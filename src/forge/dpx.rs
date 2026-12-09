//! Hopper/Blackwell (SM90+) DPX 3-input sorting and merging network synthesizer & verifier.
//!
//! Models 3-input `Sort3(a, b, c)` gates (4 instructions: `VIMNMX3` min/max + 2x `LOP3.LUT 0x96`)
//! combined with 2-input `Sort2(a, b)` gates (2 instructions: `IMNMX` min/max).

use crate::forge::common::{low_mask_u64, scan_exhaustive_64, SelectionTask, BASIS_64};
use crate::json::{parse_json, write_file_creating_parents};
use std::fs;
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpxGate {
    Sort2(usize, usize),
    Sort3(usize, usize, usize),
}

impl DpxGate {
    pub fn wires(self) -> Vec<usize> {
        match self {
            DpxGate::Sort2(a, b) => vec![a, b],
            DpxGate::Sort3(a, b, c) => vec![a, b, c],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DpxTask {
    Sort,
    Merge(usize, usize),
    Merge3(usize, usize, usize),
    Median,
    SortedTopK(usize),
    SortedTopKMerge(usize, usize, usize),
    ByzantineTrim3(usize),
}

impl DpxTask {
    pub fn parse(s: &str) -> Self {
        if s == "sort" {
            return DpxTask::Sort;
        }
        if s == "median" {
            return DpxTask::Median;
        }
        if let Some(rest) = s.strip_prefix("sorted_topk:") {
            return DpxTask::SortedTopK(rest.parse().expect("invalid sorted_topk:K"));
        }
        if let Some(rest) = s.strip_prefix("byzantine_trim3:") {
            return DpxTask::ByzantineTrim3(rest.parse().expect("invalid byzantine_trim3:F"));
        }
        if let Some(rest) = s.strip_prefix("sorted_topk_merge:") {
            if let Some((ab, ks)) = rest.split_once(':') {
                if let Some((a, b)) = ab.split_once('x') {
                    return DpxTask::SortedTopKMerge(
                        a.parse().expect("invalid sorted_topk_merge:AxB:K"),
                        b.parse().expect("invalid sorted_topk_merge:AxB:K"),
                        ks.parse().expect("invalid sorted_topk_merge:AxB:K"),
                    );
                }
            }
        }
        if let Some(rest) = s.strip_prefix("merge:") {
            if let Some((a, b)) = rest.split_once('x') {
                return DpxTask::Merge(
                    a.parse().expect("invalid merge:AxB"),
                    b.parse().expect("invalid merge:AxB"),
                );
            }
        }
        if let Some(rest) = s.strip_prefix("merge3:") {
            let parts: Vec<&str> = rest.split('x').collect();
            if parts.len() == 3 {
                return DpxTask::Merge3(
                    parts[0].parse().expect("invalid merge3:AxBxC"),
                    parts[1].parse().expect("invalid merge3:AxBxC"),
                    parts[2].parse().expect("invalid merge3:AxBxC"),
                );
            }
        }
        panic!(
            "unknown dpx task: {s} (use sort, merge:AxB, merge3:AxBxC, median, sorted_topk:K, sorted_topk_merge:AxB:K, or byzantine_trim3:F)"
        );
    }

    pub fn label(self) -> String {
        match self {
            DpxTask::Sort => "sort".to_string(),
            DpxTask::Merge(a, b) => format!("merge:{a}x{b}"),
            DpxTask::Merge3(a, b, c) => format!("merge3:{a}x{b}x{c}"),
            DpxTask::Median => "median".to_string(),
            DpxTask::SortedTopK(k) => format!("sorted_topk:{k}"),
            DpxTask::SortedTopKMerge(a, b, k) => format!("sorted_topk_merge:{a}x{b}:{k}"),
            DpxTask::ByzantineTrim3(f) => format!("byzantine_trim3:{f}"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DpxNetwork {
    pub n: usize,
    pub task: DpxTask,
    pub layers: Vec<Vec<DpxGate>>,
}

impl DpxNetwork {
    pub fn stats(&self) -> (usize, usize, usize, usize) {
        let (mut s3, mut s2) = (0usize, 0usize);
        for layer in &self.layers {
            for &g in layer {
                match g {
                    DpxGate::Sort3(_, _, _) => s3 += 1,
                    DpxGate::Sort2(_, _) => s2 += 1,
                }
            }
        }
        (self.layers.len(), 4 * s3 + 2 * s2, s3, s2)
    }
}

#[inline]
fn eval_dpx_u64(layers: &[Vec<DpxGate>], mut v: u64) -> u64 {
    for layer in layers {
        for &gate in layer {
            match gate {
                DpxGate::Sort2(a, b) => {
                    let (ba, bb) = ((v >> a) & 1, (v >> b) & 1);
                    v = (v & !((1u64 << a) | (1u64 << b))) | ((ba & bb) << a) | ((ba | bb) << b);
                }
                DpxGate::Sort3(a, b, c) => {
                    let (ba, bb, bc) = ((v >> a) & 1, (v >> b) & 1, (v >> c) & 1);
                    let lo = ba & bb & bc;
                    let mid = (ba & bb) | (ba & bc) | (bb & bc);
                    let hi = ba | bb | bc;
                    v = (v & !((1u64 << a) | (1u64 << b) | (1u64 << c)))
                        | (lo << a)
                        | (mid << b)
                        | (hi << c);
                }
            }
        }
    }
    v
}

/// Evaluate a DPX network ascending on 64 binary inputs in parallel (bit-parallel SWAR).
#[inline]
fn eval_dpx_64(layers: &[Vec<DpxGate>], wires: &mut [u64]) {
    for layer in layers {
        for &g in layer {
            match g {
                DpxGate::Sort2(a, b) => {
                    let (va, vb) = (wires[a], wires[b]);
                    wires[a] = va & vb;
                    wires[b] = va | vb;
                }
                DpxGate::Sort3(a, b, c) => {
                    let (va, vb, vc) = (wires[a], wires[b], wires[c]);
                    wires[a] = va & vb & vc;
                    wires[b] = (va & vb) | (va & vc) | (vb & vc);
                    wires[c] = va | vb | vc;
                }
            }
        }
    }
}

/// Find up to `max_found` failing binary inputs for ascending `DpxTask::Sort` using 64-way SWAR.
fn find_dpx_sort_cexs(n: usize, layers: &[Vec<DpxGate>], max_found: usize) -> Vec<u64> {
    if n <= 1 {
        return Vec::new();
    }
    scan_exhaustive_64(
        n,
        max_found,
        |inp, out| {
            out[..n].copy_from_slice(&inp[..n]);
            eval_dpx_64(layers, &mut out[..n]);
        },
        |inp, out| SelectionTask::Sort.check_bad_64(n, inp, out),
    )
}

#[inline]
fn sorted_bits_u64(n: usize, ones: u32) -> u64 {
    let o = ones as usize;
    if o == 0 || n == 0 {
        0
    } else if o >= n {
        low_mask_u64(n)
    } else {
        low_mask_u64(o) << (n - o)
    }
}

/// Enumerate all `(input_mask, total_ones)` pairs for merging ascending-sorted runs of given lengths (`sum <= 64`).
fn enum_merge_inputs(runs: &[usize]) -> Vec<(u64, u32)> {
    fn rec(runs: &[usize], offset: usize, acc_mask: u64, acc_ones: u32, out: &mut Vec<(u64, u32)>) {
        if let Some((&len, rest)) = runs.split_first() {
            for ones in 0..=len {
                let bits = if ones == 0 || offset >= 64 {
                    0u64
                } else {
                    sorted_bits_u64(len, ones as u32) << offset
                };
                rec(rest, offset + len, acc_mask | bits, acc_ones + ones as u32, out);
            }
        } else {
            out.push((acc_mask, acc_ones));
        }
    }
    let cap: usize = runs.iter().map(|&r| r + 1).product();
    let mut out = Vec::with_capacity(cap);
    rec(runs, 0, 0, 0, &mut out);
    out
}

#[cfg(feature = "sat")]
fn encode_dpx_network_sat(
    sat: &mut crate::sat::Sat,
    n: usize,
    layers: &[Vec<DpxGate>],
) -> (Vec<i32>, Vec<i32>) {
    use crate::sat::FLit;
    let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    let mut w = inputs.clone();
    for layer in layers {
        for &g in layer {
            match g {
                DpxGate::Sort2(a, b) => {
                    let (va, vb) = (FLit::Lit(w[a]), FLit::Lit(w[b]));
                    let lo = sat.new_var();
                    let hi = sat.new_var();
                    sat.encode_imp_and(FLit::True, FLit::Lit(lo), va, vb);
                    sat.encode_imp_or(FLit::True, FLit::Lit(hi), va, vb);
                    w[a] = lo;
                    w[b] = hi;
                }
                DpxGate::Sort3(a, b, c) => {
                    let (va, vb, vc) = (FLit::Lit(w[a]), FLit::Lit(w[b]), FLit::Lit(w[c]));
                    let (lo, mid, hi) = (sat.new_var(), sat.new_var(), sat.new_var());
                    sat.encode_imp_sort3(
                        FLit::True,
                        va,
                        vb,
                        vc,
                        FLit::Lit(lo),
                        FLit::Lit(mid),
                        FLit::Lit(hi),
                    );
                    w[a] = lo;
                    w[b] = mid;
                    w[c] = hi;
                }
            }
        }
    }
    (inputs, w)
}

#[cfg(feature = "sat")]
fn verify_dpx_sort_sat(n: usize, layers: &[Vec<DpxGate>]) -> Result<(), String> {
    use crate::sat::Sat;
    let mut sat = Sat::new(120_000);
    let (_inputs, w) = encode_dpx_network_sat(&mut sat, n, layers);
    let mut bads = Vec::with_capacity(n.saturating_sub(1));
    for i in 0..n.saturating_sub(1) {
        let bv = sat.new_var();
        sat.add_clause(&[-bv, w[i]]);
        sat.add_clause(&[-bv, -w[i + 1]]);
        bads.push(bv);
    }
    sat.add_clause(&bads);
    match sat.solve() {
        20 => Ok(()),
        10 => Err(format!("DPX Sort({n}) SAT counterexample found")),
        rc => Err(format!("DPX Sort({n}) CaDiCaL returned unknown ({rc})")),
    }
}

#[cfg(feature = "sat")]
fn verify_dpx_sorted_topk_sat(n: usize, k: usize, layers: &[Vec<DpxGate>]) -> Result<(), String> {
    use crate::sat::Sat;
    for wt in 1..=k {
        let mut sat = Sat::new(120_000);
        let (inputs, w) = encode_dpx_network_sat(&mut sat, n, layers);
        sat.encode_exact_weight(&inputs, wt);
        let bad: Vec<i32> = ((n - wt)..n).map(|idx| -w[idx]).collect();
        sat.add_clause(&bad);
        match sat.solve() {
            20 => {}
            10 => {
                return Err(format!(
                    "DPX SortedTopK({n}, {k}) failed on Hamming-weight slice {wt}"
                ));
            }
            rc => {
                return Err(format!(
                    "DPX SortedTopK({n}, {k}) CaDiCaL returned unknown ({rc}) on slice {wt}"
                ));
            }
        }
    }
    Ok(())
}

#[cfg(feature = "sat")]
fn verify_dpx_byz_trim3_sat(n: usize, f: usize, layers: &[Vec<DpxGate>]) -> Result<(), String> {
    use crate::sat::Sat;
    if !n.is_multiple_of(3) {
        return Err(format!("ByzantineTrim3 expects N divisible by 3, got {n}"));
    }
    let m = n / 3;
    for (wt, sign, label) in [(f, 1i32, "top"), (n - f, -1i32, "bottom")] {
        let mut sat = Sat::new(120_000);
        let (inputs, w) = encode_dpx_network_sat(&mut sat, n, layers);
        sat.encode_exact_weight(&inputs, wt);
        let bad: Vec<i32> = (m..(2 * m)).map(|idx| sign * w[idx]).collect();
        sat.add_clause(&bad);
        match sat.solve() {
            20 => {}
            10 => {
                return Err(format!(
                    "DPX ByzantineTrim3({n}, f={f}) leaked a {label}-{f} outlier into middle third"
                ));
            }
            rc => {
                return Err(format!(
                    "DPX ByzantineTrim3({n}, f={f}) CaDiCaL returned unknown ({rc}) on {label} slice"
                ));
            }
        }
    }
    Ok(())
}

fn verify_dpx_median_swar(n: usize, layers: &[Vec<DpxGate>]) -> Result<(), String> {
    use std::sync::atomic::{AtomicBool, Ordering};
    if n == 0 || n.is_multiple_of(2) {
        return Err(format!("DPX Median expects odd N >= 1, got {n}"));
    }
    if n == 1 {
        return Ok(());
    }
    if n < 6 {
        let cex = scan_exhaustive_64(
            n,
            1,
            |inp, out| {
                out[..n].copy_from_slice(&inp[..n]);
                eval_dpx_64(layers, &mut out[..n]);
            },
            |inp, out| SelectionTask::Median.check_bad_64(n, inp, out),
        );
        return if cex.is_empty() {
            Ok(())
        } else {
            Err(format!("DPX Median({n}) failed on mask=0x{:x}", cex[0]))
        };
    }
    if n > 28 {
        return Err(format!("DPX Median SWAR supports odd N <= 28, got {n}"));
    }
    let med = n / 2;
    let thresh = n.div_ceil(2);
    let mut exp_mask = vec![0u64; n - 5];
    for (u, slot) in exp_mask.iter_mut().enumerate() {
        let mut m = 0u64;
        for lane in 0..64usize {
            if u + (lane.count_ones() as usize) >= thresh {
                m |= 1u64 << lane;
            }
        }
        *slot = m;
    }
    let hi_count = 1u64 << (n - 6);
    let n_threads = if hi_count >= 4096 {
        std::thread::available_parallelism()
            .map(|x| x.get())
            .unwrap_or(4)
            .min(8)
    } else {
        1
    };
    let failed = AtomicBool::new(false);
    let exp_ref = &exp_mask;
    std::thread::scope(|s| {
        let chunk = hi_count.div_ceil(n_threads as u64);
        for t in 0..n_threads {
            let start = (t as u64) * chunk;
            let end = (start + chunk).min(hi_count);
            if start >= end {
                continue;
            }
            let failed_ref = &failed;
            s.spawn(move || {
                let mut wires = [0u64; 32];
                for hi in start..end {
                    if (hi & 0x3FFF) == 0 && failed_ref.load(Ordering::Relaxed) {
                        return;
                    }
                    wires[..6].copy_from_slice(&BASIS_64);
                    for (offset, slot) in wires[6..n].iter_mut().enumerate() {
                        *slot = if ((hi >> offset) & 1) != 0 { !0u64 } else { 0 };
                    }
                    eval_dpx_64(layers, &mut wires[..n]);
                    if wires[med] != exp_ref[hi.count_ones() as usize] {
                        failed_ref.store(true, Ordering::Relaxed);
                        return;
                    }
                }
            });
        }
    });
    if failed.load(Ordering::Relaxed) {
        return Err(format!("DPX Median({n}) failed SWAR verification"));
    }
    Ok(())
}

/// Exhaustively (for small `N`) or via exact `2^N` CaDiCaL Tseitin UNSAT verifies a 3-input + 2-input DPX network,
/// checking per-layer wire disjointness and monotone 0-1 correctness (self-dual ascending check only!).
pub fn verify_dpx_exhaustive(net: &DpxNetwork) -> Result<(usize, usize, usize, usize), String> {
    if net.n == 0 {
        return Err("DPX network requires N >= 1".to_string());
    }
    for (li, layer) in net.layers.iter().enumerate() {
        let mut used = vec![false; net.n];
        for &g in layer {
            let ws = g.wires();
            for &w in &ws {
                if w >= net.n {
                    return Err(format!("layer {li}: wire {w} >= N={}", net.n));
                }
                if used[w] {
                    return Err(format!("layer {li}: wire {w} used twice in same layer"));
                }
                used[w] = true;
            }
            if ws.windows(2).any(|p| p[0] >= p[1]) {
                return Err(format!("layer {li}: non-standard wire order {ws:?}"));
            }
        }
    }

    match net.task {
        DpxTask::Sort => {
            // Sort2/Sort3 are self-dual under bit complement, so ascending verification is 100% sufficient!
            if net.n <= 18 {
                if let Some(&mask) = find_dpx_sort_cexs(net.n, &net.layers, 1).first() {
                    let out = eval_dpx_u64(&net.layers, mask);
                    let want = sorted_bits_u64(net.n, mask.count_ones());
                    return Err(format!(
                        "Sort({}) failed on mask=0x{mask:x}: got 0x{out:x}, want 0x{want:x}",
                        net.n
                    ));
                }
            } else {
                #[cfg(feature = "sat")]
                {
                    verify_dpx_sort_sat(net.n, &net.layers)?;
                }
                #[cfg(not(feature = "sat"))]
                {
                    if net.n > 24 {
                        return Err(format!(
                            "DPX Sort({}) requires SAT feature for N > 24",
                            net.n
                        ));
                    }
                    if let Some(&mask) = find_dpx_sort_cexs(net.n, &net.layers, 1).first() {
                        let out = eval_dpx_u64(&net.layers, mask);
                        let want = sorted_bits_u64(net.n, mask.count_ones());
                        return Err(format!(
                            "Sort({}) failed on mask=0x{mask:x}: got 0x{out:x}, want 0x{want:x}",
                            net.n
                        ));
                    }
                }
            }
        }
        DpxTask::Merge(a, b) => {
            if a + b != net.n || net.n > 64 {
                return Err(format!("Merge({a},{b}) invalid for N={} (requires a+b==N <= 64)", net.n));
            }
            for (mask, ones) in enum_merge_inputs(&[a, b]) {
                let (out, want) = (eval_dpx_u64(&net.layers, mask), sorted_bits_u64(net.n, ones));
                if out != want {
                    return Err(format!("Merge({a},{b}) failed on 0x{mask:x}: got 0x{out:x}, want 0x{want:x}"));
                }
            }
        }
        DpxTask::Merge3(a, b, c) => {
            if a + b + c != net.n || net.n > 64 {
                return Err(format!("Merge3({a},{b},{c}) invalid for N={} (requires a+b+c==N <= 64)", net.n));
            }
            for (mask, ones) in enum_merge_inputs(&[a, b, c]) {
                let (out, want) = (eval_dpx_u64(&net.layers, mask), sorted_bits_u64(net.n, ones));
                if out != want {
                    return Err(format!("Merge3({a},{b},{c}) failed on 0x{mask:x}: got 0x{out:x}, want 0x{want:x}"));
                }
            }
        }
        DpxTask::Median => {
            verify_dpx_median_swar(net.n, &net.layers)?;
        }
        DpxTask::SortedTopK(k) => {
            if k == 0 || k > net.n {
                return Err(format!("SortedTopK({k}) out of bounds for N={}", net.n));
            }
            #[cfg(feature = "sat")]
            {
                verify_dpx_sorted_topk_sat(net.n, k, &net.layers)?;
            }
            #[cfg(not(feature = "sat"))]
            {
                if net.n > 18 {
                    return Err(format!(
                        "DPX SortedTopK({}, {k}) requires SAT feature for N > 18",
                        net.n
                    ));
                }
                let top_mask = low_mask_u64(k) << (net.n - k);
                for mask in 0u64..(1u64 << net.n) {
                    let top_ones = (mask.count_ones() as usize).min(k) as u32;
                    let out = eval_dpx_u64(&net.layers, mask);
                    if (out & top_mask) != sorted_bits_u64(net.n, top_ones) {
                        return Err(format!(
                            "SortedTopK({}, {k}) failed on mask=0x{mask:x}",
                            net.n
                        ));
                    }
                }
            }
        }
        DpxTask::SortedTopKMerge(a, b, k) => {
            if a + b != net.n || k == 0 || k > net.n || net.n > 64 {
                return Err(format!("SortedTopKMerge({a},{b},{k}) invalid for N={}", net.n));
            }
            let top_mask = low_mask_u64(k) << (net.n - k);
            for (mask, ones) in enum_merge_inputs(&[a, b]) {
                let out = eval_dpx_u64(&net.layers, mask) & top_mask;
                let want_top = sorted_bits_u64(net.n, (ones as usize).min(k) as u32);
                if out != want_top {
                    return Err(format!(
                        "SortedTopKMerge({a},{b},{k}) failed on 0x{mask:x}: got 0x{out:x}, want 0x{want_top:x}"
                    ));
                }
            }
        }
        DpxTask::ByzantineTrim3(f) => {
            if !net.n.is_multiple_of(3) || f == 0 || f >= net.n / 3 {
                return Err(format!("ByzantineTrim3(f={f}) invalid for N={}", net.n));
            }
            #[cfg(feature = "sat")]
            {
                verify_dpx_byz_trim3_sat(net.n, f, &net.layers)?;
            }
            #[cfg(not(feature = "sat"))]
            {
                return Err(format!(
                    "DPX ByzantineTrim3({}, f={f}) requires SAT feature",
                    net.n
                ));
            }
        }
    }
    Ok(net.stats())
}

// =============================================================================
// Native Constructive DPX Builders (Antipodal Mod-3 Merge-Sort & ByzTrim3)
// =============================================================================

fn merge_parallel_layers(dst: &mut Vec<Vec<DpxGate>>, src: &[Vec<DpxGate>]) {
    if dst.len() < src.len() {
        dst.resize_with(src.len(), Vec::new);
    }
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        d.extend_from_slice(s);
    }
}

fn am3_merge_wires(a: &[usize], b: &[usize]) -> Vec<Vec<DpxGate>> {
    let (n1, n2) = (a.len(), b.len());
    let tot = n1 + n2;
    if tot <= 1 || n1 == 0 || n2 == 0 {
        return Vec::new();
    }
    if tot == 2 {
        return vec![vec![DpxGate::Sort2(a[0], b[0])]];
    }
    if tot == 3 {
        let mut ws = [0usize; 3];
        for (i, &w) in a.iter().chain(b.iter()).enumerate() {
            ws[i] = w;
        }
        ws.sort_unstable();
        return vec![vec![DpxGate::Sort3(ws[0], ws[1], ws[2])]];
    }
    let mut sub_a: [Vec<usize>; 3] = Default::default();
    let mut sub_b: [Vec<usize>; 3] = Default::default();
    for (i, &w) in a.iter().enumerate() {
        sub_a[i % 3].push(w);
    }
    for (j, &w) in b.iter().enumerate() {
        sub_b[2 - (j % 3)].push(w);
    }
    let mut layers: Vec<Vec<DpxGate>> = Vec::new();
    let mut cols: [Vec<usize>; 3] = Default::default();
    for r in 0..3 {
        let mut merged = Vec::with_capacity(sub_a[r].len() + sub_b[r].len());
        merged.extend_from_slice(&sub_a[r]);
        merged.extend_from_slice(&sub_b[r]);
        merge_parallel_layers(&mut layers, &am3_merge_wires(&sub_a[r], &sub_b[r]));
        cols[r] = merged;
    }
    let max_rows = cols.iter().map(Vec::len).max().unwrap_or(0);
    let mut cleanup = Vec::with_capacity(max_rows);
    for row in 0..max_rows {
        let mut ws: Vec<usize> = cols
            .iter()
            .filter_map(|c| c.get(row).copied())
            .collect();
        ws.sort_unstable();
        match ws.len() {
            2 => cleanup.push(DpxGate::Sort2(ws[0], ws[1])),
            3 => cleanup.push(DpxGate::Sort3(ws[0], ws[1], ws[2])),
            _ => {}
        }
    }
    if !cleanup.is_empty() {
        layers.push(cleanup);
    }
    layers
}

/// Exact depth-optimal (`ceil(log_3(n1 + n2))`) Antipodal Mod-3 2-Way Merge network.
pub fn build_am3_merge(n1: usize, n2: usize) -> DpxNetwork {
    let a: Vec<usize> = (0..n1).collect();
    let b: Vec<usize> = (n1..(n1 + n2)).collect();
    DpxNetwork {
        n: n1 + n2,
        task: DpxTask::Merge(n1, n2),
        layers: am3_merge_wires(&a, &b),
    }
}

/// Constructive Antipodal Mod-3 DPX Merge-Sort for arbitrary `N >= 2`.
pub fn build_am3_sort(n: usize) -> DpxNetwork {
    fn rec(wires: &[usize]) -> Vec<Vec<DpxGate>> {
        match wires.len() {
            0 | 1 => Vec::new(),
            2 => vec![vec![DpxGate::Sort2(wires[0], wires[1])]],
            3 => vec![vec![DpxGate::Sort3(wires[0], wires[1], wires[2])]],
            len => {
                let mid = len / 2;
                let mut layers = rec(&wires[..mid]);
                merge_parallel_layers(&mut layers, &rec(&wires[mid..]));
                layers.extend(am3_merge_wires(&wires[..mid], &wires[mid..]));
                layers
            }
        }
    }
    let wires: Vec<usize> = (0..n).collect();
    DpxNetwork {
        n,
        task: DpxTask::Sort,
        layers: rec(&wires),
    }
}

/// Hollow-Triangle-Free 3-Partite `Sort3` Byzantine Trimmed Mean (`N = 3m`, depth `D = f`).
pub fn build_byz_trim3(n: usize, f: usize) -> DpxNetwork {
    assert!(n.is_multiple_of(3), "ByzTrim3 requires N divisible by 3");
    let m = n / 3;
    assert!(f > 0 && f < m, "ByzTrim3 requires 0 < f < N/3");
    let mut shifts: Vec<(usize, usize)> = Vec::with_capacity(f);
    let is_valid = |(ac, bc): (usize, usize), cur: &[(usize, usize)]| -> bool {
        let dc = (bc + m - ac) % m;
        for &(a, b) in cur {
            if a == ac || b == bc || (b + m - a) % m == dc {
                return false;
            }
        }
        for (i, &(ai, _)) in cur.iter().enumerate() {
            for (j, &(aj, bj)) in cur.iter().enumerate() {
                if i != j && (ai + (bj + m - aj) % m) % m == bc {
                    return false;
                }
            }
        }
        true
    };
    let mut quad_ok = true;
    for j in 0..f {
        let cand = (j % m, (j * (j + 3) / 2) % m);
        if is_valid(cand, &shifts) {
            shifts.push(cand);
        } else {
            quad_ok = false;
            break;
        }
    }
    if !quad_ok {
        shifts.clear();
        shifts.push((0, 0));
        fn dfs(
            m: usize,
            f: usize,
            start_a: usize,
            shifts: &mut Vec<(usize, usize)>,
            is_valid: &impl Fn((usize, usize), &[(usize, usize)]) -> bool,
        ) -> bool {
            if shifts.len() == f {
                return true;
            }
            for a in start_a..m {
                for b in 1..m {
                    if is_valid((a, b), shifts) {
                        shifts.push((a, b));
                        if dfs(m, f, a + 1, shifts, is_valid) {
                            return true;
                        }
                        shifts.pop();
                    }
                }
            }
            false
        }
        assert!(
            dfs(m, f, 1, &mut shifts, &is_valid),
            "no hollow-triangle-free shift set exists for N={n} (m={m}), f={f}"
        );
    }
    let layers = shifts
        .iter()
        .map(|&(a, b)| {
            (0..m)
                .map(|u| DpxGate::Sort3(u, m + (u + a) % m, 2 * m + (u + b) % m))
                .collect()
        })
        .collect();
    DpxNetwork {
        n,
        task: DpxTask::ByzantineTrim3(f),
        layers,
    }
}

pub fn save_dpx_json(path: &Path, net: &DpxNetwork) {
    let (depth, insns, s3, s2) = net.stats();
    let mut out = format!(
        "{{\n  \"N\": {},\n  \"task\": \"{}\",\n  \"depth\": {depth},\n  \"insns\": {insns},\n  \"sort3\": {s3},\n  \"sort2\": {s2},\n  \"layers\": [\n",
        net.n,
        net.task.label()
    );
    for (li, layer) in net.layers.iter().enumerate() {
        let gs: Vec<String> = layer
            .iter()
            .map(|&g| match g {
                DpxGate::Sort2(a, b) => format!("[{a}, {b}]"),
                DpxGate::Sort3(a, b, c) => format!("[{a}, {b}, {c}]"),
            })
            .collect();
        let comma = if li + 1 < net.layers.len() { "," } else { "" };
        out.push_str(&format!("    [{}]{comma}\n", gs.join(", ")));
    }
    out.push_str("  ]\n}\n");
    write_file_creating_parents(path, &out).expect("write dpx json");
}

pub fn load_dpx_json(path: &str) -> DpxNetwork {
    let raw = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed to read {path}: {e}"));
    let doc = parse_json(&raw).unwrap_or_else(|e| panic!("invalid JSON in {path}: {e}"));
    let n = doc
        .get("N")
        .and_then(|v| v.as_usize())
        .unwrap_or_else(|| panic!("missing \"N\" in {path}"));
    let task = doc
        .get("task")
        .and_then(|v| v.as_str())
        .map(DpxTask::parse)
        .unwrap_or(DpxTask::Sort);
    let raw_layers = doc
        .get("layers")
        .and_then(|v| v.as_arr())
        .unwrap_or_else(|| panic!("missing \"layers\" in {path}"));
    let mut layers = Vec::with_capacity(raw_layers.len());
    for lval in raw_layers {
        let arr = lval
            .as_arr()
            .unwrap_or_else(|| panic!("invalid layer entry in {path}"));
        let mut layer = Vec::with_capacity(arr.len());
        for gval in arr {
            let ws = gval
                .as_usize_vec()
                .unwrap_or_else(|| panic!("invalid gate entry in {path}"));
            let gate = match ws.as_slice() {
                [a, b] => DpxGate::Sort2(*a, *b),
                [a, b, c] => DpxGate::Sort3(*a, *b, *c),
                other => panic!("invalid DPX gate arity in {path}: {other:?}"),
            };
            layer.push(gate);
        }
        layers.push(layer);
    }
    DpxNetwork { n, task, layers }
}

#[cfg(feature = "sat")]
pub struct DpxForgeConfig {
    pub n: usize,
    pub task: DpxTask,
    pub depth: usize,
    pub max_insns: Option<usize>,
    pub out_path: Option<std::path::PathBuf>,
}

#[cfg(feature = "sat")]
pub fn run_dpx_forge(cfg: DpxForgeConfig) {
    use crate::sat::{FLit, Sat};
    use crate::search::super_sat::state_window;
    use std::time::Instant;

    let t0 = Instant::now();
    let n = cfg.n;
    let d_max = cfg.depth;
    assert!((3..=16).contains(&n), "dpx-forge supports 3 <= N <= 16");
    match cfg.task {
        DpxTask::Merge(a, b) => assert_eq!(a + b, n, "merge:AxB must satisfy A + B == N"),
        DpxTask::Merge3(a, b, c) => {
            assert_eq!(a + b + c, n, "merge3:AxBxC must satisfy A + B + C == N")
        }
        DpxTask::Sort => {}
        other => panic!("dpx-forge synthesis supports sort/merge/merge3; got {other:?}"),
    }

    let mut g2_list: Vec<(usize, usize)> = Vec::new();
    let mut inc2 = vec![Vec::new(); n];
    for a in 0..n {
        for b in (a + 1)..n {
            let gi = g2_list.len();
            g2_list.push((a, b));
            inc2[a].push(gi);
            inc2[b].push(gi);
        }
    }
    let mut g3_list: Vec<(usize, usize, usize)> = Vec::new();
    let mut inc3 = vec![Vec::new(); n];
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                let gi = g3_list.len();
                g3_list.push((a, b, c));
                inc3[a].push(gi);
                inc3[b].push(gi);
                inc3[c].push(gi);
            }
        }
    }

    let l0_allowed = |lo: usize, hi: usize| -> bool {
        match cfg.task {
            DpxTask::Merge(ma, _) => !(hi < ma || lo >= ma),
            DpxTask::Merge3(ma, mb, _) => {
                !((hi < ma) || (lo >= ma && hi < ma + mb) || (lo >= ma + mb))
            }
            _ => true,
        }
    };

    let mut sat = Sat::new(120_000);
    let mut g2_vars: Vec<Vec<FLit>> = vec![vec![FLit::False; g2_list.len()]; d_max];
    let mut g3_vars: Vec<Vec<FLit>> = vec![vec![FLit::False; g3_list.len()]; d_max];
    let mut idle_vars: Vec<Vec<i32>> = vec![Vec::with_capacity(n); d_max];

    for d in 0..d_max {
        for (gi, &(a, b)) in g2_list.iter().enumerate() {
            if d > 0 || l0_allowed(a, b) {
                g2_vars[d][gi] = FLit::Lit(sat.new_var());
            }
        }
        for (gi, &(a, _, c)) in g3_list.iter().enumerate() {
            if d > 0 || l0_allowed(a, c) {
                g3_vars[d][gi] = FLit::Lit(sat.new_var());
            }
        }
        for w in 0..n {
            let idle_w = sat.new_var();
            idle_vars[d].push(idle_w);
            let mut inc = Vec::with_capacity(1 + inc2[w].len() + inc3[w].len());
            inc.push(idle_w);
            for &gi in &inc2[w] {
                if let FLit::Lit(v) = g2_vars[d][gi] {
                    inc.push(v);
                }
            }
            for &gi in &inc3[w] {
                if let FLit::Lit(v) = g3_vars[d][gi] {
                    inc.push(v);
                }
            }
            sat.encode_exactly_one(&inc);
        }
    }

    if let Some(max_insns) = cfg.max_insns {
        let mut units: Vec<i32> = Vec::new();
        for d in 0..d_max {
            for &fl in &g2_vars[d] {
                if let FLit::Lit(v) = fl {
                    units.push(v);
                }
            }
            for &fl in &g3_vars[d] {
                if let FLit::Lit(v) = fl {
                    units.push(v);
                    units.push(v);
                }
            }
        }
        sat.encode_at_most_k(&units, max_insns / 2);
    }

    let add_pattern = |sat: &mut Sat, mask: u64| {
        let (ch_beg, ch_end) = state_window(n, mask);
        if ch_beg >= ch_end {
            return;
        }
        let target = sorted_bits_u64(n, mask.count_ones());
        let mut wire_lits: Vec<Vec<FLit>> = vec![vec![FLit::False; n]; d_max + 1];
        for (d, row) in wire_lits.iter_mut().enumerate() {
            for (w, cell) in row.iter_mut().enumerate() {
                *cell = if w < ch_beg {
                    FLit::False
                } else if w >= ch_end {
                    FLit::True
                } else if d == 0 {
                    if ((mask >> w) & 1) != 0 { FLit::True } else { FLit::False }
                } else if d == d_max {
                    if ((target >> w) & 1) != 0 { FLit::True } else { FLit::False }
                } else {
                    FLit::Lit(sat.new_var())
                };
            }
        }

        for d in 0..d_max {
            for w in ch_beg..ch_end {
                sat.encode_imp_eq(FLit::Lit(idle_vars[d][w]), wire_lits[d + 1][w], wire_lits[d][w]);
            }
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                let g = g2_vars[d][gi];
                if g == FLit::False || b < ch_beg || a >= ch_end {
                    continue;
                }
                sat.encode_imp_and(g, wire_lits[d + 1][a], wire_lits[d][a], wire_lits[d][b]);
                sat.encode_imp_or(g, wire_lits[d + 1][b], wire_lits[d][a], wire_lits[d][b]);
            }
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                let g = g3_vars[d][gi];
                if g == FLit::False || c < ch_beg || a >= ch_end {
                    continue;
                }
                sat.encode_imp_sort3(
                    g,
                    wire_lits[d][a],
                    wire_lits[d][b],
                    wire_lits[d][c],
                    wire_lits[d + 1][a],
                    wire_lits[d + 1][b],
                    wire_lits[d + 1][c],
                );
            }
        }
    };

    let merge_inputs: Vec<(u64, u32)> = match cfg.task {
        DpxTask::Merge(a, b) => enum_merge_inputs(&[a, b]),
        DpxTask::Merge3(a, b, c) => enum_merge_inputs(&[a, b, c]),
        _ => Vec::new(),
    };

    let mut added = 0usize;
    match cfg.task {
        DpxTask::Merge(_, _) | DpxTask::Merge3(_, _, _) => {
            for &(m, ones) in &merge_inputs {
                if m != sorted_bits_u64(n, ones) {
                    add_pattern(&mut sat, m);
                    added += 1;
                }
            }
        }
        DpxTask::Sort => {
            if n <= 6 {
                for m in 1u64..low_mask_u64(n) {
                    if m != sorted_bits_u64(n, m.count_ones()) {
                        add_pattern(&mut sat, m);
                        added += 1;
                    }
                }
            } else {
                for k in 1..n {
                    add_pattern(&mut sat, low_mask_u64(k));
                    added += 1;
                }
                add_pattern(&mut sat, 0x5555_5555_5555_5555u64 & low_mask_u64(n));
                add_pattern(&mut sat, 0xAAAA_AAAA_AAAA_AAAAu64 & low_mask_u64(n));
                added += 2;
            }
        }
        other => unreachable!("unsupported dpx-forge task {other:?}"),
    }

    println!(
        "[dpx-forge] task={} N={n} D={d_max} max_insns={:?} (seeded {added} patterns)",
        cfg.task.label(),
        cfg.max_insns
    );

    let mut round = 0usize;
    loop {
        round += 1;
        let res = sat.solve();
        if res == 20 {
            println!(
                "UNSAT ({:.2}s, {round} rounds, {added} patterns): no DPX {} network for N={n} D={d_max} max_insns={:?}",
                t0.elapsed().as_secs_f64(),
                cfg.task.label(),
                cfg.max_insns
            );
            return;
        }
        if res != 10 {
            println!("UNKNOWN / interrupted after {:.2}s", t0.elapsed().as_secs_f64());
            return;
        }

        let mut layers: Vec<Vec<DpxGate>> = Vec::with_capacity(d_max);
        for d in 0..d_max {
            let mut layer = Vec::new();
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                if let FLit::Lit(v) = g3_vars[d][gi] {
                    if sat.val_true(v) {
                        layer.push(DpxGate::Sort3(a, b, c));
                    }
                }
            }
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                if let FLit::Lit(v) = g2_vars[d][gi] {
                    if sat.val_true(v) {
                        layer.push(DpxGate::Sort2(a, b));
                    }
                }
            }
            layers.push(layer);
        }
        let net = DpxNetwork {
            n,
            task: cfg.task,
            layers,
        };

        let cexs: Vec<u64> = match cfg.task {
            DpxTask::Sort => find_dpx_sort_cexs(n, &net.layers, 16),
            DpxTask::Merge(_, _) | DpxTask::Merge3(_, _, _) => merge_inputs
                .iter()
                .filter(|&&(m, ones)| eval_dpx_u64(&net.layers, m) != sorted_bits_u64(n, ones))
                .map(|&(m, _)| m)
                .take(16)
                .collect(),
            other => unreachable!("unsupported dpx-forge task {other:?}"),
        };

        if cexs.is_empty() {
            let (depth, insns, s3, s2) = verify_dpx_exhaustive(&net).expect("exact DPX verify");
            println!(
                "FOUND VERIFIED DPX {} N={n}: D={depth} insns={insns} ({s3}xSort3 + {s2}xSort2) in {:.2}s ({round} rounds, {added} patterns)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref p) = cfg.out_path {
                save_dpx_json(p, &net);
                println!("Saved to {}", p.display());
            }
            return;
        }

        for m in cexs {
            add_pattern(&mut sat, m);
            added += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dpx_constructive_am3_merge_and_sort() {
        for n1 in 1..=10 {
            for n2 in 1..=10 {
                let net = build_am3_merge(n1, n2);
                verify_dpx_exhaustive(&net)
                    .unwrap_or_else(|e| panic!("AM3 merge({n1},{n2}) failed: {e}"));
                let (d, _, _, _) = net.stats();
                let mut bound = 0usize;
                let mut cap = 1usize;
                while cap < n1 + n2 {
                    cap *= 3;
                    bound += 1;
                }
                assert!(
                    d <= bound,
                    "AM3 merge({n1},{n2}) depth {d} > ceil(log_3({}))={bound}",
                    n1 + n2
                );
            }
        }
        for n in 2..=12 {
            let net = build_am3_sort(n);
            verify_dpx_exhaustive(&net).unwrap_or_else(|e| panic!("AM3 sort({n}) failed: {e}"));
        }
    }

    #[test]
    fn test_dpx_median_small_odd_n() {
        let m3 = DpxNetwork {
            n: 3,
            task: DpxTask::Median,
            layers: vec![vec![DpxGate::Sort3(0, 1, 2)]],
        };
        assert!(verify_dpx_exhaustive(&m3).is_ok());
    }

    #[cfg(feature = "sat")]
    #[test]
    fn test_dpx_constructive_byz_trim3() {
        for (n, f) in [(12, 2), (24, 4)] {
            let net = build_byz_trim3(n, f);
            let (d, _, _, _) = verify_dpx_exhaustive(&net).expect("ByzTrim3 verify");
            assert_eq!(d, f);
        }
    }
}
