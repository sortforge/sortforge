//! Hopper/Blackwell (SM90+) DPX 3-input sorting and merging network synthesizer & verifier.
//!
//! Models 3-input `Sort3(a, b, c)` gates (4 instructions: `VIMNMX3` min/max + 2x `LOP3.LUT 0x96`)
//! combined with 2-input `Sort2(a, b)` gates (2 instructions: `IMNMX` min/max).

use crate::network::{full_wire_mask_u64, BASIS_64};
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
            let k: usize = rest.parse().expect("invalid sorted_topk:K");
            return DpxTask::SortedTopK(k);
        }
        if let Some(rest) = s.strip_prefix("byzantine_trim3:") {
            let f: usize = rest.parse().expect("invalid byzantine_trim3:F");
            return DpxTask::ByzantineTrim3(f);
        }
        if let Some(rest) = s.strip_prefix("sorted_topk_merge:") {
            let parts: Vec<&str> = rest.split(':').collect();
            if parts.len() == 2 {
                let ab: Vec<&str> = parts[0].split('x').collect();
                if ab.len() == 2 {
                    let a: usize = ab[0].parse().expect("invalid sorted_topk_merge:AxB:K");
                    let b: usize = ab[1].parse().expect("invalid sorted_topk_merge:AxB:K");
                    let k: usize = parts[1].parse().expect("invalid sorted_topk_merge:AxB:K");
                    return DpxTask::SortedTopKMerge(a, b, k);
                }
            }
        }
        if let Some(rest) = s.strip_prefix("merge:") {
            let parts: Vec<&str> = rest.split('x').collect();
            if parts.len() == 2 {
                let a: usize = parts[0].parse().expect("invalid merge:AxB");
                let b: usize = parts[1].parse().expect("invalid merge:AxB");
                return DpxTask::Merge(a, b);
            }
        }
        if let Some(rest) = s.strip_prefix("merge3:") {
            let parts: Vec<&str> = rest.split('x').collect();
            if parts.len() == 3 {
                let a: usize = parts[0].parse().expect("invalid merge3:AxBxC");
                let b: usize = parts[1].parse().expect("invalid merge3:AxBxC");
                let c: usize = parts[2].parse().expect("invalid merge3:AxBxC");
                return DpxTask::Merge3(a, b, c);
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
        let mut s3 = 0usize;
        let mut s2 = 0usize;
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
fn eval_dpx_u64(layers: &[Vec<DpxGate>], mut v: u64, descending: bool) -> u64 {
    for layer in layers {
        for &gate in layer {
            match gate {
                DpxGate::Sort2(a, b) => {
                    let ba = (v >> a) & 1;
                    let bb = (v >> b) & 1;
                    let lo = ba & bb;
                    let hi = ba | bb;
                    let (na, nb) = if descending { (hi, lo) } else { (lo, hi) };
                    v = (v & !((1u64 << a) | (1u64 << b))) | (na << a) | (nb << b);
                }
                DpxGate::Sort3(a, b, c) => {
                    let ba = (v >> a) & 1;
                    let bb = (v >> b) & 1;
                    let bc = (v >> c) & 1;
                    let lo = ba & bb & bc;
                    let hi = ba | bb | bc;
                    let mid = (ba & bb) | (ba & bc) | (bb & bc);
                    let (na, nb, nc) = if descending {
                        (hi, mid, lo)
                    } else {
                        (lo, mid, hi)
                    };
                    v = (v & !((1u64 << a) | (1u64 << b) | (1u64 << c)))
                        | (na << a)
                        | (nb << b)
                        | (nc << c);
                }
            }
        }
    }
    v
}

/// Evaluate a DPX network on 64 binary inputs in parallel (bit-parallel SWAR).
#[inline]
fn eval_dpx_64(layers: &[Vec<DpxGate>], wires: &mut [u64], descending: bool) {
    if !descending {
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
    } else {
        for layer in layers {
            for &g in layer {
                match g {
                    DpxGate::Sort2(a, b) => {
                        let (va, vb) = (wires[a], wires[b]);
                        wires[a] = va | vb;
                        wires[b] = va & vb;
                    }
                    DpxGate::Sort3(a, b, c) => {
                        let (va, vb, vc) = (wires[a], wires[b], wires[c]);
                        wires[a] = va | vb | vc;
                        wires[b] = (va & vb) | (va & vc) | (vb & vc);
                        wires[c] = va & vb & vc;
                    }
                }
            }
        }
    }
}

/// Find up to `max_found` failing binary inputs for `DpxTask::Sort` using 64-way bit-parallel SWAR.
fn find_dpx_sort_cexs(
    n: usize,
    layers: &[Vec<DpxGate>],
    descending: bool,
    max_found: usize,
) -> Vec<u64> {
    let mut bad_inputs = Vec::new();
    let mut wires = [0u64; 24];
    if n < 6 {
        let count = 1usize << n;
        let valid = (1u64 << count) - 1;
        for (w, slot) in wires.iter_mut().enumerate().take(n) {
            *slot = BASIS_64[w] & valid;
        }
        eval_dpx_64(layers, &mut wires, descending);
        let mut bad = 0u64;
        if !descending {
            for i in 0..(n - 1) {
                bad |= wires[i] & !wires[i + 1];
            }
        } else {
            for i in 0..(n - 1) {
                bad |= !wires[i] & wires[i + 1];
            }
        }
        bad &= valid;
        while bad != 0 && bad_inputs.len() < max_found {
            let lane = bad.trailing_zeros() as u64;
            bad &= bad - 1;
            bad_inputs.push(lane);
        }
        return bad_inputs;
    }

    let hi_count = 1u64 << (n - 6);
    for hi in 0..hi_count {
        wires[..6].copy_from_slice(&BASIS_64);
        for (offset, slot) in wires[6..n].iter_mut().enumerate() {
            *slot = if ((hi >> offset) & 1) != 0 { !0u64 } else { 0 };
        }
        eval_dpx_64(layers, &mut wires, descending);
        let mut bad = 0u64;
        if !descending {
            for i in 0..(n - 1) {
                bad |= wires[i] & !wires[i + 1];
            }
        } else {
            for i in 0..(n - 1) {
                bad |= !wires[i] & wires[i + 1];
            }
        }
        while bad != 0 && bad_inputs.len() < max_found {
            let lane = bad.trailing_zeros() as u64;
            bad &= bad - 1;
            bad_inputs.push((hi << 6) | lane);
        }
        if bad_inputs.len() >= max_found {
            break;
        }
    }
    bad_inputs
}

#[inline]
fn sorted_bits_u64(n: usize, ones: u32, descending: bool) -> u64 {
    if ones == 0 {
        return 0;
    }
    let block = if ones >= 64 {
        !0u64
    } else {
        (1u64 << ones) - 1
    };
    if descending {
        block
    } else {
        block << (n - ones as usize)
    }
}

#[cfg(feature = "sat")]
fn encode_dpx_network_sat(
    sat: &mut crate::sat::Sat,
    n: usize,
    layers: &[Vec<DpxGate>],
) -> (Vec<i32>, Vec<i32>) {
    let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    let mut w = inputs.clone();
    for layer in layers {
        for &g in layer {
            match g {
                DpxGate::Sort2(a, b) => {
                    let (va, vb) = (w[a], w[b]);
                    let lo = sat.new_var();
                    let hi = sat.new_var();
                    sat.add_clause(&[-lo, va]);
                    sat.add_clause(&[-lo, vb]);
                    sat.add_clause(&[-va, -vb, lo]);
                    sat.add_clause(&[hi, -va]);
                    sat.add_clause(&[hi, -vb]);
                    sat.add_clause(&[va, vb, -hi]);
                    w[a] = lo;
                    w[b] = hi;
                }
                DpxGate::Sort3(a, b, c) => {
                    let (va, vb, vc) = (w[a], w[b], w[c]);
                    let lo = sat.new_var();
                    let mid = sat.new_var();
                    let hi = sat.new_var();
                    sat.add_clause(&[-lo, va]);
                    sat.add_clause(&[-lo, vb]);
                    sat.add_clause(&[-lo, vc]);
                    sat.add_clause(&[-va, -vb, -vc, lo]);
                    sat.add_clause(&[hi, -va]);
                    sat.add_clause(&[hi, -vb]);
                    sat.add_clause(&[hi, -vc]);
                    sat.add_clause(&[va, vb, vc, -hi]);
                    sat.add_clause(&[-va, -vb, mid]);
                    sat.add_clause(&[-va, -vc, mid]);
                    sat.add_clause(&[-vb, -vc, mid]);
                    sat.add_clause(&[va, vb, -mid]);
                    sat.add_clause(&[va, vc, -mid]);
                    sat.add_clause(&[vb, vc, -mid]);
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
    let rc = sat.solve();
    if rc == 20 {
        Ok(())
    } else if rc == 10 {
        Err(format!("DPX Sort({n}) SAT counterexample found"))
    } else {
        Err(format!("DPX Sort({n}) CaDiCaL returned unknown ({rc})"))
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
        let rc = sat.solve();
        if rc == 10 {
            return Err(format!(
                "DPX SortedTopK({n}, {k}) failed on Hamming-weight slice {wt}"
            ));
        } else if rc != 20 {
            return Err(format!(
                "DPX SortedTopK({n}, {k}) CaDiCaL returned unknown ({rc}) on slice {wt}"
            ));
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
    // Slice 1: `f` ones -> ZERO ones may survive in middle third `m..(2*m)`.
    {
        let mut sat = Sat::new(120_000);
        let (inputs, w) = encode_dpx_network_sat(&mut sat, n, layers);
        sat.encode_exact_weight(&inputs, f);
        let bad: Vec<i32> = (m..(2 * m)).map(|idx| w[idx]).collect();
        sat.add_clause(&bad);
        let rc = sat.solve();
        if rc == 10 {
            return Err(format!(
                "DPX ByzantineTrim3({n}, f={f}) leaked a top-{f} outlier into middle third"
            ));
        } else if rc != 20 {
            return Err(format!(
                "DPX ByzantineTrim3({n}, f={f}) CaDiCaL returned unknown ({rc}) on top slice"
            ));
        }
    }
    // Slice 2: `n - f` ones (`f` zeros) -> ZERO zeros may survive in middle third `m..(2*m)`.
    {
        let mut sat = Sat::new(120_000);
        let (inputs, w) = encode_dpx_network_sat(&mut sat, n, layers);
        sat.encode_exact_weight(&inputs, n - f);
        let bad: Vec<i32> = (m..(2 * m)).map(|idx| -w[idx]).collect();
        sat.add_clause(&bad);
        let rc = sat.solve();
        if rc == 10 {
            return Err(format!(
                "DPX ByzantineTrim3({n}, f={f}) leaked a bottom-{f} outlier into middle third"
            ));
        } else if rc != 20 {
            return Err(format!(
                "DPX ByzantineTrim3({n}, f={f}) CaDiCaL returned unknown ({rc}) on bottom slice"
            ));
        }
    }
    Ok(())
}

fn verify_dpx_median_swar(n: usize, layers: &[Vec<DpxGate>]) -> Result<(), String> {
    use std::sync::atomic::{AtomicBool, Ordering};
    if n.is_multiple_of(2) {
        return Err(format!("DPX Median currently expects odd N, got {n}"));
    }
    if !(6..=28).contains(&n) {
        return Err(format!("DPX Median SWAR supports 6 <= N <= 28, got {n}"));
    }
    let med = n / 2;
    let thresh = n.div_ceil(2);
    let mut lo_pop = [0usize; 64];
    for (lane, slot) in lo_pop.iter_mut().enumerate() {
        *slot = lane.count_ones() as usize;
    }
    let mut exp_mask = vec![0u64; n - 5];
    for (u, slot) in exp_mask.iter_mut().enumerate() {
        let mut m = 0u64;
        for (lane, &lp) in lo_pop.iter().enumerate() {
            if u + lp >= thresh {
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
                    eval_dpx_64(layers, &mut wires[..n], false);
                    let u = hi.count_ones() as usize;
                    if wires[med] != exp_ref[u] {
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
/// checking per-layer wire disjointness and monotone 0-1 correctness.
pub fn verify_dpx_exhaustive(net: &DpxNetwork) -> Result<(usize, usize, usize, usize), String> {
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
            if net.n <= 18 {
                for desc in [false, true] {
                    let cexs = find_dpx_sort_cexs(net.n, &net.layers, desc, 1);
                    if let Some(&mask) = cexs.first() {
                        let out = eval_dpx_u64(&net.layers, mask, desc);
                        let want = sorted_bits_u64(net.n, mask.count_ones(), desc);
                        return Err(format!(
                            "Sort({}) desc={} failed on mask=0x{:x}: got 0x{:x}, want 0x{:x}",
                            net.n, desc, mask, out, want
                        ));
                    }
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
                    for desc in [false, true] {
                        let cexs = find_dpx_sort_cexs(net.n, &net.layers, desc, 1);
                        if let Some(&mask) = cexs.first() {
                            let out = eval_dpx_u64(&net.layers, mask, desc);
                            let want = sorted_bits_u64(net.n, mask.count_ones(), desc);
                            return Err(format!(
                                "Sort({}) desc={} failed on mask=0x{:x}: got 0x{:x}, want 0x{:x}",
                                net.n, desc, mask, out, want
                            ));
                        }
                    }
                }
            }
        }
        DpxTask::Merge(a, b) => {
            if a + b != net.n {
                return Err(format!("Merge({a},{b}) wire mismatch with N={}", net.n));
            }
            if net.n > 64 {
                return Err(format!("Merge({a},{b}) verifier supports N <= 64"));
            }
            for desc in [false, true] {
                for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, desc);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, desc);
                        let mask = va | (vb << a);
                        let out = eval_dpx_u64(&net.layers, mask, desc);
                        let want = sorted_bits_u64(net.n, (ones_a + ones_b) as u32, desc);
                        if out != want {
                            return Err(format!(
                                "Merge({a},{b}) desc={} failed on ({ones_a},{ones_b}): got 0x{:x}, want 0x{:x}",
                                desc, out, want
                            ));
                        }
                    }
                }
            }
        }
        DpxTask::Merge3(a, b, c) => {
            if a + b + c != net.n {
                return Err(format!(
                    "Merge3({a},{b},{c}) wire mismatch with N={}",
                    net.n
                ));
            }
            if net.n > 64 {
                return Err(format!("Merge3({a},{b},{c}) verifier supports N <= 64"));
            }
            for desc in [false, true] {
                for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, desc);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, desc);
                        for ones_c in 0..=c {
                            let vc = sorted_bits_u64(c, ones_c as u32, desc);
                            let mask = va | (vb << a) | (vc << (a + b));
                            let out = eval_dpx_u64(&net.layers, mask, desc);
                            let want =
                                sorted_bits_u64(net.n, (ones_a + ones_b + ones_c) as u32, desc);
                            if out != want {
                                return Err(format!(
                                    "Merge3({a},{b},{c}) desc={} failed on ({ones_a},{ones_b},{ones_c}): got 0x{:x}, want 0x{:x}",
                                    desc, out, want
                                ));
                            }
                        }
                    }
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
                for mask in 0u64..(1u64 << net.n) {
                    let ones = mask.count_ones() as usize;
                    let out = eval_dpx_u64(&net.layers, mask, false);
                    let top_ones = ones.min(k);
                    let top_mask = ((1u64 << k) - 1) << (net.n - k);
                    let want_top = if top_ones == 0 {
                        0u64
                    } else {
                        ((1u64 << top_ones) - 1) << (net.n - top_ones)
                    };
                    if (out & top_mask) != want_top {
                        return Err(format!(
                            "SortedTopK({}, {k}) failed on mask=0x{mask:x}",
                            net.n
                        ));
                    }
                }
            }
        }
        DpxTask::SortedTopKMerge(a, b, k) => {
            if a + b != net.n || k == 0 || k > net.n {
                return Err(format!(
                    "SortedTopKMerge({a},{b},{k}) invalid for N={}",
                    net.n
                ));
            }
            if net.n > 64 {
                return Err(format!(
                    "SortedTopKMerge({a},{b},{k}) verifier supports N <= 64"
                ));
            }
            let top_mask = full_wire_mask_u64(k) << (net.n - k);
            for ones_a in 0..=a {
                let va = sorted_bits_u64(a, ones_a as u32, false);
                for ones_b in 0..=b {
                    let vb = sorted_bits_u64(b, ones_b as u32, false);
                    let mask = va | (vb << a);
                    let out = eval_dpx_u64(&net.layers, mask, false);
                    let top_ones = (ones_a + ones_b).min(k) as u32;
                    let want_top = sorted_bits_u64(net.n, top_ones, false);
                    if (out & top_mask) != want_top {
                        return Err(format!(
                            "SortedTopKMerge({a},{b},{k}) failed on ({ones_a},{ones_b}): got 0x{:x}, want 0x{:x}",
                            out & top_mask,
                            want_top
                        ));
                    }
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
    let n1 = a.len();
    let n2 = b.len();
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
    // Antipodal Mod-3 decimation: A_r = {A[i] : i % 3 == r}, B_r = {B[j] : 2 - (j % 3) == r}.
    let mut sub_a: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let mut sub_b: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (i, &w) in a.iter().enumerate() {
        sub_a[i % 3].push(w);
    }
    for (j, &w) in b.iter().enumerate() {
        sub_b[2 - (j % 3)].push(w);
    }
    let mut layers: Vec<Vec<DpxGate>> = Vec::new();
    let mut cols: [Vec<usize>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for r in 0..3 {
        let mut merged = Vec::with_capacity(sub_a[r].len() + sub_b[r].len());
        merged.extend_from_slice(&sub_a[r]);
        merged.extend_from_slice(&sub_b[r]);
        let sub_layers = am3_merge_wires(&sub_a[r], &sub_b[r]);
        merge_parallel_layers(&mut layers, &sub_layers);
        cols[r] = merged;
    }
    // Single parallel cleanup layer of Sort3/Sort2 across rows (columns have spread <= 1!).
    let max_rows = cols.iter().map(|c| c.len()).max().unwrap_or(0);
    let mut cleanup = Vec::with_capacity(max_rows);
    for row in 0..max_rows {
        let mut ws = Vec::with_capacity(3);
        for col in &cols {
            if row < col.len() {
                ws.push(col[row]);
            }
        }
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

/// Exact depth-optimal (`ceil(log_3(n1 + n2))`) Antipodal Mod-3 2-Way Merge network on fixed
/// sorted inputs `A = [0..n1)` and `B = [n1..n1+n2)`.
pub fn build_am3_merge(n1: usize, n2: usize) -> DpxNetwork {
    let a: Vec<usize> = (0..n1).collect();
    let b: Vec<usize> = (n1..(n1 + n2)).collect();
    DpxNetwork {
        n: n1 + n2,
        task: DpxTask::Merge(n1, n2),
        layers: am3_merge_wires(&a, &b),
    }
}

/// Constructive Antipodal Mod-3 DPX Merge-Sort for arbitrary `N >= 2`
/// (`D ~ 0.3155 (log_2 N)^2`, exact `ceil(log_3 N)` per merge level).
pub fn build_am3_sort(n: usize) -> DpxNetwork {
    fn rec(wires: &[usize]) -> Vec<Vec<DpxGate>> {
        let len = wires.len();
        if len <= 1 {
            return Vec::new();
        }
        if len == 2 {
            return vec![vec![DpxGate::Sort2(wires[0], wires[1])]];
        }
        if len == 3 {
            return vec![vec![DpxGate::Sort3(wires[0], wires[1], wires[2])]];
        }
        let mid = len / 2;
        let left = rec(&wires[..mid]);
        let right = rec(&wires[mid..]);
        let mut layers = left;
        merge_parallel_layers(&mut layers, &right);
        let merge_layers = am3_merge_wires(&wires[..mid], &wires[mid..]);
        layers.extend(merge_layers);
        layers
    }
    let wires: Vec<usize> = (0..n).collect();
    DpxNetwork {
        n,
        task: DpxTask::Sort,
        layers: rec(&wires),
    }
}

/// Hollow-Triangle-Free 3-Partite `Sort3` Byzantine Trimmed Mean (`N = 3m`, depth `D = f`).
/// Uses quadratic triangle-free shifts `a_j = j, b_j = j(j+3)/2 (mod m)` when `m` is large enough,
/// with automatic greedy hollow-triangle-free shift selection for small `m`.
pub fn build_byz_trim3(n: usize, f: usize) -> DpxNetwork {
    assert!(n.is_multiple_of(3), "ByzTrim3 requires N divisible by 3");
    let m = n / 3;
    assert!(f > 0 && f < m, "ByzTrim3 requires 0 < f < N/3");
    // Choose shifts (a_j, b_j) mod m with distinct a_j, distinct b_j, distinct (b_j - a_j) mod m,
    // and zero hollow triangles a_i + (b_j - a_j) == b_k for distinct i, j, k.
    let mut shifts: Vec<(usize, usize)> = Vec::with_capacity(f);
    let is_valid = |cand: (usize, usize), cur: &[(usize, usize)]| -> bool {
        let (ac, bc) = cand;
        let dc = (bc + m - ac) % m;
        for &(a, b) in cur {
            if a == ac || b == bc || (b + m - a) % m == dc {
                return false;
            }
        }
        // Causal hollow-triangle-free check: for any earlier layers i != j < k,
        // disallow a_i + (b_j - a_j) == b_k (mod m).
        for (i, &(ai, _)) in cur.iter().enumerate() {
            for (j, &(aj, bj)) in cur.iter().enumerate() {
                if i == j {
                    continue;
                }
                let dj = (bj + m - aj) % m;
                if (ai + dj) % m == bc {
                    return false;
                }
            }
        }
        true
    };
    // Try closed-form quadratic shifts first: a_j = j % m, b_j = (j*(j+3)/2) % m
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
    let mut layers = Vec::with_capacity(f);
    for &(a, b) in &shifts {
        let mut lay = Vec::with_capacity(m);
        for u in 0..m {
            lay.push(DpxGate::Sort3(u, m + (u + a) % m, 2 * m + (u + b) % m));
        }
        layers.push(lay);
    }
    DpxNetwork {
        n,
        task: DpxTask::ByzantineTrim3(f),
        layers,
    }
}

pub fn save_dpx_json(path: &Path, net: &DpxNetwork) {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).expect("create dpx output dir");
        }
    }
    let (depth, insns, s3, s2) = net.stats();
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"N\": {},\n", net.n));
    out.push_str(&format!("  \"task\": \"{}\",\n", net.task.label()));
    out.push_str(&format!("  \"depth\": {depth},\n"));
    out.push_str(&format!("  \"insns\": {insns},\n"));
    out.push_str(&format!("  \"sort3\": {s3},\n"));
    out.push_str(&format!("  \"sort2\": {s2},\n"));
    out.push_str("  \"layers\": [\n");
    for (li, layer) in net.layers.iter().enumerate() {
        out.push_str("    [");
        for (gi, g) in layer.iter().enumerate() {
            if gi > 0 {
                out.push_str(", ");
            }
            match *g {
                DpxGate::Sort2(a, b) => out.push_str(&format!("[{a}, {b}]")),
                DpxGate::Sort3(a, b, c) => out.push_str(&format!("[{a}, {b}, {c}]")),
            }
        }
        out.push(']');
        if li + 1 < net.layers.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push_str("  ]\n}\n");
    fs::write(path, out).expect("write dpx json");
}

pub fn load_dpx_json(path: &str) -> DpxNetwork {
    let raw = fs::read_to_string(path).unwrap_or_else(|e| panic!("failed to read {path}: {e}"));

    let parse_usize_field = |key: &str| -> usize {
        let needle = format!("\"{key}\"");
        let pos = raw
            .find(&needle)
            .unwrap_or_else(|| panic!("missing {needle} in {path}"));
        let after = &raw[pos + needle.len()..];
        let colon = after.find(':').unwrap();
        let num_str: String = after[colon + 1..]
            .chars()
            .skip_while(|c| !c.is_ascii_digit())
            .take_while(|c| c.is_ascii_digit())
            .collect();
        num_str.parse().unwrap()
    };

    let n = parse_usize_field("N");
    let task = if let Some(pos) = raw.find("\"task\"") {
        let after = &raw[pos + 6..];
        let q1 = after.find('"').unwrap();
        let rest = &after[q1 + 1..];
        let q2 = rest.find('"').unwrap();
        DpxTask::parse(&rest[..q2])
    } else {
        DpxTask::Sort
    };

    let lpos = raw
        .find("\"layers\"")
        .unwrap_or_else(|| panic!("missing \"layers\" in {path}"));
    let bytes = &raw.as_bytes()[lpos..];
    let mut i = bytes.iter().position(|&b| b == b'[').unwrap() + 1;
    let mut layers: Vec<Vec<DpxGate>> = Vec::new();
    let mut depth = 1usize;
    let mut cur_layer: Vec<DpxGate> = Vec::new();
    let mut cur_gate: Vec<usize> = Vec::new();
    let mut num_buf = String::new();

    while i < bytes.len() && depth > 0 {
        let ch = bytes[i] as char;
        if ch.is_ascii_digit() {
            num_buf.push(ch);
        } else {
            if !num_buf.is_empty() {
                cur_gate.push(num_buf.parse().unwrap());
                num_buf.clear();
            }
            match ch {
                '[' => {
                    depth += 1;
                    if depth == 2 {
                        cur_layer.clear();
                    } else if depth == 3 {
                        cur_gate.clear();
                    }
                }
                ']' => {
                    if depth == 3 {
                        let gate = match cur_gate.as_slice() {
                            [a, b] => DpxGate::Sort2(*a, *b),
                            [a, b, c] => DpxGate::Sort3(*a, *b, *c),
                            other => panic!("invalid DPX gate arity in {path}: {other:?}"),
                        };
                        cur_layer.push(gate);
                        cur_gate.clear();
                    } else if depth == 2 {
                        layers.push(std::mem::take(&mut cur_layer));
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        i += 1;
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

    // Enumerate candidate 2-input and 3-input gates per layer
    let mut g2_list: Vec<(usize, usize)> = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            g2_list.push((a, b));
        }
    }
    let mut g3_list: Vec<(usize, usize, usize)> = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                g3_list.push((a, b, c));
            }
        }
    }

    // For Merge / Merge3 on Layer 0, any gate wholly inside a single sorted run is a 100%-provable no-op!
    let l0_g2_allowed = |a: usize, b: usize| -> bool {
        match cfg.task {
            DpxTask::Merge(ma, _) => !(b < ma || a >= ma),
            DpxTask::Merge3(ma, mb, _) => !((b < ma) || (a >= ma && b < ma + mb) || (a >= ma + mb)),
            DpxTask::Sort => true,
            _ => true,
        }
    };
    let l0_g3_allowed = |a: usize, _b: usize, c: usize| -> bool {
        match cfg.task {
            DpxTask::Merge(ma, _) => !(c < ma || a >= ma),
            DpxTask::Merge3(ma, mb, _) => !((c < ma) || (a >= ma && c < ma + mb) || (a >= ma + mb)),
            DpxTask::Sort => true,
            _ => true,
        }
    };

    let mut sat = Sat::new(120_000);
    let mut g2_vars: Vec<Vec<FLit>> = vec![vec![FLit::False; g2_list.len()]; d_max];
    let mut g3_vars: Vec<Vec<FLit>> = vec![vec![FLit::False; g3_list.len()]; d_max];
    let mut idle_vars: Vec<Vec<i32>> = vec![Vec::with_capacity(n); d_max];

    for d in 0..d_max {
        for (gi, &(a, b)) in g2_list.iter().enumerate() {
            if d > 0 || l0_g2_allowed(a, b) {
                g2_vars[d][gi] = FLit::Lit(sat.new_var());
            }
        }
        for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
            if d > 0 || l0_g3_allowed(a, b, c) {
                g3_vars[d][gi] = FLit::Lit(sat.new_var());
            }
        }
        for _ in 0..n {
            idle_vars[d].push(sat.new_var());
        }
    }

    // Per-wire exactly-one-of (incident gates + idle) per layer
    for d in 0..d_max {
        for (w, &idle_w) in idle_vars[d].iter().enumerate() {
            let mut inc: Vec<i32> = Vec::new();
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                if a == w || b == w {
                    if let FLit::Lit(v) = g2_vars[d][gi] {
                        inc.push(v);
                    }
                }
            }
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                if a == w || b == w || c == w {
                    if let FLit::Lit(v) = g3_vars[d][gi] {
                        inc.push(v);
                    }
                }
            }
            // idle[d][w] <=> none of inc is true
            for &g in &inc {
                sat.add_clause(&[-idle_w, -g]);
            }
            let mut at_least_one = Vec::with_capacity(inc.len() + 1);
            at_least_one.push(idle_w);
            at_least_one.extend_from_slice(&inc);
            sat.add_clause(&at_least_one);
            // Pairwise at-most-one among incident gates (use Sinz counter for large inc)
            if inc.len() <= 8 {
                for i in 0..inc.len() {
                    for j in (i + 1)..inc.len() {
                        sat.add_clause(&[-inc[i], -inc[j]]);
                    }
                }
            } else {
                let m = inc.len();
                let mut s = Vec::with_capacity(m - 1);
                for _ in 0..(m - 1) {
                    s.push(sat.new_var());
                }
                sat.add_clause(&[-inc[0], s[0]]);
                for i in 1..(m - 1) {
                    sat.add_clause(&[-inc[i], s[i]]);
                    sat.add_clause(&[-s[i - 1], s[i]]);
                    sat.add_clause(&[-inc[i], -s[i - 1]]);
                }
                sat.add_clause(&[-inc[m - 1], -s[m - 2]]);
            }
        }
    }

    // Optional instruction bound: each Sort2 = 2 insns (1 unit), each Sort3 = 4 insns (2 units)
    if let Some(max_insns) = cfg.max_insns {
        let cap = max_insns / 2;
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
        // Sinz sequential counter: sum(units) <= cap
        let m = units.len();
        if cap == 0 {
            for &u in &units {
                sat.add_clause(&[-u]);
            }
        } else if cap < m {
            let mut prev = Vec::with_capacity(cap);
            for _ in 0..cap {
                prev.push(sat.new_var());
            }
            sat.add_clause(&[-units[0], prev[0]]);
            for &p in prev.iter().skip(1) {
                sat.add_clause(&[-p]);
            }
            for (idx, &u) in units.iter().enumerate().skip(1) {
                sat.add_clause(&[-u, -prev[cap - 1]]);
                if idx + 1 < m {
                    let mut cur = Vec::with_capacity(cap);
                    for _ in 0..cap {
                        cur.push(sat.new_var());
                    }
                    sat.add_clause(&[-u, cur[0]]);
                    sat.add_clause(&[-prev[0], cur[0]]);
                    for j in 1..cap {
                        sat.add_clause(&[-prev[j], cur[j]]);
                        sat.add_clause(&[-u, -prev[j - 1], cur[j]]);
                    }
                    prev = cur;
                }
            }
        }
    }

    let add_pattern = |sat: &mut Sat, mask: u64| {
        let (ch_beg, ch_end) = state_window(n, mask);
        if ch_beg >= ch_end {
            return;
        }
        let target = sorted_bits_u64(n, mask.count_ones(), false);
        let mut wire_lits: Vec<Vec<FLit>> = vec![vec![FLit::False; n]; d_max + 1];
        for (d, row) in wire_lits.iter_mut().enumerate() {
            for (w, cell) in row.iter_mut().enumerate() {
                *cell = if w < ch_beg {
                    FLit::False
                } else if w >= ch_end {
                    FLit::True
                } else if d == 0 {
                    if ((mask >> w) & 1) != 0 {
                        FLit::True
                    } else {
                        FLit::False
                    }
                } else if d == d_max {
                    if ((target >> w) & 1) != 0 {
                        FLit::True
                    } else {
                        FLit::False
                    }
                } else {
                    FLit::Lit(sat.new_var())
                };
            }
        }

        // Constant-folded transition clauses (`FLit` folds Layer 0, Last Layer, and fixed window wires!)
        for d in 0..d_max {
            for w in ch_beg..ch_end {
                let idl = FLit::Lit(idle_vars[d][w]);
                let x = wire_lits[d][w];
                let y = wire_lits[d + 1][w];
                sat.add_fclause(&[idl.neg(), x.neg(), y]);
                sat.add_fclause(&[idl.neg(), x, y.neg()]);
            }
            for (gi, &(a, b)) in g2_list.iter().enumerate() {
                if b < ch_beg || a >= ch_end {
                    continue;
                }
                let g = g2_vars[d][gi];
                if g == FLit::False {
                    continue;
                }
                let (xa, xb) = (wire_lits[d][a], wire_lits[d][b]);
                let (ya, yb) = (wire_lits[d + 1][a], wire_lits[d + 1][b]);
                // ya = xa & xb
                sat.add_fclause(&[g.neg(), ya.neg(), xa]);
                sat.add_fclause(&[g.neg(), ya.neg(), xb]);
                sat.add_fclause(&[g.neg(), xa.neg(), xb.neg(), ya]);
                // yb = xa | xb
                sat.add_fclause(&[g.neg(), xa.neg(), yb]);
                sat.add_fclause(&[g.neg(), xb.neg(), yb]);
                sat.add_fclause(&[g.neg(), xa, xb, yb.neg()]);
            }
            for (gi, &(a, b, c)) in g3_list.iter().enumerate() {
                if c < ch_beg || a >= ch_end {
                    continue;
                }
                let g = g3_vars[d][gi];
                if g == FLit::False {
                    continue;
                }
                let (xa, xb, xc) = (wire_lits[d][a], wire_lits[d][b], wire_lits[d][c]);
                let (ya, yb, yc) = (
                    wire_lits[d + 1][a],
                    wire_lits[d + 1][b],
                    wire_lits[d + 1][c],
                );
                // ya = xa & xb & xc
                sat.add_fclause(&[g.neg(), ya.neg(), xa]);
                sat.add_fclause(&[g.neg(), ya.neg(), xb]);
                sat.add_fclause(&[g.neg(), ya.neg(), xc]);
                sat.add_fclause(&[g.neg(), xa.neg(), xb.neg(), xc.neg(), ya]);
                // yc = xa | xb | xc
                sat.add_fclause(&[g.neg(), xa.neg(), yc]);
                sat.add_fclause(&[g.neg(), xb.neg(), yc]);
                sat.add_fclause(&[g.neg(), xc.neg(), yc]);
                sat.add_fclause(&[g.neg(), xa, xb, xc, yc.neg()]);
                // yb = maj3(xa, xb, xc)
                sat.add_fclause(&[g.neg(), xa.neg(), xb.neg(), yb]);
                sat.add_fclause(&[g.neg(), xa.neg(), xc.neg(), yb]);
                sat.add_fclause(&[g.neg(), xb.neg(), xc.neg(), yb]);
                sat.add_fclause(&[g.neg(), xa, xb, yb.neg()]);
                sat.add_fclause(&[g.neg(), xa, xc, yb.neg()]);
                sat.add_fclause(&[g.neg(), xb, xc, yb.neg()]);
            }
        }
    };

    // Seed initial patterns (all inputs for Merge or N <= 6; structured seeds otherwise)
    let mut added = 0usize;
    match cfg.task {
        DpxTask::Merge(a, b) => {
            for ones_a in 0..=a {
                let va = sorted_bits_u64(a, ones_a as u32, false);
                for ones_b in 0..=b {
                    let vb = sorted_bits_u64(b, ones_b as u32, false);
                    let m = va | (vb << a);
                    if m != sorted_bits_u64(n, (ones_a + ones_b) as u32, false) {
                        add_pattern(&mut sat, m);
                        added += 1;
                    }
                }
            }
        }
        DpxTask::Merge3(a, b, c) => {
            for ones_a in 0..=a {
                let va = sorted_bits_u64(a, ones_a as u32, false);
                for ones_b in 0..=b {
                    let vb = sorted_bits_u64(b, ones_b as u32, false);
                    for ones_c in 0..=c {
                        let vc = sorted_bits_u64(c, ones_c as u32, false);
                        let m = va | (vb << a) | (vc << (a + b));
                        if m != sorted_bits_u64(n, (ones_a + ones_b + ones_c) as u32, false) {
                            add_pattern(&mut sat, m);
                            added += 1;
                        }
                    }
                }
            }
        }
        DpxTask::Sort => {
            if n <= 6 {
                for m in 1u64..((1u64 << n) - 1) {
                    if m != sorted_bits_u64(n, m.count_ones(), false) {
                        add_pattern(&mut sat, m);
                        added += 1;
                    }
                }
            } else {
                // Reverse-sorted prefixes + alternating patterns
                for k in 1..n {
                    let m = (1u64 << k) - 1;
                    add_pattern(&mut sat, m);
                    added += 1;
                }
                let alt1 = 0x5555_5555_5555_5555u64 & ((1u64 << n) - 1);
                let alt2 = 0xAAAA_AAAA_AAAA_AAAAu64 & ((1u64 << n) - 1);
                add_pattern(&mut sat, alt1);
                add_pattern(&mut sat, alt2);
                added += 2;
            }
        }
        other => unreachable!("unsupported dpx-forge task {other:?}"),
    }

    println!(
        "[dpx-forge] task={} N={} D={} max_insns={:?} (seeded {} patterns)",
        cfg.task.label(),
        n,
        d_max,
        cfg.max_insns,
        added
    );

    let mut round = 0usize;
    loop {
        round += 1;
        let res = sat.solve();
        if res == 20 {
            println!(
                "UNSAT ({:.2}s, {} rounds, {} patterns): no DPX {} network for N={} D={} max_insns={:?}",
                t0.elapsed().as_secs_f64(),
                round,
                added,
                cfg.task.label(),
                n,
                d_max,
                cfg.max_insns
            );
            return;
        }
        if res != 10 {
            println!(
                "UNKNOWN / interrupted after {:.2}s",
                t0.elapsed().as_secs_f64()
            );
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

        // Find counterexamples (up to 16 per CEGIS round) using 64-way bit-parallel SWAR
        let cexs: Vec<u64> = match cfg.task {
            DpxTask::Sort => find_dpx_sort_cexs(n, &net.layers, false, 16),
            DpxTask::Merge(a, b) => {
                let mut found = Vec::new();
                'outer: for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, false);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, false);
                        let m = va | (vb << a);
                        if eval_dpx_u64(&net.layers, m, false)
                            != sorted_bits_u64(n, (ones_a + ones_b) as u32, false)
                        {
                            found.push(m);
                            if found.len() >= 16 {
                                break 'outer;
                            }
                        }
                    }
                }
                found
            }
            DpxTask::Merge3(a, b, c) => {
                let mut found = Vec::new();
                'outer3: for ones_a in 0..=a {
                    let va = sorted_bits_u64(a, ones_a as u32, false);
                    for ones_b in 0..=b {
                        let vb = sorted_bits_u64(b, ones_b as u32, false);
                        for ones_c in 0..=c {
                            let vc = sorted_bits_u64(c, ones_c as u32, false);
                            let m = va | (vb << a) | (vc << (a + b));
                            if eval_dpx_u64(&net.layers, m, false)
                                != sorted_bits_u64(n, (ones_a + ones_b + ones_c) as u32, false)
                            {
                                found.push(m);
                                if found.len() >= 16 {
                                    break 'outer3;
                                }
                            }
                        }
                    }
                }
                found
            }
            other => unreachable!("unsupported dpx-forge task {other:?}"),
        };

        if cexs.is_empty() {
            let (depth, insns, s3, s2) = verify_dpx_exhaustive(&net).expect("exact DPX verify");
            println!(
                "FOUND VERIFIED DPX {} N={}: D={} insns={} ({}xSort3 + {}xSort2) in {:.2}s ({} rounds, {} patterns)",
                cfg.task.label(),
                n,
                depth,
                insns,
                s3,
                s2,
                t0.elapsed().as_secs_f64(),
                round,
                added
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
        // Exhaustively test Antipodal Mod-3 2-Way Merge across all 1 <= n1, n2 <= 16
        for n1 in 1..=16 {
            for n2 in 1..=16 {
                let net = build_am3_merge(n1, n2);
                verify_dpx_exhaustive(&net).unwrap_or_else(|e| {
                    panic!("AM3 merge({n1},{n2}) failed: {e}");
                });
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
        // Exhaustively test Antipodal Mod-3 Merge-Sort across all 2 <= n <= 16
        for n in 2..=16 {
            let net = build_am3_sort(n);
            verify_dpx_exhaustive(&net).unwrap_or_else(|e| {
                panic!("AM3 sort({n}) failed: {e}");
            });
        }
    }

    #[cfg(feature = "sat")]
    #[test]
    fn test_dpx_constructive_byz_trim3() {
        for (n, f) in [(24, 4), (48, 5)] {
            let net = build_byz_trim3(n, f);
            let (d, _, _, _) = verify_dpx_exhaustive(&net).expect("ByzTrim3 verify");
            assert_eq!(d, f);
        }
    }
}
