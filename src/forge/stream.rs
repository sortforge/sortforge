//! Stateful / Streaming Top-K Update & Multi-Way Top-K Merge Synthesizer (`stream-forge`).
//!
//! Synthesizes and exhaustively verifies comparator networks under structured input preconditions:
//! - `stream:M*BLK+B`: buffer of `K = M * BLK` wires arranged as `M` ascending-sorted blocks of
//!   size `BLK` plus `B` arbitrary newcomers -> maintains the exact same invariant on the `K`
//!   smallest elements in `0..K` (exact closed loop invariant for streaming Top-K!).
//!   - `M = 1` -> classic `StreamSorted(K, B)` (`K` sorted + `B` unsorted -> `K` sorted)
//!   - `M = 2` -> `StreamHalves(K, B)` (weaker 2-sorted-halves invariant — skips final merge!)
//!   - `M = 4` -> `StreamQuarters(K, B)`
//! - `mmerge:MxK`: `M` ascending-sorted runs of length `K` -> sorted `Top-K` in `0..K`
//!   (`mmerge-unsorted:MxK` for unordered `Top-K` in `0..K`, `mmerge-full:MxK` for full sort).
//!
//! Supports three hardware backends:
//! - `classical`: unconstrained 2-input comparators (depth + optional CE-count minimization)
//! - `xor`: GPU warp pure-XOR layers (`__shfl_xor_sync`, arbitrary directions per pair)
//! - `dpx`: Hopper/Blackwell SM90+ 3-input `Sort3` + 2-input `Sort2` layers

use crate::forge::common::{cegis_loop, low_mask_u64, parallel_scan_schedules, SatOutcome};
use crate::json::write_file_creating_parents;
use crate::network::{pack_states_64, Rng};
use crate::sat::{FLit, Sat};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamTask {
    /// `m` sorted ascending blocks of size `blk` in `0..m*blk`, plus `b` unsorted in `m*blk..n`.
    /// Output: `0..m*blk` holds the exact `m*blk` smallest elements, again as `m` sorted blocks.
    StreamBlocks { m: usize, blk: usize, b: usize },
    /// `m` sorted ascending blocks of size `k` (`n = m * k`).
    /// `out_mode`: 0 = sorted Top-K in `0..k`, 1 = unordered Top-K in `0..k`, 2 = full sort `0..n`.
    MultiMerge { m: usize, k: usize, out_mode: u8 },
}

impl StreamTask {
    pub fn parse(s: &str) -> Self {
        let task = if let Some(rest) = s.strip_prefix("stream:") {
            let (left, b_str) = rest
                .split_once('+')
                .expect("stream format: stream:K+B or stream:MxBLK+B");
            let b: usize = b_str.parse().expect("invalid B");
            if let Some((m_s, blk_s)) = left.split_once('x') {
                StreamTask::StreamBlocks {
                    m: m_s.parse().expect("invalid M"),
                    blk: blk_s.parse().expect("invalid BLK"),
                    b,
                }
            } else {
                StreamTask::StreamBlocks {
                    m: 1,
                    blk: left.parse().expect("invalid K"),
                    b,
                }
            }
        } else if let Some(rest) = s.strip_prefix("mmerge:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge format: mmerge:MxK");
            StreamTask::MultiMerge {
                m: m_s.parse().expect("invalid M"),
                k: k_s.parse().expect("invalid K"),
                out_mode: 0,
            }
        } else if let Some(rest) = s.strip_prefix("mmerge-unsorted:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge-unsorted:MxK");
            StreamTask::MultiMerge {
                m: m_s.parse().expect("invalid M"),
                k: k_s.parse().expect("invalid K"),
                out_mode: 1,
            }
        } else if let Some(rest) = s.strip_prefix("mmerge-full:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge-full:MxK");
            StreamTask::MultiMerge {
                m: m_s.parse().expect("invalid M"),
                k: k_s.parse().expect("invalid K"),
                out_mode: 2,
            }
        } else {
            panic!(
                "unknown stream task: {s} (use stream:K+B | stream:MxBLK+B | mmerge:MxK | mmerge-unsorted:MxK | mmerge-full:MxK)"
            );
        };
        task.validate();
        task
    }

    pub fn validate(self) {
        match self {
            StreamTask::StreamBlocks { m, blk, b } => {
                assert!(m > 0 && blk > 0, "StreamBlocks requires M > 0 and BLK > 0");
                assert!(b < 128, "StreamBlocks requires B < 128, got {b}");
                let n = m.checked_mul(blk).and_then(|k| k.checked_add(b)).expect("N overflow");
                assert!(n <= 64, "StreamBlocks requires N = M*BLK + B <= 64, got {n}");
            }
            StreamTask::MultiMerge { m, k, out_mode } => {
                assert!(m > 0 && k > 0, "MultiMerge requires M > 0 and K > 0");
                assert!(out_mode <= 2, "invalid MultiMerge out_mode {out_mode}");
                let n = m.checked_mul(k).expect("N overflow");
                assert!(n <= 64, "MultiMerge requires N = M*K <= 64, got {n}");
            }
        }
    }

    pub fn n(self) -> usize {
        match self {
            StreamTask::StreamBlocks { m, blk, b } => m * blk + b,
            StreamTask::MultiMerge { m, k, .. } => m * k,
        }
    }

    pub fn k_out(self) -> usize {
        match self {
            StreamTask::StreamBlocks { m, blk, .. } => m * blk,
            StreamTask::MultiMerge { k, out_mode, m } => if out_mode == 2 { m * k } else { k },
        }
    }

    pub fn label(self) -> String {
        match self {
            StreamTask::StreamBlocks { m: 1, blk, b } => format!("stream_{blk}p{b}"),
            StreamTask::StreamBlocks { m, blk, b } => format!("stream_{m}x{blk}p{b}"),
            StreamTask::MultiMerge { m, k, out_mode: 0 } => format!("mmerge_{m}x{k}_topk"),
            StreamTask::MultiMerge { m, k, out_mode: 1 } => format!("mmerge_{m}x{k}_utopk"),
            StreamTask::MultiMerge { m, k, out_mode: 2 } => format!("mmerge_{m}x{k}_full"),
            _ => unreachable!(),
        }
    }

    /// True iff wires `lo < hi` both lie inside the same already-sorted input run.
    #[inline]
    fn same_sorted_run(self, lo: usize, hi: usize) -> bool {
        match self {
            StreamTask::StreamBlocks { m, blk, .. } => hi < m * blk && lo / blk == hi / blk,
            StreamTask::MultiMerge { k, .. } => lo / k == hi / k,
        }
    }

    /// Number of valid 0-1 input states under the precondition.
    pub fn state_count(self) -> u128 {
        self.validate();
        match self {
            StreamTask::StreamBlocks { m, blk, b } => {
                (blk as u128 + 1).saturating_pow(m as u32).saturating_mul(1u128 << b)
            }
            StreamTask::MultiMerge { m, k, .. } => (k as u128 + 1).saturating_pow(m as u32),
        }
    }

    /// Enumerate all valid 0-1 precondition states (requires `n <= 64` and `state_count <= limit`).
    pub fn enum_states(self, limit: usize) -> Vec<u64> {
        self.validate();
        let total = self.state_count();
        assert!(
            self.n() <= 64 && total <= limit as u128,
            "state space {total} exceeds exhaustive limit {limit}"
        );
        fn gen_blocks(idx: usize, m: usize, blk: usize, acc: u64, out: &mut Vec<u64>) {
            if idx == m {
                out.push(acc);
                return;
            }
            let base = idx * blk;
            for ones in 0..=blk {
                let bits = if ones == 0 {
                    0u64
                } else {
                    low_mask_u64(ones) << (base + blk - ones)
                };
                gen_blocks(idx + 1, m, blk, acc | bits, out);
            }
        }
        let mut out = Vec::with_capacity(total as usize);
        match self {
            StreamTask::StreamBlocks { m, blk, b } => {
                let mut blk_masks = Vec::new();
                gen_blocks(0, m, blk, 0, &mut blk_masks);
                let k = m * blk;
                let nb = 1u64 << b;
                for &bm in &blk_masks {
                    for tail in 0..nb {
                        out.push(bm | (tail << k));
                    }
                }
            }
            StreamTask::MultiMerge { m, k, .. } => {
                gen_blocks(0, m, k, 0, &mut out);
            }
        }
        out
    }

    /// Bit-parallel 64-lane bad-lane mask over evaluated `wires[0..n]` (zero unpack needed!).
    #[inline]
    fn check_bad_64(self, wires: &[u64; 64], valid_mask: u64) -> u64 {
        let n = self.n();
        let bad = match self {
            StreamTask::StreamBlocks { m, blk, .. } => {
                let k = m * blk;
                let mut acc = 0u64;
                for bi in 0..m {
                    let base = bi * blk;
                    for j in 0..(blk - 1) {
                        acc |= wires[base + j] & !wires[base + j + 1];
                    }
                }
                if k < n {
                    let any_lo_one = wires[..k].iter().fold(0u64, |a, &w| a | w);
                    let any_hi_zero = wires[k..n].iter().fold(0u64, |a, &w| a | !w);
                    acc |= any_lo_one & any_hi_zero;
                }
                acc
            }
            StreamTask::MultiMerge { k, out_mode, .. } => match out_mode {
                0 => {
                    let mut acc = 0u64;
                    if k < n {
                        let any_lo_one = wires[..k].iter().fold(0u64, |a, &w| a | w);
                        let any_hi_zero = wires[k..n].iter().fold(0u64, |a, &w| a | !w);
                        acc |= any_lo_one & any_hi_zero;
                    }
                    for i in 0..k.saturating_sub(1) {
                        acc |= wires[i] & !wires[i + 1];
                    }
                    acc
                }
                1 => {
                    if k < n {
                        let any_lo_one = wires[..k].iter().fold(0u64, |a, &w| a | w);
                        let any_hi_zero = wires[k..n].iter().fold(0u64, |a, &w| a | !w);
                        any_lo_one & any_hi_zero
                    } else {
                        0
                    }
                }
                2 => {
                    let mut acc = 0u64;
                    for i in 0..n.saturating_sub(1) {
                        acc |= wires[i] & !wires[i + 1];
                    }
                    acc
                }
                _ => unreachable!(),
            },
        };
        bad & valid_mask
    }

    /// Encode the output postcondition for a single concrete binary input `x` into `sat`
    /// over the final-layer wire literals `out_w[0..n]`.
    pub fn encode_postcond(self, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let n = self.n();
        let zeros = n - (x & low_mask_u64(n)).count_ones() as usize;
        match self {
            StreamTask::StreamBlocks { m, blk, .. } => {
                let k = m * blk;
                let want_zeros = zeros.min(k);
                if m == 1 {
                    for (i, &w) in out_w.iter().enumerate().take(k) {
                        sat.add_fclause(&[if i < want_zeros { w.neg() } else { w }]);
                    }
                    return;
                }
                for bi in 0..m {
                    let base = bi * blk;
                    for j in 0..(blk - 1) {
                        sat.add_fclause(&[out_w[base + j].neg(), out_w[base + j + 1]]);
                    }
                }
                if zeros >= k {
                    for &w in out_w.iter().take(k) {
                        sat.add_fclause(&[w.neg()]);
                    }
                }
                if zeros <= k {
                    for &w in out_w.iter().take(n).skip(k) {
                        sat.add_fclause(&[w]);
                    }
                }
            }
            StreamTask::MultiMerge { k, out_mode, .. } => match out_mode {
                0 => {
                    let want_zeros = zeros.min(k);
                    for (i, &w) in out_w.iter().enumerate().take(k) {
                        sat.add_fclause(&[if i < want_zeros { w.neg() } else { w }]);
                    }
                }
                1 => {
                    if zeros >= k {
                        for &w in out_w.iter().take(k) {
                            sat.add_fclause(&[w.neg()]);
                        }
                    }
                    if zeros <= k {
                        for &w in out_w.iter().take(n).skip(k) {
                            sat.add_fclause(&[w]);
                        }
                    }
                }
                2 => {
                    for (i, &w) in out_w.iter().enumerate().take(n) {
                        sat.add_fclause(&[if i < zeros { w.neg() } else { w }]);
                    }
                }
                _ => unreachable!(),
            },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamBackend {
    Classical,
    Xor,
    Dpx,
}

impl StreamBackend {
    pub fn parse(s: &str) -> Self {
        match s {
            "classical" | "ce" => StreamBackend::Classical,
            "xor" => StreamBackend::Xor,
            "dpx" => StreamBackend::Dpx,
            other => panic!("unknown stream backend: {other} (use classical | xor | dpx)"),
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            StreamBackend::Classical => "classical",
            StreamBackend::Xor => "xor",
            StreamBackend::Dpx => "dpx",
        }
    }
}

#[derive(Clone, Debug)]
pub enum StreamGate {
    /// Directed comparator `(lo_wire, hi_wire)`: puts `min` on `lo_wire`, `max` on `hi_wire`.
    Ce(usize, usize),
    /// Directed 3-sorter `(lo, mid, hi)`: sorts ascending onto `(lo, mid, hi)`.
    Sort3(usize, usize, usize),
}

#[derive(Clone, Debug)]
pub struct StreamNetwork {
    pub task: StreamTask,
    pub backend: StreamBackend,
    pub layers: Vec<Vec<StreamGate>>,
    /// For `xor` backend: `(xor_mask, dir_mask)` per layer (bit i = 1 iff lane i takes max).
    pub xor_layers: Vec<(usize, u64)>,
}

impl StreamNetwork {
    pub fn depth(&self) -> usize {
        self.layers.len()
    }

    pub fn gate_counts(&self) -> (usize, usize) {
        let (mut c2, mut c3) = (0usize, 0usize);
        for ly in &self.layers {
            for g in ly {
                match g {
                    StreamGate::Ce(_, _) => c2 += 1,
                    StreamGate::Sort3(_, _, _) => c3 += 1,
                }
            }
        }
        (c2, c3)
    }

    /// Count active (non-dead) PTX instructions when only wires `0..k_out` are live at exit.
    pub fn live_dpx_insns(&self) -> usize {
        let n = self.task.n();
        let k = self.task.k_out();
        let mut live = vec![false; n];
        live[..k].fill(true);
        let mut total_insns = 0usize;
        for ly in self.layers.iter().rev() {
            let mut next_live = live.clone();
            for g in ly {
                match *g {
                    StreamGate::Ce(lo, hi) => {
                        let c = live[lo] as usize + live[hi] as usize;
                        if c > 0 {
                            total_insns += c;
                            next_live[lo] = true;
                            next_live[hi] = true;
                        }
                    }
                    StreamGate::Sort3(a, b, c) => {
                        let insns = match (live[a], live[b], live[c]) {
                            (false, false, false) => 0,
                            (true, false, false) | (false, false, true) | (false, true, false) => 1,
                            (true, false, true) => 2,
                            (true, true, false) | (false, true, true) => 3,
                            (true, true, true) => 4,
                        };
                        if insns > 0 {
                            total_insns += insns;
                            next_live[a] = true;
                            next_live[b] = true;
                            next_live[c] = true;
                        }
                    }
                }
            }
            live = next_live;
        }
        total_insns
    }

    /// Exhaustive 0-1 verification over ALL valid precondition states (64-way SWAR bit-parallel).
    pub fn verify_exhaustive(&self, states: &[u64]) -> Option<u64> {
        let n = self.task.n();
        for (li, ly) in self.layers.iter().enumerate() {
            let mut used = 0u64;
            for g in ly {
                let ws: &[usize] = match *g {
                    StreamGate::Ce(a, b) => &[a, b],
                    StreamGate::Sort3(a, b, c) => &[a, b, c],
                };
                for &w in ws {
                    assert!(w < n, "layer {li}: wire {w} >= {n}");
                    assert!(((used >> w) & 1) == 0, "layer {li}: duplicate wire {w}");
                    used |= 1u64 << w;
                }
            }
        }
        self.find_counterexamples(states, 1).into_iter().next()
    }

    /// Bit-parallel 64-state evaluator with direct SWAR bad-lane checking (zero unpack!).
    pub fn find_counterexamples(&self, states: &[u64], max_found: usize) -> Vec<u64> {
        let n = self.task.n();
        let mut bad = Vec::new();
        let mut wires = [0u64; 64];
        let mut idx = 0usize;
        while idx < states.len() && bad.len() < max_found {
            let chunk = (states.len() - idx).min(64);
            pack_states_64(n, &states[idx..(idx + chunk)], &mut wires);
            for ly in &self.layers {
                for g in ly {
                    match *g {
                        StreamGate::Ce(lo, hi) => {
                            let (a, b) = (wires[lo], wires[hi]);
                            wires[lo] = a & b;
                            wires[hi] = a | b;
                        }
                        StreamGate::Sort3(a, b, c) => {
                            let (va, vb, vc) = (wires[a], wires[b], wires[c]);
                            wires[a] = va & vb & vc;
                            wires[b] = (va & vb) | (va & vc) | (vb & vc);
                            wires[c] = va | vb | vc;
                        }
                    }
                }
            }
            let mut bm = self.task.check_bad_64(&wires, low_mask_u64(chunk));
            while bm != 0 {
                let b = bm.trailing_zeros() as usize;
                bm &= bm - 1;
                bad.push(states[idx + b]);
                if bad.len() >= max_found {
                    return bad;
                }
            }
            idx += chunk;
        }
        bad
    }

    pub fn save_json(&self, path: &Path) {
        let (c2, c3) = self.gate_counts();
        let mut s = format!(
            "{{\n  \"task\": \"{}\",\n  \"backend\": \"{}\",\n  \"n\": {},\n  \"k_out\": {},\n  \"depth\": {},\n  \"sort2_gates\": {c2},\n  \"sort3_gates\": {c3},\n  \"live_dpx_insns\": {},\n  \"verified_states\": {},\n",
            self.task.label(),
            self.backend.name(),
            self.task.n(),
            self.task.k_out(),
            self.depth(),
            self.live_dpx_insns(),
            self.task.state_count()
        );
        if !self.xor_layers.is_empty() {
            s.push_str("  \"xor_layers\": [\n");
            for (li, &(mask, dmask)) in self.xor_layers.iter().enumerate() {
                let comma = if li + 1 < self.xor_layers.len() { "," } else { "" };
                s.push_str(&format!(
                    "    {{\"mask\": {mask}, \"dir_mask\": \"0x{dmask:x}\"}}{comma}\n"
                ));
            }
            s.push_str("  ],\n");
        }
        s.push_str("  \"layers\": [\n");
        for (li, ly) in self.layers.iter().enumerate() {
            let gs: Vec<String> = ly
                .iter()
                .map(|g| match *g {
                    StreamGate::Ce(a, b) => format!("[{a},{b}]"),
                    StreamGate::Sort3(a, b, c) => format!("[{a},{b},{c}]"),
                })
                .collect();
            let comma = if li + 1 < self.layers.len() { "," } else { "" };
            s.push_str(&format!("    [{}]{comma}\n", gs.join(", ")));
        }
        s.push_str("  ]\n}\n");
        write_file_creating_parents(path, &s).expect("failed to write stream JSON");
    }
}

pub struct StreamForgeConfig {
    pub task: StreamTask,
    pub backend: StreamBackend,
    pub depth: usize,
    pub timeout_sec: u64,
    pub min_gates: bool,
    pub allowed_masks: Vec<usize>,
    pub scan_trials: usize,
    pub out_path: Option<String>,
}

/// Choose a small, diverse seed subset of binary inputs to warm-start CEGIS.
fn initial_seed_states(task: StreamTask, states: &[u64]) -> Vec<u64> {
    if states.len() <= 64 {
        return states.to_vec();
    }
    let mut seeds = Vec::new();
    let step = (states.len() / 24).max(1);
    for x in states.iter().step_by(step) {
        seeds.push(*x);
    }
    let target_w = task.n() - task.k_out();
    let mut added = 0;
    for &x in states {
        let w = x.count_ones() as usize;
        if w == target_w || w + 1 == target_w {
            seeds.push(x);
            added += 1;
            if added >= 16 {
                break;
            }
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
    seeds
}

/// Classical 2-input CEGIS synthesizer in standard ascending form (`a < b`).
fn synthesize_classical(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    let d = cfg.depth;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut pairs = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let mut inc = vec![Vec::new(); n];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        inc[a].push((pi, 0u8));
        inc[b].push((pi, 1u8));
    }

    let mut g_var = vec![vec![FLit::False; pairs.len()]; d];
    let mut idle_var = vec![vec![0i32; n]; d];
    let mut all_g = Vec::with_capacity(d * pairs.len());

    for l in 0..d {
        for (pi, &(a, b)) in pairs.iter().enumerate() {
            if l > 0 || !cfg.task.same_sorted_run(a, b) {
                let v = sat.new_var();
                g_var[l][pi] = FLit::Lit(v);
                all_g.push(v);
            }
        }
        for w in 0..n {
            let id = sat.new_var();
            idle_var[l][w] = id;
            let mut ws = Vec::with_capacity(1 + inc[w].len());
            ws.push(id);
            for &(pi, _) in &inc[w] {
                if let FLit::Lit(v) = g_var[l][pi] {
                    ws.push(v);
                }
            }
            sat.encode_exactly_one(&ws);
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                sat.encode_imp_eq(FLit::Lit(idle_var[l][w]), nxt[w], cur[w]);
            }
            for (pi, &(a, b)) in pairs.iter().enumerate() {
                let gv = g_var[l][pi];
                if gv != FLit::False {
                    sat.encode_imp_and(gv, nxt[a], cur[a], cur[b]);
                    sat.encode_imp_or(gv, nxt[b], cur[a], cur[b]);
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(sat, x, &cur);
    };

    let seeds = initial_seed_states(cfg.task, states);
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    let mut best: Option<StreamNetwork> = None;
    let mut sinz_col: Option<Vec<i32>> = None;
    let mut iters = 0usize;
    let mut total_ex = seeds.len();
    loop {
        let now = Instant::now();
        if now >= deadline {
            eprintln!(
                "[stream-forge classical {} D={d}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            return best;
        }
        sat.set_timeout_ms(deadline.saturating_duration_since(now).as_millis().max(1) as u64);
        let res = sat.solve();
        iters += 1;
        if res == 20 {
            if best.is_none() {
                eprintln!(
                    "[stream-forge classical {} D={d}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                    cfg.task.label(),
                    t0.elapsed().as_secs_f64()
                );
            }
            return best;
        }
        if res != 10 {
            eprintln!(
                "[stream-forge classical {} D={d}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            return best;
        }

        let layers: Vec<Vec<StreamGate>> = g_var
            .iter()
            .map(|row| {
                pairs
                    .iter()
                    .enumerate()
                    .filter_map(|(pi, &(a, b))| match row[pi] {
                        FLit::Lit(v) if sat.val_true(v) => Some(StreamGate::Ce(a, b)),
                        _ => None,
                    })
                    .collect()
            })
            .collect();
        let cand = StreamNetwork {
            task: cfg.task,
            backend: StreamBackend::Classical,
            layers,
            xor_layers: Vec::new(),
        };
        let cex = cand.find_counterexamples(states, 16);
        if cex.is_empty() {
            let (c2, _) = cand.gate_counts();
            eprintln!(
                "[stream-forge classical {} D={d}] VERIFIED ALL {} states! CEs={c2} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            best = Some(cand);
            if !cfg.min_gates || c2 <= 1 {
                return best;
            }
            // Build ONE Sinz counter on first solution, then tighten with single unit clauses!
            let col = sinz_col.get_or_insert_with(|| sat.build_sinz_counter(&all_g, c2));
            if col.len() >= c2 {
                sat.add_clause(&[-col[c2 - 1]]);
            }
        } else {
            for &x in &cex {
                add_example(&mut sat, x);
            }
            total_ex += cex.len();
        }
    }
}

/// Unified Pure-XOR CEGIS solver supporting both fixed per-layer masks (constant-folded!) and free masks.
fn solve_xor_core(
    task: StreamTask,
    states: &[u64],
    per_layer_masks: &[Vec<usize>],
    deadline: Instant,
    stop: Option<Arc<AtomicBool>>,
) -> (SatOutcome<StreamNetwork>, usize, usize) {
    let n = task.n();
    let d = per_layer_masks.len();
    let rem0 = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
    let mut sat = Sat::new(rem0);
    if let Some(s) = stop {
        sat.set_stop_flag(s);
    }

    let mut m_var: Vec<Vec<FLit>> = Vec::with_capacity(d);
    let mut dir_var = vec![vec![0i32; n]; d];

    for l in 0..d {
        let ms = &per_layer_masks[l];
        for slot in &mut dir_var[l][..n] {
            *slot = sat.new_var();
        }
        if ms.len() == 1 {
            m_var.push(vec![FLit::True]);
            let m = ms[0];
            for i in 0..n {
                let j = i ^ m;
                if i < j {
                    sat.add_clause(&[dir_var[l][i], dir_var[l][j]]);
                    sat.add_clause(&[-dir_var[l][i], -dir_var[l][j]]);
                }
            }
        } else {
            let raw: Vec<i32> = (0..ms.len()).map(|_| sat.new_var()).collect();
            sat.encode_exactly_one(&raw);
            if l > 0 && per_layer_masks[l - 1].len() == ms.len() {
                for (mi, &rv) in raw.iter().enumerate() {
                    if let FLit::Lit(prev) = m_var[l - 1][mi] {
                        sat.add_clause(&[-prev, -rv]);
                    }
                }
            }
            for (mi, &m) in ms.iter().enumerate() {
                let mv = raw[mi];
                for i in 0..n {
                    let j = i ^ m;
                    if i < j {
                        sat.add_clause(&[-mv, dir_var[l][i], dir_var[l][j]]);
                        sat.add_clause(&[-mv, -dir_var[l][i], -dir_var[l][j]]);
                    }
                }
            }
            m_var.push(raw.into_iter().map(FLit::Lit).collect());
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let ms = &per_layer_masks[l];
            let mut nxt = vec![FLit::False; n];
            if ms.len() == 1 {
                let m = ms[0];
                for i in 0..n {
                    let j = i ^ m;
                    if i < j {
                        let (a, b) = (cur[i], cur[j]);
                        if a == b {
                            nxt[i] = a;
                            nxt[j] = b;
                            continue;
                        }
                        let di = FLit::Lit(dir_var[l][i]);
                        match (a, b) {
                            (FLit::False, FLit::True) | (FLit::True, FLit::False) => {
                                nxt[i] = di;
                                nxt[j] = di.neg();
                            }
                            _ => {
                                let ni = FLit::Lit(sat.new_var());
                                let nj = FLit::Lit(sat.new_var());
                                sat.encode_imp_or(di, ni, a, b);
                                sat.encode_imp_and(di.neg(), ni, a, b);
                                sat.encode_imp_and(di, nj, a, b);
                                sat.encode_imp_or(di.neg(), nj, a, b);
                                nxt[i] = ni;
                                nxt[j] = nj;
                            }
                        }
                    }
                }
            } else {
                for slot in &mut nxt {
                    *slot = FLit::Lit(sat.new_var());
                }
                for (mi, &m) in ms.iter().enumerate() {
                    let mv = m_var[l][mi];
                    for i in 0..n {
                        let j = i ^ m;
                        let di = FLit::Lit(dir_var[l][i]);
                        sat.add_fclause(&[mv.neg(), di.neg(), nxt[i], cur[i].neg()]);
                        sat.add_fclause(&[mv.neg(), di.neg(), nxt[i], cur[j].neg()]);
                        sat.add_fclause(&[mv.neg(), di.neg(), nxt[i].neg(), cur[i], cur[j]]);
                        sat.add_fclause(&[mv.neg(), di, nxt[i].neg(), cur[i]]);
                        sat.add_fclause(&[mv.neg(), di, nxt[i].neg(), cur[j]]);
                        sat.add_fclause(&[mv.neg(), di, nxt[i], cur[i].neg(), cur[j].neg()]);
                    }
                }
            }
            cur = nxt;
        }
        task.encode_postcond(sat, x, &cur);
    };

    let seeds = initial_seed_states(task, states);
    let mut total_ex = seeds.len();
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    let mut iters = 0usize;
    let outcome = cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            iters += 1;
            let mut layers = Vec::with_capacity(d);
            let mut xor_layers = Vec::with_capacity(d);
            for l in 0..d {
                let mut chosen_m = per_layer_masks[l][0];
                for (mi, &m) in per_layer_masks[l].iter().enumerate() {
                    match m_var[l][mi] {
                        FLit::True => {
                            chosen_m = m;
                            break;
                        }
                        FLit::Lit(v) if sat.val_true(v) => {
                            chosen_m = m;
                            break;
                        }
                        _ => {}
                    }
                }
                let mut dmask = 0u64;
                let mut ly = Vec::with_capacity(n / 2);
                for (i, &dv) in dir_var[l].iter().enumerate().take(n) {
                    if sat.val_true(dv) {
                        dmask |= 1u64 << i;
                    }
                    let j = i ^ chosen_m;
                    if i < j {
                        if sat.val_true(dv) {
                            ly.push(StreamGate::Ce(j, i));
                        } else {
                            ly.push(StreamGate::Ce(i, j));
                        }
                    }
                }
                layers.push(ly);
                xor_layers.push((chosen_m, dmask));
            }
            StreamNetwork {
                task,
                backend: StreamBackend::Xor,
                layers,
                xor_layers,
            }
        },
        |cand| Ok(cand.find_counterexamples(states, 16)),
        |sat, x| {
            add_example(sat, x);
            total_ex += 1;
        },
    );
    (outcome, iters, total_ex)
}

/// Multi-threaded fixed-mask schedule scanner for `stream-forge xor --scan T`.
fn scan_xor_schedules(
    cfg: &StreamForgeConfig,
    states: &[u64],
    masks: &[usize],
) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    let d = cfg.depth;
    let t0 = Instant::now();
    let tried = AtomicUsize::new(0);
    let nthreads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(8);

    // Pre-generate schedules respecting `masks` (even in structured trials 0..8 and single-mask pools!).
    let mut tail = Vec::new();
    let mut b = cfg.task.k_out().next_power_of_two() >> 1;
    while b >= 1 {
        if masks.contains(&b) {
            tail.push(b);
        }
        b >>= 1;
    }

    let winner = parallel_scan_schedules(cfg.scan_trials, nthreads, cfg.timeout_sec, |idx, stop, deadline| {
        tried.fetch_add(1, Ordering::Relaxed);
        let mut rng = Rng::new(0x9e3779b97f4a7c15u64 ^ (idx as u64 + 1).wrapping_mul(0xbf58476d1ce4e5b9));
        let mut sched = vec![0usize; d];
        if idx < 8 {
            let prefix_len = d.saturating_sub(tail.len());
            for (l, slot) in sched.iter_mut().enumerate().take(prefix_len) {
                let want = if l == 0 && idx % 2 == 0 {
                    Some(n - 1)
                } else if l == 0 {
                    Some(n >> 1)
                } else {
                    None
                };
                *slot = match want {
                    Some(w) if masks.contains(&w) => w,
                    _ => masks[rng.usize(masks.len())],
                };
            }
            for (ti, &tm) in tail.iter().enumerate() {
                if prefix_len + ti < d {
                    sched[prefix_len + ti] = tm;
                }
            }
        } else {
            for l in 0..d {
                loop {
                    let m = masks[rng.usize(masks.len())];
                    if l == 0 || m != sched[l - 1] || masks.len() == 1 {
                        sched[l] = m;
                        break;
                    }
                }
            }
        }
        let budget = Duration::from_millis(if idx < 8 { 8_000 } else { 4_000 });
        let trial_deadline = (Instant::now() + budget).min(deadline);
        if trial_deadline <= Instant::now() {
            return None;
        }
        let per_layer: Vec<Vec<usize>> = sched.iter().map(|&m| vec![m]).collect();
        let (out, _, _) = solve_xor_core(cfg.task, states, &per_layer, trial_deadline, Some(Arc::clone(stop)));
        out.into_option().map(|net| (idx, net))
    });

    if let Some((idx, net)) = winner {
        let ms: Vec<usize> = net.xor_layers.iter().map(|&(m, _)| m).collect();
        eprintln!(
            "[stream-forge xor-scan {} D={d}] FOUND & VERIFIED ALL {} states! masks={ms:?} (trial #{idx}, {:.2}s)",
            cfg.task.label(),
            states.len(),
            t0.elapsed().as_secs_f64()
        );
        Some(net)
    } else {
        eprintln!(
            "[stream-forge xor-scan {} D={d}] no hit in {} trials ({:.2}s)",
            cfg.task.label(),
            tried.load(Ordering::Relaxed),
            t0.elapsed().as_secs_f64()
        );
        None
    }
}

/// Pure-XOR GPU Warp CEGIS synthesizer (`__shfl_xor_sync` uniform mask per layer).
fn synthesize_xor(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    assert!(
        n.is_power_of_two() && (2..=64).contains(&n),
        "xor backend requires power-of-2 N in 2..=64, got {n}"
    );
    for &m in &cfg.allowed_masks {
        assert!(m >= 1 && m < n, "invalid XOR mask {m} for N={n} (requires 1 <= m < N)");
    }

    if cfg.scan_trials > 0 {
        let masks: Vec<usize> = if cfg.allowed_masks.is_empty() {
            let mut v = Vec::new();
            let mut b = 1usize;
            while b < n {
                v.push(b);
                if b >= 4 {
                    v.push(b - 1);
                }
                b <<= 1;
            }
            v.push(n - 1);
            v.sort_unstable();
            v.dedup();
            v
        } else {
            cfg.allowed_masks.clone()
        };
        return scan_xor_schedules(cfg, states, &masks);
    }

    let d = cfg.depth;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    let masks: Vec<usize> = if cfg.allowed_masks.is_empty() {
        (1..n).collect()
    } else {
        cfg.allowed_masks.clone()
    };
    let per_layer = vec![masks; d];
    let (outcome, iters, total_ex) = solve_xor_core(cfg.task, states, &per_layer, deadline, None);
    match outcome {
        SatOutcome::Sat(net) => {
            let ms: Vec<usize> = net.xor_layers.iter().map(|&(m, _)| m).collect();
            eprintln!(
                "[stream-forge xor {} D={d}] VERIFIED ALL {} states! masks={ms:?} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            Some(net)
        }
        SatOutcome::Unsat => {
            eprintln!(
                "[stream-forge xor {} D={d}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            None
        }
        SatOutcome::Timeout => {
            eprintln!(
                "[stream-forge xor {} D={d}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            None
        }
    }
}

/// Hopper/Blackwell SM90+ DPX 3-input (`Sort3` + `Sort2`) CEGIS synthesizer.
fn synthesize_dpx(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    let d = cfg.depth;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut pairs = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let mut triples = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                triples.push((a, b, c));
            }
        }
    }

    let mut inc2 = vec![Vec::new(); n];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        inc2[a].push(pi);
        inc2[b].push(pi);
    }
    let mut inc3 = vec![Vec::new(); n];
    for (ti, &(a, b, c)) in triples.iter().enumerate() {
        inc3[a].push(ti);
        inc3[b].push(ti);
        inc3[c].push(ti);
    }

    // Layer-0 intra-run no-op pruning for both Sort2 and Sort3!
    let mut g2_var = vec![vec![FLit::False; pairs.len()]; d];
    let mut g3_var = vec![vec![FLit::False; triples.len()]; d];
    let mut idle_var = vec![vec![0i32; n]; d];

    for l in 0..d {
        for (pi, &(a, b)) in pairs.iter().enumerate() {
            if l > 0 || !cfg.task.same_sorted_run(a, b) {
                g2_var[l][pi] = FLit::Lit(sat.new_var());
            }
        }
        for (ti, &(a, _b, c)) in triples.iter().enumerate() {
            if l > 0 || !cfg.task.same_sorted_run(a, c) {
                g3_var[l][ti] = FLit::Lit(sat.new_var());
            }
        }
        for w in 0..n {
            let id = sat.new_var();
            idle_var[l][w] = id;
            let mut inc = Vec::with_capacity(1 + inc2[w].len() + inc3[w].len());
            inc.push(id);
            for &pi in &inc2[w] {
                if let FLit::Lit(v) = g2_var[l][pi] {
                    inc.push(v);
                }
            }
            for &ti in &inc3[w] {
                if let FLit::Lit(v) = g3_var[l][ti] {
                    inc.push(v);
                }
            }
            sat.encode_exactly_one(&inc);
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                sat.encode_imp_eq(FLit::Lit(idle_var[l][w]), nxt[w], cur[w]);
            }
            for (pi, &(a, b)) in pairs.iter().enumerate() {
                let gv = g2_var[l][pi];
                if gv != FLit::False {
                    sat.encode_imp_and(gv, nxt[a], cur[a], cur[b]);
                    sat.encode_imp_or(gv, nxt[b], cur[a], cur[b]);
                }
            }
            for (ti, &(a, b, c)) in triples.iter().enumerate() {
                let gv = g3_var[l][ti];
                if gv != FLit::False {
                    sat.encode_imp_sort3(gv, cur[a], cur[b], cur[c], nxt[a], nxt[b], nxt[c]);
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(sat, x, &cur);
    };

    let seeds = initial_seed_states(cfg.task, states);
    let mut total_ex = seeds.len();
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    let mut iters = 0usize;
    let outcome = cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            iters += 1;
            let mut layers = Vec::with_capacity(d);
            for l in 0..d {
                let mut ly = Vec::new();
                for (pi, &(a, b)) in pairs.iter().enumerate() {
                    if let FLit::Lit(v) = g2_var[l][pi] {
                        if sat.val_true(v) {
                            ly.push(StreamGate::Ce(a, b));
                        }
                    }
                }
                for (ti, &(a, b, c)) in triples.iter().enumerate() {
                    if let FLit::Lit(v) = g3_var[l][ti] {
                        if sat.val_true(v) {
                            ly.push(StreamGate::Sort3(a, b, c));
                        }
                    }
                }
                layers.push(ly);
            }
            StreamNetwork {
                task: cfg.task,
                backend: StreamBackend::Dpx,
                layers,
                xor_layers: Vec::new(),
            }
        },
        |cand| Ok(cand.find_counterexamples(states, 16)),
        |sat, x| {
            add_example(sat, x);
            total_ex += 1;
        },
    );

    match outcome {
        SatOutcome::Sat(cand) => {
            let (c2, c3) = cand.gate_counts();
            let live = cand.live_dpx_insns();
            eprintln!(
                "[stream-forge dpx {} D={d}] VERIFIED ALL {} states! Sort3={c3} Sort2={c2} live_insns={live} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            Some(cand)
        }
        SatOutcome::Unsat => {
            eprintln!(
                "[stream-forge dpx {} D={d}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            None
        }
        SatOutcome::Timeout => {
            eprintln!(
                "[stream-forge dpx {} D={d}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            None
        }
    }
}

pub fn run_stream_forge(cfg: StreamForgeConfig) -> Option<StreamNetwork> {
    cfg.task.validate();
    let total = cfg.task.state_count();
    eprintln!(
        "[stream-forge] task={} backend={} N={} K_out={} D={} states={total}",
        cfg.task.label(),
        cfg.backend.name(),
        cfg.task.n(),
        cfg.task.k_out(),
        cfg.depth
    );
    let states = cfg.task.enum_states(4_000_000);
    let net = match cfg.backend {
        StreamBackend::Classical => synthesize_classical(&cfg, &states),
        StreamBackend::Xor => synthesize_xor(&cfg, &states),
        StreamBackend::Dpx => synthesize_dpx(&cfg, &states),
    };
    if let Some(ref nw) = net {
        assert!(
            nw.verify_exhaustive(&states).is_none(),
            "exhaustive verification failed!"
        );
        if let Some(ref p) = cfg.out_path {
            nw.save_json(Path::new(p));
            eprintln!("[stream-forge] saved verified network -> {p}");
        }
    }
    net
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stream_state_counts_and_halves_dpx() {
        let t = StreamTask::parse("stream:2x2+4");
        assert_eq!(t.state_count(), 144);
        let states = t.enum_states(1024);
        assert_eq!(states.len(), 144);
        let net = StreamNetwork {
            task: t,
            backend: StreamBackend::Dpx,
            layers: vec![
                vec![
                    StreamGate::Ce(0, 5),
                    StreamGate::Ce(2, 3),
                    StreamGate::Sort3(4, 6, 7),
                ],
                vec![StreamGate::Sort3(0, 2, 6), StreamGate::Sort3(1, 3, 5)],
                vec![StreamGate::Sort3(1, 6, 7), StreamGate::Sort3(2, 3, 4)],
            ],
            xor_layers: Vec::new(),
        };
        assert_eq!(net.live_dpx_insns(), 19);
        assert!(net.verify_exhaustive(&states).is_none());
        assert!(net.find_counterexamples(&states, 1).is_empty());
    }

    #[test]
    fn test_mmerge_4x8_6shfl_exhaustive() {
        let t = StreamTask::parse("mmerge-unsorted:4x8");
        assert_eq!(t.state_count(), 6561);
        let states = t.enum_states(10_000);
        let xor_layers = vec![
            (31usize, 0xffff0000u64),
            (4, 0x691ef0f0),
            (2, 0x6c366699),
            (3, 0xaa55cccc),
            (15, 0x6699ff00),
            (2, 0xcccccccc),
        ];
        let mut layers = Vec::new();
        for &(m, dm) in &xor_layers {
            let mut ly = Vec::new();
            for i in 0..32usize {
                let j = i ^ m;
                if i < j {
                    if ((dm >> i) & 1) != 0 {
                        ly.push(StreamGate::Ce(j, i));
                    } else {
                        ly.push(StreamGate::Ce(i, j));
                    }
                }
            }
            layers.push(ly);
        }
        let net = StreamNetwork {
            task: t,
            backend: StreamBackend::Xor,
            layers,
            xor_layers,
        };
        assert!(net.verify_exhaustive(&states).is_none());
    }
}
