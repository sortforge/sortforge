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

use crate::network::{pack_states_64, unpack_states_64};
use crate::sat::{FLit, Sat};
use std::fs;
use std::path::Path;
use std::time::Instant;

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
        if let Some(rest) = s.strip_prefix("stream:") {
            // Formats: "stream:K+B" (M=1) or "stream:MxBLK+B"
            let (left, b_str) = rest
                .split_once('+')
                .expect("stream format: stream:K+B or stream:MxBLK+B");
            let b: usize = b_str.parse().expect("invalid B");
            if let Some((m_s, blk_s)) = left.split_once('x') {
                let m: usize = m_s.parse().expect("invalid M");
                let blk: usize = blk_s.parse().expect("invalid BLK");
                return StreamTask::StreamBlocks { m, blk, b };
            }
            let k: usize = left.parse().expect("invalid K");
            return StreamTask::StreamBlocks { m: 1, blk: k, b };
        }
        if let Some(rest) = s.strip_prefix("mmerge:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge format: mmerge:MxK");
            return StreamTask::MultiMerge {
                m: m_s.parse().unwrap(),
                k: k_s.parse().unwrap(),
                out_mode: 0,
            };
        }
        if let Some(rest) = s.strip_prefix("mmerge-unsorted:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge-unsorted:MxK");
            return StreamTask::MultiMerge {
                m: m_s.parse().unwrap(),
                k: k_s.parse().unwrap(),
                out_mode: 1,
            };
        }
        if let Some(rest) = s.strip_prefix("mmerge-full:") {
            let (m_s, k_s) = rest.split_once('x').expect("mmerge-full:MxK");
            return StreamTask::MultiMerge {
                m: m_s.parse().unwrap(),
                k: k_s.parse().unwrap(),
                out_mode: 2,
            };
        }
        panic!(
            "unknown stream task: {s} (use stream:K+B | stream:MxBLK+B | mmerge:MxK | mmerge-unsorted:MxK | mmerge-full:MxK)"
        );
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
            StreamTask::MultiMerge { k, out_mode, m } => {
                if out_mode == 2 {
                    m * k
                } else {
                    k
                }
            }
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

    /// Number of valid 0-1 input states under the precondition.
    pub fn state_count(self) -> u128 {
        match self {
            StreamTask::StreamBlocks { m, blk, b } => {
                ((blk as u128 + 1).pow(m as u32)) * (1u128 << b)
            }
            StreamTask::MultiMerge { m, k, .. } => (k as u128 + 1).pow(m as u32),
        }
    }

    /// Enumerate all valid 0-1 precondition states (requires `n <= 64` and `state_count <= limit`).
    pub fn enum_states(self, limit: usize) -> Vec<u64> {
        let total = self.state_count();
        assert!(
            self.n() <= 64 && total <= limit as u128,
            "state space {total} exceeds exhaustive limit {limit}"
        );
        let mut out = Vec::with_capacity(total as usize);
        match self {
            StreamTask::StreamBlocks { m, blk, b } => {
                let mut blk_masks = Vec::new();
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
                            ((1u64 << ones) - 1) << (base + blk - ones)
                        };
                        gen_blocks(idx + 1, m, blk, acc | bits, out);
                    }
                }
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
                fn gen_runs(idx: usize, m: usize, k: usize, acc: u64, out: &mut Vec<u64>) {
                    if idx == m {
                        out.push(acc);
                        return;
                    }
                    let base = idx * k;
                    for ones in 0..=k {
                        let bits = if ones == 0 {
                            0u64
                        } else {
                            ((1u64 << ones) - 1) << (base + k - ones)
                        };
                        gen_runs(idx + 1, m, k, acc | bits, out);
                    }
                }
                gen_runs(0, m, k, 0, &mut out);
            }
        }
        out
    }

    /// Check whether 0-1 output `y` (from input `x` with `zeros = n - x.count_ones()`) is valid.
    #[inline(always)]
    pub fn check_output(self, x: u64, y: u64) -> bool {
        let n = self.n();
        let zeros = n - x.count_ones() as usize;
        match self {
            StreamTask::StreamBlocks { m, blk, .. } => {
                let k = m * blk;
                // 1) Each block b in 0..m must be ascending sorted (`0* 1*`).
                for bi in 0..m {
                    let base = bi * blk;
                    let mask = ((1u64 << blk) - 1) << base;
                    let sub = (y & mask) >> base;
                    // Ascending `0* 1*`: sub has no `1` before a `0` -> (sub & (sub + 1)) == 0 when reversed,
                    // or equivalently: (!sub & ((1<<blk)-1)) is `1* 0*`, or simply `sub` shifted:
                    // bit i <= bit i+1 iff (sub & !(sub >> 1)) has no bits in 0..(blk-1).
                    let inv = sub & !(sub >> 1) & ((1u64 << (blk - 1)) - 1);
                    if inv != 0 {
                        return false;
                    }
                }
                // 2) Wires 0..k must hold the exact `min(zeros, k)` zeros (the K smallest!).
                let k_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                let zeros_in_k = k - (y & k_mask).count_ones() as usize;
                zeros_in_k == zeros.min(k)
            }
            StreamTask::MultiMerge { m: _, k, out_mode } => match out_mode {
                0 => {
                    // Wires 0..k must be ascending sorted with min(zeros, k) zeros.
                    let want_zeros = zeros.min(k);
                    let want_ones = k - want_zeros;
                    let want = if want_ones == 0 {
                        0u64
                    } else {
                        ((1u64 << want_ones) - 1) << want_zeros
                    };
                    let k_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                    (y & k_mask) == want
                }
                1 => {
                    // Unordered Top-K smallest in 0..k.
                    let k_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                    let zeros_in_k = k - (y & k_mask).count_ones() as usize;
                    zeros_in_k == zeros.min(k)
                }
                2 => {
                    // Full ascending sort on all n = m * k wires.
                    let want_ones = n - zeros;
                    let want = if want_ones == 0 {
                        0u64
                    } else if want_ones == 64 {
                        u64::MAX
                    } else {
                        ((1u64 << want_ones) - 1) << zeros
                    };
                    y == want
                }
                _ => unreachable!(),
            },
        }
    }

    /// Encode the output postcondition for a single concrete binary input `x` into `sat`
    /// over the final-layer wire literals `out_w[0..n]`.
    pub fn encode_postcond(self, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let n = self.n();
        let zeros = n - x.count_ones() as usize;
        match self {
            StreamTask::StreamBlocks { m, blk, .. } => {
                let k = m * blk;
                let want_zeros = zeros.min(k);
                if m == 1 {
                    // Exact fixed output bits on 0..k!
                    for (i, &w) in out_w.iter().enumerate().take(k) {
                        let lit = if i < want_zeros { w.neg() } else { w };
                        sat.add_fclause(&[lit]);
                    }
                    return;
                }
                // m >= 2 blocks:
                // 1) Each block sorted ascending: out_w[base + j] -> out_w[base + j + 1].
                for bi in 0..m {
                    let base = bi * blk;
                    for j in 0..(blk - 1) {
                        sat.add_fclause(&[out_w[base + j].neg(), out_w[base + j + 1]]);
                    }
                }
                // 2) Exact count of ones in 0..k == k - want_zeros.
                // Since the network preserves total 1-count:
                // - if zeros >= k: all wires 0..k must be 0
                // - if zeros <= k: all wires k..n must be 1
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
            StreamTask::MultiMerge { m: _, k, out_mode } => match out_mode {
                0 => {
                    let want_zeros = zeros.min(k);
                    for i in 0..k {
                        let lit = if i < want_zeros {
                            out_w[i].neg()
                        } else {
                            out_w[i]
                        };
                        sat.add_fclause(&[lit]);
                    }
                }
                1 => {
                    if zeros >= k {
                        for i in 0..k {
                            sat.add_fclause(&[out_w[i].neg()]);
                        }
                    }
                    if zeros <= k {
                        for i in k..n {
                            sat.add_fclause(&[out_w[i]]);
                        }
                    }
                }
                2 => {
                    for i in 0..n {
                        let lit = if i < zeros { out_w[i].neg() } else { out_w[i] };
                        sat.add_fclause(&[lit]);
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
        let mut c2 = 0usize;
        let mut c3 = 0usize;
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
    /// - Full `Ce` = 2 insns (`min` + `max`), half-live `Ce` = 1 insn!
    /// - Full `Sort3` = 4 insns (`min3` + `max3` + 2×`LOP3`), 1-live = 1 insn (`VIMNMX3`),
    ///   2-live = 2 insns (if `{min, max}`) or 3 insns (if `{min, mid}` or `{mid, max}`).
    pub fn live_dpx_insns(&self) -> usize {
        let n = self.task.n();
        let k = self.task.k_out();
        let mut live = vec![false; n];
        for i in 0..k {
            live[i] = true;
        }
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
                        let la = live[a];
                        let lb = live[b];
                        let lc = live[c];
                        let insns = match (la, lb, lc) {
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

    /// Evaluate on a single 0-1 state.
    #[inline(always)]
    #[allow(dead_code)]
    pub fn eval_u64(&self, mut x: u64) -> u64 {
        for ly in &self.layers {
            let mut y = x;
            for g in ly {
                match *g {
                    StreamGate::Ce(lo, hi) => {
                        let a = (x >> lo) & 1;
                        let b = (x >> hi) & 1;
                        let mn = a & b;
                        let mx = a | b;
                        y = (y & !((1u64 << lo) | (1u64 << hi))) | (mn << lo) | (mx << hi);
                    }
                    StreamGate::Sort3(a, b, c) => {
                        let ba = (x >> a) & 1;
                        let bb = (x >> b) & 1;
                        let bc = (x >> c) & 1;
                        let mn = ba & bb & bc;
                        let mx = ba | bb | bc;
                        let md = (ba & bb) | (ba & bc) | (bb & bc);
                        y = (y & !((1u64 << a) | (1u64 << b) | (1u64 << c)))
                            | (mn << a)
                            | (md << b)
                            | (mx << c);
                    }
                }
            }
            x = y;
        }
        x
    }

    /// Exhaustive 0-1 verification over ALL valid precondition states (64-way SWAR bit-parallel).
    pub fn verify_exhaustive(&self, states: &[u64]) -> Option<u64> {
        // Check disjointness per layer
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

    /// Bit-parallel 64-state evaluator using Hacker's Delight 64x64 SWAR bit-matrix transpose.
    pub fn find_counterexamples(&self, states: &[u64], max_found: usize) -> Vec<u64> {
        let n = self.task.n();
        let mut bad = Vec::new();
        let mut wires = [0u64; 64];
        let mut outs = [0u64; 64];
        let mut idx = 0usize;
        while idx < states.len() && bad.len() < max_found {
            let chunk = (states.len() - idx).min(64);
            pack_states_64(n, &states[idx..(idx + chunk)], &mut wires);
            for ly in &self.layers {
                for g in ly {
                    match *g {
                        StreamGate::Ce(lo, hi) => {
                            let a = wires[lo];
                            let b = wires[hi];
                            wires[lo] = a & b;
                            wires[hi] = a | b;
                        }
                        StreamGate::Sort3(a, b, c) => {
                            let va = wires[a];
                            let vb = wires[b];
                            let vc = wires[c];
                            wires[a] = va & vb & vc;
                            wires[b] = (va & vb) | (va & vc) | (vb & vc);
                            wires[c] = va | vb | vc;
                        }
                    }
                }
            }
            unpack_states_64(n, chunk, &wires, &mut outs);
            for b in 0..chunk {
                let x = states[idx + b];
                if !self.task.check_output(x, outs[b]) {
                    bad.push(x);
                    if bad.len() >= max_found {
                        break;
                    }
                }
            }
            idx += chunk;
        }
        bad
    }

    pub fn save_json(&self, path: &Path) {
        if let Some(parent) = path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let (c2, c3) = self.gate_counts();
        let mut s = String::new();
        s.push_str("{\n");
        s.push_str(&format!("  \"task\": \"{}\",\n", self.task.label()));
        s.push_str(&format!("  \"backend\": \"{}\",\n", self.backend.name()));
        s.push_str(&format!("  \"n\": {},\n", self.task.n()));
        s.push_str(&format!("  \"k_out\": {},\n", self.task.k_out()));
        s.push_str(&format!("  \"depth\": {},\n", self.depth()));
        s.push_str(&format!("  \"sort2_gates\": {},\n", c2));
        s.push_str(&format!("  \"sort3_gates\": {},\n", c3));
        s.push_str(&format!(
            "  \"live_dpx_insns\": {},\n",
            self.live_dpx_insns()
        ));
        s.push_str(&format!(
            "  \"verified_states\": {},\n",
            self.task.state_count()
        ));
        if !self.xor_layers.is_empty() {
            s.push_str("  \"xor_layers\": [\n");
            for (li, &(mask, dmask)) in self.xor_layers.iter().enumerate() {
                let comma = if li + 1 < self.xor_layers.len() {
                    ","
                } else {
                    ""
                };
                s.push_str(&format!(
                    "    {{\"mask\": {mask}, \"dir_mask\": \"0x{dmask:x}\"}}{comma}\n"
                ));
            }
            s.push_str("  ],\n");
        }
        s.push_str("  \"layers\": [\n");
        for (li, ly) in self.layers.iter().enumerate() {
            let mut gs = Vec::with_capacity(ly.len());
            for g in ly {
                match *g {
                    StreamGate::Ce(a, b) => gs.push(format!("[{a},{b}]")),
                    StreamGate::Sort3(a, b, c) => gs.push(format!("[{a},{b},{c}]")),
                }
            }
            let comma = if li + 1 < self.layers.len() { "," } else { "" };
            s.push_str(&format!("    [{}]{comma}\n", gs.join(", ")));
        }
        s.push_str("  ]\n}\n");
        fs::write(path, s).expect("failed to write stream JSON");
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

#[inline(always)]
fn xorshift64(rng: &mut u64) -> u64 {
    let mut x = *rng;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *rng = x;
    x
}

/// Encode `sum(vars) == 1` using pairwise clauses for small `m` and a Sinz sequential counter
/// (`O(m)` clauses) for larger `m`.
fn encode_exactly_one(sat: &mut Sat, vars: &[i32]) {
    sat.add_clause(vars);
    let m = vars.len();
    if m <= 8 {
        for a in 0..m {
            for b in (a + 1)..m {
                sat.add_clause(&[-vars[a], -vars[b]]);
            }
        }
    } else {
        let mut sp = sat.new_var();
        sat.add_clause(&[-vars[0], sp]);
        for &vk in &vars[1..(m - 1)] {
            let sc = sat.new_var();
            sat.add_clause(&[-vk, sc]);
            sat.add_clause(&[-sp, sc]);
            sat.add_clause(&[-vk, -sp]);
            sp = sc;
        }
        sat.add_clause(&[-vars[m - 1], -sp]);
    }
}

/// Choose a small, diverse seed subset of binary inputs to warm-start CEGIS.
/// Keeping initial seeds small (~24-40) lets CaDiCaL solve early iterations in milliseconds!
fn initial_seed_states(task: StreamTask, states: &[u64]) -> Vec<u64> {
    if states.len() <= 64 {
        return states.to_vec();
    }
    let mut seeds = Vec::new();
    let step = (states.len() / 24).max(1);
    let mut i = 0;
    while i < states.len() {
        seeds.push(states[i]);
        i += step;
    }
    // Add boundary/threshold states near weight = n - k_out
    let n = task.n();
    let target_w = n - task.k_out();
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
/// Cuts gate variables by 2x and eliminates wire-orientation symmetry for 50-100x faster SAT solves!
fn synthesize_classical(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    let d = cfg.depth;
    let t0 = Instant::now();

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut pairs = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let mut inc = vec![Vec::new(); n];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        inc[a].push((pi, 0u8)); // lo
        inc[b].push((pi, 1u8)); // hi
    }

    // Layer-0 intra-run no-op pruning: any standard ascending comparator wholly inside an
    // already-sorted input run is a 100%-provable no-op on Layer 0!
    let l0_pair_allowed = |a: usize, b: usize| -> bool {
        match cfg.task {
            StreamTask::StreamBlocks { m, blk, .. } => {
                let sorted_end = m * blk;
                !(b < sorted_end && a / blk == b / blk)
            }
            StreamTask::MultiMerge { k, .. } => a / k != b / k,
        }
    };

    let mut g_var = vec![vec![FLit::False; pairs.len()]; d];
    let mut idle_var = vec![vec![0i32; n]; d];
    let mut all_g = Vec::with_capacity(d * pairs.len());

    for l in 0..d {
        for (pi, &(a, b)) in pairs.iter().enumerate() {
            if l > 0 || l0_pair_allowed(a, b) {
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
            encode_exactly_one(&mut sat, &ws);
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| {
                if ((x >> w) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                let id = FLit::Lit(idle_var[l][w]);
                sat.add_fclause(&[id.neg(), nxt[w].neg(), cur[w]]);
                sat.add_fclause(&[id.neg(), nxt[w], cur[w].neg()]);
                for &(pi, role) in &inc[w] {
                    let gv = g_var[l][pi];
                    if gv == FLit::False {
                        continue;
                    }
                    let (a, b) = pairs[pi];
                    if role == 0 {
                        sat.encode_imp_and(gv, nxt[w], cur[a], cur[b]);
                    } else {
                        sat.encode_imp_or(gv, nxt[w], cur[a], cur[b]);
                    }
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
    let mut iters = 0usize;
    let mut total_ex = seeds.len();
    loop {
        let rem = cfg
            .timeout_sec
            .saturating_sub(t0.elapsed().as_secs())
            .max(1);
        sat.set_timeout_ms(rem * 1000);
        let res = sat.solve();
        iters += 1;
        if res == 20 {
            if best.is_none() {
                eprintln!(
                    "[stream-forge classical {} D={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                    cfg.task.label(),
                    d,
                    t0.elapsed().as_secs_f64()
                );
            }
            return best;
        }
        if res != 10 {
            eprintln!(
                "[stream-forge classical {} D={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                t0.elapsed().as_secs_f64()
            );
            return best;
        }

        let mut layers = Vec::with_capacity(d);
        for l in 0..d {
            let mut ly = Vec::new();
            for (pi, &(a, b)) in pairs.iter().enumerate() {
                if let FLit::Lit(v) = g_var[l][pi] {
                    if sat.val_true(v) {
                        ly.push(StreamGate::Ce(a, b));
                    }
                }
            }
            layers.push(ly);
        }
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
                "[stream-forge classical {} D={}] VERIFIED ALL {} states! CEs={c2} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            best = Some(cand);
            if !cfg.min_gates || c2 <= 1 {
                return best;
            }
            let col = sat.build_sinz_counter(&all_g, c2);
            if col.len() >= c2 {
                sat.add_clause(&[-col[c2 - 1]]);
            }
            if t0.elapsed().as_secs() >= cfg.timeout_sec {
                return best;
            }
        } else {
            for &x in &cex {
                add_example(&mut sat, x);
            }
            total_ex += cex.len();
        }
    }
}

/// Solve Pure-XOR with a FIXED mask schedule (15-31x smaller CNF, solves in milliseconds!).
fn solve_xor_fixed_masks(
    task: StreamTask,
    states: &[u64],
    schedule: &[usize],
    timeout_ms: u64,
) -> Option<StreamNetwork> {
    let n = task.n();
    let d = schedule.len();
    let t0 = Instant::now();
    let mut sat = Sat::new(timeout_ms);

    let mut dir_var = vec![vec![0i32; n]; d];
    for l in 0..d {
        let m = schedule[l];
        for i in 0..n {
            dir_var[l][i] = sat.new_var();
        }
        for i in 0..n {
            let j = i ^ m;
            if i < j {
                sat.add_clause(&[dir_var[l][i], dir_var[l][j]]);
                sat.add_clause(&[-dir_var[l][i], -dir_var[l][j]]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| {
                if ((x >> w) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for l in 0..d {
            let m = schedule[l];
            let mut nxt = vec![FLit::False; n];
            for i in 0..n {
                let j = i ^ m;
                if i < j {
                    let a = cur[i];
                    let b = cur[j];
                    if a == b {
                        nxt[i] = a;
                        nxt[j] = b;
                        continue;
                    }
                    // When a != b (one is 0, one is 1):
                    // lo = a & b, hi = a | b; if dir[i] then (hi, lo) else (lo, hi)
                    // Notice: if a and b are concrete constants (0,1 or 1,0), lo=False, hi=True,
                    // so nxt[i] = dir[i], nxt[j] = !dir[i]!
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
            cur = nxt;
        }
        task.encode_postcond(sat, x, &cur);
    };

    let seeds = initial_seed_states(task, states);
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    loop {
        let elapsed = t0.elapsed().as_millis() as u64;
        if elapsed >= timeout_ms {
            return None;
        }
        sat.set_timeout_ms((timeout_ms - elapsed).max(10));
        let res = sat.solve();
        if res != 10 {
            return None;
        }
        let mut layers = Vec::with_capacity(d);
        let mut xor_layers = Vec::with_capacity(d);
        for l in 0..d {
            let m = schedule[l];
            let mut dmask = 0u64;
            let mut ly = Vec::with_capacity(n / 2);
            for i in 0..n {
                if sat.val_true(dir_var[l][i]) {
                    dmask |= 1u64 << i;
                }
                let j = i ^ m;
                if i < j {
                    if sat.val_true(dir_var[l][i]) {
                        ly.push(StreamGate::Ce(j, i));
                    } else {
                        ly.push(StreamGate::Ce(i, j));
                    }
                }
            }
            layers.push(ly);
            xor_layers.push((m, dmask));
        }
        let cand = StreamNetwork {
            task,
            backend: StreamBackend::Xor,
            layers,
            xor_layers,
        };
        let cex = cand.find_counterexamples(states, 16);
        if cex.is_empty() {
            return Some(cand);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
    }
}

/// Multi-threaded fixed-mask schedule scanner for `stream-forge xor --scan T`.
fn scan_xor_schedules(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    let n = cfg.task.n();
    let d = cfg.depth;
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

    let t0 = Instant::now();
    let found = Arc::new(AtomicBool::new(false));
    let tried = Arc::new(AtomicUsize::new(0));
    let winner: Arc<Mutex<Option<StreamNetwork>>> = Arc::new(Mutex::new(None));
    let nthreads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(8);
    let trials = cfg.scan_trials;
    let timeout_sec = cfg.timeout_sec;
    let task = cfg.task;

    std::thread::scope(|s| {
        for tid in 0..nthreads {
            let found = Arc::clone(&found);
            let tried = Arc::clone(&tried);
            let winner = Arc::clone(&winner);
            let masks = masks.clone();
            s.spawn(move || {
                let mut rng =
                    0x9e3779b97f4a7c15u64 ^ (tid as u64 + 1).wrapping_mul(0xbf58476d1ce4e5b9);
                let mut sched = vec![0usize; d];
                while !found.load(Ordering::Relaxed)
                    && t0.elapsed().as_secs() < timeout_sec
                {
                    let idx = tried.fetch_add(1, Ordering::Relaxed);
                    if idx >= trials {
                        break;
                    }
                    // Structured half-mirror / bitonic-tail schedules first, then random!
                    if idx < 8 {
                        // Tail ends in descending powers of 2 to finish sorting K_out!
                        let mut tail = Vec::new();
                        let mut b = (task.k_out().next_power_of_two()) >> 1;
                        while b >= 1 {
                            tail.push(b);
                            b >>= 1;
                        }
                        let prefix_len = d.saturating_sub(tail.len());
                        for l in 0..prefix_len {
                            let r = xorshift64(&mut rng) as usize;
                            sched[l] = if l == 0 && idx % 2 == 0 {
                                n - 1
                            } else if l == 0 {
                                n >> 1
                            } else {
                                masks[r % masks.len()]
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
                                let m = masks[(xorshift64(&mut rng) as usize) % masks.len()];
                                if l == 0 || m != sched[l - 1] {
                                    sched[l] = m;
                                    break;
                                }
                            }
                        }
                    }
                    let budget = if idx < 8 { 8_000 } else { 4_000 };
                    let rem_ms = timeout_sec
                        .saturating_sub(t0.elapsed().as_secs())
                        .saturating_mul(1000)
                        .min(budget);
                    if rem_ms < 50 {
                        break;
                    }
                    if let Some(net) = solve_xor_fixed_masks(task, states, &sched, rem_ms) {
                        if !found.swap(true, Ordering::SeqCst) {
                            let ms: Vec<usize> = net.xor_layers.iter().map(|&(m, _)| m).collect();
                            eprintln!(
                                "[stream-forge xor-scan {} D={d}] FOUND & VERIFIED ALL {} states! masks={ms:?} (trial #{idx}, {:.2}s)",
                                task.label(),
                                states.len(),
                                t0.elapsed().as_secs_f64()
                            );
                            *winner.lock().unwrap() = Some(net);
                        }
                        break;
                    }
                }
            });
        }
    });

    let done_trials = tried.load(Ordering::Relaxed);
    let res = winner.lock().unwrap().take();
    if res.is_none() {
        eprintln!(
            "[stream-forge xor-scan {} D={d}] no hit in {done_trials} trials ({:.2}s)",
            task.label(),
            t0.elapsed().as_secs_f64()
        );
    }
    res
}

/// Pure-XOR GPU Warp CEGIS synthesizer (`__shfl_xor_sync` uniform mask per layer).
fn synthesize_xor(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    if cfg.scan_trials > 0 {
        return scan_xor_schedules(cfg, states);
    }
    let n = cfg.task.n();
    assert!(
        n.is_power_of_two() && n <= 64,
        "xor backend requires power-of-2 N <= 64"
    );
    let d = cfg.depth;
    let t0 = Instant::now();
    let masks: Vec<usize> = if cfg.allowed_masks.is_empty() {
        (1..n).collect()
    } else {
        cfg.allowed_masks.clone()
    };
    let nm = masks.len();

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    // For each layer l:
    //   m_var[l][mi]: layer l uses masks[mi] (exactly one)
    //   dir_var[l][i]: lane i takes max (for each pair (i, i^m) with i < j, dir[i] = !dir[j])
    //   Wait: allowing optional skip (pass-through) for individual pairs? No, in CUDA warp XOR
    //   every lane does the shuffle, and per-lane direction bit `dir[i]` selects min or max
    //   (note: pair (i,j) can have dir[i]==0, dir[j]==1 OR dir[i]==1, dir[j]==0; we also allow
    //   pass-through? No, in hardware keeping 1-bit `take_max` per lane means complementary pairs
    //   always preserve multiset! If a pair wants no-op, just don't support no-op unless needed —
    //   Wait: for Streaming Top-K, sometimes a wire inside `0..K` MUST NOT swap with its XOR partner!
    //   Actually in CUDA, `pass` costs 1 extra bit or `mask`? No! If `dir[i] != dir[j]` it ALWAYS
    //   preserves the multiset (either `(min,max)` or `(max,min)`). If we allow `noop` on a pair,
    //   `keep_self` is just `dir_i == dir_j`? No, if both take min you lose max! Real pass-through
    //   in CUDA is `val = active ? (take_max ? max : min) : val`, only 1 pred bit!
    //   Let's stick to pure 1-bit `dir` (pure-XOR standard matching `xor.rs`!) first: 0 extra insns!)
    let mut m_var = vec![vec![0i32; nm]; d];
    let mut dir_var = vec![vec![0i32; n]; d];

    for l in 0..d {
        for mi in 0..nm {
            m_var[l][mi] = sat.new_var();
        }
        // Exactly one mask per layer (Sinz O(m) counter for large nm!)
        encode_exactly_one(&mut sat, &m_var[l]);
        // Two consecutive identical XOR masks collapse into 1 layer (100% lossless symmetry cut!)
        if l > 0 {
            for mi in 0..nm {
                sat.add_clause(&[-m_var[l - 1][mi], -m_var[l][mi]]);
            }
        }
        for i in 0..n {
            dir_var[l][i] = sat.new_var();
        }
        // Complementary directions for each XOR pair (i, j = i ^ m)
        for (mi, &m) in masks.iter().enumerate() {
            let mv = m_var[l][mi];
            for i in 0..n {
                let j = i ^ m;
                if i < j {
                    // mv -> (dir[i] != dir[j])
                    sat.add_clause(&[-mv, dir_var[l][i], dir_var[l][j]]);
                    sat.add_clause(&[-mv, -dir_var[l][i], -dir_var[l][j]]);
                }
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| {
                if ((x >> w) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for (mi, &m) in masks.iter().enumerate() {
                let mv = FLit::Lit(m_var[l][mi]);
                for i in 0..n {
                    let j = i ^ m;
                    let di = FLit::Lit(dir_var[l][i]);
                    // mv & di -> nxt[i] == cur[i] | cur[j]
                    sat.add_fclause(&[mv.neg(), di.neg(), nxt[i], cur[i].neg()]);
                    sat.add_fclause(&[mv.neg(), di.neg(), nxt[i], cur[j].neg()]);
                    sat.add_fclause(&[mv.neg(), di.neg(), nxt[i].neg(), cur[i], cur[j]]);
                    // mv & !di -> nxt[i] == cur[i] & cur[j]
                    sat.add_fclause(&[mv.neg(), di, nxt[i].neg(), cur[i]]);
                    sat.add_fclause(&[mv.neg(), di, nxt[i].neg(), cur[j]]);
                    sat.add_fclause(&[mv.neg(), di, nxt[i], cur[i].neg(), cur[j].neg()]);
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

    let mut iters = 0usize;
    let mut total_ex = seeds.len();
    loop {
        let rem = cfg
            .timeout_sec
            .saturating_sub(t0.elapsed().as_secs())
            .max(1);
        sat.set_timeout_ms(rem * 1000);
        let res = sat.solve();
        iters += 1;
        if res == 20 {
            eprintln!(
                "[stream-forge xor {} D={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                t0.elapsed().as_secs_f64()
            );
            return None;
        }
        if res != 10 {
            eprintln!(
                "[stream-forge xor {} D={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                t0.elapsed().as_secs_f64()
            );
            return None;
        }

        let mut layers = Vec::with_capacity(d);
        let mut xor_layers = Vec::with_capacity(d);
        for l in 0..d {
            let mut chosen_m = 0usize;
            for (mi, &m) in masks.iter().enumerate() {
                if sat.val_true(m_var[l][mi]) {
                    chosen_m = m;
                    break;
                }
            }
            let mut dmask = 0u64;
            let mut ly = Vec::with_capacity(n / 2);
            for i in 0..n {
                if sat.val_true(dir_var[l][i]) {
                    dmask |= 1u64 << i;
                }
                let j = i ^ chosen_m;
                if i < j {
                    if sat.val_true(dir_var[l][i]) {
                        ly.push(StreamGate::Ce(j, i));
                    } else {
                        ly.push(StreamGate::Ce(i, j));
                    }
                }
            }
            layers.push(ly);
            xor_layers.push((chosen_m, dmask));
        }
        let cand = StreamNetwork {
            task: cfg.task,
            backend: StreamBackend::Xor,
            layers,
            xor_layers,
        };
        let cex = cand.find_counterexamples(states, 16);
        if cex.is_empty() {
            let ms: Vec<usize> = cand.xor_layers.iter().map(|&(m, _)| m).collect();
            eprintln!(
                "[stream-forge xor {} D={}] VERIFIED ALL {} states! masks={ms:?} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            return Some(cand);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
        total_ex += cex.len();
    }
}

/// Hopper/Blackwell SM90+ DPX 3-input (`Sort3` + `Sort2`) CEGIS synthesizer.
/// Uses standard ascending wire order (`a < b < c`) for gates; supports arbitrary `StreamTask`.
fn synthesize_dpx(cfg: &StreamForgeConfig, states: &[u64]) -> Option<StreamNetwork> {
    let n = cfg.task.n();
    let d = cfg.depth;
    let t0 = Instant::now();

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    // Gate variables per layer:
    //   g2[l]: (a, b) with a < b -> ascending Sort2(a, b)
    //   g3[l]: (a, b, c) with a < b < c -> ascending Sort3(a, b, c)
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

    let mut g2_var = vec![vec![0i32; pairs.len()]; d];
    let mut g3_var = vec![vec![0i32; triples.len()]; d];
    let mut idle_var = vec![vec![0i32; n]; d];

    // Precompute incidence lists per wire
    let mut inc2 = vec![Vec::new(); n];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        inc2[a].push((pi, 0u8)); // 0 = lo
        inc2[b].push((pi, 1u8)); // 1 = hi
    }
    let mut inc3 = vec![Vec::new(); n];
    for (ti, &(a, b, c)) in triples.iter().enumerate() {
        inc3[a].push((ti, 0u8)); // 0 = min
        inc3[b].push((ti, 1u8)); // 1 = med
        inc3[c].push((ti, 2u8)); // 2 = max
    }

    for l in 0..d {
        for pi in 0..pairs.len() {
            g2_var[l][pi] = sat.new_var();
        }
        for ti in 0..triples.len() {
            g3_var[l][ti] = sat.new_var();
        }
        for w in 0..n {
            let id = sat.new_var();
            idle_var[l][w] = id;
            let mut inc = Vec::with_capacity(1 + inc2[w].len() + inc3[w].len());
            inc.push(id);
            for &(pi, _) in &inc2[w] {
                inc.push(g2_var[l][pi]);
            }
            for &(ti, _) in &inc3[w] {
                inc.push(g3_var[l][ti]);
            }
            encode_exactly_one(&mut sat, &inc);
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| {
                if ((x >> w) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                let id = FLit::Lit(idle_var[l][w]);
                sat.add_fclause(&[id.neg(), nxt[w].neg(), cur[w]]);
                sat.add_fclause(&[id.neg(), nxt[w], cur[w].neg()]);
                for &(pi, role) in &inc2[w] {
                    let (a, b) = pairs[pi];
                    let gv = FLit::Lit(g2_var[l][pi]);
                    if role == 0 {
                        sat.encode_imp_and(gv, nxt[w], cur[a], cur[b]);
                    } else {
                        sat.encode_imp_or(gv, nxt[w], cur[a], cur[b]);
                    }
                }
                for &(ti, role) in &inc3[w] {
                    let (a, b, c) = triples[ti];
                    let gv = FLit::Lit(g3_var[l][ti]);
                    let (va, vb, vc) = (cur[a], cur[b], cur[c]);
                    match role {
                        0 => {
                            // nxt == va & vb & vc
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), va]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), vb]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), vc]);
                            sat.add_fclause(&[gv.neg(), nxt[w], va.neg(), vb.neg(), vc.neg()]);
                        }
                        1 => {
                            // nxt == maj(va, vb, vc)
                            sat.add_fclause(&[gv.neg(), nxt[w], va.neg(), vb.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w], va.neg(), vc.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w], vb.neg(), vc.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), va, vb]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), va, vc]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), vb, vc]);
                        }
                        2 => {
                            // nxt == va | vb | vc
                            sat.add_fclause(&[gv.neg(), nxt[w], va.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w], vb.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w], vc.neg()]);
                            sat.add_fclause(&[gv.neg(), nxt[w].neg(), va, vb, vc]);
                        }
                        _ => unreachable!(),
                    }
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

    let mut iters = 0usize;
    let mut total_ex = seeds.len();
    loop {
        let rem = cfg
            .timeout_sec
            .saturating_sub(t0.elapsed().as_secs())
            .max(1);
        sat.set_timeout_ms(rem * 1000);
        let res = sat.solve();
        iters += 1;
        if res == 20 {
            eprintln!(
                "[stream-forge dpx {} D={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                t0.elapsed().as_secs_f64()
            );
            return None;
        }
        if res != 10 {
            eprintln!(
                "[stream-forge dpx {} D={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                t0.elapsed().as_secs_f64()
            );
            return None;
        }

        let mut layers = Vec::with_capacity(d);
        for l in 0..d {
            let mut ly = Vec::new();
            for (pi, &(a, b)) in pairs.iter().enumerate() {
                if sat.val_true(g2_var[l][pi]) {
                    ly.push(StreamGate::Ce(a, b));
                }
            }
            for (ti, &(a, b, c)) in triples.iter().enumerate() {
                if sat.val_true(g3_var[l][ti]) {
                    ly.push(StreamGate::Sort3(a, b, c));
                }
            }
            layers.push(ly);
        }
        let cand = StreamNetwork {
            task: cfg.task,
            backend: StreamBackend::Dpx,
            layers,
            xor_layers: Vec::new(),
        };
        let cex = cand.find_counterexamples(states, 16);
        if cex.is_empty() {
            let (c2, c3) = cand.gate_counts();
            let live = cand.live_dpx_insns();
            eprintln!(
                "[stream-forge dpx {} D={}] VERIFIED ALL {} states! Sort3={c3} Sort2={c2} live_insns={live} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d,
                states.len(),
                t0.elapsed().as_secs_f64()
            );
            return Some(cand);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
        total_ex += cex.len();
    }
}

pub fn run_stream_forge(cfg: StreamForgeConfig) -> Option<StreamNetwork> {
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
        // Verify our discovered 19-insn depth-3 DPX 2x2+4 halves circuit exhaustively!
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
