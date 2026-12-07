//! Precondition-Aware 1D, 2D, 3D & Joint Multi-Pixel Sliding-Window Median Synthesizer (`window-forge`).
//!
//! Synthesizes, prunes (Half-CE dead-output elimination), and formally verifies comparator networks
//! under structured sliding-window preconditions:
//! - Column-presorted 2D medians (`2D_3x3`, `2D_5x5`, `2D_7x7`, `2D_9x9`): `k` sorted columns of `k`,
//!   state space `(k + 1)^k`.
//! - Pillar-presorted 3D volume medians (`3D_3x3x3`): 9 sorted z-pillars of height 3 (`4^9 = 262,144` states).
//! - Joint Multi-Pixel Shared-Window Forked-DAG medians (`Joint2_3x3`, `Joint4_3x3`, `Joint2_5x5`,
//!   `Joint2_7x7`, `Joint2_3x3x3`): shared core comparator network + zero-cost SSA register fork into
//!   exact read-once `MergeMed(S+1, S)` branches (`F = 0, L = H = ops = 2S`).
//! - 1D sliding-window medians (`W - 1` sorted + 1 new -> median or full sorted update; `W - 2` sorted + 2 new).
//!
//! # Key Structural Theorems
//! 1. **Wire-Conservation Law of Half-CEs**: Every backward-pruned comparator network on `N` wires with
//!    `|O|` live outputs using `N_used` distinct inputs has `H = N_used - |O|` Half-CEs, `F = L - H` Full-CEs,
//!    and exact min/max instruction count `ops = 2F + H = 2L - (N_used - |O|)`.
//! 2. **Value-Multiplicity Conservation Theorem**: No wire-preserving (fan-out-1) comparator network can
//!    simultaneously output overlapping-window medians when a single shared element can be the unique
//!    median of both windows; shared-core register forking is therefore necessary and hardware-optimal.
//! 3. **Read-Once `MergeMed(S+1, S)` Optimality**: Merging two sorted runs of lengths `S+1` and `S` to
//!    extract the exact median requires `F = 0` Full-CEs, `L* = H* = ops* = 2S`, and `D* = ceil(log2(2S+1))`.

use crate::network::{compute_depth, split_layers, CE};
use crate::sat::{FLit, Sat};
use std::fs;
use std::path::Path;
use std::time::Instant;

/// 128-bit binary state supporting up to `N = 128` wires (covers `2D_9x9` at `N = 81`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct State128 {
    pub lo: u64,
    pub hi: u64,
}

impl State128 {
    #[inline(always)]
    pub const fn get(self, w: usize) -> bool {
        if w < 64 {
            ((self.lo >> w) & 1) != 0
        } else {
            ((self.hi >> (w - 64)) & 1) != 0
        }
    }

    #[inline(always)]
    pub fn set(&mut self, w: usize) {
        if w < 64 {
            self.lo |= 1u64 << w;
        } else {
            self.hi |= 1u64 << (w - 64);
        }
    }

    #[inline(always)]
    pub const fn popcount(self) -> usize {
        (self.lo.count_ones() + self.hi.count_ones()) as usize
    }
}

/// Output specification: exact 0-indexed `rank` (median for odd `window.len() == 2m + 1` has `rank == m`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutputSpec {
    pub window: Vec<usize>,
    pub rank: usize,
    pub label: String,
}

/// Sliding-window precondition and postcondition specification.
#[derive(Clone, Debug)]
pub struct WindowTask {
    pub name: String,
    pub family: String,
    pub n: usize,
    /// Ascending sorted input runs (`x[r[0]] <= x[r[1]] <= ... <= x[r[len-1]]`).
    pub runs: Vec<Vec<usize>>,
    /// Required rank outputs (empty iff `sort_all == true`).
    pub outputs: Vec<OutputSpec>,
    /// True for full sorted-window update (`W-1` sorted + 1 new -> `W` sorted).
    pub sort_all: bool,
    pub total_states: u128,
}

impl WindowTask {
    /// Parse a window task name (`2D_3x3`, `2D_5x5`, `2D_7x7`, `2D_9x9`, `3D_3x3x3`,
    /// `Joint2_3x3`, `Joint4_3x3`, `Joint2_5x5`, `Joint2_7x7`, `Joint2_3x3x3`,
    /// `1D_W5`, `1D_W5_2new`, `1D_W5_sort`, `1D_Joint2_W5`, `MergeMed_6_5`, `Core_4x5_Mid6`).
    pub fn parse(name: &str) -> Self {
        if let Some(rest) = name.strip_prefix("2D_") {
            let (k_s, _) = rest.split_once('x').expect("2D format: 2D_KxK");
            let k: usize = k_s.parse().expect("invalid K");
            let n = k * k;
            let runs: Vec<Vec<usize>> = (0..k)
                .map(|c| (0..k).map(|r| c * k + r).collect())
                .collect();
            let total_states = (k as u128 + 1).pow(k as u32);
            return Self {
                name: name.to_string(),
                family: "2d".to_string(),
                n,
                runs,
                outputs: vec![OutputSpec {
                    window: (0..n).collect(),
                    rank: n / 2,
                    label: "med".to_string(),
                }],
                sort_all: false,
                total_states,
            };
        }
        if name == "3D_3x3x3" {
            let runs: Vec<Vec<usize>> = (0..9).map(|p| vec![3 * p, 3 * p + 1, 3 * p + 2]).collect();
            return Self {
                name: name.to_string(),
                family: "3d".to_string(),
                n: 27,
                runs,
                outputs: vec![OutputSpec {
                    window: (0..27).collect(),
                    rank: 13,
                    label: "med".to_string(),
                }],
                sort_all: false,
                total_states: 4u128.pow(9),
            };
        }
        if name == "Joint2_3x3x3" {
            let runs: Vec<Vec<usize>> =
                (0..12).map(|p| vec![3 * p, 3 * p + 1, 3 * p + 2]).collect();
            return Self {
                name: name.to_string(),
                family: "joint3d".to_string(),
                n: 36,
                runs,
                outputs: vec![
                    OutputSpec {
                        window: (0..27).collect(),
                        rank: 13,
                        label: "med0".to_string(),
                    },
                    OutputSpec {
                        window: (9..36).collect(),
                        rank: 13,
                        label: "med1".to_string(),
                    },
                ],
                sort_all: false,
                total_states: 4u128.pow(12),
            };
        }
        if let Some(rest) = name.strip_prefix("Joint") {
            let (p_s, grid) = rest.split_once('_').expect("Joint format: JointP_KxK");
            let pixels: usize = p_s.parse().expect("invalid P");
            let (k_s, _) = grid.split_once('x').expect("Joint format: JointP_KxK");
            let k: usize = k_s.parse().expect("invalid K");
            let cols = k + pixels - 1;
            let n = cols * k;
            let runs: Vec<Vec<usize>> = (0..cols)
                .map(|c| (0..k).map(|r| c * k + r).collect())
                .collect();
            let outputs: Vec<OutputSpec> = (0..pixels)
                .map(|p| OutputSpec {
                    window: (p..(p + k))
                        .flat_map(|c| (0..k).map(move |r| c * k + r))
                        .collect(),
                    rank: (k * k) / 2,
                    label: format!("med{p}"),
                })
                .collect();
            return Self {
                name: name.to_string(),
                family: "joint2d".to_string(),
                n,
                runs,
                outputs,
                sort_all: false,
                total_states: (k as u128 + 1).pow(cols as u32),
            };
        }
        if let Some(rest) = name.strip_prefix("1D_Joint2_W") {
            let w: usize = rest.parse().expect("invalid W");
            let mut w0: Vec<usize> = (0..(w - 1)).collect();
            w0.push(w - 1);
            let mut w1: Vec<usize> = (0..(w - 1)).collect();
            w1.push(w);
            return Self {
                name: name.to_string(),
                family: "1d".to_string(),
                n: w + 1,
                runs: vec![(0..(w - 1)).collect(), vec![w - 1], vec![w]],
                outputs: vec![
                    OutputSpec {
                        window: w0,
                        rank: w / 2,
                        label: "med0".to_string(),
                    },
                    OutputSpec {
                        window: w1,
                        rank: w / 2,
                        label: "med1".to_string(),
                    },
                ],
                sort_all: false,
                total_states: (w as u128) * 4,
            };
        }
        if let Some(rest) = name.strip_prefix("1D_W") {
            let (w_s, suf) = rest.split_once('_').unwrap_or((rest, ""));
            let w: usize = w_s.parse().expect("invalid W");
            return match suf {
                "sort" => Self {
                    name: name.to_string(),
                    family: "1d_sort".to_string(),
                    n: w,
                    runs: vec![(0..(w - 1)).collect(), vec![w - 1]],
                    outputs: Vec::new(),
                    sort_all: true,
                    total_states: (w as u128) * 2,
                },
                "2new" => Self {
                    name: name.to_string(),
                    family: "1d".to_string(),
                    n: w,
                    runs: vec![(0..(w - 2)).collect(), vec![w - 2], vec![w - 1]],
                    outputs: vec![OutputSpec {
                        window: (0..w).collect(),
                        rank: w / 2,
                        label: "med".to_string(),
                    }],
                    sort_all: false,
                    total_states: ((w - 1) as u128) * 4,
                },
                "" => Self {
                    name: name.to_string(),
                    family: "1d".to_string(),
                    n: w,
                    runs: vec![(0..(w - 1)).collect(), vec![w - 1]],
                    outputs: vec![OutputSpec {
                        window: (0..w).collect(),
                        rank: w / 2,
                        label: "med".to_string(),
                    }],
                    sort_all: false,
                    total_states: (w as u128) * 2,
                },
                other => panic!("unknown 1D suffix: {other}"),
            };
        }
        if let Some(rest) = name.strip_prefix("MergeMed_") {
            let (a_s, b_s) = rest.split_once('_').expect("MergeMed format: MergeMed_A_B");
            let a: usize = a_s.parse().expect("invalid A");
            let b: usize = b_s.parse().expect("invalid B");
            let n = a + b;
            return Self {
                name: name.to_string(),
                family: "merge_med".to_string(),
                n,
                runs: vec![(0..a).collect(), (a..n).collect()],
                outputs: vec![OutputSpec {
                    window: (0..n).collect(),
                    rank: n / 2,
                    label: "med".to_string(),
                }],
                sort_all: false,
                total_states: (a as u128 + 1) * (b as u128 + 1),
            };
        }
        if let Some(rest) = name.strip_prefix("Core_") {
            let (mk, mid_s) = rest.split_once("_Mid").expect("Core format: Core_MxK_MidR");
            let (m_s, k_s) = mk.split_once('x').expect("Core format: Core_MxK_MidR");
            let m: usize = m_s.parse().expect("invalid M");
            let k: usize = k_s.parse().expect("invalid K");
            let r: usize = mid_s.parse().expect("invalid R");
            let n = m * k;
            let lo = (n - r) / 2;
            let runs: Vec<Vec<usize>> = (0..m)
                .map(|c| (0..k).map(|row| c * k + row).collect())
                .collect();
            let outputs: Vec<OutputSpec> = (0..r)
                .map(|i| OutputSpec {
                    window: (0..n).collect(),
                    rank: lo + i,
                    label: format!("r{}", lo + i),
                })
                .collect();
            return Self {
                name: name.to_string(),
                family: "joint_core".to_string(),
                n,
                runs,
                outputs,
                sort_all: false,
                total_states: (k as u128 + 1).pow(m as u32),
            };
        }
        panic!("unknown window task: {name}");
    }

    #[inline(always)]
    pub fn expected_out_bit(&self, s: State128, out_idx: usize) -> bool {
        let os = &self.outputs[out_idx];
        let ones: usize = os.window.iter().filter(|&&w| s.get(w)).count();
        ones >= (os.window.len() - os.rank)
    }

    pub fn same_run(&self, a: usize, b: usize) -> bool {
        self.runs.iter().any(|r| r.contains(&a) && r.contains(&b))
    }

    /// Enumerate all valid 0-1 precondition states (requires `total_states <= limit`).
    pub fn enum_all_states(&self, limit: usize) -> Vec<State128> {
        assert!(
            self.n <= 128 && self.total_states <= limit as u128,
            "state space {} exceeds exhaustive limit {limit}",
            self.total_states
        );
        fn dfs(runs: &[Vec<usize>], idx: usize, mut cur: State128, out: &mut Vec<State128>) {
            if idx == runs.len() {
                out.push(cur);
                return;
            }
            let run = &runs[idx];
            let len = run.len();
            dfs(runs, idx + 1, cur, out);
            for ones in 1..=len {
                cur.set(run[len - ones]);
                dfs(runs, idx + 1, cur, out);
            }
        }
        let mut res = Vec::with_capacity(self.total_states as usize);
        dfs(&self.runs, 0, State128::default(), &mut res);
        res
    }

    /// Enumerate critical boundary states (weight `m` or `m+1` for at least one output window).
    pub fn enum_critical_states(&self, limit: usize) -> Vec<State128> {
        let all = self.enum_all_states(limit);
        if self.sort_all {
            return all;
        }
        all.into_iter()
            .filter(|&s| {
                self.outputs.iter().any(|os| {
                    let ones = os.window.iter().filter(|&&w| s.get(w)).count();
                    let thresh = os.window.len() - os.rank;
                    ones == thresh || ones + 1 == thresh
                })
            })
            .collect()
    }
}

/// Active operation type after backward Half-CE dead-output pruning.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpKind {
    MinOnly,
    MaxOnly,
    Full,
}

impl OpKind {
    #[inline(always)]
    pub const fn as_str(self) -> &'static str {
        match self {
            OpKind::MinOnly => "min",
            OpKind::MaxOnly => "max",
            OpKind::Full => "F",
        }
    }
}

/// Result of backward Half-CE dead-output pruning on a comparator network.
#[derive(Clone, Debug)]
pub struct PrunedWindow {
    pub nw: Vec<CE>,
    pub kinds: Vec<OpKind>,
    pub depth: usize,
    pub full_ces: usize,
    pub half_ces: usize,
    pub half_min: usize,
    pub half_max: usize,
    pub ops_2f_plus_h: usize,
}

/// Backward liveness pruning from `output_wires` (or all wires when `sort_all` is true).
/// Drops completely dead comparators and marks single-live-output comparators as `MinOnly`/`MaxOnly`.
pub fn analyze_and_prune(
    n: usize,
    nw: &[CE],
    output_wires: &[usize],
    sort_all: bool,
) -> PrunedWindow {
    let mut live = vec![sort_all; n];
    if !sort_all {
        for &w in output_wires {
            live[w] = true;
        }
    }
    let mut raw_kinds: Vec<Option<OpKind>> = vec![None; nw.len()];
    for (idx, &ce) in nw.iter().enumerate().rev() {
        let (a, b) = (ce.i as usize, ce.j as usize);
        match (live[a], live[b]) {
            (false, false) => {}
            (true, false) => {
                raw_kinds[idx] = Some(OpKind::MinOnly);
                live[a] = true;
                live[b] = true;
            }
            (false, true) => {
                raw_kinds[idx] = Some(OpKind::MaxOnly);
                live[a] = true;
                live[b] = true;
            }
            (true, true) => {
                raw_kinds[idx] = Some(OpKind::Full);
                live[a] = true;
                live[b] = true;
            }
        }
    }

    let mut pruned = Vec::new();
    let mut kinds = Vec::new();
    let (mut full_ces, mut half_min, mut half_max) = (0, 0, 0);
    for (idx, opt_k) in raw_kinds.into_iter().enumerate() {
        if let Some(k) = opt_k {
            pruned.push(nw[idx]);
            kinds.push(k);
            match k {
                OpKind::Full => full_ces += 1,
                OpKind::MinOnly => half_min += 1,
                OpKind::MaxOnly => half_max += 1,
            }
        }
    }
    let half_ces = half_min + half_max;
    let depth = compute_depth(&pruned);
    PrunedWindow {
        nw: pruned,
        kinds,
        depth,
        full_ces,
        half_ces,
        half_min,
        half_max,
        ops_2f_plus_h: 2 * full_ces + half_ces,
    }
}

/// Closed-form optimal read-once Half-CE tree for `MergeMed(S+1, S)`:
/// `med(c[0..=S], a[0..S]) = min_{0<=i<=S} max(c[i], a[S-1-i])`.
/// Achieves exact information-theoretic minimum `F = 0, L* = H* = ops* = 2S, D* = ceil(log2(2S+1))`.
#[cfg(test)]
pub fn build_read_once_merge_med(s: usize) -> (Vec<CE>, usize) {
    assert!(s >= 1);
    let mut nw = Vec::with_capacity(2 * s);
    // Stage 0: parallel pairwise max(c[i], a[s-1-i]) for i in 0..s; output lands on wire a[s-1-i] = s+1+(s-1-i).
    let mut leaves: Vec<usize> = Vec::with_capacity(s + 1);
    leaves.push(s); // c[s] (no pairing needed since a[-1] = -inf)
    for i in 0..s {
        let ci = i;
        let ai = (s + 1) + (s - 1 - i);
        nw.push(CE::new(ci, ai)); // max lands on ai (since ci < ai)
        leaves.push(ai);
    }
    // Balanced binary min-reduction tree over `leaves` (min lands on min(u, v)):
    let mut cur = leaves;
    while cur.len() > 1 {
        let mut nxt = Vec::with_capacity(cur.len().div_ceil(2));
        let mut idx = 0;
        while idx + 1 < cur.len() {
            let u = cur[idx];
            let v = cur[idx + 1];
            let ce = CE::new(u, v);
            nw.push(ce);
            nxt.push(ce.i as usize); // min lands on smaller wire index
            idx += 2;
        }
        if idx < cur.len() {
            nxt.push(cur[idx]);
        }
        cur = nxt;
    }
    (nw, cur[0])
}

/// Exhaustive 64-way SWAR verification across ALL `states` (supports arbitrary `N <= 128`!).
/// Independently verifies BOTH full-CE execution AND Half-CE pruned execution (writing only live outputs).
pub fn verify_exhaustive_swar(
    task: &WindowTask,
    nw: &[CE],
    output_wires: &[usize],
    states: &[State128],
) -> Option<State128> {
    let pruned = analyze_and_prune(task.n, nw, output_wires, task.sort_all);
    let n = task.n;
    let nout = if task.sort_all { n } else { task.outputs.len() };
    let mut w_full = vec![0u64; n];
    let mut w_half = vec![0u64; n];
    let mut exp = vec![0u64; nout];

    let mut base = 0usize;
    while base < states.len() {
        let chunk = (states.len() - base).min(64);
        w_full.fill(0);
        exp.fill(0);
        let valid_mask = if chunk == 64 {
            u64::MAX
        } else {
            (1u64 << chunk) - 1
        };

        for (b, &st) in states[base..(base + chunk)].iter().enumerate() {
            let bit = 1u64 << b;
            for (wi, slot) in w_full.iter_mut().enumerate().take(n) {
                if st.get(wi) {
                    *slot |= bit;
                }
            }
            if task.sort_all {
                let zeros = n - st.popcount();
                for slot in exp.iter_mut().take(n).skip(zeros) {
                    *slot |= bit;
                }
            } else {
                for (p, slot) in exp.iter_mut().enumerate().take(nout) {
                    if task.expected_out_bit(st, p) {
                        *slot |= bit;
                    }
                }
            }
        }
        w_half.copy_from_slice(&w_full);

        // Execute full CEs
        for &ce in nw {
            let (i, j) = (ce.i as usize, ce.j as usize);
            let (a, b) = (w_full[i], w_full[j]);
            w_full[i] = a & b;
            w_full[j] = a | b;
        }
        // Execute Half-CE pruned network (only writes live outputs!)
        for (&ce, &kind) in pruned.nw.iter().zip(pruned.kinds.iter()) {
            let (i, j) = (ce.i as usize, ce.j as usize);
            let (a, b) = (w_half[i], w_half[j]);
            match kind {
                OpKind::MinOnly => w_half[i] = a & b,
                OpKind::MaxOnly => w_half[j] = a | b,
                OpKind::Full => {
                    w_half[i] = a & b;
                    w_half[j] = a | b;
                }
            }
        }

        let mut bad_mask = 0u64;
        if task.sort_all {
            for p in 0..n {
                bad_mask |= ((w_full[p] ^ exp[p]) | (w_half[p] ^ exp[p])) & valid_mask;
            }
        } else {
            for p in 0..nout {
                let ow = output_wires[p];
                bad_mask |= ((w_full[ow] ^ exp[p]) | (w_half[ow] ^ exp[p])) & valid_mask;
            }
        }
        if bad_mask != 0 {
            let lane = bad_mask.trailing_zeros() as usize;
            return Some(states[base + lane]);
        }
        base += chunk;
    }
    None
}

/// Column-Unary DP cardinality bound `sum(win_runs) <= bound` (or zeros `<= bound` if `count_zeros`).
fn encode_runs_at_most(
    sat: &mut Sat,
    win_runs: &[Vec<usize>],
    in_v: &[i32],
    bound: usize,
    count_zeros: bool,
) {
    let total_len: usize = win_runs.iter().map(Vec::len).sum();
    if bound >= total_len {
        return;
    }
    let cap = bound + 1;
    let m = win_runs.len();
    let mut suf = vec![0usize; m];
    for r in (0..m.saturating_sub(1)).rev() {
        suf[r] = suf[r + 1] + win_runs[r + 1].len();
    }
    let run_ge = |r: usize, c: usize| -> i32 {
        let k = win_runs[r].len();
        if count_zeros {
            -in_v[win_runs[r][c - 1]]
        } else {
            in_v[win_runs[r][k - c]]
        }
    };

    let mut prev = vec![0i32; cap + 1];
    let mut pref_max = 0usize;
    for r in 0..m {
        let k = win_runs[r].len();
        let new_pref = (pref_max + k).min(cap);
        let s_lo = cap.saturating_sub(suf[r]).max(1);
        if r == 0 {
            for (c, slot) in prev.iter_mut().enumerate().take(k.min(cap) + 1).skip(1) {
                *slot = run_ge(0, c);
            }
            pref_max = new_pref;
            continue;
        }
        let mut cur = vec![0i32; cap + 1];
        for slot in cur.iter_mut().take(new_pref + 1).skip(s_lo) {
            *slot = sat.new_var();
        }
        for s in s_lo..=pref_max.min(new_pref) {
            if prev[s] != 0 {
                sat.add_clause(&[-prev[s], cur[s]]);
            }
        }
        for (c, &cv) in cur.iter().enumerate().take(k.min(new_pref) + 1).skip(s_lo) {
            sat.add_clause(&[-run_ge(r, c), cv]);
        }
        for (s1, &pv) in prev.iter().enumerate().take(pref_max + 1).skip(1) {
            if pv == 0 {
                continue;
            }
            for c in 1..=k {
                let s = (s1 + c).min(cap);
                if s >= s_lo && cur[s] != 0 {
                    sat.add_clause(&[-pv, -run_ge(r, c), cur[s]]);
                }
                if s1 + c >= cap {
                    break;
                }
            }
        }
        prev = cur;
        pref_max = new_pref;
    }
    assert!(prev[cap] != 0);
    sat.add_clause(&[-prev[cap]]);
}

/// Exact CaDiCaL Tseitin UNSAT verifier over ALL precondition states (supports `N <= 128`).
/// Uses live-only Half-CE Tseitin encoding and Column-Unary DP cardinality bounds.
/// Returns `Some(Ok(()))` on 100% UNSAT proof, `Some(Err(cex))` on counterexample, or `None` on timeout.
pub fn verify_cadical_window(
    task: &WindowTask,
    nw: &[CE],
    output_wires: &[usize],
    timeout_ms: u64,
) -> Option<Result<(), State128>> {
    let encode_base = |sat: &mut Sat, single_oi: Option<usize>| -> (Vec<i32>, Vec<i32>) {
        let in_v: Vec<i32> = (0..task.n).map(|_| sat.new_var()).collect();
        for run in &task.runs {
            for k in 0..run.len().saturating_sub(1) {
                sat.add_clause(&[-in_v[run[k]], in_v[run[k + 1]]]);
            }
        }
        let ow_slice: Vec<usize> = match single_oi {
            Some(oi) => vec![output_wires[oi]],
            None => output_wires.to_vec(),
        };
        let pruned = analyze_and_prune(task.n, nw, &ow_slice, task.sort_all);
        let mut cur = in_v.clone();
        for (&ce, &kind) in pruned.nw.iter().zip(pruned.kinds.iter()) {
            let (i, j) = (ce.i as usize, ce.j as usize);
            let (a, b) = (cur[i], cur[j]);
            if matches!(kind, OpKind::MinOnly | OpKind::Full) {
                let lo = sat.new_var();
                sat.add_clause(&[-lo, a]);
                sat.add_clause(&[-lo, b]);
                sat.add_clause(&[-a, -b, lo]);
                cur[i] = lo;
            }
            if matches!(kind, OpKind::MaxOnly | OpKind::Full) {
                let hi = sat.new_var();
                sat.add_clause(&[-a, hi]);
                sat.add_clause(&[-b, hi]);
                sat.add_clause(&[-hi, a, b]);
                cur[j] = hi;
            }
        }
        (in_v, cur)
    };

    if task.sort_all {
        let mut sat = Sat::new(timeout_ms);
        let (in_v, cur) = encode_base(&mut sat, None);
        let mut bad = Vec::with_capacity(task.n.saturating_sub(1));
        for k in 0..task.n.saturating_sub(1) {
            let bv = sat.new_var();
            sat.add_clause(&[-bv, cur[k]]);
            sat.add_clause(&[-bv, -cur[k + 1]]);
            bad.push(bv);
        }
        sat.add_clause(&bad);
        return match sat.solve() {
            20 => Some(Ok(())),
            10 => {
                let mut cex = State128::default();
                for (w, &v) in in_v.iter().enumerate() {
                    if sat.val_true(v) {
                        cex.set(w);
                    }
                }
                Some(Err(cex))
            }
            _ => None,
        };
    }

    for (oi, os) in task.outputs.iter().enumerate() {
        let sz = os.window.len();
        let thresh = sz - os.rank;
        let mut in_win = vec![false; task.n];
        for &w in &os.window {
            in_win[w] = true;
        }
        let win_runs: Vec<Vec<usize>> = task
            .runs
            .iter()
            .map(|run| {
                run.iter()
                    .copied()
                    .filter(|&w| in_win[w])
                    .collect::<Vec<_>>()
            })
            .filter(|sub| !sub.is_empty())
            .collect();

        for slice in 0..2 {
            let mut sat = Sat::new(timeout_ms);
            let (in_v, cur) = encode_base(&mut sat, Some(oi));
            if slice == 0 {
                encode_runs_at_most(&mut sat, &win_runs, &in_v, thresh - 1, false);
                sat.add_clause(&[cur[output_wires[oi]]]);
            } else {
                encode_runs_at_most(&mut sat, &win_runs, &in_v, sz - thresh, true);
                sat.add_clause(&[-cur[output_wires[oi]]]);
            }
            match sat.solve() {
                20 => {}
                10 => {
                    let mut cex = State128::default();
                    for (w, &v) in in_v.iter().enumerate() {
                        if sat.val_true(v) {
                            cex.set(w);
                        }
                    }
                    return Some(Err(cex));
                }
                _ => return None,
            }
        }
    }
    Some(Ok(()))
}

/// Configuration for exact layered SAT synthesis via `window-forge`.
#[derive(Clone, Debug)]
pub struct WindowForgeConfig {
    pub task: WindowTask,
    pub depth: usize,
    pub max_ce: Option<usize>,
    pub max_ops: Option<usize>,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Outcome of exact CaDiCaL CEGIS synthesis.
#[derive(Clone, Debug)]
pub enum SatSynthOutcome {
    Found {
        nw: Vec<CE>,
        output_wires: Vec<usize>,
        pruned: PrunedWindow,
    },
    ProvenUnsat,
    Timeout,
}

/// Exact layered CaDiCaL CEGIS synthesizer with optional `max_ce` and exact `2F + H` (`max_ops`) bounds.
/// Standard-form `i < j` gates with existential output wire selection is 100% lossless over all directed networks.
pub fn synthesize_sat_layered(cfg: &WindowForgeConfig) -> SatSynthOutcome {
    let task = &cfg.task;
    let n = task.n;
    let d = cfg.depth;
    let nout = if task.sort_all { 0 } else { task.outputs.len() };
    let t0 = Instant::now();

    let verify_states = task.enum_critical_states(2_500_000);
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut pairs = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            pairs.push(CE::new(i, j));
        }
    }
    let mut inc = vec![Vec::new(); n];
    for (pi, &ce) in pairs.iter().enumerate() {
        inc[ce.i as usize].push((pi, 0u8));
        inc[ce.j as usize].push((pi, 1u8));
    }

    let mut g_var = vec![vec![FLit::False; pairs.len()]; d];
    let mut idle_var = vec![vec![0i32; n]; d];
    let mut all_g = Vec::new();
    for l in 0..d {
        for (pi, &ce) in pairs.iter().enumerate() {
            if l == 0 && task.same_run(ce.i as usize, ce.j as usize) {
                continue;
            }
            let v = sat.new_var();
            g_var[l][pi] = FLit::Lit(v);
            all_g.push(v);
        }
        for w in 0..n {
            let iv = sat.new_var();
            idle_var[l][w] = iv;
            let mut e1 = Vec::with_capacity(1 + inc[w].len());
            e1.push(iv);
            for &(pi, _) in &inc[w] {
                if let FLit::Lit(v) = g_var[l][pi] {
                    e1.push(v);
                }
            }
            sat.encode_exactly_one(&e1);
        }
    }

    let mut out_sel = vec![vec![0i32; n]; nout];
    if !task.sort_all {
        for row in &mut out_sel {
            for slot in row.iter_mut() {
                *slot = sat.new_var();
            }
            sat.encode_exactly_one(row);
        }
        for w in 0..n {
            for p in 0..nout {
                for q in (p + 1)..nout {
                    sat.add_clause(&[-out_sel[p][w], -out_sel[q][w]]);
                }
            }
        }
    }

    if let Some(max_ce) = cfg.max_ce {
        let col = sat.build_sinz_counter(&all_g, max_ce + 1);
        if col.len() > max_ce {
            sat.add_clause(&[-col[max_ce]]);
        }
    }

    if let Some(max_ops) = cfg.max_ops {
        let mut live = vec![vec![0i32; n]; d + 1];
        for row in &mut live {
            for slot in row.iter_mut() {
                *slot = sat.new_var();
            }
        }
        for w in 0..n {
            if task.sort_all {
                sat.add_clause(&[live[d][w]]);
            } else {
                let mut rev = vec![-live[d][w]];
                for row in &out_sel {
                    sat.add_clause(&[-row[w], live[d][w]]);
                    rev.push(row[w]);
                }
                sat.add_clause(&rev);
            }
        }
        let mut all_ops = Vec::with_capacity(d * n);
        for l in 0..d {
            for w in 0..n {
                sat.add_clause(&[-idle_var[l][w], -live[l + 1][w], live[l][w]]);
                let op = sat.new_var();
                sat.add_clause(&[idle_var[l][w], -live[l + 1][w], op]);
                all_ops.push(op);
            }
            for (pi, &ce) in pairs.iter().enumerate() {
                if let FLit::Lit(gv) = g_var[l][pi] {
                    let (a, b) = (ce.i as usize, ce.j as usize);
                    sat.add_clause(&[-gv, -live[l + 1][a], live[l][a]]);
                    sat.add_clause(&[-gv, -live[l + 1][a], live[l][b]]);
                    sat.add_clause(&[-gv, -live[l + 1][b], live[l][a]]);
                    sat.add_clause(&[-gv, -live[l + 1][b], live[l][b]]);
                }
            }
        }
        let col = sat.build_sinz_counter(&all_ops, max_ops + 1);
        if col.len() > max_ops {
            sat.add_clause(&[-col[max_ops]]);
        }
    }

    let add_example = |sat: &mut Sat, st: State128| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if st.get(w) { FLit::True } else { FLit::False })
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
                    let ce = pairs[pi];
                    let (a, b) = (ce.i as usize, ce.j as usize);
                    if role == 0 {
                        sat.encode_imp_and(gv, nxt[w], cur[a], cur[b]);
                    } else {
                        sat.encode_imp_or(gv, nxt[w], cur[a], cur[b]);
                    }
                }
            }
            cur = nxt;
        }
        if task.sort_all {
            let zeros = n - st.popcount();
            for (w, &cw) in cur.iter().enumerate() {
                sat.add_fclause(&[if w < zeros { cw.neg() } else { cw }]);
            }
        } else {
            for (p, row) in out_sel.iter().enumerate() {
                let want = task.expected_out_bit(st, p);
                for (w, &sw) in row.iter().enumerate() {
                    sat.add_fclause(&[FLit::Lit(-sw), if want { cur[w] } else { cur[w].neg() }]);
                }
            }
        }
    };

    let step = (verify_states.len() / 24).max(1);
    let mut i = 0;
    while i < verify_states.len() {
        add_example(&mut sat, verify_states[i]);
        i += step;
    }

    loop {
        let rem = cfg
            .timeout_sec
            .saturating_sub(t0.elapsed().as_secs())
            .max(1);
        sat.set_timeout_ms(rem * 1000);
        match sat.solve() {
            20 => return SatSynthOutcome::ProvenUnsat,
            10 => {
                let mut cand = Vec::new();
                for row in &g_var {
                    for (pi, &gv) in row.iter().enumerate() {
                        if let FLit::Lit(v) = gv {
                            if sat.val_true(v) {
                                cand.push(pairs[pi]);
                            }
                        }
                    }
                }
                let mut ow = Vec::with_capacity(nout);
                for row in &out_sel {
                    let chosen = (0..n).find(|&w| sat.val_true(row[w])).unwrap_or(0);
                    ow.push(chosen);
                }
                if let Some(cex) = verify_exhaustive_swar(task, &cand, &ow, &verify_states) {
                    add_example(&mut sat, cex);
                } else {
                    let pruned = analyze_and_prune(n, &cand, &ow, task.sort_all);
                    return SatSynthOutcome::Found {
                        nw: pruned.nw.clone(),
                        output_wires: ow,
                        pruned,
                    };
                }
            }
            _ => return SatSynthOutcome::Timeout,
        }
    }
}

/// Save a verified sliding-window network in `experimental/records/window/*.json` format.
pub fn save_window_json(
    path: &Path,
    task: &WindowTask,
    nw: &[CE],
    output_wires: &[usize],
    proof_method: &str,
) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let st0 = analyze_and_prune(task.n, nw, output_wires, task.sort_all);
    let mut layers = split_layers(&st0.nw);
    for ly in &mut layers {
        ly.sort_unstable_by_key(|c| (c.i, c.j));
    }
    let flat: Vec<CE> = layers.iter().flat_map(|ly| ly.iter().copied()).collect();
    let st = analyze_and_prune(task.n, &flat, output_wires, task.sort_all);
    let layers2 = split_layers(&st.nw);

    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"task\": \"{}\",\n", task.name));
    s.push_str(&format!("  \"family\": \"{}\",\n", task.family));
    s.push_str(&format!("  \"N\": {},\n", task.n));
    s.push_str(&format!("  \"L\": {},\n", st.nw.len()));
    s.push_str(&format!("  \"D\": {},\n", st.depth));
    s.push_str(&format!("  \"full_ces\": {},\n", st.full_ces));
    s.push_str(&format!("  \"half_ces\": {},\n", st.half_ces));
    s.push_str(&format!("  \"half_min\": {},\n", st.half_min));
    s.push_str(&format!("  \"half_max\": {},\n", st.half_max));
    s.push_str(&format!("  \"ops_2F_plus_H\": {},\n", st.ops_2f_plus_h));
    s.push_str(&format!("  \"verified_states\": {},\n", task.total_states));
    s.push_str(&format!("  \"proof_method\": \"{proof_method}\",\n"));
    let ow_s: Vec<String> = output_wires.iter().map(ToString::to_string).collect();
    s.push_str(&format!("  \"output_wires\": [{}],\n", ow_s.join(", ")));
    let runs_s: Vec<String> = task
        .runs
        .iter()
        .map(|r| {
            let items: Vec<String> = r.iter().map(ToString::to_string).collect();
            format!("[{}]", items.join(","))
        })
        .collect();
    s.push_str(&format!("  \"sorted_runs\": [{}],\n", runs_s.join(", ")));
    s.push_str("  \"nw\": [\n");
    for (li, ly) in layers2.iter().enumerate() {
        let row: Vec<String> = ly.iter().map(|c| format!("[{},{}]", c.i, c.j)).collect();
        let comma = if li + 1 < layers2.len() { "," } else { "" };
        s.push_str(&format!("    {}{comma}\n", row.join(", ")));
    }
    s.push_str("  ],\n");
    let kinds_s: Vec<String> = st
        .kinds
        .iter()
        .map(|k| format!("\"{}\"", k.as_str()))
        .collect();
    s.push_str(&format!("  \"op_kinds\": [{}]\n", kinds_s.join(",")));
    s.push_str("}\n");
    fs::write(path, s).expect("failed to write window JSON");
}

/// Load `(nw, output_wires)` from a flat `experimental/records/window/*.json` file.
#[cfg(test)]
pub fn load_window_json(path: &Path) -> (Vec<CE>, Vec<usize>) {
    let s = fs::read_to_string(path).expect("failed to read window JSON");
    let mut ow = Vec::new();
    if let Some(pos) = s.find("\"output_wires\"") {
        if let Some(rel_b) = s[pos..].find('[') {
            let b = pos + rel_b;
            let e = b + s[b..].find(']').expect("unterminated output_wires");
            for tok in s[(b + 1)..e].split(',') {
                let t = tok.trim();
                if !t.is_empty() {
                    ow.push(t.parse::<usize>().expect("invalid output wire"));
                }
            }
        }
    }
    let nw_pos = s.find("\"nw\"").expect("missing nw field");
    let arr = nw_pos + s[nw_pos..].find('[').unwrap();
    let (mut nw, mut depth, mut nums, mut cur) = (Vec::new(), 0usize, Vec::new(), String::new());
    for ch in s[arr..].chars() {
        match ch {
            '[' => depth += 1,
            ']' => {
                if !cur.is_empty() {
                    nums.push(cur.parse::<usize>().unwrap());
                    cur.clear();
                }
                if depth == 2 && nums.len() == 2 {
                    nw.push(CE::new(nums[0], nums[1]));
                    nums.clear();
                }
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            '0'..='9' => cur.push(ch),
            _ if !cur.is_empty() => {
                nums.push(cur.parse::<usize>().unwrap());
                cur.clear();
            }
            _ => {}
        }
    }
    (nw, ow)
}

/// Top-level CLI runner for `window-forge`.
pub fn run_window_forge(cfg: WindowForgeConfig) {
    let t0 = Instant::now();
    match synthesize_sat_layered(&cfg) {
        SatSynthOutcome::Found {
            nw,
            output_wires,
            pruned,
        } => {
            if cfg.task.total_states <= 2_500_000 {
                let all = cfg.task.enum_all_states(2_500_000);
                assert!(
                    verify_exhaustive_swar(&cfg.task, &nw, &output_wires, &all).is_none(),
                    "exhaustive verification failed"
                );
            }
            assert_eq!(
                verify_cadical_window(&cfg.task, &nw, &output_wires, 30_000),
                Some(Ok(())),
                "CaDiCaL verification failed"
            );
            println!(
                "[window-forge {}] VERIFIED! L={} D={} F={} H={} ops(2F+H)={} out={:?} ({:.2}s)",
                cfg.task.name,
                pruned.nw.len(),
                pruned.depth,
                pruned.full_ces,
                pruned.half_ces,
                pruned.ops_2f_plus_h,
                output_wires,
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref p) = cfg.out_path {
                let pm = if cfg.task.total_states <= 2_500_000 {
                    "exhaustive_swar+cadical_unsat"
                } else {
                    "cadical_tseitin_unsat"
                };
                save_window_json(Path::new(p), &cfg.task, &nw, &output_wires, pm);
            }
        }
        SatSynthOutcome::ProvenUnsat => {
            println!(
                "[window-forge {} D={}] PROVEN UNSAT ({:.2}s)",
                cfg.task.name,
                cfg.depth,
                t0.elapsed().as_secs_f64()
            );
        }
        SatSynthOutcome::Timeout => {
            println!(
                "[window-forge {} D={}] TIMEOUT ({:.2}s)",
                cfg.task.name,
                cfg.depth,
                t0.elapsed().as_secs_f64()
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_read_once_merge_med_optimal_and_wire_conservation() {
        for s in [1usize, 3, 5, 7, 9] {
            let task = WindowTask::parse(&format!("MergeMed_{}_{}", s + 1, s));
            let (nw, ow) = build_read_once_merge_med(s);
            let pr = analyze_and_prune(task.n, &nw, &[ow], false);
            // Exact Read-Once Optimality Theorem: F = 0, L = H = ops = 2S, D = ceil(log2(2S+1))
            assert_eq!(pr.full_ces, 0, "MergeMed({},{}) must have F=0", s + 1, s);
            assert_eq!(pr.half_ces, 2 * s);
            assert_eq!(pr.nw.len(), 2 * s);
            assert_eq!(pr.ops_2f_plus_h, 2 * s);
            let exp_d = (2 * s + 1).next_power_of_two().trailing_zeros() as usize;
            assert_eq!(pr.depth, exp_d);
            let states = task.enum_all_states(10_000);
            assert!(verify_exhaustive_swar(&task, &nw, &[ow], &states).is_none());
            assert_eq!(
                verify_cadical_window(&task, &nw, &[ow], 10_000),
                Some(Ok(()))
            );
        }
    }

    #[test]
    fn test_exact_2d_3x3_depth_and_ops_optimality() {
        let task = WindowTask::parse("2D_3x3");
        // D = 4 is UNSAT
        let r4 = synthesize_sat_layered(&WindowForgeConfig {
            task: task.clone(),
            depth: 4,
            max_ce: None,
            max_ops: None,
            timeout_sec: 15,
            out_path: None,
        });
        assert!(matches!(r4, SatSynthOutcome::ProvenUnsat));

        // D = 5 SAT synthesis + exact Wire-Conservation check on optimal L=10 record
        let r5 = synthesize_sat_layered(&WindowForgeConfig {
            task: task.clone(),
            depth: 5,
            max_ce: None,
            max_ops: None,
            timeout_sec: 15,
            out_path: None,
        });
        match r5 {
            SatSynthOutcome::Found {
                nw,
                output_wires,
                pruned,
            } => {
                assert_eq!(pruned.depth, 5);
                assert_eq!(pruned.half_ces, 8);
                assert_eq!(pruned.ops_2f_plus_h, 2 * pruned.nw.len() - 8);
                let all = task.enum_all_states(100);
                assert!(verify_exhaustive_swar(&task, &nw, &output_wires, &all).is_none());
            }
            other => panic!("expected Found for 2D_3x3 D=5, got {other:?}"),
        }
        let (nw10, ow10) = load_window_json(Path::new("experimental/records/window/2D_3x3_L10_D5.json"));
        let pr10 = analyze_and_prune(9, &nw10, &ow10, false);
        assert_eq!(
            (
                pr10.nw.len(),
                pr10.depth,
                pr10.full_ces,
                pr10.half_ces,
                pr10.ops_2f_plus_h
            ),
            (10, 5, 2, 8, 12)
        );
        assert_eq!(
            verify_cadical_window(&task, &nw10, &ow10, 10_000),
            Some(Ok(()))
        );
    }

    #[test]
    fn test_1d_exact_median_and_value_multiplicity_impossibility() {
        // 1D_W7: L*=2, D*=2, F=0, H=2, ops*=2
        let t1 = WindowTask::parse("1D_W7");
        let r1 = synthesize_sat_layered(&WindowForgeConfig {
            task: t1.clone(),
            depth: 2,
            max_ce: Some(2),
            max_ops: Some(2),
            timeout_sec: 10,
            out_path: None,
        });
        assert!(matches!(r1, SatSynthOutcome::Found { .. }));

        // 1D_Joint2_W5: Value-Multiplicity Conservation Theorem => UNSAT for fan-out-1 networks!
        let tj = WindowTask::parse("1D_Joint2_W5");
        let rj = synthesize_sat_layered(&WindowForgeConfig {
            task: tj,
            depth: 4,
            max_ce: None,
            max_ops: None,
            timeout_sec: 10,
            out_path: None,
        });
        assert!(matches!(rj, SatSynthOutcome::ProvenUnsat));
    }

    #[test]
    fn test_verify_saved_window_records() {
        for (tname, rel, use_swar) in [
            ("2D_3x3", "experimental/records/window/2D_3x3_L10_D5.json", true),
            ("2D_5x5", "experimental/records/window/2D_5x5_L51_D12.json", true),
            ("3D_3x3x3", "experimental/records/window/3D_3x3x3_L76_D16.json", false),
            ("1D_W5", "experimental/records/window/1D_W5_L2_D2.json", true),
            ("1D_W15_2new", "experimental/records/window/1D_W15_2new_L5_D3.json", true),
            (
                "1D_W15_sort",
                "experimental/records/window/1D_W15_sort_L14_D4.json",
                true,
            ),
        ] {
            let p = Path::new(rel);
            if !p.exists() {
                continue;
            }
            let task = WindowTask::parse(tname);
            let (nw, ow) = load_window_json(p);
            if use_swar {
                let all = task.enum_all_states(10_000);
                assert!(
                    verify_exhaustive_swar(&task, &nw, &ow, &all).is_none(),
                    "SWAR verify failed for {rel}"
                );
            }
            assert_eq!(
                verify_cadical_window(&task, &nw, &ow, 20_000),
                Some(Ok(())),
                "CaDiCaL verify failed for {rel}"
            );
        }
    }
}
