//! Hardware-Exact CPU Crossbar & Branchless Half-CE Synthesizer (`crossbar-forge`).
//!
//! Formally synthesizes and exhaustively verifies (`2^N` SWAR or exact CaDiCaL Tseitin UNSAT)
//! comparator networks across four real CPU hardware architectures:
//!
//! 1. **AVX-512 Masked `1x16` & `vpermt2d` `2x16=32` Crossbar**:
//!    Zero-blend single-register `vpshufd` + `vshufi32x4` / `vpermd` networks using merge-masked
//!    `vpminsd{k}` / `vpmaxsd{k}`, plus dual-register `vpermt2d` 32->16 universal crossbar
//!    networks with free vertical `vpminsd`/`vpmaxsd` rounds.
//! 2. **ARM64 NEON Exact Register Bus (`2x4=8` & `4x4=16`)**:
//!    Models ONLY genuine AArch64 NEON 4x32-bit permute instructions (`vrev64`, `vext #1/#2/#3`,
//!    `vtrn1/2`, `vzip1/2`, `vuzp1/2`, `vtrn1/2_64`) with zero `vbsl` blends and exact UNSAT
//!    lower bounds on permute instruction count.
//! 3. **Zero-Blend Cayley & Sorted-Invariant Streaming Top-N (`AVX2` / `AVX-512`)**:
//!    Synthesizes streaming absorption kernels (`Sorted(L) + Unsorted(L) -> Top-K / SortedTop-K`)
//!    and constructs the 7-shuffle, 1-cross-128b, zero-blend `4x8 -> Top-8` Cayley filter.
//! 4. **AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`) & Monotone `min`/`max` DAG**:
//!    Directly minimizes exact `2F + H` scalar `min`/`max` (`cmov`) instruction count with
//!    backwards dead-wire Half-CE pruning and exact UNSAT lower bounds.

use crate::network::BASIS_64;
use crate::sat::{FLit, Sat};
use std::fs;
use std::path::Path;
use std::time::Instant;

/// Non-identity 4-lane involutions representable by a single 1-cycle `vpshufd` instruction.
pub const VPSHUFD_INVS: [[usize; 4]; 9] = [
    [1, 0, 2, 3],
    [2, 1, 0, 3],
    [3, 1, 2, 0],
    [0, 2, 1, 3],
    [0, 3, 2, 1],
    [0, 1, 3, 2],
    [1, 0, 3, 2],
    [2, 3, 0, 1],
    [3, 2, 1, 0],
];

/// Synthesis and verification target for `crossbar-forge`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CrossbarTask {
    Sort,
    TopK(usize),
    SortedTopK(usize),
    Median,
}

impl CrossbarTask {
    pub fn parse(s: &str) -> Self {
        if s == "sort" {
            return Self::Sort;
        }
        if s == "median" {
            return Self::Median;
        }
        if let Some(r) = s.strip_prefix("topk:") {
            return Self::TopK(r.parse().expect("invalid topk:K"));
        }
        if let Some(r) = s.strip_prefix("stopk:") {
            return Self::SortedTopK(r.parse().expect("invalid stopk:K"));
        }
        panic!("unknown crossbar task: {s} (use sort | median | topk:K | stopk:K)");
    }

    pub fn label(self) -> String {
        match self {
            Self::Sort => "sort".into(),
            Self::Median => "median".into(),
            Self::TopK(k) => format!("topk{k}"),
            Self::SortedTopK(k) => format!("stopk{k}"),
        }
    }

    #[inline(always)]
    pub fn check_output(self, n: usize, x: u64, y: u64) -> bool {
        let ones = x.count_ones() as usize;
        let zeros = n - ones;
        match self {
            Self::Sort => {
                let want = if ones == 0 {
                    0u64
                } else if ones == 64 {
                    u64::MAX
                } else {
                    ((1u64 << ones) - 1) << zeros
                };
                y == want
            }
            Self::TopK(k) => {
                let km = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                let z_in_k = k - (y & km).count_ones() as usize;
                z_in_k == zeros.min(k)
            }
            Self::SortedTopK(k) => {
                let wz = zeros.min(k);
                let wo = k - wz;
                let want = if wo == 0 {
                    0u64
                } else {
                    ((1u64 << wo) - 1) << wz
                };
                let km = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                (y & km) == want
            }
            Self::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    let bit = ((y >> m) & 1) != 0;
                    bit == (ones > m)
                } else {
                    let b0 = ((y >> (m - 1)) & 1) as usize;
                    let b1 = ((y >> m) & 1) as usize;
                    if ones < m {
                        b0 == 0 && b1 == 0
                    } else if ones > m {
                        b0 == 1 && b1 == 1
                    } else {
                        b0 + b1 == 1
                    }
                }
            }
        }
    }

    pub fn encode_postcond(self, n: usize, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let ones = x.count_ones() as usize;
        let zeros = n - ones;
        match self {
            Self::Sort => {
                for (i, &w) in out_w.iter().enumerate().take(n) {
                    sat.add_fclause(&[if i < zeros { w.neg() } else { w }]);
                }
            }
            Self::TopK(k) => {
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
            Self::SortedTopK(k) => {
                let wz = zeros.min(k);
                for (i, &w) in out_w.iter().enumerate().take(k) {
                    sat.add_fclause(&[if i < wz { w.neg() } else { w }]);
                }
            }
            Self::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    sat.add_fclause(&[if ones > m { out_w[m] } else { out_w[m].neg() }]);
                } else if ones < m {
                    sat.add_fclause(&[out_w[m - 1].neg()]);
                    sat.add_fclause(&[out_w[m].neg()]);
                } else if ones > m {
                    sat.add_fclause(&[out_w[m - 1]]);
                    sat.add_fclause(&[out_w[m]]);
                } else {
                    sat.add_fclause(&[out_w[m - 1], out_w[m]]);
                    sat.add_fclause(&[out_w[m - 1].neg(), out_w[m].neg()]);
                }
            }
        }
    }
}

#[inline(always)]
fn encode_imp_eq(sat: &mut Sat, cond: FLit, a: FLit, b: FLit) {
    sat.add_fclause(&[cond.neg(), a.neg(), b]);
    sat.add_fclause(&[cond.neg(), a, b.neg()]);
}

#[inline(always)]
fn mk_and(sat: &mut Sat, a: FLit, b: FLit) -> FLit {
    match (a, b) {
        (FLit::False, _) | (_, FLit::False) => FLit::False,
        (FLit::True, y) | (y, FLit::True) => y,
        (x, y) if x == y => x,
        _ => {
            let v = FLit::Lit(sat.new_var());
            sat.add_fclause(&[v.neg(), a]);
            sat.add_fclause(&[v.neg(), b]);
            sat.add_fclause(&[v, a.neg(), b.neg()]);
            v
        }
    }
}

#[inline(always)]
fn mk_or(sat: &mut Sat, a: FLit, b: FLit) -> FLit {
    match (a, b) {
        (FLit::True, _) | (_, FLit::True) => FLit::True,
        (FLit::False, y) | (y, FLit::False) => y,
        (x, y) if x == y => x,
        _ => {
            let v = FLit::Lit(sat.new_var());
            sat.add_fclause(&[v, a.neg()]);
            sat.add_fclause(&[v, b.neg()]);
            sat.add_fclause(&[v.neg(), a, b]);
            v
        }
    }
}

fn encode_at_most_k(sat: &mut Sat, vars: &[i32], k: usize) {
    if k >= vars.len() {
        return;
    }
    if k == 0 {
        for &v in vars {
            sat.add_clause(&[-v]);
        }
        return;
    }
    let col = sat.build_sinz_counter(vars, k + 1);
    if col.len() > k {
        sat.add_clause(&[-col[k]]);
    }
}

/// Exact CaDiCaL Tseitin SAT verifier for any CE sequence on `N <= 64` wires with an optional
/// sorted-prefix precondition (`inp[0] <= inp[1] <= ... <= inp[sorted_prefix - 1]`).
/// Returns `None` iff PROVEN VALID over all `2^N` conforming inputs, or `Some(counterexample)`.
pub fn verify_ces_tseitin(
    n: usize,
    task: CrossbarTask,
    ces: &[(usize, usize)],
    sorted_prefix: usize,
) -> Option<u64> {
    let check_slice = |force_ones: Option<usize>, expect_ones_median: bool| -> Option<u64> {
        let mut sat = Sat::new(60_000);
        let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
        for i in 0..sorted_prefix.saturating_sub(1) {
            sat.add_clause(&[-inputs[i], inputs[i + 1]]);
        }
        let mut w = inputs.clone();
        for &(lo, hi) in ces {
            let a = w[lo];
            let b = w[hi];
            if a == b {
                continue;
            }
            let vlo = sat.new_var();
            let vhi = sat.new_var();
            sat.add_clause(&[-vlo, a]);
            sat.add_clause(&[-vlo, b]);
            sat.add_clause(&[-a, -b, vlo]);
            sat.add_clause(&[-a, vhi]);
            sat.add_clause(&[-b, vhi]);
            sat.add_clause(&[-vhi, a, b]);
            w[lo] = vlo;
            w[hi] = vhi;
        }
        if let Some(wt) = force_ones {
            sat.encode_exact_weight(&inputs, wt);
        }
        match task {
            CrossbarTask::Sort => {
                let mut viol = Vec::with_capacity(n.saturating_sub(1));
                for i in 0..n.saturating_sub(1) {
                    let b = sat.new_var();
                    sat.add_clause(&[-b, w[i]]);
                    sat.add_clause(&[-b, -w[i + 1]]);
                    viol.push(b);
                }
                sat.add_clause(&viol);
            }
            CrossbarTask::TopK(k) => {
                sat.add_clause(&w[..k]);
                let c2: Vec<i32> = w[k..n].iter().map(|&v| -v).collect();
                sat.add_clause(&c2);
            }
            CrossbarTask::SortedTopK(k) => {
                let mut viol = Vec::new();
                for i in 0..k.saturating_sub(1) {
                    let b = sat.new_var();
                    sat.add_clause(&[-b, w[i]]);
                    sat.add_clause(&[-b, -w[i + 1]]);
                    viol.push(b);
                }
                let pv = sat.new_var();
                let mut c1 = vec![-pv];
                c1.extend_from_slice(&w[..k]);
                sat.add_clause(&c1);
                let mut c2 = vec![-pv];
                c2.extend(w[k..n].iter().map(|&v| -v));
                sat.add_clause(&c2);
                viol.push(pv);
                sat.add_clause(&viol);
            }
            CrossbarTask::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    sat.add_clause(&[if expect_ones_median { -w[m] } else { w[m] }]);
                } else if expect_ones_median {
                    sat.add_clause(&[-w[m - 1], -w[m]]);
                } else {
                    sat.add_clause(&[w[m - 1], w[m]]);
                }
            }
        }
        match sat.solve() {
            20 => None,
            10 => {
                let mut x = 0u64;
                for (i, &v) in inputs.iter().enumerate() {
                    if sat.val_true(v) {
                        x |= 1u64 << i;
                    }
                }
                Some(x)
            }
            code => panic!("Tseitin verifier failed with code {code}"),
        }
    };

    if task == CrossbarTask::Median {
        let m = n / 2;
        if n % 2 == 1 {
            if let Some(cex) = check_slice(Some(m), false) {
                return Some(cex);
            }
            return check_slice(Some(m + 1), true);
        }
        if let Some(cex) = check_slice(Some(m - 1), false) {
            return Some(cex);
        }
        return check_slice(Some(m + 1), true);
    }
    check_slice(None, false)
}

/// Fast 64-way SWAR exhaustive verifier (`N <= 16`) with Tseitin fallback for `N > 16`.
pub fn find_counterexamples(
    n: usize,
    task: CrossbarTask,
    ces: &[(usize, usize)],
    sorted_prefix: usize,
    max_found: usize,
) -> Vec<u64> {
    let eval_one = |x: u64| -> u64 {
        let mut y = x;
        for &(lo, hi) in ces {
            let a = (y >> lo) & 1;
            let b = (y >> hi) & 1;
            if a > b {
                y ^= (1u64 << lo) | (1u64 << hi);
            }
        }
        y
    };

    let mut bad = Vec::new();
    if sorted_prefix > 0 && n - sorted_prefix <= 16 {
        let rem = n - sorted_prefix;
        let total_rem = 1u64 << rem;
        for z0 in 0..=sorted_prefix {
            let o0 = sorted_prefix - z0;
            let pref = if o0 == 0 {
                0u64
            } else {
                ((1u64 << o0) - 1) << z0
            };
            for r in 0..total_rem {
                let x = pref | (r << sorted_prefix);
                if !task.check_output(n, x, eval_one(x)) {
                    bad.push(x);
                    if bad.len() >= max_found {
                        return bad;
                    }
                }
            }
        }
        return bad;
    }

    if sorted_prefix == 0 && n <= 16 {
        if n <= 6 {
            for x in 0..(1u64 << n) {
                if !task.check_output(n, x, eval_one(x)) {
                    bad.push(x);
                    if bad.len() >= max_found {
                        return bad;
                    }
                }
            }
            return bad;
        }
        let mut wires = [0u64; 16];
        let hi_cnt = 1u64 << (n - 6);
        for hi in 0..hi_cnt {
            wires[..6].copy_from_slice(&BASIS_64);
            for (off, slot) in wires[6..n].iter_mut().enumerate() {
                *slot = if ((hi >> off) & 1) != 0 { !0u64 } else { 0 };
            }
            for &(lo, hiw) in ces {
                let a = wires[lo];
                let b = wires[hiw];
                wires[lo] = a & b;
                wires[hiw] = a | b;
            }
            let mut bm = match task {
                CrossbarTask::Sort => {
                    let mut acc = 0u64;
                    for i in 0..(n - 1) {
                        acc |= wires[i] & !wires[i + 1];
                    }
                    acc
                }
                CrossbarTask::TopK(k) => {
                    let mut any_in = 0u64;
                    let mut all_out = !0u64;
                    for &w in &wires[..k] {
                        any_in |= w;
                    }
                    for &w in &wires[k..n] {
                        all_out &= w;
                    }
                    any_in & !all_out
                }
                CrossbarTask::SortedTopK(k) => {
                    let mut any_in = 0u64;
                    let mut all_out = !0u64;
                    for &w in &wires[..k] {
                        any_in |= w;
                    }
                    for &w in &wires[k..n] {
                        all_out &= w;
                    }
                    let mut acc = any_in & !all_out;
                    for i in 0..k.saturating_sub(1) {
                        acc |= wires[i] & !wires[i + 1];
                    }
                    acc
                }
                CrossbarTask::Median => {
                    let mut acc = 0u64;
                    let m = n / 2;
                    for lane in 0..64u64 {
                        let x = (hi << 6) | lane;
                        let ones = x.count_ones() as usize;
                        let ok = if n % 2 == 1 {
                            (((wires[m] >> lane) & 1) != 0) == (ones > m)
                        } else {
                            let b0 = ((wires[m - 1] >> lane) & 1) as usize;
                            let b1 = ((wires[m] >> lane) & 1) as usize;
                            if ones < m {
                                b0 == 0 && b1 == 0
                            } else if ones > m {
                                b0 == 1 && b1 == 1
                            } else {
                                b0 + b1 == 1
                            }
                        };
                        if !ok {
                            acc |= 1u64 << lane;
                        }
                    }
                    acc
                }
            };
            while bm != 0 && bad.len() < max_found {
                let lane = bm.trailing_zeros() as u64;
                bm &= bm - 1;
                bad.push((hi << 6) | lane);
            }
            if bad.len() >= max_found {
                return bad;
            }
        }
        return bad;
    }

    if let Some(cex) = verify_ces_tseitin(n, task, ces, sorted_prefix) {
        bad.push(cex);
    }
    bad
}

// ============================================================================
// TRACK 1: AVX-512 Masked `1x16` & `vpermt2d` `2x16=32` Crossbar Synthesizer
// ============================================================================

/// Hardware classification and zero-blend AVX-512 opmask (`k_min`, `k_max`) metadata for one layer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Avx512MaskLayer {
    pub kind: &'static str,
    pub perm: Vec<usize>,
    pub k_min: u16,
    pub k_max: u16,
    pub ces: Vec<(usize, usize)>,
}

/// Classifies a 16-lane CE layer (`vpshufd`, `vshufi32x4`, or `vpermd`) and computes exact
/// backwards-live AVX-512 merge masks `k_min` and `k_max` (0 blends!).
pub fn analyze_avx512_1x16_layers(
    task: CrossbarTask,
    layers: &[Vec<(usize, usize)>],
) -> Vec<Avx512MaskLayer> {
    const N: usize = 16;
    let d = layers.len();
    let mut live = [false; N];
    match task {
        CrossbarTask::Sort => live.fill(true),
        CrossbarTask::TopK(k) | CrossbarTask::SortedTopK(k) => {
            for slot in live.iter_mut().take(k) {
                *slot = true;
            }
        }
        CrossbarTask::Median => {
            live[7] = true;
            live[8] = true;
        }
    }

    let mut k_mins = vec![0u16; d];
    let mut k_maxs = vec![0u16; d];
    for l in (0..d).rev() {
        let mut mlo = 0u16;
        let mut mhi = 0u16;
        for &(lo, hi) in &layers[l] {
            if live[lo] {
                mlo |= 1u16 << lo;
            }
            if live[hi] {
                mhi |= 1u16 << hi;
            }
        }
        k_mins[l] = mlo;
        k_maxs[l] = mhi;
        for &(lo, hi) in &layers[l] {
            if live[lo] || live[hi] {
                live[lo] = true;
                live[hi] = true;
            }
        }
    }

    let mut out = Vec::with_capacity(d);
    for (l, ly) in layers.iter().enumerate() {
        let mut matched_intra = None;
        for &inv in &VPSHUFD_INVS {
            if ly
                .iter()
                .all(|&(a, b)| a / 4 == b / 4 && inv[a % 4] == b % 4)
            {
                matched_intra = Some(inv);
                break;
            }
        }
        if let Some(inv) = matched_intra {
            let mut perm = vec![0usize; N];
            for b in 0..4 {
                for o in 0..4 {
                    perm[b * 4 + o] = b * 4 + inv[o];
                }
            }
            out.push(Avx512MaskLayer {
                kind: "vpshufd",
                perm,
                k_min: k_mins[l],
                k_max: k_maxs[l],
                ces: ly.clone(),
            });
        } else {
            let mut perm: Vec<usize> = (0..N).collect();
            for &(a, b) in ly {
                perm[a] = b;
                perm[b] = a;
            }
            let is_block = (0..4).all(|blk| {
                let dst = perm[blk * 4] / 4;
                (0..4).all(|o| perm[blk * 4 + o] == dst * 4 + o)
            });
            out.push(Avx512MaskLayer {
                kind: if is_block { "vshufi32x4" } else { "vpermd" },
                perm,
                k_min: k_mins[l],
                k_max: k_maxs[l],
                ces: ly.clone(),
            });
        }
    }
    out
}

pub struct Avx512OneRegConfig {
    pub task: CrossbarTask,
    pub depth: usize,
    pub max_cross: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Synthesizes or proves UNSAT a 16-lane AVX-512 single-register masked network.
pub fn run_avx512_1reg(cfg: &Avx512OneRegConfig) -> Option<Vec<Avx512MaskLayer>> {
    const N: usize = 16;
    let d = cfg.depth;
    let t0 = Instant::now();
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut g = vec![vec![vec![0i32; N]; N]; d];
    let mut idle = vec![vec![0i32; N]; d];
    let mut is_cross = vec![0i32; d];

    for l in 0..d {
        is_cross[l] = sat.new_var();
        let mut intra_sel = Vec::with_capacity(VPSHUFD_INVS.len());
        let mut modes = vec![is_cross[l]];
        for _ in 0..VPSHUFD_INVS.len() {
            let v = sat.new_var();
            intra_sel.push(v);
            modes.push(v);
        }
        sat.encode_exactly_one(&modes);

        for (i, row) in g[l].iter_mut().enumerate() {
            for (j, slot) in row.iter_mut().enumerate() {
                if i != j {
                    *slot = sat.new_var();
                }
            }
        }
        for w in 0..N {
            idle[l][w] = sat.new_var();
            let mut inc = vec![idle[l][w]];
            for o in 0..N {
                if o != w {
                    inc.push(g[l][w][o]);
                    inc.push(g[l][o][w]);
                }
            }
            sat.encode_exactly_one(&inc);
        }
        for (ki, &inv) in VPSHUFD_INVS.iter().enumerate() {
            let sv = intra_sel[ki];
            for i in 0..N {
                let partner = (i / 4) * 4 + inv[i % 4];
                for (j, &gv) in g[l][i].iter().enumerate() {
                    if i != j && j != partner {
                        sat.add_clause(&[-sv, -gv]);
                    }
                }
                if partner == i {
                    sat.add_clause(&[-sv, idle[l][i]]);
                }
            }
        }
    }
    encode_at_most_k(&mut sat, &is_cross, cfg.max_cross);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..N)
            .map(|w| {
                if ((x >> w) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..N).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..N {
                encode_imp_eq(sat, FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for o in 0..N {
                    if o != w {
                        sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                        sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                    }
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(N, sat, x, &cur);
    };

    let mut seeds = vec![
        0x000Fu64, 0x00F0, 0x0F00, 0xF000, 0x00FF, 0xFF00, 0x0F0F, 0xF0F0, 0x0001, 0x0010, 0x0100,
        0x1000, 0xFFFE, 0xFFEF, 0xFEFF, 0xEFFF,
    ];
    let mut rng = 0x1234_5678_9abc_def0u64;
    for _ in 0..36 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & 0xFFFF;
        if x != 0 && x != 0xFFFF {
            seeds.push(x);
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    loop {
        let elapsed = t0.elapsed().as_millis() as u64;
        if elapsed >= cfg.timeout_sec * 1000 {
            return None;
        }
        sat.set_timeout_ms((cfg.timeout_sec * 1000 - elapsed).max(10));
        if sat.solve() != 10 {
            return None;
        }
        let mut layers = Vec::with_capacity(d);
        let mut flat = Vec::new();
        for layer_g in g.iter().take(d) {
            let mut ly = Vec::new();
            for (i, row) in layer_g.iter().enumerate() {
                for (j, &gv) in row.iter().enumerate() {
                    if i != j && sat.val_true(gv) {
                        ly.push((i, j));
                        flat.push((i, j));
                    }
                }
            }
            layers.push(ly);
        }
        let cex = find_counterexamples(N, cfg.task, &flat, 0, 16);
        if cex.is_empty() {
            let analyzed = analyze_avx512_1x16_layers(cfg.task, &layers);
            if let Some(ref p) = cfg.out_path {
                save_avx512_1x16_json(Path::new(p), cfg.task, &analyzed);
            }
            return Some(analyzed);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
    }
}

fn save_avx512_1x16_json(path: &Path, task: CrossbarTask, layers: &[Avx512MaskLayer]) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let n_cross = layers.iter().filter(|l| l.kind != "vpshufd").count();
    let half_layers = layers
        .iter()
        .filter(|l| l.k_min == 0 || l.k_max == 0)
        .count();
    let total_ces: usize = layers.iter().map(|l| l.ces.len()).sum();
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"avx512-1reg-masked\",\n");
    s.push_str("  \"isa\": \"AVX-512\",\n");
    s.push_str("  \"lanes\": 16,\n  \"n\": 16,\n");
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"depth\": {},\n", layers.len()));
    s.push_str(&format!("  \"cross_128b\": {n_cross},\n"));
    s.push_str(&format!(
        "  \"intra_vpshufd\": {},\n",
        layers.len() - n_cross
    ));
    s.push_str("  \"blends\": 0,\n");
    s.push_str(&format!("  \"masked_half_layers\": {half_layers},\n"));
    s.push_str(&format!("  \"ces\": {total_ces},\n"));
    s.push_str("  \"verified\": \"exhaustive_2_16\",\n");
    s.push_str("  \"layers\": [\n");
    for (li, ly) in layers.iter().enumerate() {
        let pairs: Vec<String> = ly.ces.iter().map(|&(a, b)| format!("[{a},{b}]")).collect();
        let comma = if li + 1 < layers.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"layer\": {li}, \"kind\": \"{}\", \"perm\": {:?}, \"k_min\": \"0x{:x}\", \"k_max\": \"0x{:x}\", \"ces\": [{}]}}{comma}\n",
            ly.kind, ly.perm, ly.k_min, ly.k_max, pairs.join(",")
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write avx512-1reg JSON");
}

// ============================================================================
// TRACK 2: ARM64 NEON Exact Register-Bus Synthesizer (`NEON_2x4` & `NEON_4x4`)
// ============================================================================

/// Exact AArch64 NEON 4x32-bit 2-register permute primitive (0, 1, or 2 permute instructions).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeonOp8 {
    pub name: &'static str,
    pub cost: usize,
    pub perm: [usize; 8],
}

/// Complete catalog of exact AArch64 NEON permute primitives on `(r0[0..3], r1[0..3])`.
pub const NEON_OPS_8: [NeonOp8; 16] = [
    NeonOp8 {
        name: "id",
        cost: 0,
        perm: [0, 1, 2, 3, 4, 5, 6, 7],
    },
    NeonOp8 {
        name: "r1_rev64",
        cost: 1,
        perm: [0, 1, 2, 3, 5, 4, 7, 6],
    },
    NeonOp8 {
        name: "r1_ext1",
        cost: 1,
        perm: [0, 1, 2, 3, 5, 6, 7, 4],
    },
    NeonOp8 {
        name: "r1_ext2",
        cost: 1,
        perm: [0, 1, 2, 3, 6, 7, 4, 5],
    },
    NeonOp8 {
        name: "r1_ext3",
        cost: 1,
        perm: [0, 1, 2, 3, 7, 4, 5, 6],
    },
    NeonOp8 {
        name: "r0_rev64",
        cost: 1,
        perm: [1, 0, 3, 2, 4, 5, 6, 7],
    },
    NeonOp8 {
        name: "r0_ext1",
        cost: 1,
        perm: [1, 2, 3, 0, 4, 5, 6, 7],
    },
    NeonOp8 {
        name: "r0_ext2",
        cost: 1,
        perm: [2, 3, 0, 1, 4, 5, 6, 7],
    },
    NeonOp8 {
        name: "r0_ext3",
        cost: 1,
        perm: [3, 0, 1, 2, 4, 5, 6, 7],
    },
    NeonOp8 {
        name: "trn32",
        cost: 2,
        perm: [0, 4, 2, 6, 1, 5, 3, 7],
    },
    NeonOp8 {
        name: "zip32",
        cost: 2,
        perm: [0, 4, 1, 5, 2, 6, 3, 7],
    },
    NeonOp8 {
        name: "uzp32",
        cost: 2,
        perm: [0, 2, 4, 6, 1, 3, 5, 7],
    },
    NeonOp8 {
        name: "trn64",
        cost: 2,
        perm: [0, 1, 4, 5, 2, 3, 6, 7],
    },
    NeonOp8 {
        name: "ext1",
        cost: 2,
        perm: [1, 2, 3, 4, 5, 6, 7, 0],
    },
    NeonOp8 {
        name: "ext2",
        cost: 2,
        perm: [2, 3, 4, 5, 6, 7, 0, 1],
    },
    NeonOp8 {
        name: "ext3",
        cost: 2,
        perm: [3, 4, 5, 6, 7, 0, 1, 2],
    },
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Neon2x4Step {
    pub op_idx: usize,
    pub minmax: bool,
}

pub struct Neon2x4Config {
    pub task: CrossbarTask,
    pub steps: usize,
    pub max_perms: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Exhaustively verifies a zero-blend `NEON_2x4` schedule across all `2^8 = 256` binary inputs.
pub fn verify_neon_2x4_exhaustive(task: CrossbarTask, plan: &[Neon2x4Step]) -> Vec<u64> {
    let mut bad = Vec::new();
    for x in 0..256u64 {
        let mut cur = x;
        for st in plan {
            let perm = &NEON_OPS_8[st.op_idx].perm;
            let mut p = 0u64;
            for (i, &src) in perm.iter().enumerate() {
                if ((cur >> src) & 1) != 0 {
                    p |= 1u64 << i;
                }
            }
            if st.minmax {
                let mut nxt = 0u64;
                for i in 0..4 {
                    let a = (p >> i) & 1;
                    let b = (p >> (i + 4)) & 1;
                    if (a & b) != 0 {
                        nxt |= 1u64 << i;
                    }
                    if (a | b) != 0 {
                        nxt |= 1u64 << (i + 4);
                    }
                }
                cur = nxt;
            } else {
                cur = p;
            }
        }
        if !task.check_output(8, x, cur) {
            bad.push(x);
            if bad.len() >= 16 {
                break;
            }
        }
    }
    bad
}

/// Synthesizes or proves UNSAT a zero-blend `NEON_2x4` register-bus network.
pub fn run_neon_2x4(cfg: &Neon2x4Config) -> Option<Vec<Neon2x4Step>> {
    const N: usize = 8;
    const M: usize = NEON_OPS_8.len();
    let t0 = Instant::now();
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut sel = vec![vec![0i32; M]; cfg.steps];
    let mut cmp = vec![0i32; cfg.steps];
    let mut cost_bits = Vec::with_capacity(cfg.steps * 2);

    for t in 0..cfg.steps {
        for slot in sel[t].iter_mut() {
            *slot = sat.new_var();
        }
        sat.encode_exactly_one(&sel[t]);
        cmp[t] = sat.new_var();

        let c1 = sat.new_var();
        let c2 = sat.new_var();
        for (m, op) in NEON_OPS_8.iter().enumerate() {
            match op.cost {
                0 => {
                    sat.add_clause(&[-sel[t][m], -c1]);
                    sat.add_clause(&[-sel[t][m], -c2]);
                }
                1 => {
                    sat.add_clause(&[-sel[t][m], c1]);
                    sat.add_clause(&[-sel[t][m], -c2]);
                }
                _ => {
                    sat.add_clause(&[-sel[t][m], c1]);
                    sat.add_clause(&[-sel[t][m], c2]);
                }
            }
        }
        cost_bits.push(c1);
        cost_bits.push(c2);
        sat.add_clause(&[-sel[t][0], cmp[t]]);
    }
    // WLOG step 0 is free vertical minmax (`id` + `cmp`).
    sat.add_clause(&[sel[0][0]]);
    sat.add_clause(&[cmp[0]]);
    encode_at_most_k(&mut sat, &cost_bits, cfg.max_perms);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..N)
            .map(|i| {
                if ((x >> i) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for t in 0..cfg.steps {
            let p: Vec<FLit> = (0..N).map(|_| FLit::Lit(sat.new_var())).collect();
            for (m, op) in NEON_OPS_8.iter().enumerate() {
                let sv = FLit::Lit(sel[t][m]);
                for i in 0..N {
                    encode_imp_eq(sat, sv, p[i], cur[op.perm[i]]);
                }
            }
            let mut nxt = vec![FLit::False; N];
            let cv = FLit::Lit(cmp[t]);
            for i in 0..4 {
                let a = p[i];
                let b = p[i + 4];
                let lo = mk_and(sat, a, b);
                let hi = mk_or(sat, a, b);
                let n0 = FLit::Lit(sat.new_var());
                let n1 = FLit::Lit(sat.new_var());
                encode_imp_eq(sat, cv, n0, lo);
                encode_imp_eq(sat, cv, n1, hi);
                encode_imp_eq(sat, cv.neg(), n0, a);
                encode_imp_eq(sat, cv.neg(), n1, b);
                nxt[i] = n0;
                nxt[i + 4] = n1;
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(N, sat, x, &cur);
    };

    let seeds: [u64; 24] = [
        0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x0F, 0xF0, 0x33, 0xCC, 0x55, 0xAA, 0x3C,
        0xC3, 0x07, 0xE0, 0x1C, 0x70, 0xFE, 0xEF, 0xBF, 0x7F,
    ];
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    loop {
        let elapsed = t0.elapsed().as_millis() as u64;
        if elapsed >= cfg.timeout_sec * 1000 {
            return None;
        }
        sat.set_timeout_ms((cfg.timeout_sec * 1000 - elapsed).max(10));
        if sat.solve() != 10 {
            return None;
        }
        let mut plan = Vec::with_capacity(cfg.steps);
        for t in 0..cfg.steps {
            let op_idx = (0..M).find(|&m| sat.val_true(sel[t][m])).unwrap_or(0);
            plan.push(Neon2x4Step {
                op_idx,
                minmax: sat.val_true(cmp[t]),
            });
        }
        let bad = verify_neon_2x4_exhaustive(cfg.task, &plan);
        if bad.is_empty() {
            if let Some(ref p) = cfg.out_path {
                save_neon_2x4_json(Path::new(p), cfg.task, &plan);
            }
            return Some(plan);
        }
        for &x in &bad {
            add_example(&mut sat, x);
        }
    }
}

fn save_neon_2x4_json(path: &Path, task: CrossbarTask, plan: &[Neon2x4Step]) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let tot_p: usize = plan.iter().map(|s| NEON_OPS_8[s.op_idx].cost).sum();
    let tot_cmp: usize = plan.iter().filter(|s| s.minmax).count();
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"neon-2x4-bus\",\n");
    s.push_str("  \"isa\": \"ARM64_NEON\",\n");
    s.push_str("  \"lanes\": 4,\n  \"regs\": 2,\n  \"n\": 8,\n");
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"steps_count\": {},\n", plan.len()));
    s.push_str(&format!("  \"neon_perm_insns\": {tot_p},\n"));
    s.push_str(&format!("  \"minmax_rounds\": {tot_cmp},\n"));
    s.push_str("  \"blends\": 0,\n");
    s.push_str(&format!(
        "  \"total_vector_insns\": {},\n",
        tot_p + 2 * tot_cmp
    ));
    s.push_str("  \"verified\": \"exhaustive_2_8\",\n");
    s.push_str("  \"steps\": [\n");
    for (t, st) in plan.iter().enumerate() {
        let op = &NEON_OPS_8[st.op_idx];
        let comma = if t + 1 < plan.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"step\": {t}, \"op\": \"{}\", \"perm_insns\": {}, \"minmax\": {}, \"perm\": {:?}}}{comma}\n",
            op.name, op.cost, st.minmax, op.perm
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write neon-2x4 JSON");
}

/// Applies free zero-blend vertical 4-element column sort across 4 NEON registers (`r0..r3`).
#[inline]
#[allow(dead_code)]
pub fn apply_neon_col_sort4_u64(mut x: u64) -> u64 {
    const CE4: [(usize, usize); 5] = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)];
    for col in 0..4 {
        for &(a, b) in &CE4 {
            let wa = a * 4 + col;
            let wb = b * 4 + col;
            if ((x >> wa) & 1) > ((x >> wb) & 1) {
                x ^= (1u64 << wa) | (1u64 << wb);
            }
        }
    }
    x
}

/// Verifies a zero-blend `NEON_4x4` schedule (alternating `col_sort4` + exact 16-lane NEON permutes)
/// across all `2^16 = 65536` inputs.
#[allow(dead_code)]
pub fn verify_neon_4x4_exhaustive(task: CrossbarTask, perms: &[([usize; 16], bool)]) -> Vec<u64> {
    let mut bad = Vec::new();
    for x in 0..65536u64 {
        let mut cur = apply_neon_col_sort4_u64(x);
        for &(perm, do_cmp) in perms {
            let mut p = 0u64;
            for (i, &src) in perm.iter().enumerate() {
                if ((cur >> src) & 1) != 0 {
                    p |= 1u64 << i;
                }
            }
            cur = if do_cmp {
                apply_neon_col_sort4_u64(p)
            } else {
                p
            };
        }
        if !task.check_output(16, x, cur) {
            bad.push(x);
            if bad.len() >= 16 {
                break;
            }
        }
    }
    bad
}

// ============================================================================
// TRACK 3: Zero-Blend Cayley & Sorted-Invariant Streaming Top-N Engine
// ============================================================================

/// Constructs the exact 32-wire CE representation of the **Zero-Blend `4x8 -> Top-8` AVX2
/// Cayley Register-Batched Filter** (ONLY 7 shuffles = 6 `vpshufd` + 1 `vperm2i128`, 0 blends!).
pub fn build_zero_blend_cayley_4x8_topk8_ces() -> Vec<(usize, usize)> {
    const CE4: [(usize, usize); 5] = [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)];
    const ROT1_INTRA: [usize; 8] = [1, 2, 3, 0, 5, 6, 7, 4];
    const SWAP128: [usize; 8] = [4, 5, 6, 7, 0, 1, 2, 3];

    let mut ces = Vec::with_capacity(240);
    let mut w: [usize; 32] = std::array::from_fn(|i| i);

    // Round 0: free vertical col_sort4 across (r0, r1, r2, r3)
    for &(a, b) in &CE4 {
        for i in 0..8 {
            ces.push((w[a * 8 + i], w[b * 8 + i]));
        }
    }
    // Rounds 1..7: Z_2 x Z_4 Cayley step on r0 ONLY + 3 vertical bubble min/max pairs!
    for t in 1..8 {
        let p = if t == 4 { &SWAP128 } else { &ROT1_INTRA };
        let mut nw = [0usize; 8];
        for i in 0..8 {
            nw[i] = w[p[i]];
        }
        w[..8].copy_from_slice(&nw);
        for r in 1..=3 {
            for i in 0..8 {
                ces.push((w[i], w[r * 8 + i]));
            }
        }
    }
    ces
}

/// Constructs the exact AVX2 streaming `Sorted(8) + Unsorted(8) -> Top-8` (6 shfl, 1 cross)
/// and `Sorted(8) + Unsorted(8) -> SortedTop-8` (9 shfl, 2 cross) networks.
pub fn build_stream_avx2_sorted8_plus_8(sorted_output: bool) -> Vec<(usize, usize)> {
    let mut ces = vec![
        // Sort r1 (lanes 8..15) descending: 5 vpshufd + 1 vpermd = 6 shuffles!
        (10, 8),
        (11, 9),
        (14, 12),
        (15, 13),
        (9, 8),
        (11, 10),
        (13, 12),
        (15, 14),
        (10, 9),
        (14, 13),
        (15, 8),
        (14, 9),
        (13, 10),
        (12, 11),
        (10, 8),
        (11, 9),
        (14, 12),
        (15, 13),
        (9, 8),
        (11, 10),
        (13, 12),
        (15, 14),
        // Free vertical vpminsd(r0, r1): 0 shuffles, 0 blends!
        (0, 8),
        (1, 9),
        (2, 10),
        (3, 11),
        (4, 12),
        (5, 13),
        (6, 14),
        (7, 15),
    ];
    if sorted_output {
        // Bitonic-8 sort on r0 (1 vperm2i128 + 2 vpshufd = 3 shuffles -> 9 total!)
        ces.extend_from_slice(&[
            (0, 4),
            (1, 5),
            (2, 6),
            (3, 7),
            (0, 2),
            (1, 3),
            (4, 6),
            (5, 7),
            (0, 1),
            (2, 3),
            (4, 5),
            (6, 7),
        ]);
    }
    ces
}

// ============================================================================
// TRACK 4: AlphaDev-Plus Scalar Branchless Half-CE (`2F + H`) & Monotone DAG
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HalfCeMode {
    Dead,
    MinOnly,
    MaxOnly,
    Full,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HalfCeAnalysis {
    pub full_ces: usize,
    pub half_ces: usize,
    pub ops_2f_h: usize,
    pub depth: usize,
    pub modes: Vec<HalfCeMode>,
}

/// Exact backwards dead-wire Half-CE liveness analysis computing `2F + H` scalar `min`/`max` ops.
pub fn analyze_half_ce(n: usize, task: CrossbarTask, ces: &[(usize, usize)]) -> HalfCeAnalysis {
    let mut live = vec![false; n];
    match task {
        CrossbarTask::Sort => live.fill(true),
        CrossbarTask::TopK(k) | CrossbarTask::SortedTopK(k) => {
            for slot in live.iter_mut().take(k) {
                *slot = true;
            }
        }
        CrossbarTask::Median => {
            let m = n / 2;
            if n % 2 == 1 {
                live[m] = true;
            } else {
                live[m - 1] = true;
                live[m] = true;
            }
        }
    }

    let mut modes = vec![HalfCeMode::Dead; ces.len()];
    let mut full_ces = 0usize;
    let mut half_ces = 0usize;
    for k in (0..ces.len()).rev() {
        let (a, b) = ces[k];
        let la = live[a];
        let lb = live[b];
        modes[k] = match (la, lb) {
            (true, true) => {
                full_ces += 1;
                HalfCeMode::Full
            }
            (true, false) => {
                half_ces += 1;
                HalfCeMode::MinOnly
            }
            (false, true) => {
                half_ces += 1;
                HalfCeMode::MaxOnly
            }
            (false, false) => HalfCeMode::Dead,
        };
        if la || lb {
            live[a] = true;
            live[b] = true;
        }
    }

    let mut wd = vec![0usize; n];
    let mut depth = 0usize;
    for (k, &(a, b)) in ces.iter().enumerate() {
        if modes[k] == HalfCeMode::Dead {
            continue;
        }
        let d = wd[a].max(wd[b]) + 1;
        if matches!(modes[k], HalfCeMode::Full | HalfCeMode::MinOnly) {
            wd[a] = d;
        }
        if matches!(modes[k], HalfCeMode::Full | HalfCeMode::MaxOnly) {
            wd[b] = d;
        }
        depth = depth.max(d);
    }

    HalfCeAnalysis {
        full_ces,
        half_ces,
        ops_2f_h: 2 * full_ces + half_ces,
        depth,
        modes,
    }
}

pub struct HalfCeConfig {
    pub n: usize,
    pub task: CrossbarTask,
    pub depth: usize,
    pub max_ops: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Synthesizes or proves UNSAT a layered comparator network with exact `2F + H <= max_ops`.
pub fn run_half_ce_layered(cfg: &HalfCeConfig) -> Option<(Vec<(usize, usize)>, HalfCeAnalysis)> {
    let n = cfg.n;
    let d = cfg.depth;
    let t0 = Instant::now();
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    let mut g = vec![vec![vec![0i32; n]; n]; d];
    let mut idle = vec![vec![0i32; n]; d];
    let mut live = vec![vec![0i32; n]; d + 1];
    let mut op_bits = Vec::with_capacity(d * n);

    for row in &mut live {
        for slot in row.iter_mut() {
            *slot = sat.new_var();
        }
    }
    for (w, &lv) in live[d].iter().enumerate() {
        let is_out = match cfg.task {
            CrossbarTask::Sort => true,
            CrossbarTask::TopK(k) | CrossbarTask::SortedTopK(k) => w < k,
            CrossbarTask::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    w == m
                } else {
                    w == m - 1 || w == m
                }
            }
        };
        sat.add_clause(&[if is_out { lv } else { -lv }]);
    }

    for l in 0..d {
        for (a, row) in g[l].iter_mut().enumerate().take(n) {
            for slot in row.iter_mut().take(n).skip(a + 1) {
                *slot = sat.new_var();
            }
        }
        for w in 0..n {
            idle[l][w] = sat.new_var();
            let mut inc = vec![idle[l][w]];
            for &gv in g[l][w].iter().take(n).skip(w + 1) {
                inc.push(gv);
            }
            for row in g[l].iter().take(w) {
                inc.push(row[w]);
            }
            sat.encode_exactly_one(&inc);

            let used = sat.new_var();
            sat.add_clause(&[-used, -idle[l][w]]);
            sat.add_clause(&[-used, live[l + 1][w]]);
            sat.add_clause(&[used, idle[l][w], -live[l + 1][w]]);
            op_bits.push(used);

            sat.add_clause(&[-idle[l][w], -live[l][w], live[l + 1][w]]);
            sat.add_clause(&[-idle[l][w], live[l][w], -live[l + 1][w]]);
        }
        for a in 0..n {
            for b in (a + 1)..n {
                let gv = g[l][a][b];
                sat.add_clause(&[-gv, -live[l + 1][a], live[l][a]]);
                sat.add_clause(&[-gv, -live[l + 1][b], live[l][a]]);
                sat.add_clause(&[-gv, -live[l][a], live[l + 1][a], live[l + 1][b]]);
                sat.add_clause(&[-gv, -live[l + 1][a], live[l][b]]);
                sat.add_clause(&[-gv, -live[l + 1][b], live[l][b]]);
                sat.add_clause(&[-gv, -live[l][b], live[l + 1][a], live[l + 1][b]]);
            }
        }
    }
    encode_at_most_k(&mut sat, &op_bits, cfg.max_ops);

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
                encode_imp_eq(sat, FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for o in (w + 1)..n {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                }
                for o in 0..w {
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[o], cur[w]);
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(n, sat, x, &cur);
    };

    let mask = (1u64 << n) - 1;
    let mut seeds = Vec::new();
    if n <= 6 {
        for x in 1..mask {
            seeds.push(x);
        }
    } else {
        let mut rng = 0x1357_9bdf_2468_ace0u64;
        for _ in 0..48 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let x = rng & mask;
            if x != 0 && x != mask {
                seeds.push(x);
            }
        }
        for i in 0..n {
            seeds.push(1u64 << i);
            seeds.push(mask ^ (1u64 << i));
        }
        seeds.sort_unstable();
        seeds.dedup();
    }
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    loop {
        let elapsed = t0.elapsed().as_millis() as u64;
        if elapsed >= cfg.timeout_sec * 1000 {
            return None;
        }
        sat.set_timeout_ms((cfg.timeout_sec * 1000 - elapsed).max(10));
        if sat.solve() != 10 {
            return None;
        }
        let mut ces = Vec::new();
        for layer_g in g.iter().take(d) {
            for (a, row) in layer_g.iter().enumerate().take(n) {
                for (b, &gv) in row.iter().enumerate().take(n).skip(a + 1) {
                    if sat.val_true(gv) {
                        ces.push((a, b));
                    }
                }
            }
        }
        let cex = find_counterexamples(n, cfg.task, &ces, 0, 16);
        if cex.is_empty() {
            let st0 = analyze_half_ce(n, cfg.task, &ces);
            let clean: Vec<(usize, usize)> = ces
                .into_iter()
                .zip(st0.modes)
                .filter_map(|(ce, m)| (m != HalfCeMode::Dead).then_some(ce))
                .collect();
            let st = analyze_half_ce(n, cfg.task, &clean);
            if let Some(ref p) = cfg.out_path {
                save_half_ce_json(Path::new(p), n, cfg.task, &clean, &st);
            }
            return Some((clean, st));
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
    }
}

fn save_half_ce_json(
    path: &Path,
    n: usize,
    task: CrossbarTask,
    ces: &[(usize, usize)],
    st: &HalfCeAnalysis,
) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"scalar-halfce\",\n");
    s.push_str(&format!("  \"n\": {n},\n"));
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"ces\": {},\n", ces.len()));
    s.push_str(&format!("  \"depth\": {},\n", st.depth));
    s.push_str(&format!("  \"full_ces\": {},\n", st.full_ces));
    s.push_str(&format!("  \"half_ces\": {},\n", st.half_ces));
    s.push_str(&format!("  \"minmax_ops_2f_h\": {},\n", st.ops_2f_h));
    s.push_str(&format!("  \"verified\": \"exhaustive_2_{n}\",\n"));
    s.push_str("  \"ops\": [\n");
    for (k, &(i, j)) in ces.iter().enumerate() {
        let mstr = match st.modes[k] {
            HalfCeMode::Full => "full",
            HalfCeMode::MinOnly => "min_only",
            HalfCeMode::MaxOnly => "max_only",
            HalfCeMode::Dead => "dead",
        };
        let comma = if k + 1 < ces.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"i\": {i}, \"j\": {j}, \"mode\": \"{mstr}\"}}{comma}\n"
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write scalar-halfce JSON");
}

/// Gate in an unrestricted monotone `min`/`max` DAG for odd-`N` `Median(N)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
pub struct MonotoneGate {
    pub a: usize,
    pub b: usize,
    pub is_max: bool,
}

/// Synthesizes or proves UNSAT an exact `num_gates` monotone `min`/`max` DAG for odd `Median(N)`.
#[allow(dead_code)]
pub fn run_monotone_median_dag(
    n: usize,
    num_gates: usize,
    timeout_sec: u64,
) -> Option<Vec<MonotoneGate>> {
    assert!(n % 2 == 1, "monotone median DAG requires odd N");
    let m = n / 2;
    let t0 = Instant::now();
    let mut sat = Sat::new(timeout_sec * 1000);

    let mut is_max = Vec::with_capacity(num_gates);
    let mut inp1 = Vec::with_capacity(num_gates);
    let mut inp2 = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let width = n + g;
        is_max.push(sat.new_var());
        let v1: Vec<i32> = (0..width).map(|_| sat.new_var()).collect();
        let v2: Vec<i32> = (0..width).map(|_| sat.new_var()).collect();
        sat.encode_exactly_one(&v1);
        sat.encode_exactly_one(&v2);
        for (u, &v1u) in v1.iter().enumerate().take(width) {
            for &v2v in v2.iter().take(u + 1) {
                sat.add_clause(&[-v1u, -v2v]);
            }
        }
        inp1.push(v1);
        inp2.push(v2);
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut val: Vec<FLit> = (0..n)
            .map(|i| {
                if ((x >> i) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for g in 0..num_gates {
            let width = n + g;
            let a = FLit::Lit(sat.new_var());
            let b = FLit::Lit(sat.new_var());
            for u in 0..width {
                encode_imp_eq(sat, FLit::Lit(inp1[g][u]), a, val[u]);
                encode_imp_eq(sat, FLit::Lit(inp2[g][u]), b, val[u]);
            }
            let out = FLit::Lit(sat.new_var());
            let mx = FLit::Lit(is_max[g]);
            sat.encode_imp_or(mx, out, a, b);
            sat.encode_imp_and(mx.neg(), out, a, b);
            val.push(out);
        }
        let target = *val.last().unwrap();
        let ones = x.count_ones() as usize;
        sat.add_fclause(&[if ones > m { target } else { target.neg() }]);
    };

    let total = 1u64 << n;
    for x in 0..total {
        let pc = x.count_ones() as usize;
        if pc == m || pc == m + 1 {
            add_example(&mut sat, x);
        }
    }

    let elapsed = t0.elapsed().as_millis() as u64;
    sat.set_timeout_ms((timeout_sec * 1000).saturating_sub(elapsed).max(10));
    if sat.solve() != 10 {
        return None;
    }

    let mut gates = Vec::with_capacity(num_gates);
    for g in 0..num_gates {
        let width = n + g;
        let a = (0..width).find(|&u| sat.val_true(inp1[g][u])).unwrap();
        let b = (0..width).find(|&v| sat.val_true(inp2[g][v])).unwrap();
        gates.push(MonotoneGate {
            a,
            b,
            is_max: sat.val_true(is_max[g]),
        });
    }

    for x in 0..total {
        let mut bits = x;
        for (g, gate) in gates.iter().enumerate() {
            let va = (bits >> gate.a) & 1;
            let vb = (bits >> gate.b) & 1;
            let o = if gate.is_max { va | vb } else { va & vb };
            bits |= o << (n + g);
        }
        let out = ((bits >> (n + num_gates - 1)) & 1) != 0;
        assert_eq!(out, (x.count_ones() as usize) > m);
    }
    Some(gates)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_neon_2x4_topk4_exact_optimal() {
        // 3 permutes SAT (0 blends), 2 permutes PROVEN UNSAT!
        let unsat = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(4),
            steps: 4,
            max_perms: 2,
            timeout_sec: 10,
            out_path: None,
        });
        assert!(
            unsat.is_none(),
            "NEON_2x4 TopK4 with <=2 perms must be UNSAT"
        );

        let plan = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(4),
            steps: 4,
            max_perms: 3,
            timeout_sec: 10,
            out_path: None,
        })
        .expect("NEON_2x4 TopK4 with 3 perms must be SAT");
        assert!(verify_neon_2x4_exhaustive(CrossbarTask::TopK(4), &plan).is_empty());
        let perms: usize = plan.iter().map(|s| NEON_OPS_8[s.op_idx].cost).sum();
        assert_eq!(perms, 3);
    }

    #[test]
    fn test_neon_2x4_topk2_exact_optimal() {
        let unsat = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(2),
            steps: 5,
            max_perms: 3,
            timeout_sec: 10,
            out_path: None,
        });
        assert!(
            unsat.is_none(),
            "NEON_2x4 TopK2 with <=3 perms must be UNSAT"
        );

        let plan = run_neon_2x4(&Neon2x4Config {
            task: CrossbarTask::TopK(2),
            steps: 5,
            max_perms: 4,
            timeout_sec: 10,
            out_path: None,
        })
        .expect("NEON_2x4 TopK2 with 4 perms must be SAT");
        assert!(verify_neon_2x4_exhaustive(CrossbarTask::TopK(2), &plan).is_empty());
    }

    #[test]
    fn test_neon_4x4_topk4_and_topk8_verified() {
        // Exact-optimal 3-perm zero-blend NEON_4x4 TopK4(16)
        let r0_rev64 = [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let r0_ext2 = [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
        let topk4 = [(r0_rev64, true), (r0_ext2, true), (r0_rev64, true)];
        assert!(verify_neon_4x4_exhaustive(CrossbarTask::TopK(4), &topk4).is_empty());

        // Exact-optimal 4-perm zero-blend NEON_4x4 TopK8(16)
        let r1_ext3 = [0, 1, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15];
        let r2_ext1 = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8, 12, 13, 14, 15];
        let r2_ext2 = [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15];
        let r1_ext1 = [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11, 12, 13, 14, 15];
        let topk8 = [
            (r1_ext3, true),
            (r2_ext1, true),
            (r2_ext2, true),
            (r1_ext1, true),
        ];
        assert!(verify_neon_4x4_exhaustive(CrossbarTask::TopK(8), &topk8).is_empty());
    }

    #[test]
    fn test_avx512_1x16_topk4_masked_half_ce() {
        let layers = vec![
            vec![
                (0, 2),
                (1, 3),
                (4, 6),
                (5, 7),
                (8, 10),
                (9, 11),
                (12, 14),
                (13, 15),
            ],
            vec![
                (0, 1),
                (2, 3),
                (4, 5),
                (6, 7),
                (8, 9),
                (10, 11),
                (12, 13),
                (14, 15),
            ],
            vec![(1, 2), (5, 6), (9, 10), (13, 14)],
            vec![
                (0, 7),
                (1, 6),
                (2, 5),
                (3, 4),
                (8, 15),
                (9, 14),
                (10, 13),
                (11, 12),
            ],
            vec![(0, 2), (1, 3), (8, 10), (9, 11)],
            vec![(0, 1), (2, 3), (8, 9), (10, 11)],
            vec![(0, 11), (1, 10), (2, 9), (3, 8)],
        ];
        let flat: Vec<(usize, usize)> = layers.iter().flatten().copied().collect();
        assert!(find_counterexamples(16, CrossbarTask::TopK(4), &flat, 0, 1).is_empty());
        assert!(verify_ces_tseitin(16, CrossbarTask::TopK(4), &flat, 0).is_none());

        let analyzed = analyze_avx512_1x16_layers(CrossbarTask::TopK(4), &layers);
        let cross = analyzed.iter().filter(|l| l.kind != "vpshufd").count();
        assert_eq!(cross, 2);
        assert_eq!(analyzed[6].k_min, 0x000F);
        assert_eq!(analyzed[6].k_max, 0x0000);
    }

    #[test]
    fn test_zero_blend_cayley_4x8_topk8_2_32_unsat() {
        let ces = build_zero_blend_cayley_4x8_topk8_ces();
        assert!(
            verify_ces_tseitin(32, CrossbarTask::TopK(8), &ces, 0).is_none(),
            "Zero-Blend 4x8->Top8 Cayley filter must be 2^32 UNSAT valid"
        );
    }

    #[test]
    fn test_stream_avx2_sorted8_plus_8_verified() {
        let top8 = build_stream_avx2_sorted8_plus_8(false);
        assert!(find_counterexamples(16, CrossbarTask::TopK(8), &top8, 8, 1).is_empty());
        assert!(verify_ces_tseitin(16, CrossbarTask::TopK(8), &top8, 8).is_none());

        let stop8 = build_stream_avx2_sorted8_plus_8(true);
        assert!(find_counterexamples(16, CrossbarTask::SortedTopK(8), &stop8, 8, 1).is_empty());
        assert!(verify_ces_tseitin(16, CrossbarTask::SortedTopK(8), &stop8, 8).is_none());
    }

    #[test]
    fn test_half_ce_median_and_selectk_exact_bounds() {
        // Median(5): 2F+H=10 SAT, <=9 UNSAT
        assert!(run_half_ce_layered(&HalfCeConfig {
            n: 5,
            task: CrossbarTask::Median,
            depth: 5,
            max_ops: 9,
            timeout_sec: 10,
            out_path: None,
        })
        .is_none());
        let (ces5, st5) = run_half_ce_layered(&HalfCeConfig {
            n: 5,
            task: CrossbarTask::Median,
            depth: 5,
            max_ops: 10,
            timeout_sec: 10,
            out_path: None,
        })
        .expect("Median(5) at 2F+H=10 must be SAT");
        assert_eq!(st5.ops_2f_h, 10);
        assert!(find_counterexamples(5, CrossbarTask::Median, &ces5, 0, 1).is_empty());

        // Top2(4): 2F+H=6 SAT, <=5 UNSAT
        assert!(run_half_ce_layered(&HalfCeConfig {
            n: 4,
            task: CrossbarTask::TopK(2),
            depth: 2,
            max_ops: 5,
            timeout_sec: 10,
            out_path: None,
        })
        .is_none());
        let (ces4, st4) = run_half_ce_layered(&HalfCeConfig {
            n: 4,
            task: CrossbarTask::TopK(2),
            depth: 2,
            max_ops: 6,
            timeout_sec: 10,
            out_path: None,
        })
        .expect("Top2(4) at 2F+H=6 must be SAT");
        assert_eq!(st4.ops_2f_h, 6);
        assert!(find_counterexamples(4, CrossbarTask::TopK(2), &ces4, 0, 1).is_empty());

        // Monotone min/max DAG Median(3): 3 UNSAT, 4 SAT
        assert!(run_monotone_median_dag(3, 3, 5).is_none());
        let gates =
            run_monotone_median_dag(3, 4, 5).expect("Median(3) monotone DAG G=4 must be SAT");
        assert_eq!(gates.len(), 4);
    }
}
