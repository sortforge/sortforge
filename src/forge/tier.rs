//! Two-Tier Shuffle-Minimal Network Synthesizer (`tier-forge`).
//!
//! Formally synthesizes and exhaustively verifies (2^N exhaustive or exact CaDiCaL Tseitin UNSAT)
//! comparator networks under real hardware two-tier communication cost models:
//!
//! 1. `simd-1reg`: Single SIMD vector (`L=8` AVX2, `L=16` AVX-512) minimizing BOTH total layers `D`
//!    and expensive cross-128b shuffles (`vpermd`, 3 cyc Port 5) vs cheap intra-128b `vpshufd` (1 cyc).
//! 2. `simd-2reg`: Two-register "Single-Shuffle Permutation Bus" (`2x4=8` NEON/SSE, `2x8=16` AVX2,
//!    `2x16=32` AVX-512): Round 0 does free vertical `min/max(r0, r1)` (0 shuffles); each subsequent
//!    round applies ONE `vpermd` to `r1` only + vertical directed `min/max` across all `L` lanes!
//!    Total shuffles for sorting ALL `2L` elements = `R - 1` (vs 19 in 2-reg AVX2 Bitonic!).
//! 3. `warp-tier`: GPU multi-item warp (`W` lanes x `M` regs/lane, e.g. `8x2=16`, `16x2=32`,
//!    `32x2=64`, `8x4=32`): alternates FREE in-lane `Sort_M` (0 shuffles) with ONE single
//!    `__shfl_xor_sync` selective cross-lane compare-exchange per round!

use crate::network::{pack_states_64, unpack_states_64};
use crate::sat::{FLit, Sat};
use std::fs;
use std::path::Path;
use std::time::Instant;

const BASIS_64: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

type Simd2Plan = (Vec<Vec<usize>>, Vec<u32>);
type WarpRound = (usize, u32, (usize, usize));

fn encode_exactly_one(sat: &mut Sat, vars: &[i32]) {
    sat.add_clause(vars);
    let m = vars.len();
    if m <= 10 {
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

fn encode_local_sort(
    sat: &mut Sat,
    w_lanes: usize,
    m: usize,
    local_ces: &[(usize, usize)],
    cur: &mut [FLit],
) {
    for w in 0..w_lanes {
        let base = w * m;
        for &(a, b) in local_ces {
            let va = cur[base + a];
            let vb = cur[base + b];
            let lo = match (va, vb) {
                (FLit::False, _) | (_, FLit::False) => FLit::False,
                (FLit::True, y) | (y, FLit::True) => y,
                _ => {
                    let v = FLit::Lit(sat.new_var());
                    sat.add_fclause(&[v.neg(), va]);
                    sat.add_fclause(&[v.neg(), vb]);
                    sat.add_fclause(&[v, va.neg(), vb.neg()]);
                    v
                }
            };
            let hi = match (va, vb) {
                (FLit::True, _) | (_, FLit::True) => FLit::True,
                (FLit::False, y) | (y, FLit::False) => y,
                _ => {
                    let v = FLit::Lit(sat.new_var());
                    sat.add_fclause(&[v, va.neg()]);
                    sat.add_fclause(&[v, vb.neg()]);
                    sat.add_fclause(&[v.neg(), va, vb]);
                    v
                }
            };
            cur[base + a] = lo;
            cur[base + b] = hi;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TierTask {
    Sort,
    TopK(usize),       // Unordered K smallest in wires 0..K
    SortedTopK(usize), // Sorted ascending K smallest in wires 0..K
}

impl TierTask {
    pub fn parse(s: &str) -> Self {
        if s == "sort" {
            return TierTask::Sort;
        }
        if let Some(r) = s.strip_prefix("topk:") {
            return TierTask::TopK(r.parse().expect("invalid topk:K"));
        }
        if let Some(r) = s.strip_prefix("sorted-topk:") {
            return TierTask::SortedTopK(r.parse().expect("invalid sorted-topk:K"));
        }
        panic!("unknown tier task: {s} (use sort | topk:K | sorted-topk:K)");
    }

    pub fn label(self) -> String {
        match self {
            TierTask::Sort => "sort".into(),
            TierTask::TopK(k) => format!("topk{k}"),
            TierTask::SortedTopK(k) => format!("stopk{k}"),
        }
    }

    #[inline(always)]
    pub fn check_output(self, n: usize, x: u64, y: u64) -> bool {
        let zeros = n - x.count_ones() as usize;
        match self {
            TierTask::Sort => {
                let ones = n - zeros;
                let want = if ones == 0 {
                    0u64
                } else if ones == 64 {
                    u64::MAX
                } else {
                    ((1u64 << ones) - 1) << zeros
                };
                y == want
            }
            TierTask::TopK(k) => {
                let k_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                let zeros_in_k = k - (y & k_mask).count_ones() as usize;
                zeros_in_k == zeros.min(k)
            }
            TierTask::SortedTopK(k) => {
                let wz = zeros.min(k);
                let wo = k - wz;
                let want = if wo == 0 {
                    0u64
                } else {
                    ((1u64 << wo) - 1) << wz
                };
                let k_mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                (y & k_mask) == want
            }
        }
    }

    pub fn encode_postcond(self, n: usize, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let zeros = n - x.count_ones() as usize;
        match self {
            TierTask::Sort => {
                for i in 0..n {
                    let lit = if i < zeros { out_w[i].neg() } else { out_w[i] };
                    sat.add_fclause(&[lit]);
                }
            }
            TierTask::TopK(k) => {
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
            TierTask::SortedTopK(k) => {
                let wz = zeros.min(k);
                for i in 0..k {
                    let lit = if i < wz { out_w[i].neg() } else { out_w[i] };
                    sat.add_fclause(&[lit]);
                }
            }
        }
    }
}

/// Exact CaDiCaL Tseitin verifier for ANY monotone 2-input CE sequence on `N <= 64` wires.
/// Returns `None` if PROVEN VALID on all `2^N` inputs, or `Some(failing_input)` otherwise.
fn verify_ces_tseitin(n: usize, task: TierTask, ces: &[(usize, usize)]) -> Option<u64> {
    let mut sat = Sat::new(60_000);
    let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    let mut w = inputs.clone();
    for &(lo, hi) in ces {
        let a = w[lo];
        let b = w[hi];
        if a == b {
            continue;
        }
        let v_lo = sat.new_var();
        let v_hi = sat.new_var();
        sat.add_clause(&[-v_lo, a]);
        sat.add_clause(&[-v_lo, b]);
        sat.add_clause(&[-a, -b, v_lo]);
        sat.add_clause(&[-a, v_hi]);
        sat.add_clause(&[-b, v_hi]);
        sat.add_clause(&[-v_hi, a, b]);
        w[lo] = v_lo;
        w[hi] = v_hi;
    }

    // Assert output VIOLATES `task`!
    match task {
        TierTask::Sort => {
            // Violation: exists i in 0..n-1 with w[i] = 1 and w[i+1] = 0
            let mut viol = Vec::with_capacity(n - 1);
            for i in 0..(n - 1) {
                let b = sat.new_var();
                sat.add_clause(&[-b, w[i]]);
                sat.add_clause(&[-b, -w[i + 1]]);
                viol.push(b);
            }
            sat.add_clause(&viol);
        }
        TierTask::TopK(k) => {
            // Violation: exists i in 0..k with w[i]=1 AND j in k..n with w[j]=0
            // (since network preserves 1-count, that's exact iff 0..k does not hold K smallest!)
            let any_one_in_k = sat.new_var();
            let mut cl1 = vec![-any_one_in_k];
            for i in 0..k {
                cl1.push(w[i]);
            }
            sat.add_clause(&cl1);
            sat.add_clause(&[any_one_in_k]);

            let any_zero_outside = sat.new_var();
            let mut cl2 = vec![-any_zero_outside];
            for j in k..n {
                cl2.push(-w[j]);
            }
            sat.add_clause(&cl2);
            sat.add_clause(&[any_zero_outside]);
        }
        TierTask::SortedTopK(k) => {
            // Violation: EITHER not TopK(k) OR exists i in 0..k-1 with w[i]=1, w[i+1]=0.
            let mut viol = Vec::new();
            // Sortedness inside 0..k
            for i in 0..(k.saturating_sub(1)) {
                let b = sat.new_var();
                sat.add_clause(&[-b, w[i]]);
                sat.add_clause(&[-b, -w[i + 1]]);
                viol.push(b);
            }
            // Partition violation: (exists i<k: w[i]=1) & (exists j>=k: w[j]=0)
            let p_viol = sat.new_var();
            let mut cl1 = vec![-p_viol];
            for i in 0..k {
                cl1.push(w[i]);
            }
            sat.add_clause(&cl1);
            let mut cl2 = vec![-p_viol];
            for j in k..n {
                cl2.push(-w[j]);
            }
            sat.add_clause(&cl2);
            viol.push(p_viol);
            sat.add_clause(&viol);
        }
    }

    let res = sat.solve();
    if res == 20 {
        return None; // PROVEN VALID on all 2^N inputs!
    }
    if res == 10 {
        let mut x = 0u64;
        for (i, &v) in inputs.iter().enumerate() {
            if sat.val_true(v) {
                x |= 1u64 << i;
            }
        }
        return Some(x);
    }
    panic!("Tseitin verifier timed out (res={res})");
}

/// Bit-parallel 64-lane bad-lane mask for `TierTask` (0..k holds K smallest elements).
#[inline]
fn check_tier_bad_64(n: usize, task: TierTask, wires: &[u64; 64], valid: u64) -> u64 {
    let bad = match task {
        TierTask::Sort => {
            let mut acc = 0u64;
            for i in 0..(n - 1) {
                acc |= wires[i] & !wires[i + 1];
            }
            acc
        }
        TierTask::TopK(k) => {
            let mut any_in_k = 0u64;
            for &w in &wires[..k] {
                any_in_k |= w;
            }
            let mut all_out_one = !0u64;
            for &w in &wires[k..n] {
                all_out_one &= w;
            }
            any_in_k & !all_out_one
        }
        TierTask::SortedTopK(k) => {
            let mut any_in_k = 0u64;
            for &w in &wires[..k] {
                any_in_k |= w;
            }
            let mut all_out_one = !0u64;
            for &w in &wires[k..n] {
                all_out_one &= w;
            }
            let mut acc = any_in_k & !all_out_one;
            for i in 0..k.saturating_sub(1) {
                acc |= wires[i] & !wires[i + 1];
            }
            acc
        }
    };
    bad & valid
}

/// Deterministic pseudo-random xorshift64 for fast CEGIS sampling before exact Tseitin proof.
fn sample_counterexamples(
    n: usize,
    task: TierTask,
    ces: &[(usize, usize)],
    max_found: usize,
) -> Vec<u64> {
    if n <= 16 {
        // Exhaustive 64-way bit-parallel SWAR scan using compile-time basis masks!
        let mut bad = Vec::new();
        let mut wires = [0u64; 64];
        if n < 6 {
            let valid = (1u64 << (1usize << n)) - 1;
            for (w, slot) in wires.iter_mut().enumerate().take(n) {
                *slot = BASIS_64[w] & valid;
            }
            for &(lo, hi) in ces {
                let a = wires[lo];
                let b = wires[hi];
                wires[lo] = a & b;
                wires[hi] = a | b;
            }
            let mut bm = check_tier_bad_64(n, task, &wires, valid);
            while bm != 0 && bad.len() < max_found {
                let lane = bm.trailing_zeros() as u64;
                bm &= bm - 1;
                bad.push(lane);
            }
        } else {
            let hi_count = 1u64 << (n - 6);
            for hi in 0..hi_count {
                wires[..6].copy_from_slice(&BASIS_64);
                for w in 6..n {
                    wires[w] = if ((hi >> (w - 6)) & 1) != 0 { !0u64 } else { 0 };
                }
                for &(lo, hi_w) in ces {
                    let a = wires[lo];
                    let b = wires[hi_w];
                    wires[lo] = a & b;
                    wires[hi_w] = a | b;
                }
                let mut bm = check_tier_bad_64(n, task, &wires, !0u64);
                while bm != 0 && bad.len() < max_found {
                    let lane = bm.trailing_zeros() as u64;
                    bm &= bm - 1;
                    bad.push((hi << 6) | lane);
                }
                if bad.len() >= max_found {
                    break;
                }
            }
        }
        return bad;
    }

    // For N > 16: fast 64-way SWAR random sampling (using 64x64 bit-matrix transpose), then exact Tseitin oracle!
    let mut bad = Vec::new();
    let mut rng = 0x9e3779b97f4a7c15u64 ^ (ces.len() as u64);
    let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut wires = [0u64; 64];
    let mut outs = [0u64; 64];
    for _ in 0..256 {
        let mut xs = [0u64; 64];
        for slot in &mut xs {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            *slot = rng & mask;
        }
        pack_states_64(n, &xs, &mut wires);
        for &(lo, hi) in ces {
            let a = wires[lo];
            let b = wires[hi];
            wires[lo] = a & b;
            wires[hi] = a | b;
        }
        let bm = check_tier_bad_64(n, task, &wires, !0u64);
        if bm != 0 {
            unpack_states_64(n, 64, &wires, &mut outs);
            let mut m = bm;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                if !task.check_output(n, xs[b], outs[b]) {
                    bad.push(xs[b]);
                    if bad.len() >= max_found {
                        return bad;
                    }
                }
            }
        }
    }
    if !bad.is_empty() {
        return bad;
    }
    if let Some(cex) = verify_ces_tseitin(n, task, ces) {
        bad.push(cex);
    }
    bad
}

// ============================================================================
// MODE 1: `simd-1reg` (L=8 AVX2, L=16 AVX-512)
// Minimizing cross-128b shuffles (`vpermd`) vs cheap intra-128b `vpshufd`!
// ============================================================================

/// All 10 involutions on 4 elements (3 pairs/fixed points) corresponding to `vpshufd` imm8!
/// Returns `(perm4, imm8)` where lane `i` reads from `perm4[i]` and `perm4[perm4[i]] == i`.
fn vpshufd_involutions() -> Vec<([usize; 4], u8)> {
    // Non-identity involutions on {0,1,2,3}:
    // 6 single transpositions + 3 double transpositions = 9 involutions!
    let perms: [[usize; 4]; 9] = [
        [1, 0, 2, 3], // swap (0,1)
        [2, 1, 0, 3], // swap (0,2)
        [3, 1, 2, 0], // swap (0,3)
        [0, 2, 1, 3], // swap (1,2)
        [0, 3, 2, 1], // swap (1,3)
        [0, 1, 3, 2], // swap (2,3)
        [1, 0, 3, 2], // swap (0,1),(2,3)
        [2, 3, 0, 1], // swap (0,2),(1,3)
        [3, 2, 1, 0], // swap (0,3),(1,2)
    ];
    perms
        .iter()
        .map(|&p| {
            let imm = (p[0] | (p[1] << 2) | (p[2] << 4) | (p[3] << 6)) as u8;
            (p, imm)
        })
        .collect()
}

pub struct Simd1RegConfig {
    pub lanes: usize, // 8 (AVX2) or 16 (AVX-512)
    pub task: TierTask,
    pub depth: usize,
    pub max_cross: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

pub fn run_simd_1reg(cfg: Simd1RegConfig) -> bool {
    let n = cfg.lanes;
    assert!(
        n == 8 || n == 16,
        "simd-1reg supports L=8 (AVX2) or L=16 (AVX-512)"
    );
    let d = cfg.depth;
    let t0 = Instant::now();
    eprintln!(
        "[tier-forge simd-1reg] L={n} task={} D={d} max_cross={}",
        cfg.task.label(),
        cfg.max_cross
    );

    let intra_invs = vpshufd_involutions();
    let mut sat = Sat::new(cfg.timeout_sec * 1000);

    // Per layer l:
    //   g[l][i][j] (i != j): directed CE putting min on i, max on j.
    //   idle[l][w]: wire w untouched.
    //   is_cross[l]: true if layer l uses cross-128b `vpermd`, false if it uses uniform `vpshufd`!
    //   intra_sel[l][k]: if !is_cross[l], selects which of the 9 `vpshufd` involutions is active
    //     across ALL 128-bit lanes identically!
    let mut g_var = vec![vec![vec![0i32; n]; n]; d];
    let mut idle_var = vec![vec![0i32; n]; d];
    let mut is_cross = vec![0i32; d];

    for l in 0..d {
        is_cross[l] = sat.new_var();
        let mut intra_sel = Vec::with_capacity(intra_invs.len());
        for _ in 0..intra_invs.len() {
            intra_sel.push(sat.new_var());
        }
        // Exactly one of {is_cross[l]} U intra_sel[l]
        let mut all_modes = vec![is_cross[l]];
        all_modes.extend_from_slice(&intra_sel);
        sat.add_clause(&all_modes);
        for a in 0..all_modes.len() {
            for b in (a + 1)..all_modes.len() {
                sat.add_clause(&[-all_modes[a], -all_modes[b]]);
            }
        }

        for i in 0..n {
            for j in 0..n {
                if i != j {
                    g_var[l][i][j] = sat.new_var();
                }
            }
        }
        // At-most-one incident gate per wire + idle var
        for w in 0..n {
            let id = sat.new_var();
            idle_var[l][w] = id;
            let mut inc = vec![id];
            for other in 0..n {
                if other != w {
                    inc.push(g_var[l][w][other]);
                    inc.push(g_var[l][other][w]);
                }
            }
            encode_exactly_one(&mut sat, &inc);
        }

        // If intra_sel[k] is chosen, ONLY pairs (base + a, base + perm[a]) are permitted!
        for (ki, &(perm, _)) in intra_invs.iter().enumerate() {
            let sv = intra_sel[ki];
            for i in 0..n {
                let blk = i / 4;
                let off = i % 4;
                let partner = blk * 4 + perm[off];
                for j in 0..n {
                    if i != j && j != partner {
                        sat.add_clause(&[-sv, -g_var[l][i][j]]);
                    }
                }
                if partner == i {
                    sat.add_clause(&[-sv, idle_var[l][i]]);
                }
            }
        }
    }

    // Cardinality bound: sum(is_cross) <= max_cross
    if cfg.max_cross < d {
        if cfg.max_cross == 0 {
            for &cv in &is_cross {
                sat.add_clause(&[-cv]);
            }
        } else {
            let col = sat.build_sinz_counter(&is_cross, cfg.max_cross + 1);
            if col.len() > cfg.max_cross {
                sat.add_clause(&[-col[cfg.max_cross]]);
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
            for w in 0..n {
                let id = FLit::Lit(idle_var[l][w]);
                sat.add_fclause(&[id.neg(), nxt[w].neg(), cur[w]]);
                sat.add_fclause(&[id.neg(), nxt[w], cur[w].neg()]);
                for other in 0..n {
                    if other == w {
                        continue;
                    }
                    sat.encode_imp_and(FLit::Lit(g_var[l][w][other]), nxt[w], cur[w], cur[other]);
                    sat.encode_imp_or(FLit::Lit(g_var[l][other][w]), nxt[w], cur[w], cur[other]);
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(n, sat, x, &cur);
    };

    // Seed examples (keep initial CEGIS seed set lean for fast early solves!)
    let mut seeds = Vec::new();
    let mut rng = 0x123456789abcdefu64;
    let n_init = if n == 8 { 28 } else { 36 };
    for _ in 0..n_init {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & ((1u64 << n) - 1);
        if x != 0 && x != ((1u64 << n) - 1) {
            seeds.push(x);
        }
    }
    for i in 0..n.min(8) {
        seeds.push(1u64 << i);
    }
    seeds.sort_unstable();
    seeds.dedup();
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
                "[tier-forge simd-1reg L={n} {} D={d} C<={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                cfg.max_cross,
                t0.elapsed().as_secs_f64()
            );
            return false;
        }
        if res != 10 {
            eprintln!(
                "[tier-forge simd-1reg L={n} {} D={d} C<={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                cfg.max_cross,
                t0.elapsed().as_secs_f64()
            );
            return false;
        }

        let mut layers: Vec<Vec<(usize, usize)>> = Vec::with_capacity(d);
        let mut flat_ces = Vec::new();
        let mut cross_flags = Vec::with_capacity(d);
        for l in 0..d {
            cross_flags.push(sat.val_true(is_cross[l]));
            let mut ly = Vec::new();
            for i in 0..n {
                for j in 0..n {
                    if i != j && sat.val_true(g_var[l][i][j]) {
                        ly.push((i, j));
                        flat_ces.push((i, j));
                    }
                }
            }
            layers.push(ly);
        }
        let cex = sample_counterexamples(n, cfg.task, &flat_ces, 16);
        if cex.is_empty() {
            let n_cross: usize = cross_flags.iter().filter(|&&c| c).count();
            let n_intra = d - n_cross;
            eprintln!(
                "[tier-forge simd-1reg L={n} {} D={d}] VERIFIED ALL 2^{n}! cross_vpermd={n_cross} intra_vpshufd={n_intra} CEs={} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                flat_ces.len(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_simd_1reg_json(Path::new(path), n, cfg.task, &layers, &cross_flags);
            }
            return true;
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
        total_ex += cex.len();
    }
}

fn save_simd_1reg_json(
    path: &Path,
    n: usize,
    task: TierTask,
    layers: &[Vec<(usize, usize)>],
    cross_flags: &[bool],
) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let n_cross: usize = cross_flags.iter().filter(|&&c| c).count();
    let total_ces: usize = layers.iter().map(|l| l.len()).sum();
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"simd-1reg\",\n");
    s.push_str(&format!("  \"lanes\": {n},\n"));
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"depth\": {},\n", layers.len()));
    s.push_str(&format!("  \"cross_vpermd\": {n_cross},\n"));
    s.push_str(&format!(
        "  \"intra_vpshufd\": {},\n",
        layers.len() - n_cross
    ));
    s.push_str(&format!("  \"ces\": {total_ces},\n"));
    s.push_str("  \"layers\": [\n");
    for (li, ly) in layers.iter().enumerate() {
        let kind = if cross_flags[li] { "vpermd" } else { "vpshufd" };
        let mut perm: Vec<usize> = (0..n).collect();
        let mut blend_max = 0u32;
        for &(lo, hi) in ly {
            perm[lo] = hi;
            perm[hi] = lo;
            blend_max |= 1u32 << hi;
        }
        let pairs: Vec<String> = ly.iter().map(|&(a, b)| format!("[{a},{b}]")).collect();
        let comma = if li + 1 < layers.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"kind\": \"{kind}\", \"perm\": {perm:?}, \"blend_max_mask\": \"0x{blend_max:x}\", \"ces\": [{}]}}{comma}\n",
            pairs.join(",")
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write simd-1reg JSON");
}

// ============================================================================
// MODE 2: `simd-2reg` (2 x L: 2x4=8 NEON, 2x8=16 AVX2, 2x16=32 AVX-512)
// "Single-Shuffle Permutation Bus":
//   Round 0: r0, r1 = min(r0, r1), max(r0, r1)              [0 shuffles, 0 blends!]
//   Round t (1..R-1):
//     r1_p[i] = r1[perm_t[i]]                               [1 SINGLE vpermd!]
//     lo = min(r0, r1_p); hi = max(r0, r1_p);               [vertical, 0 shuffles!]
//     r0[i], r1[i] = dir[t][i] ? (hi[i], lo[i]) : (lo[i], hi[i])
//   Total shuffles for ALL 2L elements = R - 1 !!
// ============================================================================

pub struct Simd2RegConfig {
    pub lanes: usize, // 4 (N=8), 8 (N=16 AVX2), 16 (N=32 AVX-512)
    pub task: TierTask,
    pub rounds: usize,      // Total vertical rounds R (shuffles = R - 1)
    pub scan_trials: usize, // If >0, parallel fixed-perm scan over hardware-native {xor,rot} perms!
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Hardware-native permutation pool for `simd-2reg --scan`:
/// XOR butterflies `i^m` (m=1..L-1; note m=1,2,3 are 1-cycle `vpshufd`!) + cyclic shifts `rot(k)`
/// + reverse + pair-swaps. Every single one is 1 `vpermd` (or 1-cycle `vpshufd`)!
fn simd2_perm_pool(l: usize) -> Vec<Vec<usize>> {
    let mut pool: Vec<Vec<usize>> = Vec::new();
    for m in 1..l {
        pool.push((0..l).map(|i| i ^ m).collect());
    }
    for k in 1..l {
        let p: Vec<usize> = (0..l).map(|i| (i + k) % l).collect();
        if !pool.contains(&p) {
            pool.push(p);
        }
    }
    // Bit-reversal and half-reverse
    let rev: Vec<usize> = (0..l).map(|i| l - 1 - i).collect();
    if !pool.contains(&rev) {
        pool.push(rev);
    }
    if l == 8 {
        // Perfect shuffle (interleave low/high halves) & inverse
        pool.push(vec![0, 4, 1, 5, 2, 6, 3, 7]);
        pool.push(vec![0, 2, 4, 6, 1, 3, 5, 7]);
        pool.push(vec![1, 2, 3, 4, 5, 6, 7, 0]);
        // Adjacent odd-even shift
        pool.push(vec![0, 2, 1, 4, 3, 6, 5, 7]);
    }
    pool.sort();
    pool.dedup();
    pool
}

/// Ultra-fast CEGIS solver for `simd-2reg` with FIXED permutation schedule `perms[0..R]`.
/// Only `(R - 2) * L` direction variables exist in the entire SAT problem — solves in ~20ms!
fn solve_simd2_fixed_perms(
    l: usize,
    task: TierTask,
    perms: &[Vec<usize>],
    timeout_ms: u64,
) -> Option<Vec<u32>> {
    let n = 2 * l;
    let r = perms.len();
    let t0 = Instant::now();
    let mut sat = Sat::new(timeout_ms);
    let mut dir_var = vec![vec![0i32; l]; r];
    for t in 1..r {
        for i in 0..l {
            dir_var[t][i] = sat.new_var();
        }
        if t == r - 1 && task == TierTask::Sort {
            for i in 0..l {
                sat.add_clause(&[-dir_var[t][i]]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut r0: Vec<FLit> = Vec::with_capacity(l);
        let mut r1: Vec<FLit> = Vec::with_capacity(l);
        for i in 0..l {
            let a = ((x >> i) & 1) != 0;
            let b = ((x >> (l + i)) & 1) != 0;
            r0.push(if a && b { FLit::True } else { FLit::False });
            r1.push(if a || b { FLit::True } else { FLit::False });
        }
        for t in 1..r {
            let perm = &perms[t];
            let mut nr0 = Vec::with_capacity(l);
            let mut nr1 = Vec::with_capacity(l);
            for i in 0..l {
                let a = r0[i];
                let b = r1[perm[i]];
                if a == b {
                    nr0.push(a);
                    nr1.push(b);
                    continue;
                }
                if t == r - 1 && task == TierTask::Sort {
                    let lo = match (a, b) {
                        (FLit::False, _) | (_, FLit::False) => FLit::False,
                        (FLit::True, y) | (y, FLit::True) => y,
                        _ => {
                            let v = FLit::Lit(sat.new_var());
                            sat.add_fclause(&[v.neg(), a]);
                            sat.add_fclause(&[v.neg(), b]);
                            sat.add_fclause(&[v, a.neg(), b.neg()]);
                            v
                        }
                    };
                    let hi = match (a, b) {
                        (FLit::True, _) | (_, FLit::True) => FLit::True,
                        (FLit::False, y) | (y, FLit::False) => y,
                        _ => {
                            let v = FLit::Lit(sat.new_var());
                            sat.add_fclause(&[v, a.neg()]);
                            sat.add_fclause(&[v, b.neg()]);
                            sat.add_fclause(&[v.neg(), a, b]);
                            v
                        }
                    };
                    nr0.push(lo);
                    nr1.push(hi);
                } else {
                    let d = FLit::Lit(dir_var[t][i]);
                    match (a, b) {
                        (FLit::False, FLit::True) | (FLit::True, FLit::False) => {
                            nr0.push(d);
                            nr1.push(d.neg());
                        }
                        _ => {
                            let o0 = FLit::Lit(sat.new_var());
                            let o1 = FLit::Lit(sat.new_var());
                            sat.encode_imp_or(d, o0, a, b);
                            sat.encode_imp_and(d.neg(), o0, a, b);
                            sat.encode_imp_and(d, o1, a, b);
                            sat.encode_imp_or(d.neg(), o1, a, b);
                            nr0.push(o0);
                            nr1.push(o1);
                        }
                    }
                }
            }
            r0 = nr0;
            r1 = nr1;
        }
        let mut out_w = Vec::with_capacity(n);
        out_w.extend_from_slice(&r0);
        out_w.extend_from_slice(&r1);
        task.encode_postcond(n, sat, x, &out_w);
    };

    let mut rng = 0xfeedfacecafebeefu64;
    let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut seeds = Vec::new();
    for _ in 0..32 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & mask;
        if x != 0 && x != mask {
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
        if elapsed >= timeout_ms {
            return None;
        }
        sat.set_timeout_ms((timeout_ms - elapsed).max(10));
        if sat.solve() != 10 {
            return None;
        }
        let mut dirs = vec![0u32; r];
        for t in 1..r {
            let mut dm = 0u32;
            for i in 0..l {
                if sat.val_true(dir_var[t][i]) {
                    dm |= 1u32 << i;
                }
            }
            dirs[t] = dm;
        }
        let cex = verify_simd_2reg(l, task, perms, &dirs, 16);
        if cex.is_empty() {
            return Some(dirs);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
    }
}

fn scan_simd_2reg(cfg: &Simd2RegConfig) -> bool {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    let l = cfg.lanes;
    let n = 2 * l;
    let r = cfg.rounds;
    let pool = simd2_perm_pool(l);
    let t0 = Instant::now();
    eprintln!(
        "[tier-forge simd-2reg-scan] 2x{l}={n} task={} R={r} shfl={} pool={} trials={}",
        cfg.task.label(),
        r - 1,
        pool.len(),
        cfg.scan_trials
    );

    let found = Arc::new(AtomicBool::new(false));
    let tried = Arc::new(AtomicUsize::new(0));
    let winner: Arc<Mutex<Option<Simd2Plan>>> = Arc::new(Mutex::new(None));
    let nthreads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(8);

    std::thread::scope(|s| {
        for tid in 0..nthreads {
            let found = Arc::clone(&found);
            let tried = Arc::clone(&tried);
            let winner = Arc::clone(&winner);
            let pool = pool.clone();
            let task = cfg.task;
            let trials = cfg.scan_trials;
            let timeout_sec = cfg.timeout_sec;
            s.spawn(move || {
                let mut rng =
                    0x517cc1b727220a95u64 ^ (tid as u64 + 1).wrapping_mul(0x94d049bb133111eb);
                let id: Vec<usize> = (0..l).collect();
                while !found.load(Ordering::Relaxed)
                    && t0.elapsed().as_secs() < timeout_sec
                {
                    let idx = tried.fetch_add(1, Ordering::Relaxed);
                    if idx >= trials {
                        break;
                    }
                    let mut perms = Vec::with_capacity(r);
                    perms.push(id.clone());
                    // Try high-leverage structured schedules first, then random!
                    match idx {
                        0 => {
                            // Pure cyclic shift rot(1): ONE constant mask register!
                            let p: Vec<usize> = (0..l).map(|i| (i + 1) % l).collect();
                            for _ in 1..r { perms.push(p.clone()); }
                        }
                        1 => {
                            // Alternating rot(1), rot(3)
                            let p1: Vec<usize> = (0..l).map(|i| (i + 1) % l).collect();
                            let p3: Vec<usize> = (0..l).map(|i| (i + 3) % l).collect();
                            for t in 1..r { perms.push(if t % 2 == 1 { p1.clone() } else { p3.clone() }); }
                        }
                        2 => {
                            // Pure Stone perfect-shuffle!
                            let p: Vec<usize> = (0..l).map(|i| (i / 2) + (i % 2) * (l / 2)).collect();
                            for _ in 1..r { perms.push(p.clone()); }
                        }
                        3 => {
                            // Periodic XOR hypercube [1, 2, 4, ..., L-1] (mostly 1-cycle vpshufd!)
                            let mut ms = Vec::new();
                            let mut b = 1;
                            while b < l { ms.push(b); b <<= 1; }
                            ms.push(l - 1);
                            for t in 1..r {
                                let m = ms[(t - 1) % ms.len()];
                                perms.push((0..l).map(|i| i ^ m).collect());
                            }
                        }
                        4 => {
                            // Reverse + hypercube [L-1, 1, 2, 4, ...]
                            let mut ms = vec![l - 1];
                            let mut b = 1;
                            while b < l { ms.push(b); b <<= 1; }
                            for t in 1..r {
                                let m = ms[(t - 1) % ms.len()];
                                perms.push((0..l).map(|i| i ^ m).collect());
                            }
                        }
                        5 => {
                            // Half-swap + intra-128b vpshufd cycle
                            let ms = match l {
                                4 => vec![1, 2, 3, 1, 2, 3],
                                8 => vec![1, 2, 4, 3, 7, 1, 2, 4],
                                _ => vec![1, 2, 4, 8, 15],
                            };
                            for t in 1..r {
                                let m = ms[(t - 1) % ms.len()];
                                perms.push((0..l).map(|i| i ^ m).collect());
                            }
                        }
                        6 => {
                            // Reverse + rot(1) alternating
                            let prev: Vec<usize> = (0..l).map(|i| l - 1 - i).collect();
                            let prot: Vec<usize> = (0..l).map(|i| (i + 1) % l).collect();
                            for t in 1..r { perms.push(if t % 2 == 1 { prev.clone() } else { prot.clone() }); }
                        }
                        7 => {
                            // Bitonic-style XOR schedule
                            let ms = match l {
                                4 => vec![1, 2, 1, 3, 2, 1, 3, 2, 1],
                                8 => vec![1, 2, 1, 4, 2, 1, 7, 4, 2, 1, 7, 4, 2, 1],
                                _ => vec![1, 2, 1, 4, 2, 1, 8, 4, 2, 1, 15, 8, 4, 2, 1],
                            };
                            for t in 1..r {
                                let m = ms[(t - 1) % ms.len()];
                                perms.push((0..l).map(|i| i ^ m).collect());
                            }
                        }
                        _ => {
                            for _ in 1..r {
                                rng ^= rng << 13;
                                rng ^= rng >> 7;
                                rng ^= rng << 17;
                                perms.push(pool[(rng as usize) % pool.len()].clone());
                            }
                        }
                    }
                    let budget = if idx < 8 { 12_000 } else { 5_000 };
                    let rem_ms = timeout_sec
                        .saturating_sub(t0.elapsed().as_secs())
                        .saturating_mul(1000)
                        .min(budget);
                    if rem_ms < 50 {
                        break;
                    }
                    if let Some(dirs) = solve_simd2_fixed_perms(l, task, &perms, rem_ms) {
                        if !found.swap(true, Ordering::SeqCst) {
                            let nb: usize = dirs.iter().filter(|&&m| m != 0).count();
                            eprintln!(
                                "[tier-forge simd-2reg-scan 2x{l}={n} {} R={r} shfl={}] FOUND & VERIFIED ALL 2^{n}! blends={nb} (trial #{idx}, {:.2}s)",
                                task.label(),
                                r - 1,
                                t0.elapsed().as_secs_f64()
                            );
                            *winner.lock().unwrap() = Some((perms, dirs));
                        }
                        break;
                    }
                }
            });
        }
    });

    if let Some((perms, dirs)) = winner.lock().unwrap().take() {
        if let Some(ref path) = cfg.out_path {
            save_simd_2reg_json(Path::new(path), l, cfg.task, &perms, &dirs);
        }
        return true;
    }
    eprintln!(
        "[tier-forge simd-2reg-scan 2x{l}={n} {} R={r} shfl={}] no hit in {} trials ({:.2}s)",
        cfg.task.label(),
        r - 1,
        tried.load(Ordering::Relaxed),
        t0.elapsed().as_secs_f64()
    );
    false
}

pub fn run_simd_2reg(cfg: Simd2RegConfig) -> bool {
    if cfg.scan_trials > 0 {
        return scan_simd_2reg(&cfg);
    }
    let l = cfg.lanes;
    let n = 2 * l;
    let r = cfg.rounds;
    assert!(r >= 2, "rounds must be >= 2");
    let t0 = Instant::now();
    eprintln!(
        "[tier-forge simd-2reg] 2x{l}={n} task={} rounds={r} shuffles={}",
        cfg.task.label(),
        r - 1
    );

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    // For each round t in 1..r:
    //   p[t][i][j]: lane i of r1_p reads from lane j of r1 (bijective permutation matrix!)
    //   dir[t][i]: 0 -> (r0=min, r1=max), 1 -> (r0=max, r1=min)
    // Symmetry breaking:
    //   - Round 0 has perm = id, dir = 0 (WLOG!)
    //   - Final round (if Sort) has dir = 0 (necessary for r0[i] <= r1[i]!)
    let mut p_var = vec![vec![vec![0i32; l]; l]; r];
    let mut dir_var = vec![vec![0i32; l]; r];

    for t in 1..r {
        for i in 0..l {
            for j in 0..l {
                p_var[t][i][j] = sat.new_var();
            }
            dir_var[t][i] = sat.new_var();
        }
        // Bijection constraints: each row has exactly 1 true, each col has exactly 1 true.
        for i in 0..l {
            sat.add_clause(&p_var[t][i]);
            for j1 in 0..l {
                for j2 in (j1 + 1)..l {
                    sat.add_clause(&[-p_var[t][i][j1], -p_var[t][i][j2]]);
                }
            }
        }
        for j in 0..l {
            let col: Vec<i32> = (0..l).map(|i| p_var[t][i][j]).collect();
            sat.add_clause(&col);
            for i1 in 0..l {
                for i2 in (i1 + 1)..l {
                    sat.add_clause(&[-col[i1], -col[i2]]);
                }
            }
        }
        if t == r - 1 && cfg.task == TierTask::Sort {
            for i in 0..l {
                sat.add_clause(&[-dir_var[t][i]]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        // Wire 0..l = r0[0..l], wire l..2l = r1[0..l]
        // Round 0 (fixed): r0'[i] = min(r0[i], r1[i]), r1'[i] = max(r0[i], r1[i])
        let mut r0: Vec<FLit> = Vec::with_capacity(l);
        let mut r1: Vec<FLit> = Vec::with_capacity(l);
        for i in 0..l {
            let a = ((x >> i) & 1) != 0;
            let b = ((x >> (l + i)) & 1) != 0;
            r0.push(if a && b { FLit::True } else { FLit::False });
            r1.push(if a || b { FLit::True } else { FLit::False });
        }

        for t in 1..r {
            // 1) Permuted r1: r1p[i] = r1[perm[i]]
            let mut r1p: Vec<FLit> = Vec::with_capacity(l);
            for i in 0..l {
                let vp = FLit::Lit(sat.new_var());
                for j in 0..l {
                    let pv = FLit::Lit(p_var[t][i][j]);
                    sat.add_fclause(&[pv.neg(), vp.neg(), r1[j]]);
                    sat.add_fclause(&[pv.neg(), vp, r1[j].neg()]);
                }
                r1p.push(vp);
            }
            // 2) Vertical min/max + directed blend
            let mut nr0: Vec<FLit> = Vec::with_capacity(l);
            let mut nr1: Vec<FLit> = Vec::with_capacity(l);
            for i in 0..l {
                let lo = FLit::Lit(sat.new_var());
                let hi = FLit::Lit(sat.new_var());
                let a = r0[i];
                let b = r1p[i];
                // lo = a & b
                sat.add_fclause(&[lo.neg(), a]);
                sat.add_fclause(&[lo.neg(), b]);
                sat.add_fclause(&[lo, a.neg(), b.neg()]);
                // hi = a | b
                sat.add_fclause(&[hi, a.neg()]);
                sat.add_fclause(&[hi, b.neg()]);
                sat.add_fclause(&[hi.neg(), a, b]);

                if t == r - 1 && cfg.task == TierTask::Sort {
                    nr0.push(lo);
                    nr1.push(hi);
                } else {
                    let d = FLit::Lit(dir_var[t][i]);
                    let o0 = FLit::Lit(sat.new_var());
                    let o1 = FLit::Lit(sat.new_var());
                    // !d -> o0 == lo, o1 == hi; d -> o0 == hi, o1 == lo
                    sat.add_fclause(&[d, o0.neg(), lo]);
                    sat.add_fclause(&[d, o0, lo.neg()]);
                    sat.add_fclause(&[d, o1.neg(), hi]);
                    sat.add_fclause(&[d, o1, hi.neg()]);
                    sat.add_fclause(&[d.neg(), o0.neg(), hi]);
                    sat.add_fclause(&[d.neg(), o0, hi.neg()]);
                    sat.add_fclause(&[d.neg(), o1.neg(), lo]);
                    sat.add_fclause(&[d.neg(), o1, lo.neg()]);
                    nr0.push(o0);
                    nr1.push(o1);
                }
            }
            r0 = nr0;
            r1 = nr1;
        }

        let mut out_w = Vec::with_capacity(n);
        out_w.extend_from_slice(&r0);
        out_w.extend_from_slice(&r1);
        cfg.task.encode_postcond(n, sat, x, &out_w);
    };

    // Initial seeds (keep lean for fast CEGIS convergence!)
    let mut seeds = Vec::new();
    let mut rng = 0xfeedfacecafebeefu64;
    let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let n_init = if n <= 8 { 28 } else { 36 };
    for _ in 0..n_init {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & mask;
        if x != 0 && x != mask {
            seeds.push(x);
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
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
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            return false;
        }
        if res != 10 {
            eprintln!(
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            return false;
        }

        // Extract candidate permutations + dirs and convert to equivalent CE list for verification!
        // Note: tracking wire permutation makes verification over CEs exact AND trivial!
        let mut perms: Vec<Vec<usize>> = Vec::with_capacity(r);
        let mut dirs: Vec<u32> = Vec::with_capacity(r);
        perms.push((0..l).collect());
        dirs.push(0);
        for t in 1..r {
            let mut perm = vec![0usize; l];
            let mut dmask = 0u32;
            for i in 0..l {
                if sat.val_true(dir_var[t][i]) {
                    dmask |= 1u32 << i;
                }
                for j in 0..l {
                    if sat.val_true(p_var[t][i][j]) {
                        perm[i] = j;
                        break;
                    }
                }
            }
            perms.push(perm);
            dirs.push(dmask);
        }

        // Verify directly via simulator (and Tseitin for N > 16!)
        let cex = verify_simd_2reg(l, cfg.task, &perms, &dirs, 16);
        if cex.is_empty() {
            let n_blends: usize = dirs.iter().filter(|&&m| m != 0).count();
            eprintln!(
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] VERIFIED ALL 2^{n}! blend_rounds={n_blends} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_simd_2reg_json(Path::new(path), l, cfg.task, &perms, &dirs);
            }
            return true;
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
        total_ex += cex.len();
    }
}

fn eval_simd_2reg_batch(l: usize, perms: &[Vec<usize>], dirs: &[u32], wires: &mut [u64]) {
    // Round 0
    for i in 0..l {
        let a = wires[i];
        let b = wires[l + i];
        wires[i] = a & b;
        wires[l + i] = a | b;
    }
    let mut r1p = [0u64; 32];
    for t in 1..perms.len() {
        for i in 0..l {
            r1p[i] = wires[l + perms[t][i]];
        }
        let dm = dirs[t];
        for i in 0..l {
            let a = wires[i];
            let b = r1p[i];
            let lo = a & b;
            let hi = a | b;
            if ((dm >> i) & 1) != 0 {
                wires[i] = hi;
                wires[l + i] = lo;
            } else {
                wires[i] = lo;
                wires[l + i] = hi;
            }
        }
    }
}

fn verify_simd_2reg_tseitin(
    l: usize,
    task: TierTask,
    perms: &[Vec<usize>],
    dirs: &[u32],
) -> Option<u64> {
    let n = 2 * l;
    let mut sat = Sat::new(60_000);
    let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    let mut w = inputs.clone();
    // Round 0
    for i in 0..l {
        let a = w[i];
        let b = w[l + i];
        let lo = sat.new_var();
        let hi = sat.new_var();
        sat.add_clause(&[-lo, a]);
        sat.add_clause(&[-lo, b]);
        sat.add_clause(&[-a, -b, lo]);
        sat.add_clause(&[-a, hi]);
        sat.add_clause(&[-b, hi]);
        sat.add_clause(&[-hi, a, b]);
        w[i] = lo;
        w[l + i] = hi;
    }
    for t in 1..perms.len() {
        let r1p: Vec<i32> = (0..l).map(|i| w[l + perms[t][i]]).collect();
        let dm = dirs[t];
        for i in 0..l {
            let a = w[i];
            let b = r1p[i];
            let lo = sat.new_var();
            let hi = sat.new_var();
            sat.add_clause(&[-lo, a]);
            sat.add_clause(&[-lo, b]);
            sat.add_clause(&[-a, -b, lo]);
            sat.add_clause(&[-a, hi]);
            sat.add_clause(&[-b, hi]);
            sat.add_clause(&[-hi, a, b]);
            if ((dm >> i) & 1) != 0 {
                w[i] = hi;
                w[l + i] = lo;
            } else {
                w[i] = lo;
                w[l + i] = hi;
            }
        }
    }
    match task {
        TierTask::Sort => {
            let mut viol = Vec::with_capacity(n - 1);
            for i in 0..(n - 1) {
                let b = sat.new_var();
                sat.add_clause(&[-b, w[i]]);
                sat.add_clause(&[-b, -w[i + 1]]);
                viol.push(b);
            }
            sat.add_clause(&viol);
        }
        TierTask::TopK(k) => {
            let mut cl1 = Vec::with_capacity(k);
            for i in 0..k {
                cl1.push(w[i]);
            }
            sat.add_clause(&cl1);
            let mut cl2 = Vec::with_capacity(n - k);
            for j in k..n {
                cl2.push(-w[j]);
            }
            sat.add_clause(&cl2);
        }
        TierTask::SortedTopK(k) => {
            let mut viol = Vec::new();
            for i in 0..(k.saturating_sub(1)) {
                let b = sat.new_var();
                sat.add_clause(&[-b, w[i]]);
                sat.add_clause(&[-b, -w[i + 1]]);
                viol.push(b);
            }
            let pv = sat.new_var();
            let mut cl1 = vec![-pv];
            for i in 0..k {
                cl1.push(w[i]);
            }
            sat.add_clause(&cl1);
            let mut cl2 = vec![-pv];
            for j in k..n {
                cl2.push(-w[j]);
            }
            sat.add_clause(&cl2);
            viol.push(pv);
            sat.add_clause(&viol);
        }
    }
    let res = sat.solve();
    if res == 20 {
        return None;
    }
    if res == 10 {
        let mut x = 0u64;
        for (i, &v) in inputs.iter().enumerate() {
            if sat.val_true(v) {
                x |= 1u64 << i;
            }
        }
        return Some(x);
    }
    panic!("verify_simd_2reg_tseitin timeout");
}

fn verify_simd_2reg(
    l: usize,
    task: TierTask,
    perms: &[Vec<usize>],
    dirs: &[u32],
    max_found: usize,
) -> Vec<u64> {
    let n = 2 * l;
    let mut bad = Vec::new();
    let mut wires = [0u64; 64];
    if n <= 16 {
        let total = 1usize << n;
        let mut base = 0usize;
        while base < total && bad.len() < max_found {
            let chunk = (total - base).min(64);
            for w in 0..n {
                wires[w] = 0;
            }
            for b in 0..chunk {
                let x = (base + b) as u64;
                for w in 0..n {
                    if ((x >> w) & 1) != 0 {
                        wires[w] |= 1u64 << b;
                    }
                }
            }
            eval_simd_2reg_batch(l, perms, dirs, &mut wires);
            for b in 0..chunk {
                let mut y = 0u64;
                for w in 0..n {
                    if ((wires[w] >> b) & 1) != 0 {
                        y |= 1u64 << w;
                    }
                }
                let x = (base + b) as u64;
                if !task.check_output(n, x, y) {
                    bad.push(x);
                    if bad.len() >= max_found {
                        break;
                    }
                }
            }
            base += chunk;
        }
        return bad;
    }

    // Random sampling then exact Tseitin!
    let mut rng = 0xabcdef0123456789u64 ^ (dirs.iter().sum::<u32>() as u64);
    let mask = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    for _ in 0..256 {
        let mut xs = [0u64; 64];
        for w in 0..n {
            wires[w] = 0;
        }
        for b in 0..64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let x = rng & mask;
            xs[b] = x;
            for w in 0..n {
                if ((x >> w) & 1) != 0 {
                    wires[w] |= 1u64 << b;
                }
            }
        }
        eval_simd_2reg_batch(l, perms, dirs, &mut wires);
        for b in 0..64 {
            let mut y = 0u64;
            for w in 0..n {
                if ((wires[w] >> b) & 1) != 0 {
                    y |= 1u64 << w;
                }
            }
            if !task.check_output(n, xs[b], y) {
                bad.push(xs[b]);
                if bad.len() >= max_found {
                    return bad;
                }
            }
        }
    }
    if !bad.is_empty() {
        return bad;
    }
    if let Some(cex) = verify_simd_2reg_tseitin(l, task, perms, dirs) {
        bad.push(cex);
    }
    bad
}

fn save_simd_2reg_json(path: &Path, l: usize, task: TierTask, perms: &[Vec<usize>], dirs: &[u32]) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"simd-2reg\",\n");
    s.push_str(&format!("  \"lanes\": {l},\n"));
    s.push_str(&format!("  \"n\": {},\n", 2 * l));
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"rounds\": {},\n", perms.len()));
    s.push_str(&format!("  \"total_shuffles\": {},\n", perms.len() - 1));
    s.push_str("  \"steps\": [\n");
    for t in 0..perms.len() {
        let comma = if t + 1 < perms.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"round\": {t}, \"r1_perm\": {:?}, \"dir_mask\": \"0x{:x}\"}}{comma}\n",
            perms[t], dirs[t]
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write simd-2reg JSON");
}

// ============================================================================
// MODE 3: `warp-tier` (W warp lanes x M registers/lane, M = 2 or 4)
// Alternating FREE local Sort_M + 1 SINGLE `__shfl_xor_sync` selective exchange!
//
// In each round t (0..R-1):
//   1. Local Sort_M in every lane w (0 shuffles!)
//   2. Pick ONE XOR mask `mask_t`, per-pair direction `is_lo[w]` (w vs w^mask_t),
//      and slot pair `(slot_lo, slot_hi)` (e.g. `(M-1, 0)`):
//        send = is_lo ? r[slot_lo] : r[slot_hi]
//        recv = __shfl_xor_sync(0xffffffff, send, mask_t)   // ONLY 1 SHUFFLE!
//        if (is_lo) r[slot_lo] = min(r[slot_lo], recv)
//        else       r[slot_hi] = max(r[slot_hi], recv)
//   Final local Sort_M (0 shuffles!)
// Wire mapping: lane w holds wires `[w*M .. w*M + M]`.
// For `TopK(W)` with `M=2`: we can ALSO support striped `r0` (`lane w`'s min slot)
// OR contiguous `0..K`! Contiguous `0..K` means lanes `0..K/M` hold all Top-K!
// ============================================================================

pub struct WarpTierConfig {
    pub lanes: usize, // W (power of 2: 8, 16, 32)
    pub items: usize, // M (2 or 4)
    pub task: TierTask,
    pub rounds: usize,           // Number of 1-shuffle cross-lane rounds!
    pub striped_topk: bool, // If true and task=TopK(W), output is lane w's slot 0 (1 item/lane!)
    pub scan_trials: usize, // If >0, parallel fixed-mask scan using canonical (M-1, 0) exchange!
    pub fixed_masks: Vec<usize>, // Optional explicit mask schedule
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

/// Optimal local Sort_M comparator sequence on offsets `0..M`.
fn local_sort_ces(m: usize) -> Vec<(usize, usize)> {
    match m {
        2 => vec![(0, 1)],
        3 => vec![(0, 2), (0, 1), (1, 2)],
        4 => vec![(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)],
        _ => panic!("warp-tier supports items M in {{2, 3, 4}}"),
    }
}

/// Fast CEGIS solver for `warp-tier` with FIXED XOR mask schedule and canonical `(M-1, 0)` exchange.
/// Cuts CNF size by ~50x compared to muxed mask+slot encoding!
fn solve_warp_tier_fixed(
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    masks: &[usize],
    timeout_ms: u64,
) -> Option<Vec<WarpRound>> {
    let n = w_lanes * m;
    let r = masks.len();
    let local_ces = local_sort_ces(m);
    let t0 = Instant::now();
    let mut sat = Sat::new(timeout_ms);

    let mut lo_var = vec![vec![0i32; w_lanes]; r];
    for t in 0..r {
        let mask = masks[t];
        for w in 0..w_lanes {
            lo_var[t][w] = sat.new_var();
        }
        for w in 0..w_lanes {
            let p = w ^ mask;
            if w < p {
                sat.add_clause(&[lo_var[t][w], lo_var[t][p]]);
                sat.add_clause(&[-lo_var[t][w], -lo_var[t][p]]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|i| {
                if ((x >> i) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for t in 0..r {
            encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
            let mask = masks[t];
            let mut nxt = cur.clone();
            for w in 0..w_lanes {
                let p = w ^ mask;
                if w < p {
                    let is_w_lo = FLit::Lit(lo_var[t][w]);
                    // If is_w_lo: CE(w.max, p.min) -> w.max = min(w.max, p.min), p.min = max(w.max, p.min)
                    // Else:       CE(p.max, w.min) -> p.max = min(p.max, w.min), w.min = max(p.max, w.min)
                    let w_min = cur[w * m];
                    let w_max = cur[w * m + m - 1];
                    let p_min = cur[p * m];
                    let p_max = cur[p * m + m - 1];

                    let nw_max = FLit::Lit(sat.new_var());
                    let np_min = FLit::Lit(sat.new_var());
                    let np_max = FLit::Lit(sat.new_var());
                    let nw_min = FLit::Lit(sat.new_var());

                    // When is_w_lo:
                    sat.encode_imp_and(is_w_lo, nw_max, w_max, p_min);
                    sat.encode_imp_or(is_w_lo, np_min, w_max, p_min);
                    sat.add_fclause(&[is_w_lo.neg(), nw_min.neg(), w_min]);
                    sat.add_fclause(&[is_w_lo.neg(), nw_min, w_min.neg()]);
                    sat.add_fclause(&[is_w_lo.neg(), np_max.neg(), p_max]);
                    sat.add_fclause(&[is_w_lo.neg(), np_max, p_max.neg()]);

                    // When !is_w_lo:
                    sat.encode_imp_and(is_w_lo.neg(), np_max, p_max, w_min);
                    sat.encode_imp_or(is_w_lo.neg(), nw_min, p_max, w_min);
                    sat.add_fclause(&[is_w_lo, nw_max.neg(), w_max]);
                    sat.add_fclause(&[is_w_lo, nw_max, w_max.neg()]);
                    sat.add_fclause(&[is_w_lo, np_min.neg(), p_min]);
                    sat.add_fclause(&[is_w_lo, np_min, p_min.neg()]);

                    nxt[w * m] = nw_min;
                    nxt[w * m + m - 1] = nw_max;
                    nxt[p * m] = np_min;
                    nxt[p * m + m - 1] = np_max;
                }
            }
            cur = nxt;
        }
        encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
        if striped {
            let mut reordered = Vec::with_capacity(n);
            for sl in 0..m {
                for w in 0..w_lanes {
                    reordered.push(cur[w * m + sl]);
                }
            }
            task.encode_postcond(n, sat, x, &reordered);
        } else {
            task.encode_postcond(n, sat, x, &cur);
        }
    };

    let mut rng = 0x5555aaaa12345678u64;
    let mask_n = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut seeds = Vec::new();
    for _ in 0..24 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & mask_n;
        if x != 0 && x != mask_n {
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
        if elapsed >= timeout_ms {
            return None;
        }
        sat.set_timeout_ms((timeout_ms - elapsed).max(10));
        if sat.solve() != 10 {
            return None;
        }
        let mut flat_ces = Vec::new();
        let mut round_info = Vec::with_capacity(r);
        for t in 0..r {
            for w in 0..w_lanes {
                for &(a, b) in &local_ces {
                    flat_ces.push((w * m + a, w * m + b));
                }
            }
            let mask = masks[t];
            let mut lo_mask = 0u32;
            for w in 0..w_lanes {
                if sat.val_true(lo_var[t][w]) {
                    lo_mask |= 1u32 << w;
                    let p = w ^ mask;
                    flat_ces.push((w * m + m - 1, p * m));
                }
            }
            round_info.push((mask, lo_mask, (m - 1, 0)));
        }
        for w in 0..w_lanes {
            for &(a, b) in &local_ces {
                flat_ces.push((w * m + a, w * m + b));
            }
        }
        let cex = if striped {
            let perm_ce: Vec<(usize, usize)> = flat_ces
                .iter()
                .map(|&(a, b)| ((a % m) * w_lanes + (a / m), (b % m) * w_lanes + (b / m)))
                .collect();
            sample_counterexamples(n, task, &perm_ce, 16)
                .into_iter()
                .map(|px| {
                    let mut x = 0u64;
                    for w in 0..w_lanes {
                        for sl in 0..m {
                            if ((px >> (sl * w_lanes + w)) & 1) != 0 {
                                x |= 1u64 << (w * m + sl);
                            }
                        }
                    }
                    x
                })
                .collect()
        } else {
            sample_counterexamples(n, task, &flat_ces, 16)
        };
        if cex.is_empty() {
            return Some(round_info);
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
    }
}

fn scan_warp_tier(cfg: &WarpTierConfig) -> bool {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    let w_lanes = cfg.lanes;
    let m = cfg.items;
    let n = w_lanes * m;
    let r = cfg.rounds;
    let mut mask_pool = Vec::new();
    let mut b = 1usize;
    while b < w_lanes {
        mask_pool.push(b);
        if b >= 4 {
            mask_pool.push(b - 1);
        }
        b <<= 1;
    }
    mask_pool.push(w_lanes - 1);
    mask_pool.sort_unstable();
    mask_pool.dedup();

    let t0 = Instant::now();
    eprintln!(
        "[tier-forge warp-tier-scan] {w_lanes}x{m}={n} task={} striped={} shfl={r} pool={mask_pool:?} trials={}",
        cfg.task.label(),
        cfg.striped_topk,
        cfg.scan_trials
    );

    let found = Arc::new(AtomicBool::new(false));
    let tried = Arc::new(AtomicUsize::new(0));
    let winner: Arc<Mutex<Option<Vec<WarpRound>>>> = Arc::new(Mutex::new(None));
    let nthreads = std::thread::available_parallelism()
        .map(|x| x.get())
        .unwrap_or(8);

    std::thread::scope(|s| {
        for tid in 0..nthreads {
            let found = Arc::clone(&found);
            let tried = Arc::clone(&tried);
            let winner = Arc::clone(&winner);
            let mask_pool = mask_pool.clone();
            let task = cfg.task;
            let striped = cfg.striped_topk;
            let trials = cfg.scan_trials;
            let timeout_sec = cfg.timeout_sec;
            s.spawn(move || {
                let mut rng =
                    0x1337c0defacebabeu64 ^ (tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15);
                let mut sched = vec![0usize; r];
                while !found.load(Ordering::Relaxed)
                    && t0.elapsed().as_secs() < timeout_sec
                {
                    let idx = tried.fetch_add(1, Ordering::Relaxed);
                    if idx >= trials {
                        break;
                    }
                    // Structured schedules first (periodic hypercube, reverse hypercube, half-mirror), then random!
                    match idx {
                        0 => {
                            let mut ms = Vec::new();
                            let mut b = 1;
                            while b < w_lanes { ms.push(b); b <<= 1; }
                            for t in 0..r { sched[t] = ms[t % ms.len()]; }
                        }
                        1 => {
                            let mut ms = Vec::new();
                            let mut b = w_lanes >> 1;
                            while b >= 1 { ms.push(b); b >>= 1; }
                            for t in 0..r { sched[t] = ms[t % ms.len()]; }
                        }
                        2 => {
                            let mut ms = vec![w_lanes - 1, w_lanes - 1];
                            let mut b = w_lanes >> 1;
                            while b >= 1 { ms.push(b); ms.push(b); b >>= 1; }
                            for t in 0..r { sched[t] = ms[t % ms.len()]; }
                        }
                        3 => {
                            let mut ms = vec![1, 1, 2, 2, 1, 1, 4, 4, 2, 2, 1, 1, 8, 8, 4, 4, 2, 2, 1, 1];
                            ms.retain(|&x| x < w_lanes);
                            for t in 0..r { sched[t] = ms[t % ms.len()]; }
                        }
                        4 => {
                            // Single-pass half-mirror + doubled powers of 2
                            let mut ms = vec![w_lanes - 1];
                            let mut b = w_lanes >> 1;
                            while b >= 1 { ms.push(b); b >>= 1; }
                            ms.push(w_lanes - 1);
                            for t in 0..r { sched[t] = ms[t % ms.len()]; }
                        }
                        _ => {
                            // NOTE: Consecutive identical masks ARE allowed and crucial in warp-tier
                            // (repeating mask m transfers both registers across a pair (w, w^m)!).
                            for t in 0..r {
                                rng ^= rng << 13;
                                rng ^= rng >> 7;
                                rng ^= rng << 17;
                                sched[t] = mask_pool[(rng as usize) % mask_pool.len()];
                            }
                        }
                    }
                    let budget = if idx < 4 { 10_000 } else { 4_500 };
                    let rem_ms = timeout_sec
                        .saturating_sub(t0.elapsed().as_secs())
                        .saturating_mul(1000)
                        .min(budget);
                    if rem_ms < 50 {
                        break;
                    }
                    if let Some(info) =
                        solve_warp_tier_fixed(w_lanes, m, task, striped, &sched, rem_ms)
                    {
                        if !found.swap(true, Ordering::SeqCst) {
                            let ms: Vec<usize> = info.iter().map(|&(mk, _, _)| mk).collect();
                            eprintln!(
                                "[tier-forge warp-tier-scan {w_lanes}x{m}={n} {} shfl={r}] FOUND & VERIFIED ALL 2^{n}! masks={ms:?} (trial #{idx}, {:.2}s)",
                                task.label(),
                                t0.elapsed().as_secs_f64()
                            );
                            *winner.lock().unwrap() = Some(info);
                        }
                        break;
                    }
                }
            });
        }
    });

    if let Some(info) = winner.lock().unwrap().take() {
        if let Some(ref path) = cfg.out_path {
            save_warp_tier_json(
                Path::new(path),
                w_lanes,
                m,
                cfg.task,
                cfg.striped_topk,
                &info,
            );
        }
        return true;
    }
    eprintln!(
        "[tier-forge warp-tier-scan {w_lanes}x{m}={n} {} shfl={r}] no hit in {} trials ({:.2}s)",
        cfg.task.label(),
        tried.load(Ordering::Relaxed),
        t0.elapsed().as_secs_f64()
    );
    false
}

pub fn run_warp_tier(cfg: WarpTierConfig) -> bool {
    if !cfg.fixed_masks.is_empty() {
        let t0 = Instant::now();
        let n = cfg.lanes * cfg.items;
        eprintln!(
            "[tier-forge warp-tier-fixed] {}x{}={n} task={} masks={:?}",
            cfg.lanes,
            cfg.items,
            cfg.task.label(),
            cfg.fixed_masks
        );
        if let Some(info) = solve_warp_tier_fixed(
            cfg.lanes,
            cfg.items,
            cfg.task,
            cfg.striped_topk,
            &cfg.fixed_masks,
            cfg.timeout_sec * 1000,
        ) {
            eprintln!(
                "[tier-forge warp-tier-fixed {}x{}={n} {} shfl={}] VERIFIED ALL 2^{n}! ({:.2}s)",
                cfg.lanes,
                cfg.items,
                cfg.task.label(),
                info.len(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_warp_tier_json(
                    Path::new(path),
                    cfg.lanes,
                    cfg.items,
                    cfg.task,
                    cfg.striped_topk,
                    &info,
                );
            }
            return true;
        }
        eprintln!(
            "[tier-forge warp-tier-fixed {}x{}={n} {} shfl={}] UNSAT/TIMEOUT ({:.2}s)",
            cfg.lanes,
            cfg.items,
            cfg.task.label(),
            cfg.fixed_masks.len(),
            t0.elapsed().as_secs_f64()
        );
        return false;
    }
    if cfg.scan_trials > 0 {
        return scan_warp_tier(&cfg);
    }
    let w_lanes = cfg.lanes;
    let m = cfg.items;
    let n = w_lanes * m;
    assert!(
        w_lanes.is_power_of_two() && n <= 64,
        "warp-tier requires W pow2 and W*M <= 64"
    );
    let r = cfg.rounds;
    let t0 = Instant::now();
    eprintln!(
        "[tier-forge warp-tier] {w_lanes}x{m}={n} task={} striped={} shuffles={r}",
        cfg.task.label(),
        cfg.striped_topk
    );

    let masks: Vec<usize> = (1..w_lanes).collect();
    let nm = masks.len();
    let local_ces = local_sort_ces(m);

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut m_var = vec![vec![0i32; nm]; r];
    let mut lo_var = vec![vec![0i32; w_lanes]; r]; // lo_var[t][w] = 1 iff lane w is the LOW side of the CE
                                                   // Allow SAT to pick WHICH slot pair (s_lo, s_hi) is exchanged per round!
                                                   // Still ONLY 1 __shfl_xor_sync per round!
    let mut slot_pairs = Vec::new();
    for a in 0..m {
        for b in 0..m {
            slot_pairs.push((a, b));
        }
    }
    let ns = slot_pairs.len();
    let mut s_var = vec![vec![0i32; ns]; r];

    for t in 0..r {
        for mi in 0..nm {
            m_var[t][mi] = sat.new_var();
        }
        sat.add_clause(&m_var[t]);
        for a in 0..nm {
            for b in (a + 1)..nm {
                sat.add_clause(&[-m_var[t][a], -m_var[t][b]]);
            }
        }
        for si in 0..ns {
            s_var[t][si] = sat.new_var();
        }
        sat.add_clause(&s_var[t]);
        for a in 0..ns {
            for b in (a + 1)..ns {
                sat.add_clause(&[-s_var[t][a], -s_var[t][b]]);
            }
        }
        for w in 0..w_lanes {
            lo_var[t][w] = sat.new_var();
        }
        for (mi, &mask) in masks.iter().enumerate() {
            let mv = m_var[t][mi];
            for w in 0..w_lanes {
                let p = w ^ mask;
                if w < p {
                    sat.add_clause(&[-mv, lo_var[t][w], lo_var[t][p]]);
                    sat.add_clause(&[-mv, -lo_var[t][w], -lo_var[t][p]]);
                }
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|i| {
                if ((x >> i) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();
        for t in 0..r {
            encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
            // Cross-lane 1-shuffle exchange
            // Pre-compute each lane's `send[w]` = is_lo[w] ? cur[w, s_lo] : cur[w, s_hi]
            let mut send = Vec::with_capacity(w_lanes);
            for w in 0..w_lanes {
                let sv = FLit::Lit(sat.new_var());
                let is_lo = FLit::Lit(lo_var[t][w]);
                for (si, &(s_lo, s_hi)) in slot_pairs.iter().enumerate() {
                    let sel = FLit::Lit(s_var[t][si]);
                    let v_lo = cur[w * m + s_lo];
                    let v_hi = cur[w * m + s_hi];
                    // sel & is_lo -> sv == v_lo
                    sat.add_fclause(&[sel.neg(), is_lo.neg(), sv.neg(), v_lo]);
                    sat.add_fclause(&[sel.neg(), is_lo.neg(), sv, v_lo.neg()]);
                    // sel & !is_lo -> sv == v_hi
                    sat.add_fclause(&[sel.neg(), is_lo, sv.neg(), v_hi]);
                    sat.add_fclause(&[sel.neg(), is_lo, sv, v_hi.neg()]);
                }
                send.push(sv);
            }
            // recv[w] = send[w ^ mask_t]
            let mut recv = Vec::with_capacity(w_lanes);
            for w in 0..w_lanes {
                let rv = FLit::Lit(sat.new_var());
                for (mi, &mask) in masks.iter().enumerate() {
                    let mv = FLit::Lit(m_var[t][mi]);
                    let src = send[w ^ mask];
                    sat.add_fclause(&[mv.neg(), rv.neg(), src]);
                    sat.add_fclause(&[mv.neg(), rv, src.neg()]);
                }
                recv.push(rv);
            }
            // Update the active slot in each lane; untouched slots pass through!
            let mut nxt = Vec::with_capacity(n);
            for w in 0..w_lanes {
                let is_lo = FLit::Lit(lo_var[t][w]);
                let rv = recv[w];
                for sl in 0..m {
                    let ov = FLit::Lit(sat.new_var());
                    let cv = cur[w * m + sl];
                    for (si, &(s_lo, s_hi)) in slot_pairs.iter().enumerate() {
                        let sel = FLit::Lit(s_var[t][si]);
                        // When is_lo: if sl == s_lo -> ov = cv & rv else ov = cv
                        if sl == s_lo {
                            sat.add_fclause(&[sel.neg(), is_lo.neg(), ov.neg(), cv]);
                            sat.add_fclause(&[sel.neg(), is_lo.neg(), ov.neg(), rv]);
                            sat.add_fclause(&[sel.neg(), is_lo.neg(), ov, cv.neg(), rv.neg()]);
                        } else {
                            sat.add_fclause(&[sel.neg(), is_lo.neg(), ov.neg(), cv]);
                            sat.add_fclause(&[sel.neg(), is_lo.neg(), ov, cv.neg()]);
                        }
                        // When !is_lo: if sl == s_hi -> ov = cv | rv else ov = cv
                        if sl == s_hi {
                            sat.add_fclause(&[sel.neg(), is_lo, ov, cv.neg()]);
                            sat.add_fclause(&[sel.neg(), is_lo, ov, rv.neg()]);
                            sat.add_fclause(&[sel.neg(), is_lo, ov.neg(), cv, rv]);
                        } else {
                            sat.add_fclause(&[sel.neg(), is_lo, ov.neg(), cv]);
                            sat.add_fclause(&[sel.neg(), is_lo, ov, cv.neg()]);
                        }
                    }
                    nxt.push(ov);
                }
            }
            cur = nxt;
        }
        encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);

        if cfg.striped_topk {
            // Reorder output so slot-0 of every lane is in 0..W, rest in W..N!
            let mut reordered = Vec::with_capacity(n);
            for sl in 0..m {
                for w in 0..w_lanes {
                    reordered.push(cur[w * m + sl]);
                }
            }
            cfg.task.encode_postcond(n, sat, x, &reordered);
        } else {
            cfg.task.encode_postcond(n, sat, x, &cur);
        }
    };

    // Seed inputs (lean for fast CEGIS!)
    let mut seeds = Vec::new();
    let mut rng = 0x5555aaaa12345678u64;
    let mask_n = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let n_init = 28;
    for _ in 0..n_init {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let x = rng & mask_n;
        if x != 0 && x != mask_n {
            seeds.push(x);
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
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
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            return false;
        }
        if res != 10 {
            eprintln!(
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            return false;
        }

        // Extract rounds and flatten to CEs for exact verification!
        let mut flat_ces = Vec::new();
        let mut round_info = Vec::with_capacity(r);
        for t in 0..r {
            // Local sort
            for w in 0..w_lanes {
                for &(a, b) in &local_ces {
                    flat_ces.push((w * m + a, w * m + b));
                }
            }
            let mut chosen_m = 0usize;
            for (mi, &mask) in masks.iter().enumerate() {
                if sat.val_true(m_var[t][mi]) {
                    chosen_m = mask;
                    break;
                }
            }
            let mut chosen_s = (m - 1, 0);
            for (si, &sp) in slot_pairs.iter().enumerate() {
                if sat.val_true(s_var[t][si]) {
                    chosen_s = sp;
                    break;
                }
            }
            let mut lo_mask = 0u32;
            for w in 0..w_lanes {
                if sat.val_true(lo_var[t][w]) {
                    lo_mask |= 1u32 << w;
                    let p = w ^ chosen_m;
                    flat_ces.push((w * m + chosen_s.0, p * m + chosen_s.1));
                }
            }
            round_info.push((chosen_m, lo_mask, chosen_s));
        }
        for w in 0..w_lanes {
            for &(a, b) in &local_ces {
                flat_ces.push((w * m + a, w * m + b));
            }
        }

        // If striped_topk, map wire indices through inverse permutation? Easier: verify directly!
        let cex = if cfg.striped_topk {
            // Remap CEs so output slot 0 of every lane is in 0..W:
            // perm[w*m + sl] = sl*w_lanes + w
            let perm_ce: Vec<(usize, usize)> = flat_ces
                .iter()
                .map(|&(a, b)| {
                    let pa = (a % m) * w_lanes + (a / m);
                    let pb = (b % m) * w_lanes + (b / m);
                    (pa, pb)
                })
                .collect();
            // Note: input bits also get permuted by the same bijection, which preserves all 2^N inputs!
            // Map any failing input back via inverse perm!
            sample_counterexamples(n, cfg.task, &perm_ce, 16)
                .into_iter()
                .map(|px| {
                    let mut x = 0u64;
                    for w in 0..w_lanes {
                        for sl in 0..m {
                            let pbit = sl * w_lanes + w;
                            if ((px >> pbit) & 1) != 0 {
                                x |= 1u64 << (w * m + sl);
                            }
                        }
                    }
                    x
                })
                .collect()
        } else {
            sample_counterexamples(n, cfg.task, &flat_ces, 16)
        };

        if cex.is_empty() {
            let ms: Vec<usize> = round_info.iter().map(|&(mk, _, _)| mk).collect();
            let ss: Vec<(usize, usize)> = round_info.iter().map(|&(_, _, sp)| sp).collect();
            eprintln!(
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] VERIFIED ALL 2^{n}! masks={ms:?} slots={ss:?} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_warp_tier_json(
                    Path::new(path),
                    w_lanes,
                    m,
                    cfg.task,
                    cfg.striped_topk,
                    &round_info,
                );
            }
            return true;
        }
        for &x in &cex {
            add_example(&mut sat, x);
        }
        total_ex += cex.len();
    }
}

fn save_warp_tier_json(
    path: &Path,
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    rounds: &[(usize, u32, (usize, usize))],
) {
    if let Some(parent) = path.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str("  \"model\": \"warp-tier\",\n");
    s.push_str(&format!("  \"lanes\": {w_lanes},\n"));
    s.push_str(&format!("  \"items_per_lane\": {m},\n"));
    s.push_str(&format!("  \"n\": {},\n", w_lanes * m));
    s.push_str(&format!("  \"task\": \"{}\",\n", task.label()));
    s.push_str(&format!("  \"striped_output\": {striped},\n"));
    s.push_str(&format!("  \"total_shuffles\": {},\n", rounds.len()));
    s.push_str("  \"rounds\": [\n");
    for (ri, &(mask, lo_mask, (slo, shi))) in rounds.iter().enumerate() {
        let comma = if ri + 1 < rounds.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"round\": {ri}, \"xor_mask\": {mask}, \"lo_lane_mask\": \"0x{lo_mask:x}\", \"slot_lo\": {slo}, \"slot_hi\": {shi}}}{comma}\n"
        ));
    }
    s.push_str("  ]\n}\n");
    fs::write(path, s).expect("failed to write warp-tier JSON");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zero_blend_1cross_cyclic_topk8_exhaustive() {
        // 1-cross-lane vperm2i128 + 6x intra-128b vpshufd(0x39), ZERO blends:
        // Exhaustively verify all 2^16 = 65,536 0-1 inputs!
        let intra_rot = vec![1, 2, 3, 0, 5, 6, 7, 4];
        let half_swap = vec![4, 5, 6, 7, 0, 1, 2, 3];
        let perms = vec![
            vec![0, 1, 2, 3, 4, 5, 6, 7],
            intra_rot.clone(),
            intra_rot.clone(),
            intra_rot.clone(),
            half_swap,
            intra_rot.clone(),
            intra_rot.clone(),
            intra_rot,
        ];
        let dirs = vec![0u32; 8];
        let bad = verify_simd_2reg(8, TierTask::TopK(8), &perms, &dirs, 1);
        assert!(
            bad.is_empty(),
            "1-cross-lane cyclic Top-8 failed on {bad:?}"
        );
    }

    #[test]
    fn test_simd2_2x4_6shfl_sort_exhaustive() {
        let perms = vec![
            vec![0, 1, 2, 3],
            vec![3, 2, 1, 0],
            vec![3, 2, 1, 0],
            vec![2, 3, 0, 1],
            vec![3, 2, 1, 0],
            vec![2, 0, 3, 1],
            vec![3, 2, 1, 0],
        ];
        let dirs = vec![0x0, 0xa, 0x6, 0xf, 0x5, 0xd, 0x0];
        let bad = verify_simd_2reg(4, TierTask::Sort, &perms, &dirs, 1);
        assert!(bad.is_empty(), "2x4 6-shuffle sort failed on {bad:?}");
    }
}
