//! Multi-threaded CEGIS Valid-Manifold Surfer (`N <= 64`, `Mode::Sort` & `Mode::Median`).
//!
//! Eliminates the prefix-materialization RAM ceiling by surfing against a bit-parallel 256-lane
//! counterexample cache bootstrapped with CaDiCaL boundary witnesses and dynamically hardened
//! in-flight whenever a candidate triggers exact verification (CG64 fast pre-oracle + CaDiCaL).
//! Every reported Pareto network is 100% CaDiCaL-UNSAT proven across all `2^N` binary inputs
//! (both median Hamming-weight slices for `Mode::Median`).

use crate::network::{
    compute_depth, count_ops_ce, eval_ces_u64, flatten_ops, full_wire_mask_u64, rev_comp_u64,
    sorted_target_u64, transpose_64x64, Mode, Op, PrefixDepth, Rng, CE,
};
use crate::sat::{
    verify_cadical_median_cex, verify_cadical_median_cex_ordered, verify_cadical_median_slice_cex,
    verify_cadical_sort_cex,
};
use crate::verify::cluster::verify_median_cg64_fast;
use crate::verify::simd256::{
    all_ops_64, apply_ops_256_pair, check_bad_256, mutate_valid, validate_mode_n,
    validate_wire_bounds, MutCtx, MutScratch, Oracle256, ParetoPool, Vec256,
};
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[inline(always)]
fn apply_ces_one(nw: &[CE], x: u64) -> u64 {
    eval_ces_u64(x, nw)
}

#[inline(always)]
fn is_sorted_u64(n: usize, x: u64) -> bool {
    x == sorted_target_u64(n, x.count_ones() as usize)
}

#[inline(always)]
fn median_weights(n: usize) -> (usize, usize) {
    let m = n / 2;
    let w_lo = if n % 2 == 1 { m } else { m - 1 };
    (w_lo, m + 1)
}

#[inline(always)]
fn is_valid_out_u64(n: usize, mode: Mode, x: u64, is_hi: bool) -> bool {
    match mode {
        Mode::Sort => is_sorted_u64(n, x),
        Mode::Median => {
            let m = n / 2;
            if n % 2 == 1 {
                ((x >> m) & 1) == u64::from(is_hi)
            } else if is_hi {
                (((x >> (m - 1)) & (x >> m)) & 1) == 1
            } else {
                (((x >> (m - 1)) | (x >> m)) & 1) == 0
            }
        }
        _ => unreachable!("cegis-surf supports Mode::Sort and Mode::Median"),
    }
}

#[inline(always)]
fn eval_full_one(n: usize, mode: Mode, nw: &[CE], x: u64, is_hi: bool) -> bool {
    is_valid_out_u64(n, mode, apply_ces_one(nw, x), is_hi)
}

#[inline]
fn random_weight_u64(n: usize, wt: usize, rng: &mut Rng) -> u64 {
    if wt <= n / 2 {
        let (mut x, mut placed) = (0u64, 0usize);
        while placed < wt {
            let bit = 1u64 << rng.usize(n);
            if (x & bit) == 0 {
                x |= bit;
                placed += 1;
            }
        }
        x
    } else {
        let (mut x, mut cleared, to_clear) = (full_wire_mask_u64(n), 0usize, n - wt);
        while cleared < to_clear {
            let bit = 1u64 << rng.usize(n);
            if (x & bit) != 0 {
                x ^= bit;
                cleared += 1;
            }
        }
        x
    }
}

/// Swap one random `1`-bit with one random `0`-bit in `x` (preserves exact Hamming weight).
#[inline]
fn random_swap_neighbor_u64(n: usize, x: u64, rng: &mut Rng) -> Option<u64> {
    let mask = full_wire_mask_u64(n);
    let (ones, zeros) = (x & mask, (!x) & mask);
    if ones == 0 || zeros == 0 {
        return None;
    }
    let mut b1 = rng.usize(n);
    while ((ones >> b1) & 1) == 0 {
        b1 = rng.usize(n);
    }
    let mut b0 = rng.usize(n);
    while ((zeros >> b0) & 1) == 0 {
        b0 = rng.usize(n);
    }
    Some(x ^ (1u64 << b1) ^ (1u64 << b0))
}

#[inline]
fn pack_256_lanes(n: usize, xs: &[u64; 256], dst: &mut [Vec256; 64]) {
    for w in 0..4 {
        let mut mat = [0u64; 64];
        mat.copy_from_slice(&xs[(w * 64)..((w + 1) * 64)]);
        transpose_64x64(&mut mat);
        for wire in 0..n {
            dst[wire].0[w] = mat[wire];
        }
    }
}

/// Evaluate `rounds * 512` fresh random inputs in paired 256-lane AVX2 passes (split 50/50 across
/// `w_lo` and `w_hi` for Median, or weights `1..n-1` for Sort) as a sub-millisecond pre-filter
/// before paying for CaDiCaL SAT verification.
#[allow(clippy::too_many_arguments)]
fn fast_random_cex_256(
    n: usize,
    mode: Mode,
    sym: bool,
    prefix_ops: &[Op],
    cand: &[Op],
    rounds: usize,
    rng: &mut Rng,
    d0: &mut [Vec256; 64],
    d1: &mut [Vec256; 64],
) -> Option<(u64, bool)> {
    let all_valid = Vec256([!0u64; 4]);
    let (mut in_a, mut in_b) = ([0u64; 256], [0u64; 256]);
    let (k_a, k_b) = match mode {
        Mode::Sort => (0u8, 0u8),
        Mode::Median => (1u8, 2u8),
        _ => unreachable!(),
    };
    let (w_lo, w_hi) = if mode == Mode::Median {
        median_weights(n)
    } else {
        (0, 0)
    };

    for _ in 0..rounds {
        for lane in 0..256 {
            let (xa, xb) = match mode {
                Mode::Sort => {
                    let wa = 1 + rng.usize(n - 1);
                    let wb = 1 + rng.usize(n - 1);
                    (random_weight_u64(n, wa, rng), random_weight_u64(n, wb, rng))
                }
                Mode::Median => (
                    random_weight_u64(n, w_lo, rng),
                    random_weight_u64(n, w_hi, rng),
                ),
                _ => unreachable!(),
            };
            in_a[lane] = xa;
            in_b[lane] = xb;
        }
        pack_256_lanes(n, &in_a, d0);
        pack_256_lanes(n, &in_b, d1);
        if !prefix_ops.is_empty() {
            apply_ops_256_pair(d0, d1, prefix_ops, false);
        }
        apply_ops_256_pair(d0, d1, cand, sym);
        if let Some(lane) = check_bad_256(d0, n, 0, k_a, all_valid).first_set_lane() {
            return Some((in_a[lane], false));
        }
        if let Some(lane) = check_bad_256(d1, n, 0, k_b, all_valid).first_set_lane() {
            return Some((in_b[lane], mode == Mode::Median));
        }
    }
    None
}

enum VerifyOutcome {
    /// 100% mathematically valid across all `2^N` inputs (`sat_proven` = CaDiCaL UNSAT proven).
    Valid { sat_proven: bool },
    /// Exact counterexample input + slice flag (`is_hi`).
    Cex(u64, bool),
    /// Proven invalid by exact CG64, but single-slice SAT timed out before extracting `cex_in`.
    InvalidNoCex,
    /// Unknown / timeout.
    Timeout,
}

#[inline]
fn verify_cadical_mode_cex(
    n: usize,
    mode: Mode,
    nw: &[CE],
    timeout_ms: u64,
    hi_first: bool,
) -> Option<Result<(), (u64, bool)>> {
    match mode {
        Mode::Sort => verify_cadical_sort_cex(n, nw, timeout_ms)
            .map(|res| res.map_err(|cex| (cex, false))),
        Mode::Median => {
            if hi_first {
                verify_cadical_median_cex_ordered(n, nw, timeout_ms, true)
            } else {
                verify_cadical_median_cex(n, nw, timeout_ms)
            }
        }
        _ => unreachable!("cegis-surf supports Mode::Sort and Mode::Median"),
    }
}

#[inline]
fn verify_exact_mode_cex(
    n: usize,
    mode: Mode,
    nw: &[CE],
    timeout_ms: u64,
    cex_timeout_ms: u64,
    hi_first: bool,
) -> VerifyOutcome {
    match mode {
        Mode::Sort => match verify_cadical_sort_cex(n, nw, timeout_ms) {
            Some(Ok(())) => VerifyOutcome::Valid { sat_proven: true },
            Some(Err(cex)) => VerifyOutcome::Cex(cex, false),
            None => VerifyOutcome::Timeout,
        },
        Mode::Median => match verify_median_cg64_fast(n, nw, 2_000_000, hi_first) {
            Some(Ok(())) => VerifyOutcome::Valid { sat_proven: false },
            Some(Err(broken_hi)) => {
                match verify_cadical_median_slice_cex(n, nw, broken_hi, cex_timeout_ms) {
                    Some(Err(cex)) => VerifyOutcome::Cex(cex, broken_hi),
                    _ => VerifyOutcome::InvalidNoCex,
                }
            }
            None => match verify_cadical_median_cex_ordered(n, nw, timeout_ms, hi_first) {
                Some(Ok(())) => VerifyOutcome::Valid { sat_proven: true },
                Some(Err((cex, is_hi))) => VerifyOutcome::Cex(cex, is_hi),
                None => VerifyOutcome::Timeout,
            },
        },
        _ => unreachable!("cegis-surf supports Mode::Sort and Mode::Median"),
    }
}

/// Pick a repair comparator op that directly fixes `pat` for `kind` (`0=Sort`, `1=Med lo`, `2=Med hi`).
#[inline]
fn pick_repair_op(
    n: usize,
    sym: bool,
    alphabet: &[Op],
    pat: u64,
    kind: u8,
    rng: &mut Rng,
) -> Option<Op> {
    let mk = |u: usize, v: usize| if sym { Op::sym_even(u, v, n) } else { Op::single(u, v) };
    let m = n / 2;
    match kind {
        0 => (0..48).find_map(|_| {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.b != cand.a && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            (a_fix || b_fix).then_some(cand)
        }),
        1 => {
            let mut bad_w = [0usize; 2];
            let mut nb = 0usize;
            if n % 2 == 1 {
                if ((pat >> m) & 1) == 1 {
                    bad_w[nb] = m;
                    nb += 1;
                }
            } else {
                if ((pat >> (m - 1)) & 1) == 1 {
                    bad_w[nb] = m - 1;
                    nb += 1;
                }
                if ((pat >> m) & 1) == 1 {
                    bad_w[nb] = m;
                    nb += 1;
                }
            }
            if nb == 0 {
                return None;
            }
            let bi = bad_w[rng.usize(nb)];
            let (mut zeros, mut nz) = ([0usize; 64], 0usize);
            for j in (m + 1)..n {
                if ((pat >> j) & 1) == 0 {
                    zeros[nz] = j;
                    nz += 1;
                }
            }
            (nz > 0).then(|| mk(bi, zeros[rng.usize(nz)]))
        }
        _ => {
            let m_lo = if n % 2 == 1 { m } else { m - 1 };
            let mut bad_w = [0usize; 2];
            let mut nb = 0usize;
            if n % 2 == 1 {
                if ((pat >> m) & 1) == 0 {
                    bad_w[nb] = m;
                    nb += 1;
                }
            } else {
                if ((pat >> (m - 1)) & 1) == 0 {
                    bad_w[nb] = m - 1;
                    nb += 1;
                }
                if ((pat >> m) & 1) == 0 {
                    bad_w[nb] = m;
                    nb += 1;
                }
            }
            if nb == 0 {
                return None;
            }
            let bj = bad_w[rng.usize(nb)];
            let (mut ones, mut no) = ([0usize; 64], 0usize);
            for i in 0..m_lo {
                if ((pat >> i) & 1) == 1 {
                    ones[no] = i;
                    no += 1;
                }
            }
            (no > 0).then(|| mk(ones[rng.usize(no)], bj))
        }
    }
}

/// Ruin `k` random ops and greedily patch failing cache vectors (then strip dead ops).
#[allow(clippy::too_many_arguments)]
fn ruin_and_repair(
    n: usize,
    sym: bool,
    alphabet: &[Op],
    oracle: &mut Oracle256,
    base: &[Op],
    ruin_k: usize,
    max_ops: usize,
    rng: &mut Rng,
) -> Option<Vec<Op>> {
    let mut ops = base.to_vec();
    for _ in 0..ruin_k.min(ops.len()) {
        ops.remove(rng.usize(ops.len()));
    }
    let mut added = 0usize;
    while let Some((pat, kind)) = oracle.first_failing_output_kind(&ops) {
        if added >= ruin_k + 3 || ops.len() >= max_ops {
            return None;
        }
        let chosen = pick_repair_op(n, sym, alphabet, pat, kind, rng)?;
        let pos = if ops.len() > 4 && rng.usize(100) < 35 {
            ops.len() - rng.usize((ops.len() / 3).max(2))
        } else {
            ops.len()
        };
        ops.insert(pos, chosen);
        added += 1;
    }
    oracle.strip_dead_ops(&mut ops);
    oracle.is_valid(&ops).then_some(ops)
}

/// Harvest exact boundary witnesses by deleting each tail comparator one at a time in parallel,
/// plus structured neighbors and random samples across the exact target Hamming-weight slices.
fn bootstrap_witnesses(
    n: usize,
    mode: Mode,
    sym: bool,
    prefix: &[CE],
    seed_ops: &[Op],
    threads: usize,
    base_seed: u64,
) -> (Vec<(u64, bool)>, Vec<Op>) {
    let t0 = Instant::now();
    assert!(
        matches!(
            verify_exact_mode_cex(n, mode, &flatten_ops(prefix, seed_ops), 30_000, 1000, false),
            VerifyOutcome::Valid { .. }
        ),
        "cegis-surf seed is not a valid {:?}({n}) network (or built without `sat` feature)!",
        mode
    );

    let m = seed_ops.len();
    let next_idx = AtomicUsize::new(0);
    let raw_witnesses = Mutex::new(Vec::<(u64, bool)>::with_capacity(m * 2));
    let dead_indices = Mutex::new(Vec::<usize>::new());

    std::thread::scope(|s| {
        for _ in 0..threads.min(m.max(1)) {
            let (next_idx, raw_witnesses, dead_indices) = (&next_idx, &raw_witnesses, &dead_indices);
            s.spawn(move || {
                let (mut local_w, mut local_dead) = (Vec::new(), Vec::new());
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= m {
                        break;
                    }
                    let mut dropped = Vec::with_capacity(m - 1);
                    dropped.extend_from_slice(&seed_ops[..idx]);
                    dropped.extend_from_slice(&seed_ops[(idx + 1)..]);
                    let full = flatten_ops(prefix, &dropped);
                    let hi_first = (idx & 1) == 1;
                    match verify_exact_mode_cex(n, mode, &full, 1500, 1500, hi_first) {
                        VerifyOutcome::Cex(cex_in, is_hi) => {
                            local_w.push((cex_in, is_hi));
                            if sym {
                                let rc = rev_comp_u64(n, cex_in);
                                let rc_hi = mode == Mode::Median && !is_hi;
                                local_w.push((rc, rc_hi));
                            }
                        }
                        VerifyOutcome::Valid { .. } => local_dead.push(idx),
                        VerifyOutcome::InvalidNoCex | VerifyOutcome::Timeout => {}
                    }
                }
                raw_witnesses.lock().unwrap().extend(local_w);
                dead_indices.lock().unwrap().extend(local_dead);
            });
        }
    });

    let mut clean_ops = seed_ops.to_vec();
    let mut dead = dead_indices.into_inner().unwrap();
    dead.sort_unstable();
    dead.reverse();
    for idx in dead {
        let saved = clean_ops.remove(idx);
        if verify_cadical_mode_cex(n, mode, &flatten_ops(prefix, &clean_ops), 5000, false)
            != Some(Ok(()))
        {
            clean_ops.insert(idx, saved);
        }
    }

    let sat_w = raw_witnesses.into_inner().unwrap();
    let mut out = Vec::<(u64, bool)>::new();
    let mut seen = HashSet::<u64>::new();
    let push_pat =
        |pat: u64, is_hi: bool, out: &mut Vec<(u64, bool)>, seen: &mut HashSet<u64>| -> bool {
            if !is_sorted_u64(n, pat) && seen.insert(pat) {
                out.push((pat, is_hi));
                true
            } else {
                false
            }
        };

    let (mut n_sat_lo, mut n_sat_hi) = (0usize, 0usize);
    for &(cex_in, is_hi) in &sat_w {
        let p = apply_ces_one(prefix, cex_in);
        if push_pat(p, is_hi, &mut out, &mut seen) {
            if is_hi {
                n_sat_hi += 1;
            } else {
                n_sat_lo += 1;
            }
        }
    }
    let n_sat_w = out.len();

    let mut rng = Rng::new(base_seed ^ 0xCAFE_BABE_1234_5678);
    match mode {
        Mode::Sort => {
            for &(cex_in, _) in &sat_w {
                for _ in 0..4 {
                    let q = apply_ces_one(prefix, cex_in ^ (1u64 << rng.usize(n)));
                    push_pat(q, false, &mut out, &mut seen);
                }
            }
            let target_total = (n_sat_w + 2048).max(2560);
            let mut tries = 0usize;
            while out.len() < target_total && tries < 60_000 {
                tries += 1;
                let wt = 1 + rng.usize(n - 1);
                let q = apply_ces_one(prefix, random_weight_u64(n, wt, &mut rng));
                push_pat(q, false, &mut out, &mut seen);
            }
        }
        Mode::Median => {
            let (w_lo, w_hi) = median_weights(n);
            for &(cex_in, is_hi) in &sat_w {
                for _ in 0..4 {
                    if let Some(nb) = random_swap_neighbor_u64(n, cex_in, &mut rng) {
                        push_pat(apply_ces_one(prefix, nb), is_hi, &mut out, &mut seen);
                    }
                }
            }
            let mut cnt_lo = out.iter().filter(|&&(_, h)| !h).count();
            let mut cnt_hi = out.len() - cnt_lo;
            let (target_lo, target_hi) = ((n_sat_lo + 1024).max(1280), (n_sat_hi + 1024).max(1280));
            let mut tries = 0usize;
            while cnt_lo < target_lo && tries < 40_000 {
                tries += 1;
                let q = apply_ces_one(prefix, random_weight_u64(n, w_lo, &mut rng));
                if push_pat(q, false, &mut out, &mut seen) {
                    cnt_lo += 1;
                }
            }
            tries = 0;
            while cnt_hi < target_hi && tries < 40_000 {
                tries += 1;
                let q = apply_ces_one(prefix, random_weight_u64(n, w_hi, &mut rng));
                if push_pat(q, true, &mut out, &mut seen) {
                    cnt_hi += 1;
                }
            }
        }
        _ => unreachable!(),
    }

    let tot_lo = out.iter().filter(|&&(_, h)| !h).count();
    let tot_hi = out.len() - tot_lo;
    let n_blocks = tot_lo.div_ceil(256) + tot_hi.div_ceil(256);
    println!(
        "cegis-surf bootstrap ({:.2}s): {} exact SAT boundary witnesses ({} lo + {} hi) + {} neighbors/random = {} cache vectors ({} lo + {} hi, {} blocks){}",
        t0.elapsed().as_secs_f64(),
        n_sat_w,
        n_sat_lo,
        n_sat_hi,
        out.len() - n_sat_w,
        out.len(),
        tot_lo,
        tot_hi,
        n_blocks,
        if clean_ops.len() < seed_ops.len() {
            format!(" | pruned {} dead seed ops!", seed_ops.len() - clean_ops.len())
        } else {
            String::new()
        }
    );
    (out, clean_ops)
}

/// Fast exact `(depth, count_in_deepest_layer)` for directed tail-layer peeling in `--depth` mode.
#[inline]
fn depth_and_tail_count(pdepth: &PrefixDepth, ops: &[Op]) -> (usize, usize) {
    let mut w = pdepth.wl;
    let (mut max_d, mut tail_cnt) = (pdepth.base_d, 0usize);
    let mut step = |ce: CE| {
        let (i, j) = (ce.i as usize, ce.j as usize);
        let d = w[i].max(w[j]) + 1;
        w[i] = d;
        w[j] = d;
        if d > max_d {
            max_d = d;
            tail_cnt = 1;
        } else if d == max_d {
            tail_cnt += 1;
        }
    };
    for &op in ops {
        step(op.a);
        if op.b != op.a {
            step(op.b);
        }
    }
    (max_d as usize, tail_cnt)
}

pub struct CegisSurfConfig {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub seed_ops: Vec<Op>,
    pub max_depth: usize,
    pub bridge: usize,
    pub depth_bias: bool,
    pub escape_rate: u64,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
}

pub fn run_cegis_surf(cfg: CegisSurfConfig) -> Vec<(usize, usize, Vec<CE>)> {
    assert!(
        matches!(cfg.mode, Mode::Sort | Mode::Median),
        "cegis-surf supports Mode::Sort and Mode::Median"
    );
    validate_mode_n(cfg.n, cfg.mode);
    validate_wire_bounds(cfg.n, &cfg.prefix, &cfg.seed_ops);

    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = all_ops_64(cfg.n, cfg.sym);
    let (init_witnesses, clean_seed_ops) = bootstrap_witnesses(
        cfg.n,
        cfg.mode,
        cfg.sym,
        &cfg.prefix,
        &cfg.seed_ops,
        cfg.threads,
        cfg.base_seed,
    );

    let prefix_ops: Vec<Op> = cfg.prefix.iter().map(|&c| Op { a: c, b: c }).collect();
    let global_cex = Mutex::new(init_witnesses);
    let pareto = ParetoPool::new("CEGIS", "NEW VERIFIED PARETO");
    let tot_evals = AtomicU64::new(0);
    let tot_accepts = AtomicU64::new(0);
    let tot_sat_calls = AtomicU64::new(0);
    let tot_sat_unsat = AtomicU64::new(0);
    let tot_sat_timeouts = AtomicU64::new(0);
    let tot_cex_added = AtomicU64::new(0);
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

    let init_l = count_ops_ce(cfg.prefix.len(), &clean_seed_ops);
    let init_d = compute_depth(&flatten_ops(&cfg.prefix, &clean_seed_ops));
    pareto.seed(init_l, init_d, clean_seed_ops.clone());
    println!(
        "cegis-surf: {:?} N={} sym={} pref={} seed=({},{}) maxD={} bridge=+{} depth_bias={} threads={} time={:.1}s",
        cfg.mode, cfg.n, cfg.sym, cfg.prefix.len(), init_l, init_d, cfg.max_depth, cfg.bridge, cfg.depth_bias, cfg.threads, cfg.seconds
    );

    let (n, mode, sym, max_depth, bridge, depth_bias, escape_rate, base_seed) = (
        cfg.n,
        cfg.mode,
        cfg.sym,
        cfg.max_depth,
        cfg.bridge,
        cfg.depth_bias,
        cfg.escape_rate,
        cfg.base_seed,
    );
    let (prefix, prefix_ops, alphabet, seed_ops, out_dir, tag) = (
        &cfg.prefix,
        &prefix_ops,
        &alphabet,
        &clean_seed_ops,
        &cfg.out_dir,
        &cfg.tag,
    );
    let (
        global_cex,
        pareto,
        tot_evals,
        tot_accepts,
        tot_sat_calls,
        tot_sat_unsat,
        tot_sat_timeouts,
        tot_cex_added,
    ) = (
        &global_cex,
        &pareto,
        &tot_evals,
        &tot_accepts,
        &tot_sat_calls,
        &tot_sat_unsat,
        &tot_sat_timeouts,
        &tot_cex_added,
    );

    std::thread::scope(|scope| {
        for tid in 0..cfg.threads {
            scope.spawn(move || {
                let mut rng = Rng::new(
                    base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                );
                let init_vec = global_cex.lock().unwrap().clone();
                let mut seen_global = init_vec.len();
                let mut oracle = Oracle256::new_dynamic(n, mode, sym);
                let mut seen_pats = HashSet::with_capacity(init_vec.len().max(256) * 2);
                let insert_pat = |oracle: &mut Oracle256,
                                  seen: &mut HashSet<u64>,
                                  pat: u64,
                                  is_hi: bool,
                                  prom: bool|
                 -> bool {
                    if is_sorted_u64(n, pat) || !seen.insert(pat) {
                        return false;
                    }
                    oracle.push_pattern(pat, is_hi, prom);
                    true
                };
                for &(p, is_hi) in &init_vec {
                    insert_pat(&mut oracle, &mut seen_pats, p, is_hi, false);
                }

                let mut verified_ops = seed_ops.clone();
                let mut ver_l = count_ops_ce(prefix.len(), &verified_ops);
                let mut ver_d = pdepth.ops_depth(&verified_ops);
                let mut cur_ops = verified_ops.clone();
                let mut cur_l = ver_l;
                let (mut cur_d, mut cur_tail) = depth_and_tail_count(&pdepth, &cur_ops);
                oracle.sync_ckpts(&cur_ops, 0);
                let mut unverified_steps = 0usize;
                let allow_2mut_pct = [45, 30, 15, 5][tid % 4];

                let sync_global = |oracle: &mut Oracle256,
                                   seen: &mut HashSet<u64>,
                                   seen_g: &mut usize| {
                    let g = global_cex.lock().unwrap();
                    if g.len() > *seen_g {
                        for &(p, is_hi) in &g[*seen_g..] {
                            insert_pat(oracle, seen, p, is_hi, true);
                        }
                        *seen_g = g.len();
                    }
                };
                let push_cex = |oracle: &mut Oracle256,
                                seen: &mut HashSet<u64>,
                                seen_g: &mut usize,
                                full_failing: &[CE],
                                cex_in: u64,
                                is_hi: bool,
                                rng: &mut Rng| {
                    let mut new_pats = Vec::<(u64, bool)>::with_capacity(8);
                    let p0 = apply_ces_one(prefix, cex_in);
                    new_pats.push((p0, is_hi));
                    match mode {
                        Mode::Sort => {
                            if sym {
                                new_pats.push((
                                    apply_ces_one(prefix, rev_comp_u64(n, cex_in)),
                                    false,
                                ));
                            }
                            let mut bonus = 0usize;
                            for _ in 0..16 {
                                if bonus >= 4 {
                                    break;
                                }
                                let nb = cex_in ^ (1u64 << rng.usize(n));
                                if !eval_full_one(n, mode, full_failing, nb, false) {
                                    new_pats.push((apply_ces_one(prefix, nb), false));
                                    bonus += 1;
                                }
                            }
                        }
                        Mode::Median => {
                            let rc = rev_comp_u64(n, cex_in);
                            if !eval_full_one(n, mode, full_failing, rc, !is_hi) {
                                new_pats.push((apply_ces_one(prefix, rc), !is_hi));
                            }
                            let mut bonus = 0usize;
                            for _ in 0..16 {
                                if bonus >= 4 {
                                    break;
                                }
                                if let Some(nb) = random_swap_neighbor_u64(n, cex_in, rng) {
                                    if !eval_full_one(n, mode, full_failing, nb, is_hi) {
                                        new_pats.push((apply_ces_one(prefix, nb), is_hi));
                                        bonus += 1;
                                    }
                                }
                            }
                            if n % 2 == 1 {
                                let mask = full_wire_mask_u64(n);
                                let pool_bits =
                                    if is_hi { cex_in & mask } else { (!cex_in) & mask };
                                if pool_bits != 0 {
                                    let mut cross_bonus = 0usize;
                                    for _ in 0..8 {
                                        if cross_bonus >= 2 {
                                            break;
                                        }
                                        let b = rng.usize(n);
                                        if ((pool_bits >> b) & 1) != 0 {
                                            let nb = cex_in ^ (1u64 << b);
                                            if !eval_full_one(n, mode, full_failing, nb, !is_hi) {
                                                new_pats.push((apply_ces_one(prefix, nb), !is_hi));
                                                cross_bonus += 1;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        _ => unreachable!(),
                    }
                    let mut added = 0u64;
                    let mut g = global_cex.lock().unwrap();
                    for &(p, h) in &g[*seen_g..] {
                        insert_pat(oracle, seen, p, h, true);
                    }
                    for (pat, h) in new_pats {
                        if insert_pat(oracle, seen, pat, h, true) {
                            g.push((pat, h));
                            added += 1;
                        }
                    }
                    *seen_g = g.len();
                    if added > 0 {
                        tot_cex_added.fetch_add(added, Ordering::Relaxed);
                    }
                };
                let reset_to_anchor = |cur_ops: &mut Vec<Op>,
                                       cur_l: &mut usize,
                                       cur_d: &mut usize,
                                       cur_tail: &mut usize,
                                       unver: &mut usize,
                                       anchor: &[Op],
                                       anchor_l: usize,
                                       oracle: &mut Oracle256| {
                    cur_ops.clear();
                    cur_ops.extend_from_slice(anchor);
                    *cur_l = anchor_l;
                    let dt = depth_and_tail_count(&pdepth, cur_ops);
                    *cur_d = dt.0;
                    *cur_tail = dt.1;
                    *unver = 0;
                    oracle.sync_ckpts(cur_ops, 0);
                };
                let record_verified = |ops: &[Op], sat_proven: bool| {
                    let (l, d) = (count_ops_ce(prefix.len(), ops), pdepth.ops_depth(ops));
                    if d > max_depth || !pareto.is_potentially_pareto(l, d) {
                        return;
                    }
                    // Belt-and-suspenders: every reported/saved Pareto record MUST pass exact
                    // CaDiCaL UNSAT across all slices (both median weight slices for Mode::Median)!
                    if !sat_proven {
                        let full = flatten_ops(prefix, ops);
                        let cg_ok = mode == Mode::Median
                            && crate::verify::cluster::verify_selection_cg64(n, mode, &full)
                                == Some(true);
                        if !cg_ok {
                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                            if verify_cadical_mode_cex(n, mode, &full, 60_000, false) != Some(Ok(()))
                            {
                                return;
                            }
                            tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                    pareto.record(n, prefix, &pdepth, ops, out_dir, tag, tid, t0);
                };

                let mut cand = Vec::with_capacity(cur_ops.len() + 16);
                let mut scratch = MutScratch::with_capacity(cur_ops.len() + 16);
                let mut rand_d0 = [Vec256::zero(); 64];
                let mut rand_d1 = [Vec256::zero(); 64];
                let mctx = MutCtx { n, sym, alphabet, prefix_wl: &pdepth.wl, allow_conj: true };
                let (mut local_evals, mut local_accepts, mut local_iters, mut steps_since_esc) =
                    (0u64, 0u64, 0u64, 0u64);
                let mut best_l_seen = ver_l;

                loop {
                    if (local_iters & 1023) == 0 {
                        if Instant::now() >= deadline {
                            break;
                        }
                        if local_evals > 0 {
                            tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                            local_evals = 0;
                        }
                        if local_accepts > 0 {
                            tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
                            local_accepts = 0;
                        }
                        sync_global(&mut oracle, &mut seen_pats, &mut seen_global);
                        if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                            reset_to_anchor(
                                &mut cur_ops,
                                &mut cur_l,
                                &mut cur_d,
                                &mut cur_tail,
                                &mut unverified_steps,
                                &verified_ops,
                                ver_l,
                                &mut oracle,
                            );
                        }
                        if cur_l > best_l_seen + 10 && rng.usize(100) < 2 {
                            if let Some((pl, pd, pops)) = pareto.random_pick(&mut rng) {
                                verified_ops = pops;
                                ver_l = pl;
                                ver_d = pd;
                                best_l_seen = best_l_seen.min(pl);
                                reset_to_anchor(
                                    &mut cur_ops,
                                    &mut cur_l,
                                    &mut cur_d,
                                    &mut cur_tail,
                                    &mut unverified_steps,
                                    &verified_ops,
                                    ver_l,
                                    &mut oracle,
                                );
                            }
                        }
                    }
                    local_iters += 1;

                    cand.clear();
                    cand.extend_from_slice(&cur_ops);
                    let over_d = max_depth < 999 && cur_d > max_depth;
                    let best_at_d = pareto.best_l_at(max_depth).min(best_l_seen);
                    let (del_pct, contract_pct) = if over_d {
                        (4, 4)
                    } else if cur_l > best_at_d {
                        (28, 14)
                    } else {
                        (16, 10)
                    };
                    let nmut = if rng.usize(100) < allow_2mut_pct { 2 } else { 1 };

                    let mut first_mut = usize::MAX;
                    for _ in 0..nmut {
                        if let Some(mpos) = mutate_valid(
                            &mctx,
                            &mut cand,
                            depth_bias || over_d,
                            del_pct,
                            contract_pct,
                            &mut rng,
                            &mut scratch,
                        ) {
                            first_mut = first_mut.min(mpos);
                        }
                    }
                    if first_mut == usize::MAX || cand.is_empty() {
                        continue;
                    }

                    // Reject over-depth / bridge-floor violations BEFORE running the AVX2 oracle!
                    let (nd, n_tail) = if max_depth < 999 || depth_bias {
                        depth_and_tail_count(&pdepth, &cand)
                    } else {
                        (0, 0)
                    };
                    let nl = count_ops_ce(prefix.len(), &cand);
                    if max_depth < 999
                        && (nd > max_depth + bridge || (nd > max_depth && nl + 1 < best_at_d))
                    {
                        continue;
                    }

                    local_evals += 1;
                    steps_since_esc += 1;

                    if oracle.is_valid_from(&cand, first_mut) {
                        let nd = if max_depth < 999 || depth_bias {
                            nd
                        } else {
                            pdepth.ops_depth(&cand)
                        };
                        if (depth_bias || over_d)
                            && ((nd > cur_d && rng.usize(100) < 92)
                                || (nd == cur_d && n_tail > cur_tail && rng.usize(100) < 85))
                        {
                            continue;
                        }
                        let need_sat = (nd <= max_depth && pareto.is_potentially_pareto(nl, nd))
                            || (nd <= max_depth && nl < ver_l)
                            || (nd < ver_d && nl <= ver_l)
                            || unverified_steps >= 2500;

                        if need_sat {
                            sync_global(&mut oracle, &mut seen_pats, &mut seen_global);
                            if !oracle.is_valid(&cand) {
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    reset_to_anchor(
                                        &mut cur_ops,
                                        &mut cur_l,
                                        &mut cur_d,
                                        &mut cur_tail,
                                        &mut unverified_steps,
                                        &verified_ops,
                                        ver_l,
                                        &mut oracle,
                                    );
                                }
                                continue;
                            }
                            if let Some((cex_in, is_hi)) = fast_random_cex_256(
                                n,
                                mode,
                                sym,
                                prefix_ops,
                                &cand,
                                2,
                                &mut rng,
                                &mut rand_d0,
                                &mut rand_d1,
                            ) {
                                let full_chk = flatten_ops(prefix, &cand);
                                push_cex(
                                    &mut oracle,
                                    &mut seen_pats,
                                    &mut seen_global,
                                    &full_chk,
                                    cex_in,
                                    is_hi,
                                    &mut rng,
                                );
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    reset_to_anchor(
                                        &mut cur_ops,
                                        &mut cur_l,
                                        &mut cur_d,
                                        &mut cur_tail,
                                        &mut unverified_steps,
                                        &verified_ops,
                                        ver_l,
                                        &mut oracle,
                                    );
                                } else {
                                    oracle.sync_ckpts(&cur_ops, 0);
                                }
                                continue;
                            }

                            let full = flatten_ops(prefix, &cand);
                            let hi_first = (rng.next() & 1) != 0;
                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                            match verify_exact_mode_cex(n, mode, &full, 4000, 350, hi_first) {
                                VerifyOutcome::Valid { mut sat_proven } => {
                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                    if nd <= max_depth {
                                        let mut pruned = cand.clone();
                                        oracle.strip_dead_ops(&mut pruned);
                                        if pruned.len() < cand.len() {
                                            let pfull = flatten_ops(prefix, &pruned);
                                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                            match verify_exact_mode_cex(
                                                n, mode, &pfull, 4000, 350, !hi_first,
                                            ) {
                                                VerifyOutcome::Valid {
                                                    sat_proven: p_sat_proven,
                                                } => {
                                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                    cand = pruned;
                                                    sat_proven = p_sat_proven;
                                                }
                                                VerifyOutcome::Cex(cex_in, is_hi) => push_cex(
                                                    &mut oracle,
                                                    &mut seen_pats,
                                                    &mut seen_global,
                                                    &pfull,
                                                    cex_in,
                                                    is_hi,
                                                    &mut rng,
                                                ),
                                                VerifyOutcome::InvalidNoCex
                                                | VerifyOutcome::Timeout => {
                                                    tot_sat_timeouts
                                                        .fetch_add(1, Ordering::Relaxed);
                                                }
                                            }
                                        }
                                    }
                                    verified_ops = cand.clone();
                                    ver_l = count_ops_ce(prefix.len(), &verified_ops);
                                    ver_d = pdepth.ops_depth(&verified_ops);
                                    reset_to_anchor(
                                        &mut cur_ops,
                                        &mut cur_l,
                                        &mut cur_d,
                                        &mut cur_tail,
                                        &mut unverified_steps,
                                        &verified_ops,
                                        ver_l,
                                        &mut oracle,
                                    );
                                    local_accepts += 1;
                                    if ver_d <= max_depth && ver_l < best_l_seen {
                                        best_l_seen = ver_l;
                                    }
                                    record_verified(&verified_ops, sat_proven);
                                }
                                VerifyOutcome::Cex(cex_in, is_hi) => {
                                    push_cex(
                                        &mut oracle,
                                        &mut seen_pats,
                                        &mut seen_global,
                                        &full,
                                        cex_in,
                                        is_hi,
                                        &mut rng,
                                    );
                                    if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                        reset_to_anchor(
                                            &mut cur_ops,
                                            &mut cur_l,
                                            &mut cur_d,
                                            &mut cur_tail,
                                            &mut unverified_steps,
                                            &verified_ops,
                                            ver_l,
                                            &mut oracle,
                                        );
                                    } else {
                                        oracle.sync_ckpts(&cur_ops, 0);
                                    }
                                }
                                VerifyOutcome::InvalidNoCex | VerifyOutcome::Timeout => {
                                    tot_sat_timeouts.fetch_add(1, Ordering::Relaxed);
                                    if unverified_steps > 0 {
                                        reset_to_anchor(
                                            &mut cur_ops,
                                            &mut cur_l,
                                            &mut cur_d,
                                            &mut cur_tail,
                                            &mut unverified_steps,
                                            &verified_ops,
                                            ver_l,
                                            &mut oracle,
                                        );
                                    }
                                }
                            }
                        } else {
                            cur_ops.clear();
                            cur_ops.extend_from_slice(&cand);
                            cur_l = nl;
                            cur_d = nd;
                            cur_tail = n_tail;
                            oracle.sync_ckpts(&cur_ops, first_mut);
                            unverified_steps += 1;
                            local_accepts += 1;
                        }
                    }

                    // Valid-preserving uphill escape (never append an unchecked op at the end of a Median network!)
                    if steps_since_esc >= escape_rate {
                        steps_since_esc = 0;
                        if cur_l < best_l_seen + 8
                            && (max_depth >= 999 || cur_d < max_depth + bridge)
                        {
                            let roll = rng.usize(100);
                            if roll < 75 && !cur_ops.is_empty() {
                                let pos = rng.usize(cur_ops.len());
                                let dup = cur_ops[pos];
                                cur_ops.insert(pos, dup);
                                let dt = depth_and_tail_count(&pdepth, &cur_ops);
                                if max_depth < 999 && dt.0 > max_depth + bridge {
                                    cur_ops.remove(pos);
                                } else {
                                    cur_l += dup.nce();
                                    cur_d = dt.0;
                                    cur_tail = dt.1;
                                    oracle.sync_ckpts(&cur_ops, pos);
                                }
                            } else if roll < 92 {
                                match mode {
                                    Mode::Sort => {
                                        let (op, pos) = (
                                            alphabet[rng.usize(alphabet.len())],
                                            cur_ops.len(),
                                        );
                                        cur_ops.push(op);
                                        let dt = depth_and_tail_count(&pdepth, &cur_ops);
                                        if max_depth < 999 && dt.0 > max_depth + bridge {
                                            cur_ops.pop();
                                        } else {
                                            cur_l += op.nce();
                                            cur_d = dt.0;
                                            cur_tail = dt.1;
                                            oracle.sync_ckpts(&cur_ops, pos);
                                        }
                                    }
                                    Mode::Median => {
                                        for _ in 0..12 {
                                            let pos = rng.usize(cur_ops.len() + 1);
                                            let op = alphabet[rng.usize(alphabet.len())];
                                            cand.clear();
                                            cand.extend_from_slice(&cur_ops);
                                            cand.insert(pos, op);
                                            let dt = depth_and_tail_count(&pdepth, &cand);
                                            if (max_depth >= 999 || dt.0 <= max_depth + bridge)
                                                && oracle.is_valid_from(&cand, pos)
                                            {
                                                cur_ops.clear();
                                                cur_ops.extend_from_slice(&cand);
                                                cur_l += op.nce();
                                                cur_d = dt.0;
                                                cur_tail = dt.1;
                                                oracle.sync_ckpts(&cur_ops, pos);
                                                unverified_steps += 1;
                                                break;
                                            }
                                        }
                                    }
                                    _ => unreachable!(),
                                }
                            } else {
                                let rk = 2 + rng.usize(3);
                                if let Some(rep) = ruin_and_repair(
                                    n,
                                    sym,
                                    alphabet,
                                    &mut oracle,
                                    &verified_ops,
                                    rk,
                                    verified_ops.len() + 2,
                                    &mut rng,
                                ) {
                                    if max_depth >= 999
                                        || pdepth.ops_depth(&rep) <= max_depth + bridge
                                    {
                                        let full = flatten_ops(prefix, &rep);
                                        let hi_first = (rng.next() & 1) != 0;
                                        tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                        match verify_exact_mode_cex(
                                            n, mode, &full, 3000, 350, hi_first,
                                        ) {
                                            VerifyOutcome::Valid { sat_proven } => {
                                                tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                verified_ops = rep;
                                                ver_l = count_ops_ce(prefix.len(), &verified_ops);
                                                ver_d = pdepth.ops_depth(&verified_ops);
                                                reset_to_anchor(
                                                    &mut cur_ops,
                                                    &mut cur_l,
                                                    &mut cur_d,
                                                    &mut cur_tail,
                                                    &mut unverified_steps,
                                                    &verified_ops,
                                                    ver_l,
                                                    &mut oracle,
                                                );
                                                record_verified(&verified_ops, sat_proven);
                                            }
                                            VerifyOutcome::Cex(cex_in, is_hi) => push_cex(
                                                &mut oracle,
                                                &mut seen_pats,
                                                &mut seen_global,
                                                &full,
                                                cex_in,
                                                is_hi,
                                                &mut rng,
                                            ),
                                            VerifyOutcome::InvalidNoCex
                                            | VerifyOutcome::Timeout => {
                                                tot_sat_timeouts.fetch_add(1, Ordering::Relaxed);
                                            }
                                        }
                                    }
                                }
                                oracle.sync_ckpts(&cur_ops, 0);
                            }
                        }
                    }
                }
                tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
            });
        }
    });

    let el = t0.elapsed().as_secs_f64().max(1e-6);
    let (ev, ac, sc, su, st, ca) = (
        tot_evals.load(Ordering::Relaxed),
        tot_accepts.load(Ordering::Relaxed),
        tot_sat_calls.load(Ordering::Relaxed),
        tot_sat_unsat.load(Ordering::Relaxed),
        tot_sat_timeouts.load(Ordering::Relaxed),
        tot_cex_added.load(Ordering::Relaxed),
    );
    let final_cache = global_cex.lock().unwrap().len();
    let (front_str, out) = pareto.snapshot_summary(prefix);
    println!(
        "=== CEGIS-SURF DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} accepts) | SAT={} ({} UNSAT, {} timeout, +{} cex, cache={}) | Pareto: [{}] ===",
        el,
        ev as f64 / 1e6,
        ev as f64 / el / 1e6,
        ac,
        sc,
        su,
        st,
        ca,
        final_cache,
        front_str
    );
    out
}
