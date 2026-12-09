//! Multi-threaded CEGIS Valid-Manifold Surfer (`N <= 64`, `Mode::Sort`).
//!
//! Eliminates the prefix-materialization RAM ceiling by surfing against a bit-parallel 256-lane
//! counterexample cache bootstrapped with CaDiCaL boundary witnesses and dynamically hardened
//! in-flight whenever a candidate triggers exact SAT verification. Every reported Pareto network
//! is 100% CaDiCaL-UNSAT proven across all `2^N` binary inputs.

use crate::network::{
    compute_depth, count_ops_ce, flatten_ops, rev_comp_u64, sorted_target_u64, Mode, Op,
    PrefixDepth, Rng, CE,
};
use crate::sat::verify_cadical_sort_cex;
use crate::verify::simd256::{
    all_ops_64, apply_ops_256, check_bad_256, mutate_valid, validate_mode_n, validate_wire_bounds,
    MutCtx, MutScratch, Oracle256, ParetoPool, Vec256,
};
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[inline(always)]
fn apply_ces_one(nw: &[CE], mut x: u64) -> u64 {
    for &ce in nw {
        let sw = ((x >> ce.i) & 1) & !((x >> ce.j) & 1);
        x ^= (sw << ce.i) ^ (sw << ce.j);
    }
    x
}

#[inline(always)]
fn is_sorted_u64(n: usize, x: u64) -> bool {
    x == sorted_target_u64(n, x.count_ones() as usize)
}

#[inline(always)]
fn eval_full_one(n: usize, nw: &[CE], x: u64) -> bool {
    is_sorted_u64(n, apply_ces_one(nw, x))
}

#[inline]
fn random_non_trivial_input(n: usize, rng: &mut Rng) -> u64 {
    let wt = 1 + rng.usize(n - 1);
    let (mut x, mut placed) = (0u64, 0usize);
    while placed < wt {
        let b = rng.usize(n);
        if ((x >> b) & 1) == 0 {
            x |= 1u64 << b;
            placed += 1;
        }
    }
    x
}

/// Evaluate 256 random non-trivial inputs in a single AVX2 pass via `transpose_64x64`
/// as a sub-microsecond pre-filter before paying for CaDiCaL SAT verification.
fn fast_random_cex_256(
    n: usize,
    sym: bool,
    prefix_ops: &[Op],
    cand: &[Op],
    rng: &mut Rng,
    d: &mut [Vec256; 64],
) -> Option<u64> {
    let mut xs = [0u64; 256];
    for slot in &mut xs {
        *slot = random_non_trivial_input(n, rng);
    }
    #[cfg(any(feature = "sat", test))]
    for w in 0..4 {
        let mut mat = [0u64; 64];
        mat.copy_from_slice(&xs[(w * 64)..((w + 1) * 64)]);
        crate::network::transpose_64x64(&mut mat);
        for wire in 0..n {
            d[wire].0[w] = mat[wire];
        }
    }
    #[cfg(not(any(feature = "sat", test)))]
    {
        d[..n].fill(Vec256::zero());
        for (lane, &x) in xs.iter().enumerate() {
            let (word, bit) = (lane >> 6, 1u64 << (lane & 63));
            let mut m = x;
            while m != 0 {
                d[m.trailing_zeros() as usize].0[word] |= bit;
                m &= m - 1;
            }
        }
    }
    apply_ops_256(d, prefix_ops, false);
    apply_ops_256(d, cand, sym);
    check_bad_256(d, n, 0, 0, Vec256([!0u64; 4]))
        .first_set_lane()
        .map(|lane| xs[lane])
}

/// Ruin `k` random ops and greedily patch failing cache vectors (then strip dead ops).
fn ruin_and_repair(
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
    while let Some(pat) = oracle.first_failing_output(&ops) {
        if added >= ruin_k + 3 || ops.len() >= max_ops {
            return None;
        }
        let chosen = (0..48).find_map(|_| {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.b != cand.a && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            (a_fix || b_fix).then_some(cand)
        })?;
        let pos = if ops.len() > 4 && rng.usize(100) < 40 {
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
/// plus structured inversions and random Hamming-weight samples.
fn bootstrap_witnesses(
    n: usize,
    sym: bool,
    prefix: &[CE],
    seed_ops: &[Op],
    threads: usize,
    base_seed: u64,
) -> (Vec<u64>, Vec<Op>) {
    let t0 = Instant::now();
    assert_eq!(
        verify_cadical_sort_cex(n, &flatten_ops(prefix, seed_ops), 30_000),
        Some(Ok(())),
        "cegis-surf seed is not a valid Sort({n}) network (or built without `sat` feature)!"
    );

    let m = seed_ops.len();
    let next_idx = AtomicUsize::new(0);
    let witnesses = Mutex::new(Vec::<u64>::with_capacity(m * 2));
    let dead_indices = Mutex::new(Vec::<usize>::new());

    std::thread::scope(|s| {
        for _ in 0..threads.min(m.max(1)) {
            let (next_idx, witnesses, dead_indices) = (&next_idx, &witnesses, &dead_indices);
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
                    match verify_cadical_sort_cex(n, &flatten_ops(prefix, &dropped), 1500) {
                        Some(Err(cex_in)) => {
                            let p = apply_ces_one(prefix, cex_in);
                            if !is_sorted_u64(n, p) {
                                local_w.push(p);
                                if sym {
                                    let rc = rev_comp_u64(n, p);
                                    if !is_sorted_u64(n, rc) {
                                        local_w.push(rc);
                                    }
                                }
                            }
                        }
                        Some(Ok(())) => local_dead.push(idx),
                        None => {}
                    }
                }
                witnesses.lock().unwrap().extend(local_w);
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
        if verify_cadical_sort_cex(n, &flatten_ops(prefix, &clean_ops), 5000) != Some(Ok(())) {
            clean_ops.insert(idx, saved);
        }
    }

    let sat_w = witnesses.into_inner().unwrap();
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    for &p in &sat_w {
        if !is_sorted_u64(n, p) && seen.insert(p) {
            out.push(p);
        }
    }
    let n_sat_w = out.len();

    let mut rng = Rng::new(base_seed ^ 0xCAFE_BABE_1234_5678);
    for &p in &sat_w {
        for _ in 0..4 {
            let q = apply_ces_one(prefix, p ^ (1u64 << rng.usize(n)));
            if !is_sorted_u64(n, q) && seen.insert(q) {
                out.push(q);
            }
        }
    }
    let target_total = (n_sat_w + 2048).max(2560);
    let mut tries = 0usize;
    while out.len() < target_total && tries < 60_000 {
        tries += 1;
        let q = apply_ces_one(prefix, random_non_trivial_input(n, &mut rng));
        if !is_sorted_u64(n, q) && seen.insert(q) {
            out.push(q);
        }
    }

    println!(
        "cegis-surf bootstrap ({:.2}s): {} exact SAT boundary witnesses + {} neighbors/random = {} cache vectors ({} blocks){}",
        t0.elapsed().as_secs_f64(),
        n_sat_w,
        out.len() - n_sat_w,
        out.len(),
        out.len().div_ceil(256),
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
    validate_mode_n(cfg.n, Mode::Sort);
    validate_wire_bounds(cfg.n, &cfg.prefix, &cfg.seed_ops);

    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = all_ops_64(cfg.n, cfg.sym);
    let (init_witnesses, clean_seed_ops) = bootstrap_witnesses(
        cfg.n, cfg.sym, &cfg.prefix, &cfg.seed_ops, cfg.threads, cfg.base_seed,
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
        "cegis-surf: Sort N={} sym={} pref={} seed=({},{}) maxD={} bridge=+{} depth_bias={} threads={} time={:.1}s",
        cfg.n, cfg.sym, cfg.prefix.len(), init_l, init_d, cfg.max_depth, cfg.bridge, cfg.depth_bias, cfg.threads, cfg.seconds
    );

    let (n, sym, max_depth, bridge, depth_bias, escape_rate, base_seed) = (
        cfg.n, cfg.sym, cfg.max_depth, cfg.bridge, cfg.depth_bias, cfg.escape_rate, cfg.base_seed,
    );
    let (prefix, prefix_ops, alphabet, seed_ops, out_dir, tag) =
        (&cfg.prefix, &prefix_ops, &alphabet, &clean_seed_ops, &cfg.out_dir, &cfg.tag);
    let (global_cex, pareto, tot_evals, tot_accepts, tot_sat_calls, tot_sat_unsat, tot_sat_timeouts, tot_cex_added) = (
        &global_cex, &pareto, &tot_evals, &tot_accepts, &tot_sat_calls, &tot_sat_unsat, &tot_sat_timeouts, &tot_cex_added,
    );

    std::thread::scope(|scope| {
        for tid in 0..cfg.threads {
            scope.spawn(move || {
                let mut rng = Rng::new(
                    base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                );
                let init_vec = global_cex.lock().unwrap().clone();
                let mut seen_global = init_vec.len();
                let mut oracle = Oracle256::new_dynamic_sort(n, sym);
                let mut seen_pats = HashSet::with_capacity(init_vec.len().max(256) * 2);
                let insert_pat = |oracle: &mut Oracle256, seen: &mut HashSet<u64>, pat: u64, prom: bool| -> bool {
                    if is_sorted_u64(n, pat) || !seen.insert(pat) {
                        return false;
                    }
                    oracle.push_pattern(pat, prom);
                    true
                };
                for &p in &init_vec {
                    insert_pat(&mut oracle, &mut seen_pats, p, false);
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

                let sync_global = |oracle: &mut Oracle256, seen: &mut HashSet<u64>, seen_g: &mut usize| {
                    let g = global_cex.lock().unwrap();
                    if g.len() > *seen_g {
                        for &p in &g[*seen_g..] {
                            insert_pat(oracle, seen, p, true);
                        }
                        *seen_g = g.len();
                    }
                };
                let push_cex = |oracle: &mut Oracle256,
                                seen: &mut HashSet<u64>,
                                seen_g: &mut usize,
                                full_failing: &[CE],
                                cex_in: u64,
                                rng: &mut Rng| {
                    let mut new_pats = Vec::with_capacity(6);
                    let p0 = apply_ces_one(prefix, cex_in);
                    new_pats.push(p0);
                    if sym {
                        new_pats.push(rev_comp_u64(n, p0));
                    }
                    let mut bonus = 0usize;
                    for _ in 0..16 {
                        if bonus >= 4 {
                            break;
                        }
                        let nb = cex_in ^ (1u64 << rng.usize(n));
                        if !eval_full_one(n, full_failing, nb) {
                            new_pats.push(apply_ces_one(prefix, nb));
                            bonus += 1;
                        }
                    }
                    let mut added = 0u64;
                    let mut g = global_cex.lock().unwrap();
                    for &p in &g[*seen_g..] {
                        insert_pat(oracle, seen, p, true);
                    }
                    for pat in new_pats {
                        if insert_pat(oracle, seen, pat, true) {
                            g.push(pat);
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

                let mut cand = Vec::with_capacity(cur_ops.len() + 16);
                let mut scratch = MutScratch::with_capacity(cur_ops.len() + 16);
                let mut rand_d = [Vec256::zero(); 64];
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
                                &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                            );
                        }
                        if cur_l > best_l_seen + 10 && rng.usize(100) < 2 {
                            if let Some((pl, pd, pops)) = pareto.random_pick(&mut rng) {
                                verified_ops = pops;
                                ver_l = pl;
                                ver_d = pd;
                                best_l_seen = best_l_seen.min(pl);
                                reset_to_anchor(
                                    &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                    &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                );
                            }
                        }
                    }
                    local_iters += 1;

                    cand.clear();
                    cand.extend_from_slice(&cur_ops);
                    let over_d = max_depth < 999 && cur_d > max_depth;
                    let best_at_d = pareto.best_l_at(max_depth).min(best_l_seen);
                    let del_pct = if over_d { 4 } else if cur_l > best_at_d { 38 } else { 22 };
                    let nmut = if rng.usize(100) < allow_2mut_pct { 2 } else { 1 };

                    let mut first_mut = usize::MAX;
                    for _ in 0..nmut {
                        if let Some(mpos) = mutate_valid(
                            &mctx, &mut cand, depth_bias || over_d, del_pct, &mut rng, &mut scratch,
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
                        let nd = if max_depth < 999 || depth_bias { nd } else { pdepth.ops_depth(&cand) };
                        if (depth_bias || over_d)
                            && ((nd > cur_d && rng.usize(100) < 92)
                                || (nd == cur_d && n_tail > cur_tail && rng.usize(100) < 85))
                        {
                            continue;
                        }
                        let need_sat = pareto.is_potentially_pareto(nl, nd)
                            || nl < ver_l
                            || (nd < ver_d && nl <= ver_l)
                            || unverified_steps >= 2500;

                        if need_sat {
                            sync_global(&mut oracle, &mut seen_pats, &mut seen_global);
                            if !oracle.is_valid(&cand) {
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    reset_to_anchor(
                                        &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                        &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                    );
                                }
                                continue;
                            }
                            if let Some(cex_in) = fast_random_cex_256(
                                n, sym, prefix_ops, &cand, &mut rng, &mut rand_d,
                            ) {
                                let full_chk = flatten_ops(prefix, &cand);
                                push_cex(
                                    &mut oracle, &mut seen_pats, &mut seen_global, &full_chk, cex_in, &mut rng,
                                );
                                if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                    reset_to_anchor(
                                        &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                        &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                    );
                                }
                                continue;
                            }

                            let full = flatten_ops(prefix, &cand);
                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                            match verify_cadical_sort_cex(n, &full, 4000) {
                                Some(Ok(())) => {
                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                    if nd <= max_depth {
                                        let mut pruned = cand.clone();
                                        oracle.strip_dead_ops(&mut pruned);
                                        if pruned.len() < cand.len() {
                                            let pfull = flatten_ops(prefix, &pruned);
                                            tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                            match verify_cadical_sort_cex(n, &pfull, 4000) {
                                                Some(Ok(())) => {
                                                    tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                    cand = pruned;
                                                }
                                                Some(Err(cex_in)) => push_cex(
                                                    &mut oracle, &mut seen_pats, &mut seen_global, &pfull, cex_in, &mut rng,
                                                ),
                                                None => {
                                                    tot_sat_timeouts.fetch_add(1, Ordering::Relaxed);
                                                }
                                            }
                                        }
                                    }
                                    verified_ops = cand.clone();
                                    ver_l = count_ops_ce(prefix.len(), &verified_ops);
                                    let dt = depth_and_tail_count(&pdepth, &verified_ops);
                                    ver_d = dt.0;
                                    reset_to_anchor(
                                        &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                        &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                    );
                                    local_accepts += 1;
                                    if ver_d <= max_depth && ver_l < best_l_seen {
                                        best_l_seen = ver_l;
                                    }
                                    pareto.record(n, prefix, &pdepth, &verified_ops, out_dir, tag, tid, t0);
                                }
                                Some(Err(cex_in)) => {
                                    push_cex(
                                        &mut oracle, &mut seen_pats, &mut seen_global, &full, cex_in, &mut rng,
                                    );
                                    if unverified_steps > 0 && !oracle.is_valid(&cur_ops) {
                                        reset_to_anchor(
                                            &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                            &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                        );
                                    } else {
                                        oracle.sync_ckpts(&cur_ops, 0);
                                    }
                                }
                                None => {
                                    tot_sat_timeouts.fetch_add(1, Ordering::Relaxed);
                                    if unverified_steps > 0 {
                                        reset_to_anchor(
                                            &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                            &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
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

                    if steps_since_esc >= escape_rate {
                        steps_since_esc = 0;
                        if cur_l < best_l_seen + 8 && (max_depth >= 999 || cur_d < max_depth + bridge) {
                            let roll = rng.usize(100);
                            if roll < 80 && !cur_ops.is_empty() {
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
                            } else if roll < 95 {
                                let (op, pos) = (alphabet[rng.usize(alphabet.len())], cur_ops.len());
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
                            } else {
                                let rk = 2 + rng.usize(3);
                                if let Some(rep) = ruin_and_repair(
                                    alphabet, &mut oracle, &verified_ops, rk, verified_ops.len() + 2, &mut rng,
                                ) {
                                    if max_depth >= 999 || pdepth.ops_depth(&rep) <= max_depth + bridge {
                                        let full = flatten_ops(prefix, &rep);
                                        tot_sat_calls.fetch_add(1, Ordering::Relaxed);
                                        match verify_cadical_sort_cex(n, &full, 3000) {
                                            Some(Ok(())) => {
                                                tot_sat_unsat.fetch_add(1, Ordering::Relaxed);
                                                verified_ops = rep;
                                                ver_l = count_ops_ce(prefix.len(), &verified_ops);
                                                ver_d = pdepth.ops_depth(&verified_ops);
                                                reset_to_anchor(
                                                    &mut cur_ops, &mut cur_l, &mut cur_d, &mut cur_tail,
                                                    &mut unverified_steps, &verified_ops, ver_l, &mut oracle,
                                                );
                                                pareto.record(n, prefix, &pdepth, &verified_ops, out_dir, tag, tid, t0);
                                            }
                                            Some(Err(cex_in)) => push_cex(
                                                &mut oracle, &mut seen_pats, &mut seen_global, &full, cex_in, &mut rng,
                                            ),
                                            None => {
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
        el, ev as f64 / 1e6, ev as f64 / el / 1e6, ac, sc, su, st, ca, final_cache, front_str
    );
    out
}
