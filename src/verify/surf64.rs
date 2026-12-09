//! `u64` Valid-Manifold Surfing Engine (`N <= 64`, Sort, Median, TopK, Trimmed):
//! Strictly stays on the `F = 0` valid network manifold (`L <-> L+k`), combining:
//! - Two-tier dynamic killer witness front (per-kind L1-hot ladder + shared bulk blocks)
//! - Valid-manifold mutations + 2-op neutral bridges + critical-path Depth-Snap
//! - Drain-to-Best delete pressure + `+1` Depth Bridge with Bridge-Floor Guard
//! - Automatic exact dead-gate stripping + shared multi-thread Pareto pool.

use crate::network::{
    count_ops_ce, critical_op_indices_into, Mode, Op, PrefixDepth, Rng, CE,
};
use crate::verify::simd256::{
    all_ops_64, mutate_valid, validate_mode_n, validate_wire_bounds, Block256, MutCtx,
    MutScratch, Oracle256, ParetoPool,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Deterministic odd-even transposition sort (`n` layers, symmetric when `sym && n % 2 == 0`),
/// guaranteeing a 100%-valid fallback for every mode (`Sort`, `Median`, `TopK`, `Trimmed`).
fn odd_even_fallback_ops(n: usize, sym: bool) -> Vec<Op> {
    let mut ops = Vec::with_capacity(n * n / 2);
    for layer in 0..n {
        let mut i = layer & 1;
        while i + 1 < n {
            if !sym || i <= n - 2 - i {
                ops.push(if sym { Op::sym_even(i, i + 1, n) } else { Op::single(i, i + 1) });
            }
            i += 2;
        }
    }
    ops
}

fn build_valid_init_ops(
    n: usize,
    sym: bool,
    oracle: &mut Oracle256,
    alphabet: &[Op],
    rng: &mut Rng,
) -> Vec<Op> {
    let mut ops = Vec::new();
    while let Some(pat) = oracle.first_failing_output(&ops) {
        let mut chosen = alphabet[rng.usize(alphabet.len())];
        for _ in 0..64 {
            let cand = alphabet[rng.usize(alphabet.len())];
            let a_fix = ((pat >> cand.a.i) & 1) == 1 && ((pat >> cand.a.j) & 1) == 0;
            let b_fix =
                cand.a != cand.b && ((pat >> cand.b.i) & 1) == 1 && ((pat >> cand.b.j) & 1) == 0;
            if a_fix || b_fix {
                chosen = cand;
                break;
            }
        }
        ops.push(chosen);
        if ops.len() > n * n {
            ops.extend(odd_even_fallback_ops(n, sym));
            break;
        }
    }
    assert!(oracle.is_valid(&ops), "build_valid_init_ops failed to construct a valid network");
    oracle.strip_dead_ops(&mut ops);
    ops
}

pub struct Surf64Config {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub threads: usize,
    pub seconds: f64,
    pub prefix: Vec<CE>,
    pub states_primary: Vec<u64>,
    pub states_secondary: Vec<u64>,
    pub seed_ops: Vec<Vec<Op>>,
    pub max_depth: usize,
    pub depth_bias: bool,
    pub escape_rate: u64,
    pub out_dir: PathBuf,
    pub tag: String,
    pub base_seed: u64,
}

/// Run multi-threaded `u64` Valid-Manifold Surfing (strictly `F = 0`, `2 <= N <= 64`).
pub fn run_surf64(cfg: Surf64Config) -> Vec<(usize, usize, Vec<CE>)> {
    validate_mode_n(cfg.n, cfg.mode);
    validate_wire_bounds(cfg.n, &cfg.prefix, &[]);
    for sops in &cfg.seed_ops {
        validate_wire_bounds(cfg.n, &[], sops);
    }

    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let pdepth = PrefixDepth::from_prefix(&cfg.prefix);
    let alphabet = all_ops_64(cfg.n, cfg.sym);
    let mut pack_rng = Rng(cfg.base_seed ^ 0x517cc1b727220a95);
    let packed_s1 = Arc::new(Block256::pack_slice(&cfg.states_primary, &mut pack_rng));
    let packed_s2 = Arc::new(if cfg.states_secondary.is_empty() {
        Vec::new()
    } else {
        Block256::pack_slice(&cfg.states_secondary, &mut pack_rng)
    });

    let pareto = ParetoPool::new("SURF", "NEW PARETO");
    let tot_evals = AtomicU64::new(0);
    let tot_accepts = AtomicU64::new(0);
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs_f64(cfg.seconds);

    println!(
        "surf64: {:?} N={} sym={} |O|={}+{} pref={} maxD={} threads={} time={:.1}s",
        cfg.mode,
        cfg.n,
        cfg.sym,
        cfg.states_primary.len(),
        cfg.states_secondary.len(),
        cfg.prefix.len(),
        cfg.max_depth,
        cfg.threads,
        cfg.seconds
    );

    let (n, mode, sym, max_depth, depth_bias) =
        (cfg.n, cfg.mode, cfg.sym, cfg.max_depth, cfg.depth_bias);
    let (prefix, seeds, out_dir, tag) = (&cfg.prefix, &cfg.seed_ops, &cfg.out_dir, &cfg.tag);

    std::thread::scope(|scope| {
        for tid in 0..cfg.threads {
            let (b1, b2) = (Arc::clone(&packed_s1), Arc::clone(&packed_s2));
            let escape_rate =
                (cfg.escape_rate.max(64) * [1, 2, 4, 8, 1, 3, 6, 12][tid % 8] / 2).max(64);
            let allow_2mut_pct = [15, 25, 35, 20, 10, 30, 40, 25][tid % 8];
            let seed =
                cfg.base_seed.wrapping_add((tid as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
            let (alphabet, pareto, tot_evals, tot_accepts) =
                (&alphabet, &pareto, &tot_evals, &tot_accepts);

            scope.spawn(move || {
                let mut rng = Rng(seed);
                let mut oracle = Oracle256::from_packed(n, mode, sym, b1, b2, rng.next());

                let mut cur_ops = if !seeds.is_empty() {
                    let mut v = seeds[tid % seeds.len()].clone();
                    if oracle.is_valid(&v) {
                        oracle.strip_dead_ops(&mut v);
                        v
                    } else {
                        build_valid_init_ops(n, sym, &mut oracle, alphabet, &mut rng)
                    }
                } else {
                    build_valid_init_ops(n, sym, &mut oracle, alphabet, &mut rng)
                };
                oracle.sync_ckpts(&cur_ops, 0);

                let mut cur_l = count_ops_ce(prefix.len(), &cur_ops);
                let mut cur_d = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                if oracle.is_valid(&cur_ops) {
                    pareto.record(n, prefix, &pdepth, &cur_ops, out_dir, tag, tid, t0);
                }

                let mut cand = Vec::with_capacity(cur_ops.len() + 16);
                let mut scratch = MutScratch::with_capacity(cur_ops.len() + 16);
                let mctx = MutCtx { n, sym, alphabet, prefix_wl: &pdepth.wl, allow_conj: false };
                let (mut local_evals, mut local_iters, mut local_accepts, mut steps_since_esc) =
                    (0u64, 0u64, 0u64, 0u64);
                let mut best_l_seen = cur_l;

                loop {
                    if (local_iters & 4095) == 0 {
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
                        if cur_l > best_l_seen + 6 && rng.usize(100) < 25 {
                            if let Some((pl, pd, pops)) = pareto.random_pick(&mut rng) {
                                cur_ops = pops;
                                cur_l = pl;
                                cur_d = if max_depth < 999 { pd } else { 0 };
                                best_l_seen = best_l_seen.min(pl);
                                oracle.sync_ckpts(&cur_ops, 0);
                            }
                        }
                    }
                    local_iters += 1;

                    cand.clear();
                    cand.extend_from_slice(&cur_ops);
                    let over_d = max_depth < 999 && cur_d > max_depth;
                    let best_at_d = pareto.best_l_at(max_depth).min(best_l_seen);
                    let del_pct = if over_d { 2 } else if cur_l > best_at_d { 38 } else { 22 };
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

                    let cand_d = if max_depth < 999 {
                        let cd = pdepth.ops_depth(&cand);
                        if cd > max_depth + 1
                            || (cd > max_depth && count_ops_ce(prefix.len(), &cand) + 1 < best_at_d)
                        {
                            continue;
                        }
                        cd
                    } else {
                        0
                    };

                    local_evals += 1;
                    steps_since_esc += 1;

                    if oracle.is_valid_from(&cand, first_mut) {
                        local_accepts += 1;
                        let nl = count_ops_ce(prefix.len(), &cand);
                        let ol = cur_l;
                        cur_ops.clear();
                        cur_ops.extend_from_slice(&cand);
                        if (nl < ol || (local_accepts & 127) == 0) && cand_d <= max_depth {
                            oracle.strip_dead_ops(&mut cur_ops);
                            cur_l = count_ops_ce(prefix.len(), &cur_ops);
                            cur_d = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                        } else {
                            oracle.sync_ckpts(&cur_ops, first_mut);
                            cur_l = nl;
                            cur_d = cand_d;
                        }
                        if cur_d <= max_depth && cur_l < best_l_seen {
                            best_l_seen = cur_l;
                        }
                        pareto.record(n, prefix, &pdepth, &cur_ops, out_dir, tag, tid, t0);
                    }

                    if steps_since_esc >= escape_rate {
                        steps_since_esc = 0;
                        if !cur_ops.is_empty() {
                            if cur_l <= best_l_seen + 2 {
                                critical_op_indices_into(
                                    &pdepth.wl, &cur_ops, &mut scratch.op_ly, &mut scratch.crit,
                                );
                                let mut pos = rng.usize(cur_ops.len());
                                for _ in 0..8 {
                                    let p = rng.usize(cur_ops.len());
                                    if !scratch.crit.contains(&p) {
                                        pos = p;
                                        break;
                                    }
                                }
                                let dup = cur_ops[pos];
                                cur_ops.insert(pos, dup);
                                let new_d = if max_depth < 999 { pdepth.ops_depth(&cur_ops) } else { 0 };
                                if max_depth < 999 && new_d > max_depth + 1 {
                                    cur_ops.remove(pos);
                                } else {
                                    cur_l += dup.nce();
                                    cur_d = new_d;
                                    oracle.sync_ckpts(&cur_ops, pos);
                                }
                            } else if rng.usize(100) < 35 {
                                if let Some((pl, pd, pops)) = pareto.random_pick(&mut rng) {
                                    cur_ops = pops;
                                    cur_l = pl;
                                    cur_d = if max_depth < 999 { pd } else { 0 };
                                    oracle.sync_ckpts(&cur_ops, 0);
                                }
                            }
                        }
                    }
                }
                tot_evals.fetch_add(local_evals, Ordering::Relaxed);
                tot_accepts.fetch_add(local_accepts, Ordering::Relaxed);
            });
        }
    });

    let dt = t0.elapsed().as_secs_f64().max(1e-6);
    let (ev, ac) = (tot_evals.load(Ordering::Relaxed), tot_accepts.load(Ordering::Relaxed));
    let (front_str, out) = pareto.snapshot_summary(prefix);
    println!(
        "=== SURF64 DONE ({:.2}s): {:.2}M evals ({:.2}M/s, {} valid accepts) | Pareto: [{}] ===",
        dt, ev as f64 / 1e6, ev as f64 / dt / 1e6, ac, front_str
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::network::sorted_target_u64;

    fn eval_scalar_ref(n: usize, mode: Mode, ops: &[Op], s1: &[u64], s2: &[u64]) -> bool {
        let apply = |mut x: u64| -> u64 {
            for &op in ops {
                let c = op.a;
                let sw = ((x >> c.i) & 1) & !((x >> c.j) & 1);
                x ^= (sw << c.i) ^ (sw << c.j);
                if op.b != op.a {
                    let c2 = op.b;
                    let sw2 = ((x >> c2.i) & 1) & !((x >> c2.j) & 1);
                    x ^= (sw2 << c2.i) ^ (sw2 << c2.j);
                }
            }
            x
        };
        let m = n >> 1;
        match mode {
            Mode::Sort => s1.iter().all(|&x| apply(x) == sorted_target_u64(n, x.count_ones() as usize)),
            Mode::Median => {
                let ok1 = s1.iter().all(|&x| {
                    let y = apply(x);
                    if (n & 1) == 1 { ((y >> m) & 1) == 0 } else { (((y >> (m - 1)) | (y >> m)) & 1) == 0 }
                });
                let ok2 = s2.iter().all(|&x| {
                    let y = apply(x);
                    if (n & 1) == 1 { ((y >> m) & 1) == 1 } else { (((y >> (m - 1)) & (y >> m)) & 1) == 1 }
                });
                ok1 && ok2
            }
            Mode::TopK(k) => {
                let hi_mask = ((1u64 << k) - 1) << (n - k);
                s1.iter().all(|&x| (apply(x) & hi_mask) == hi_mask)
            }
            Mode::Trimmed(t) => {
                let (hi_mask, lo_mask) = (((1u64 << t) - 1) << (n - t), (1u64 << t) - 1);
                s1.iter().all(|&x| (apply(x) & hi_mask) == hi_mask)
                    && s2.iter().all(|&x| (apply(x) & lo_mask) == 0)
            }
        }
    }

    #[test]
    fn test_avx2_oracle_and_checkpoint_parity_all_modes() {
        let mut rng = Rng(0xA5A5_1234_5678_9ABC);
        for &(n, mode, sym) in &[
            (10, Mode::Sort, false),
            (10, Mode::Sort, true),
            (9, Mode::Median, false),
            (10, Mode::Median, false),
            (10, Mode::TopK(3), false),
            (10, Mode::Trimmed(2), false),
        ] {
            let (mut s1, mut s2) = (Vec::new(), Vec::new());
            for x in 1u64..((1u64 << n) - 1) {
                let w = x.count_ones() as usize;
                match mode {
                    Mode::Sort => if s1.len() < 700 { s1.push(x); },
                    Mode::Median => {
                        let m = n >> 1;
                        if (n & 1) == 1 {
                            if w == m { s1.push(x); } else if w == m + 1 { s2.push(x); }
                        } else if w == m - 1 {
                            s1.push(x);
                        } else if w == m + 1 {
                            s2.push(x);
                        }
                    }
                    Mode::TopK(k) => if w == k { s1.push(x); },
                    Mode::Trimmed(t) => if w == t { s1.push(x); } else if w == n - t { s2.push(x); },
                }
            }
            let alphabet = all_ops_64(n, sym);
            let b1 = Arc::new(Block256::pack_slice(&s1, &mut rng));
            let b2 = Arc::new(if s2.is_empty() { Vec::new() } else { Block256::pack_slice(&s2, &mut rng) });
            let mut oracle = Oracle256::from_packed(n, mode, sym, b1, b2, rng.next());
            let mut base_ops = build_valid_init_ops(n, sym, &mut oracle, &alphabet, &mut rng);
            oracle.sync_ckpts(&base_ops, 0);
            assert!(eval_scalar_ref(n, mode, &base_ops, &s1, &s2));
            assert!(oracle.is_valid(&base_ops));

            for _ in 0..40 {
                let mut cand = base_ops.clone();
                let pos = rng.usize(cand.len());
                if (rng.next() & 1) == 0 { cand.remove(pos); } else { cand[pos] = alphabet[rng.usize(alphabet.len())]; }
                assert_eq!(
                    oracle.is_valid_from(&cand, pos),
                    eval_scalar_ref(n, mode, &cand, &s1, &s2),
                    "parity mismatch for n={n} mode={mode:?} sym={sym} pos={pos}"
                );
            }
            oracle.strip_dead_ops(&mut base_ops);
            assert!(eval_scalar_ref(n, mode, &base_ops, &s1, &s2));
        }
    }
}
