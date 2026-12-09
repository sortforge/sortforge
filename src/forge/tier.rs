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
//! 3. `warp-tier`: GPU multi-item warp (`W` lanes x `M` regs/lane, e.g. `8x2=16`, `16x2=32`,
//!    `32x2=64`, `8x4=32`): alternates FREE in-lane `Sort_M` (0 shuffles) with ONE single
//!    `__shfl_xor_sync` selective cross-lane compare-exchange per round!

use super::common::{
    cegis_loop, low_mask_u64, parallel_scan_schedules, scan_exhaustive_64,
    verify_ces_tseitin_outcome, verify_wires_tseitin, SatOutcome, SelectionTask, VerifyOutcome,
};
use crate::json::write_file_creating_parents;
use crate::network::Rng;
use crate::sat::{FLit, Sat};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

pub type TierTask = SelectionTask;

type Simd2Plan = (Vec<Vec<usize>>, Vec<u32>);
type WarpRound = (usize, u64, (usize, usize));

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
            let (va, vb) = (cur[base + a], cur[base + b]);
            cur[base + a] = sat.mk_and(va, vb);
            cur[base + b] = sat.mk_or(va, vb);
        }
    }
}

/// Generate lean, deduplicated non-trivial random seeds for CEGIS warm-start.
fn make_seeds(n: usize, count: usize, seed: u64) -> Vec<u64> {
    let mask = low_mask_u64(n);
    let mut rng = Rng::new(seed);
    let mut seeds = Vec::with_capacity(count);
    for _ in 0..count {
        let x = rng.next() & mask;
        if x != 0 && x != mask {
            seeds.push(x);
        }
    }
    seeds.sort_unstable();
    seeds.dedup();
    seeds
}

/// Fast 64-way SWAR random pre-filter for `N > 16` (zero bit-matrix transpose!).
fn random_swar_cexs(
    n: usize,
    task: TierTask,
    chunks: usize,
    seed: u64,
    max_found: usize,
    mut eval: impl FnMut(&[u64], &mut [u64]),
) -> Vec<u64> {
    let mut rng = Rng::new(seed);
    let mut inp = vec![0u64; n];
    let mut out = vec![0u64; n];
    let mut bad = Vec::new();
    for _ in 0..chunks {
        for slot in &mut inp {
            *slot = rng.next();
        }
        eval(&inp, &mut out);
        let mut bm = task.check_bad_64(n, &inp, &out);
        while bm != 0 {
            let lane = bm.trailing_zeros() as usize;
            bm &= bm - 1;
            let mut x = 0u64;
            for (w, &plane) in inp.iter().enumerate() {
                if ((plane >> lane) & 1) != 0 {
                    x |= 1u64 << w;
                }
            }
            bad.push(x);
            if bad.len() >= max_found {
                return bad;
            }
        }
    }
    bad
}

#[inline]
fn eval_ces_64(n: usize, ces: &[(usize, usize)], inp: &[u64], out: &mut [u64]) {
    out[..n].copy_from_slice(&inp[..n]);
    for &(lo, hi) in ces {
        let (a, b) = (out[lo], out[hi]);
        out[lo] = a & b;
        out[hi] = a | b;
    }
}

/// Exact verifier for a 2-input CE sequence on `N <= 64` wires (SWAR for `N <= 16`, SWAR + Tseitin for `N > 16`).
/// Returns `Ok(cexs)` (`cexs.is_empty()` iff 100% valid) or `Err(())` on Tseitin timeout.
fn sample_counterexamples(
    n: usize,
    task: TierTask,
    ces: &[(usize, usize)],
    max_found: usize,
    timeout_ms: u64,
) -> Result<Vec<u64>, ()> {
    if n <= 16 {
        return Ok(scan_exhaustive_64(
            n,
            max_found,
            |inp, out| eval_ces_64(n, ces, inp, out),
            |inp, out| task.check_bad_64(n, inp, out),
        ));
    }
    let pre = random_swar_cexs(n, task, 256, 0x9e3779b97f4a7c15 ^ (ces.len() as u64), max_found, |inp, out| {
        eval_ces_64(n, ces, inp, out);
    });
    if !pre.is_empty() {
        return Ok(pre);
    }
    match verify_ces_tseitin_outcome(n, task, ces, 0, timeout_ms.clamp(1, 60_000)) {
        VerifyOutcome::Valid => Ok(Vec::new()),
        VerifyOutcome::Cex(x) => Ok(vec![x]),
        VerifyOutcome::Timeout => Err(()),
    }
}

// ============================================================================
// MODE 1: `simd-1reg` (L=8 AVX2, L=16 AVX-512)
// ============================================================================

const VPSHUFD_INVS: [[usize; 4]; 9] = [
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
        "simd-1reg supports L=8 (AVX2) or L=16 (AVX-512), got {n}"
    );
    cfg.task.validate(n);
    let d = cfg.depth;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    eprintln!(
        "[tier-forge simd-1reg] L={n} task={} D={d} max_cross={}",
        cfg.task.label(),
        cfg.max_cross
    );

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut g_var = vec![vec![vec![0i32; n]; n]; d];
    let mut idle_var = vec![vec![0i32; n]; d];
    let mut is_cross = vec![0i32; d];

    for l in 0..d {
        is_cross[l] = sat.new_var();
        let intra_sel: Vec<i32> = (0..VPSHUFD_INVS.len()).map(|_| sat.new_var()).collect();
        let mut all_modes = vec![is_cross[l]];
        all_modes.extend_from_slice(&intra_sel);
        sat.encode_exactly_one(&all_modes);

        for (i, row) in g_var[l].iter_mut().enumerate().take(n) {
            for (j, slot) in row.iter_mut().enumerate().take(n) {
                if i != j {
                    *slot = sat.new_var();
                }
            }
        }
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
            sat.encode_exactly_one(&inc);
        }
        // Compact intra/cross gating: 1 clause per directed gate (8x fewer clauses!)
        for i in 0..n {
            for (j, &g_ij) in g_var[l][i].iter().enumerate().take(n) {
                if i == j {
                    continue;
                }
                let mut cl = vec![-g_ij, is_cross[l]];
                if i / 4 == j / 4 {
                    for (ki, perm) in VPSHUFD_INVS.iter().enumerate() {
                        if perm[i % 4] == j % 4 {
                            cl.push(intra_sel[ki]);
                        }
                    }
                }
                sat.add_clause(&cl);
            }
        }
    }
    sat.encode_at_most_k(&is_cross, cfg.max_cross);

    let add_example = |sat: &mut Sat, x: u64| {
        let mut cur: Vec<FLit> = (0..n)
            .map(|w| if ((x >> w) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for l in 0..d {
            let nxt: Vec<FLit> = (0..n).map(|_| FLit::Lit(sat.new_var())).collect();
            for w in 0..n {
                sat.encode_imp_eq(FLit::Lit(idle_var[l][w]), nxt[w], cur[w]);
                for other in 0..n {
                    if other != w {
                        sat.encode_imp_and(FLit::Lit(g_var[l][w][other]), nxt[w], cur[w], cur[other]);
                        sat.encode_imp_or(FLit::Lit(g_var[l][other][w]), nxt[w], cur[w], cur[other]);
                    }
                }
            }
            cur = nxt;
        }
        cfg.task.encode_postcond(n, sat, x, &cur);
    };

    let mut seeds = make_seeds(n, if n == 8 { 28 } else { 36 }, 0x123456789abcdef);
    for i in 0..n.min(8) {
        seeds.push(1u64 << i);
    }
    seeds.sort_unstable();
    seeds.dedup();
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
            let mut flat_ces = Vec::new();
            let mut cross_flags = Vec::with_capacity(d);
            for l in 0..d {
                cross_flags.push(sat.val_true(is_cross[l]));
                let mut ly = Vec::new();
                for (i, row) in g_var[l].iter().enumerate().take(n) {
                    for (j, &gv) in row.iter().enumerate().take(n) {
                        if i != j && sat.val_true(gv) {
                            ly.push((i, j));
                            flat_ces.push((i, j));
                        }
                    }
                }
                layers.push(ly);
            }
            (layers, flat_ces, cross_flags)
        },
        |(_, flat_ces, _)| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            sample_counterexamples(n, cfg.task, flat_ces, 16, rem_ms)
        },
        |sat, x| {
            add_example(sat, x);
            total_ex += 1;
        },
    );

    match outcome {
        SatOutcome::Sat((layers, flat_ces, cross_flags)) => {
            let n_cross = cross_flags.iter().filter(|&&c| c).count();
            eprintln!(
                "[tier-forge simd-1reg L={n} {} D={d}] VERIFIED ALL 2^{n}! cross_vpermd={n_cross} intra_vpshufd={} CEs={} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                d - n_cross,
                flat_ces.len(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_simd_1reg_json(Path::new(path), n, cfg.task, &layers, &cross_flags);
            }
            true
        }
        SatOutcome::Unsat => {
            eprintln!(
                "[tier-forge simd-1reg L={n} {} D={d} C<={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                cfg.max_cross,
                t0.elapsed().as_secs_f64()
            );
            false
        }
        SatOutcome::Timeout => {
            eprintln!(
                "[tier-forge simd-1reg L={n} {} D={d} C<={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                cfg.max_cross,
                t0.elapsed().as_secs_f64()
            );
            false
        }
    }
}

fn save_simd_1reg_json(
    path: &Path,
    n: usize,
    task: TierTask,
    layers: &[Vec<(usize, usize)>],
    cross_flags: &[bool],
) {
    let n_cross = cross_flags.iter().filter(|&&c| c).count();
    let total_ces: usize = layers.iter().map(Vec::len).sum();
    let mut s = format!(
        "{{\n  \"model\": \"simd-1reg\",\n  \"lanes\": {n},\n  \"task\": \"{}\",\n  \"depth\": {},\n  \"cross_vpermd\": {n_cross},\n  \"intra_vpshufd\": {},\n  \"ces\": {total_ces},\n  \"layers\": [\n",
        task.label(),
        layers.len(),
        layers.len() - n_cross
    );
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
    write_file_creating_parents(path, &s).expect("failed to write simd-1reg JSON");
}

// ============================================================================
// MODE 2: `simd-2reg` (2 x L: 2x4=8 NEON, 2x8=16 AVX2, 2x16=32 AVX-512)
// ============================================================================

pub struct Simd2RegConfig {
    pub lanes: usize, // pow2 in 4..=32 (N = 2*L <= 64)
    pub task: TierTask,
    pub rounds: usize, // Total vertical rounds R >= 2 (shuffles = R - 1)
    pub scan_trials: usize,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

fn simd2_perm_pool(l: usize) -> Vec<Vec<usize>> {
    let mut pool: Vec<Vec<usize>> = Vec::new();
    for m in 1..l {
        pool.push((0..l).map(|i| i ^ m).collect());
    }
    for k in 1..l {
        pool.push((0..l).map(|i| (i + k) % l).collect());
    }
    pool.push((0..l).map(|i| l - 1 - i).collect());
    if l == 8 {
        pool.push(vec![0, 4, 1, 5, 2, 6, 3, 7]);
        pool.push(vec![0, 2, 4, 6, 1, 3, 5, 7]);
        pool.push(vec![0, 2, 1, 4, 3, 6, 5, 7]);
    }
    pool.sort();
    pool.dedup();
    pool
}

fn eval_simd_2reg_64(l: usize, perms: &[Vec<usize>], dirs: &[u32], inp: &[u64], out: &mut [u64]) {
    for i in 0..l {
        let (a, b) = (inp[i], inp[l + i]);
        out[i] = a & b;
        out[l + i] = a | b;
    }
    let mut r1p = [0u64; 32];
    for t in 1..perms.len() {
        for i in 0..l {
            r1p[i] = out[l + perms[t][i]];
        }
        let dm = dirs[t];
        for i in 0..l {
            let (a, b) = (out[i], r1p[i]);
            let (lo, hi) = (a & b, a | b);
            if ((dm >> i) & 1) != 0 {
                out[i] = hi;
                out[l + i] = lo;
            } else {
                out[i] = lo;
                out[l + i] = hi;
            }
        }
    }
}

fn verify_simd_2reg_outcome(
    l: usize,
    task: TierTask,
    perms: &[Vec<usize>],
    dirs: &[u32],
    max_found: usize,
    timeout_ms: u64,
) -> Result<Vec<u64>, ()> {
    let n = 2 * l;
    if n <= 16 {
        return Ok(scan_exhaustive_64(
            n,
            max_found,
            |inp, out| eval_simd_2reg_64(l, perms, dirs, inp, out),
            |inp, out| task.check_bad_64(n, inp, out),
        ));
    }
    let pre = random_swar_cexs(
        n,
        task,
        256,
        0xabcdef0123456789u64 ^ (dirs.iter().sum::<u32>() as u64),
        max_found,
        |inp, out| eval_simd_2reg_64(l, perms, dirs, inp, out),
    );
    if !pre.is_empty() {
        return Ok(pre);
    }
    match verify_wires_tseitin(n, task, 0, timeout_ms.clamp(1, 60_000), |sat, inputs| {
        let mut w = inputs.to_vec();
        let emit_ce = |sat: &mut Sat, a: i32, b: i32| -> (i32, i32) {
            let (lo, hi) = (sat.new_var(), sat.new_var());
            sat.add_clause(&[-lo, a]);
            sat.add_clause(&[-lo, b]);
            sat.add_clause(&[-a, -b, lo]);
            sat.add_clause(&[-a, hi]);
            sat.add_clause(&[-b, hi]);
            sat.add_clause(&[-hi, a, b]);
            (lo, hi)
        };
        for i in 0..l {
            let (lo, hi) = emit_ce(sat, w[i], w[l + i]);
            w[i] = lo;
            w[l + i] = hi;
        }
        for t in 1..perms.len() {
            let r1p: Vec<i32> = (0..l).map(|i| w[l + perms[t][i]]).collect();
            let dm = dirs[t];
            for i in 0..l {
                let (lo, hi) = emit_ce(sat, w[i], r1p[i]);
                if ((dm >> i) & 1) != 0 {
                    w[i] = hi;
                    w[l + i] = lo;
                } else {
                    w[i] = lo;
                    w[l + i] = hi;
                }
            }
        }
        w
    }) {
        VerifyOutcome::Valid => Ok(Vec::new()),
        VerifyOutcome::Cex(x) => Ok(vec![x]),
        VerifyOutcome::Timeout => Err(()),
    }
}

/// Fast CEGIS solver for `simd-2reg` with FIXED permutation schedule `perms[0..R]`.
fn solve_simd2_fixed_perms(
    l: usize,
    task: TierTask,
    perms: &[Vec<usize>],
    deadline: Instant,
    stop: Option<Arc<AtomicBool>>,
) -> Option<Vec<u32>> {
    let n = 2 * l;
    let r = perms.len();
    let rem0 = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
    let mut sat = Sat::new(rem0);
    if let Some(s) = stop {
        sat.set_stop_flag(s);
    }
    let mut dir_var = vec![vec![0i32; l]; r];
    for (t, row) in dir_var.iter_mut().enumerate().take(r).skip(1) {
        for slot in row.iter_mut().take(l) {
            *slot = sat.new_var();
        }
        if t == r - 1 && task == TierTask::Sort {
            for &dv in row.iter().take(l) {
                sat.add_clause(&[-dv]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut r0: Vec<FLit> = Vec::with_capacity(l);
        let mut r1: Vec<FLit> = Vec::with_capacity(l);
        for i in 0..l {
            let (a, b) = (((x >> i) & 1) != 0, ((x >> (l + i)) & 1) != 0);
            r0.push(if a && b { FLit::True } else { FLit::False });
            r1.push(if a || b { FLit::True } else { FLit::False });
        }
        for t in 1..r {
            let perm = &perms[t];
            let mut nr0 = Vec::with_capacity(l);
            let mut nr1 = Vec::with_capacity(l);
            for i in 0..l {
                let (a, b) = (r0[i], r1[perm[i]]);
                if a == b {
                    nr0.push(a);
                    nr1.push(b);
                } else if t == r - 1 && task == TierTask::Sort {
                    nr0.push(sat.mk_and(a, b));
                    nr1.push(sat.mk_or(a, b));
                } else {
                    let d = FLit::Lit(dir_var[t][i]);
                    match (a, b) {
                        (FLit::False, FLit::True) | (FLit::True, FLit::False) => {
                            nr0.push(d);
                            nr1.push(d.neg());
                        }
                        _ => {
                            let (o0, o1) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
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

    for x in make_seeds(n, 32, 0xfeedfacecafebeef) {
        add_example(&mut sat, x);
    }

    cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            let mut dirs = vec![0u32; r];
            for t in 1..r {
                let mut dm = 0u32;
                for (i, &dv) in dir_var[t].iter().enumerate().take(l) {
                    if sat.val_true(dv) {
                        dm |= 1u32 << i;
                    }
                }
                dirs[t] = dm;
            }
            dirs
        },
        |dirs| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            verify_simd_2reg_outcome(l, task, perms, dirs, 16, rem_ms)
        },
        add_example,
    )
    .into_option()
}

fn scan_simd_2reg(cfg: &Simd2RegConfig) -> bool {
    let (l, r) = (cfg.lanes, cfg.rounds);
    let n = 2 * l;
    let pool = simd2_perm_pool(l);
    let t0 = Instant::now();
    eprintln!(
        "[tier-forge simd-2reg-scan] 2x{l}={n} task={} R={r} shfl={} pool={} trials={}",
        cfg.task.label(),
        r - 1,
        pool.len(),
        cfg.scan_trials
    );

    let tried = AtomicUsize::new(0);
    let nthreads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let xor_p = |m: usize| -> Vec<usize> { (0..l).map(|i| i ^ m).collect() };
    let rot_p = |k: usize| -> Vec<usize> { (0..l).map(|i| (i + k) % l).collect() };
    let pow2s: Vec<usize> = (0..l.trailing_zeros()).map(|b| 1usize << b).collect();

    let winner = parallel_scan_schedules(cfg.scan_trials, nthreads, cfg.timeout_sec, |idx, stop, deadline| {
        tried.fetch_add(1, Ordering::Relaxed);
        let mut rng = Rng::new(0x517cc1b727220a95u64 ^ (idx as u64 + 1).wrapping_mul(0x94d049bb133111eb));
        let mut perms = Vec::with_capacity(r);
        perms.push((0..l).collect());
        let cycle_xor = |perms: &mut Vec<Vec<usize>>, ms: &[usize]| {
            for t in 1..r {
                perms.push(xor_p(ms[(t - 1) % ms.len()]));
            }
        };
        match idx {
            0 => perms.resize(r, rot_p(1)),
            1 => {
                let (p1, p3) = (rot_p(1), rot_p(3));
                for t in 1..r {
                    perms.push(if t % 2 == 1 { p1.clone() } else { p3.clone() });
                }
            }
            2 => perms.resize(r, (0..l).map(|i| (i / 2) + (i % 2) * (l / 2)).collect()),
            3 => {
                let mut ms = pow2s.clone();
                ms.push(l - 1);
                cycle_xor(&mut perms, &ms);
            }
            4 => {
                let mut ms = vec![l - 1];
                ms.extend_from_slice(&pow2s);
                cycle_xor(&mut perms, &ms);
            }
            5 => {
                let ms: &[usize] = match l {
                    4 => &[1, 2, 3],
                    8 => &[1, 2, 4, 3, 7, 1, 2, 4],
                    _ => &[1, 2, 4, 8, 15],
                };
                cycle_xor(&mut perms, ms);
            }
            6 => {
                let (prev, prot) = ((0..l).map(|i| l - 1 - i).collect::<Vec<_>>(), rot_p(1));
                for t in 1..r {
                    perms.push(if t % 2 == 1 { prev.clone() } else { prot.clone() });
                }
            }
            7 => {
                let ms: &[usize] = match l {
                    4 => &[1, 2, 1, 3, 2, 1],
                    8 => &[1, 2, 1, 4, 2, 1, 7, 4, 2, 1],
                    _ => &[1, 2, 1, 4, 2, 1, 8, 4, 2, 1, 15, 8, 4, 2, 1],
                };
                cycle_xor(&mut perms, ms);
            }
            _ => {
                for _ in 1..r {
                    perms.push(pool[rng.usize(pool.len())].clone());
                }
            }
        }
        let budget = Duration::from_millis(if idx < 8 { 12_000 } else { 5_000 });
        let trial_deadline = (Instant::now() + budget).min(deadline);
        if trial_deadline <= Instant::now() {
            return None;
        }
        solve_simd2_fixed_perms(l, cfg.task, &perms, trial_deadline, Some(Arc::clone(stop)))
            .map(|dirs| (idx, (perms, dirs)))
    });

    if let Some((idx, (perms, dirs))) = winner {
        let nb = dirs.iter().filter(|&&m| m != 0).count();
        eprintln!(
            "[tier-forge simd-2reg-scan 2x{l}={n} {} R={r} shfl={}] FOUND & VERIFIED ALL 2^{n}! blends={nb} (trial #{idx}, {:.2}s)",
            cfg.task.label(),
            r - 1,
            t0.elapsed().as_secs_f64()
        );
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
    let l = cfg.lanes;
    assert!(
        l.is_power_of_two() && (4..=32).contains(&l),
        "simd-2reg requires power-of-2 lanes in 4..=32, got {l}"
    );
    assert!(cfg.rounds >= 2, "simd-2reg requires rounds >= 2, got {}", cfg.rounds);
    let n = 2 * l;
    cfg.task.validate(n);

    if cfg.scan_trials > 0 {
        return scan_simd_2reg(&cfg);
    }

    let r = cfg.rounds;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    eprintln!(
        "[tier-forge simd-2reg] 2x{l}={n} task={} rounds={r} shuffles={}",
        cfg.task.label(),
        r - 1
    );

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut p_var = vec![vec![vec![0i32; l]; l]; r];
    let mut dir_var = vec![vec![0i32; l]; r];

    for t in 1..r {
        for i in 0..l {
            for slot in p_var[t][i].iter_mut().take(l) {
                *slot = sat.new_var();
            }
            dir_var[t][i] = sat.new_var();
        }
        for row in p_var[t].iter().take(l) {
            sat.encode_exactly_one(row);
        }
        for j in 0..l {
            let col: Vec<i32> = p_var[t].iter().take(l).map(|row| row[j]).collect();
            sat.encode_exactly_one(&col);
        }
        if t == r - 1 && cfg.task == TierTask::Sort {
            for &dv in dir_var[t].iter().take(l) {
                sat.add_clause(&[-dv]);
            }
        }
    }

    let add_example = |sat: &mut Sat, x: u64| {
        let mut r0: Vec<FLit> = Vec::with_capacity(l);
        let mut r1: Vec<FLit> = Vec::with_capacity(l);
        for i in 0..l {
            let (a, b) = (((x >> i) & 1) != 0, ((x >> (l + i)) & 1) != 0);
            r0.push(if a && b { FLit::True } else { FLit::False });
            r1.push(if a || b { FLit::True } else { FLit::False });
        }

        for t in 1..r {
            let mut r1p: Vec<FLit> = Vec::with_capacity(l);
            for row in p_var[t].iter().take(l) {
                let vp = FLit::Lit(sat.new_var());
                for (j, &pij) in row.iter().enumerate().take(l) {
                    sat.encode_imp_eq(FLit::Lit(pij), vp, r1[j]);
                }
                r1p.push(vp);
            }
            // Direct encode_imp_and / encode_imp_or (2 vars per lane instead of 4!)
            let mut nr0 = Vec::with_capacity(l);
            let mut nr1 = Vec::with_capacity(l);
            for i in 0..l {
                let (a, b) = (r0[i], r1p[i]);
                if t == r - 1 && cfg.task == TierTask::Sort {
                    nr0.push(sat.mk_and(a, b));
                    nr1.push(sat.mk_or(a, b));
                } else {
                    let d = FLit::Lit(dir_var[t][i]);
                    let (o0, o1) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                    sat.encode_imp_or(d, o0, a, b);
                    sat.encode_imp_and(d.neg(), o0, a, b);
                    sat.encode_imp_and(d, o1, a, b);
                    sat.encode_imp_or(d.neg(), o1, a, b);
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

    let seeds = make_seeds(n, if n <= 8 { 28 } else { 36 }, 0xfeedfacecafebeef);
    let mut total_ex = seeds.len();
    for &x in &seeds {
        add_example(&mut sat, x);
    }

    let mut iters = 0usize;
    let outcome = cegis_loop(
        &mut sat,
        deadline,
        |sat| -> Simd2Plan {
            iters += 1;
            let mut perms = Vec::with_capacity(r);
            let mut dirs = Vec::with_capacity(r);
            perms.push((0..l).collect());
            dirs.push(0);
            for t in 1..r {
                let mut perm = vec![0usize; l];
                let mut dmask = 0u32;
                for i in 0..l {
                    if sat.val_true(dir_var[t][i]) {
                        dmask |= 1u32 << i;
                    }
                    for (j, &pij) in p_var[t][i].iter().enumerate().take(l) {
                        if sat.val_true(pij) {
                            perm[i] = j;
                            break;
                        }
                    }
                }
                perms.push(perm);
                dirs.push(dmask);
            }
            (perms, dirs)
        },
        |(perms, dirs)| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            verify_simd_2reg_outcome(l, cfg.task, perms, dirs, 16, rem_ms)
        },
        |sat, x| {
            add_example(sat, x);
            total_ex += 1;
        },
    );

    match outcome {
        SatOutcome::Sat((perms, dirs)) => {
            let n_blends = dirs.iter().filter(|&&m| m != 0).count();
            eprintln!(
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] VERIFIED ALL 2^{n}! blend_rounds={n_blends} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_simd_2reg_json(Path::new(path), l, cfg.task, &perms, &dirs);
            }
            true
        }
        SatOutcome::Unsat => {
            eprintln!(
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            false
        }
        SatOutcome::Timeout => {
            eprintln!(
                "[tier-forge simd-2reg 2x{l}={n} {} R={r} shfl={}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                r - 1,
                t0.elapsed().as_secs_f64()
            );
            false
        }
    }
}

fn save_simd_2reg_json(path: &Path, l: usize, task: TierTask, perms: &[Vec<usize>], dirs: &[u32]) {
    let mut s = format!(
        "{{\n  \"model\": \"simd-2reg\",\n  \"lanes\": {l},\n  \"n\": {},\n  \"task\": \"{}\",\n  \"rounds\": {},\n  \"total_shuffles\": {},\n  \"steps\": [\n",
        2 * l,
        task.label(),
        perms.len(),
        perms.len() - 1
    );
    for t in 0..perms.len() {
        let comma = if t + 1 < perms.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"round\": {t}, \"r1_perm\": {:?}, \"dir_mask\": \"0x{:x}\"}}{comma}\n",
            perms[t], dirs[t]
        ));
    }
    s.push_str("  ]\n}\n");
    write_file_creating_parents(path, &s).expect("failed to write simd-2reg JSON");
}

// ============================================================================
// MODE 3: `warp-tier` (W warp lanes x M registers/lane, M in {2, 3, 4})
// ============================================================================

pub struct WarpTierConfig {
    pub lanes: usize,
    pub items: usize,
    pub task: TierTask,
    pub rounds: usize,
    pub striped_topk: bool,
    pub scan_trials: usize,
    pub fixed_masks: Vec<usize>,
    pub timeout_sec: u64,
    pub out_path: Option<String>,
}

fn local_sort_ces(m: usize) -> Vec<(usize, usize)> {
    match m {
        2 => vec![(0, 1)],
        3 => vec![(0, 2), (0, 1), (1, 2)],
        4 => vec![(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)],
        _ => panic!("warp-tier supports items M in {{2, 3, 4}}, got {m}"),
    }
}

/// Shared verification helper handling optional `striped_topk` wire bijection remap.
fn verify_warp_ces(
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    flat_ces: &[(usize, usize)],
    timeout_ms: u64,
) -> Result<Vec<u64>, ()> {
    let n = w_lanes * m;
    if !striped {
        return sample_counterexamples(n, task, flat_ces, 16, timeout_ms);
    }
    let perm_ce: Vec<(usize, usize)> = flat_ces
        .iter()
        .map(|&(a, b)| ((a % m) * w_lanes + (a / m), (b % m) * w_lanes + (b / m)))
        .collect();
    sample_counterexamples(n, task, &perm_ce, 16, timeout_ms).map(|cexs| {
        cexs.into_iter()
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
    })
}

fn encode_warp_postcond(
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    sat: &mut Sat,
    x: u64,
    cur: &[FLit],
) {
    let n = w_lanes * m;
    if striped {
        let mut reordered = Vec::with_capacity(n);
        for sl in 0..m {
            for w in 0..w_lanes {
                reordered.push(cur[w * m + sl]);
            }
        }
        task.encode_postcond(n, sat, x, &reordered);
    } else {
        task.encode_postcond(n, sat, x, cur);
    }
}

fn push_local_sort_ces(out: &mut Vec<(usize, usize)>, w_lanes: usize, m: usize, local: &[(usize, usize)]) {
    for w in 0..w_lanes {
        for &(a, b) in local {
            out.push((w * m + a, w * m + b));
        }
    }
}

/// Fast CEGIS solver for `warp-tier` with FIXED XOR mask schedule and canonical `(M-1, 0)` exchange.
fn solve_warp_tier_fixed(
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    masks: &[usize],
    deadline: Instant,
    stop: Option<Arc<AtomicBool>>,
) -> SatOutcome<Vec<WarpRound>> {
    let n = w_lanes * m;
    let r = masks.len();
    let local_ces = local_sort_ces(m);
    let rem0 = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
    let mut sat = Sat::new(rem0);
    if let Some(s) = stop {
        sat.set_stop_flag(s);
    }

    let mut lo_var = vec![vec![0i32; w_lanes]; r];
    for t in 0..r {
        let mask = masks[t];
        for slot in lo_var[t].iter_mut().take(w_lanes) {
            *slot = sat.new_var();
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
            .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for t in 0..r {
            encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
            let mask = masks[t];
            let mut nxt = cur.clone();
            for w in 0..w_lanes {
                let p = w ^ mask;
                if w < p {
                    let is_w_lo = FLit::Lit(lo_var[t][w]);
                    let (w_min, w_max) = (cur[w * m], cur[w * m + m - 1]);
                    let (p_min, p_max) = (cur[p * m], cur[p * m + m - 1]);
                    let (nw_min, nw_max) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                    let (np_min, np_max) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));

                    sat.encode_imp_and(is_w_lo, nw_max, w_max, p_min);
                    sat.encode_imp_or(is_w_lo, np_min, w_max, p_min);
                    sat.encode_imp_eq(is_w_lo, nw_min, w_min);
                    sat.encode_imp_eq(is_w_lo, np_max, p_max);

                    sat.encode_imp_and(is_w_lo.neg(), np_max, p_max, w_min);
                    sat.encode_imp_or(is_w_lo.neg(), nw_min, p_max, w_min);
                    sat.encode_imp_eq(is_w_lo.neg(), nw_max, w_max);
                    sat.encode_imp_eq(is_w_lo.neg(), np_min, p_min);

                    nxt[w * m] = nw_min;
                    nxt[w * m + m - 1] = nw_max;
                    nxt[p * m] = np_min;
                    nxt[p * m + m - 1] = np_max;
                }
            }
            cur = nxt;
        }
        encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
        encode_warp_postcond(w_lanes, m, task, striped, sat, x, &cur);
    };

    for x in make_seeds(n, 24, 0x5555aaaa12345678) {
        add_example(&mut sat, x);
    }

    match cegis_loop(
        &mut sat,
        deadline,
        |sat| {
            let mut flat_ces = Vec::new();
            let mut round_info = Vec::with_capacity(r);
            for t in 0..r {
                push_local_sort_ces(&mut flat_ces, w_lanes, m, &local_ces);
                let mask = masks[t];
                let mut lo_mask = 0u64;
                for (w, &lv) in lo_var[t].iter().enumerate().take(w_lanes) {
                    if sat.val_true(lv) {
                        lo_mask |= 1u64 << w;
                        flat_ces.push((w * m + m - 1, (w ^ mask) * m));
                    }
                }
                round_info.push((mask, lo_mask, (m - 1, 0)));
            }
            push_local_sort_ces(&mut flat_ces, w_lanes, m, &local_ces);
            (round_info, flat_ces)
        },
        |(_, flat_ces)| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            verify_warp_ces(w_lanes, m, task, striped, flat_ces, rem_ms)
        },
        add_example,
    ) {
        SatOutcome::Sat((info, _)) => SatOutcome::Sat(info),
        SatOutcome::Unsat => SatOutcome::Unsat,
        SatOutcome::Timeout => SatOutcome::Timeout,
    }
}

fn scan_warp_tier(cfg: &WarpTierConfig) -> bool {
    let (w_lanes, m, r) = (cfg.lanes, cfg.items, cfg.rounds);
    let n = w_lanes * m;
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

    let tried = AtomicUsize::new(0);
    let nthreads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let pow2_up: Vec<usize> = (0..w_lanes.trailing_zeros()).map(|k| 1usize << k).collect();
    let pow2_dn: Vec<usize> = pow2_up.iter().copied().rev().collect();

    let winner = parallel_scan_schedules(cfg.scan_trials, nthreads, cfg.timeout_sec, |idx, stop, deadline| {
        tried.fetch_add(1, Ordering::Relaxed);
        let mut rng = Rng::new(0x1337c0defacebabeu64 ^ (idx as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15));
        let sched: Vec<usize> = match idx {
            0 => (0..r).map(|t| pow2_up[t % pow2_up.len()]).collect(),
            1 => (0..r).map(|t| pow2_dn[t % pow2_dn.len()]).collect(),
            2 => {
                let mut ms = vec![w_lanes - 1, w_lanes - 1];
                for &x in &pow2_dn {
                    ms.push(x);
                    ms.push(x);
                }
                (0..r).map(|t| ms[t % ms.len()]).collect()
            }
            3 => {
                let ms: Vec<usize> = [1, 1, 2, 2, 1, 1, 4, 4, 2, 2, 1, 1, 8, 8, 4, 4, 2, 2, 1, 1]
                    .into_iter()
                    .filter(|&x| x < w_lanes)
                    .collect();
                (0..r).map(|t| ms[t % ms.len()]).collect()
            }
            4 => {
                let mut ms = vec![w_lanes - 1];
                ms.extend_from_slice(&pow2_dn);
                ms.push(w_lanes - 1);
                (0..r).map(|t| ms[t % ms.len()]).collect()
            }
            _ => (0..r).map(|_| mask_pool[rng.usize(mask_pool.len())]).collect(),
        };
        let budget = Duration::from_millis(if idx < 4 { 10_000 } else { 4_500 });
        let trial_deadline = (Instant::now() + budget).min(deadline);
        if trial_deadline <= Instant::now() {
            return None;
        }
        solve_warp_tier_fixed(w_lanes, m, cfg.task, cfg.striped_topk, &sched, trial_deadline, Some(Arc::clone(stop)))
            .into_option()
            .map(|info| (idx, info))
    });

    if let Some((idx, info)) = winner {
        let ms: Vec<usize> = info.iter().map(|&(mk, _, _)| mk).collect();
        eprintln!(
            "[tier-forge warp-tier-scan {w_lanes}x{m}={n} {} shfl={r}] FOUND & VERIFIED ALL 2^{n}! masks={ms:?} (trial #{idx}, {:.2}s)",
            cfg.task.label(),
            t0.elapsed().as_secs_f64()
        );
        if let Some(ref path) = cfg.out_path {
            save_warp_tier_json(Path::new(path), w_lanes, m, cfg.task, cfg.striped_topk, &info);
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
    let (w_lanes, m) = (cfg.lanes, cfg.items);
    assert!(
        w_lanes.is_power_of_two() && w_lanes >= 2,
        "warp-tier requires W power of 2 >= 2, got {w_lanes}"
    );
    let local_ces = local_sort_ces(m);
    let n = w_lanes.checked_mul(m).expect("W*M overflow");
    assert!(n <= 64, "warp-tier requires W*M <= 64, got {n}");
    cfg.task.validate(n);
    for &mask in &cfg.fixed_masks {
        assert!(
            mask >= 1 && mask < w_lanes,
            "invalid warp-tier mask {mask} for W={w_lanes} (requires 1 <= mask < W)"
        );
    }

    if !cfg.fixed_masks.is_empty() {
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
        eprintln!(
            "[tier-forge warp-tier-fixed] {w_lanes}x{m}={n} task={} masks={:?}",
            cfg.task.label(),
            cfg.fixed_masks
        );
        match solve_warp_tier_fixed(w_lanes, m, cfg.task, cfg.striped_topk, &cfg.fixed_masks, deadline, None) {
            SatOutcome::Sat(info) => {
                eprintln!(
                    "[tier-forge warp-tier-fixed {w_lanes}x{m}={n} {} shfl={}] VERIFIED ALL 2^{n}! ({:.2}s)",
                    cfg.task.label(),
                    info.len(),
                    t0.elapsed().as_secs_f64()
                );
                if let Some(ref path) = cfg.out_path {
                    save_warp_tier_json(Path::new(path), w_lanes, m, cfg.task, cfg.striped_topk, &info);
                }
                return true;
            }
            SatOutcome::Unsat => {
                eprintln!(
                    "[tier-forge warp-tier-fixed {w_lanes}x{m}={n} {} shfl={}] PROVEN UNSAT ({:.2}s)",
                    cfg.task.label(),
                    cfg.fixed_masks.len(),
                    t0.elapsed().as_secs_f64()
                );
                return false;
            }
            SatOutcome::Timeout => {
                eprintln!(
                    "[tier-forge warp-tier-fixed {w_lanes}x{m}={n} {} shfl={}] TIMEOUT ({:.2}s)",
                    cfg.task.label(),
                    cfg.fixed_masks.len(),
                    t0.elapsed().as_secs_f64()
                );
                return false;
            }
        }
    }
    if cfg.scan_trials > 0 {
        return scan_warp_tier(&cfg);
    }

    let r = cfg.rounds;
    let t0 = Instant::now();
    let deadline = t0 + Duration::from_secs(cfg.timeout_sec);
    eprintln!(
        "[tier-forge warp-tier] {w_lanes}x{m}={n} task={} striped={} shuffles={r}",
        cfg.task.label(),
        cfg.striped_topk
    );

    let masks: Vec<usize> = (1..w_lanes).collect();
    let nm = masks.len();

    let mut sat = Sat::new(cfg.timeout_sec * 1000);
    let mut m_var = vec![vec![0i32; nm]; r];
    let mut lo_var = vec![vec![0i32; w_lanes]; r];
    // Split M^2 slot_pairs into two independent M-var choices: s_lo[t][0..m], s_hi[t][0..m]!
    let mut s_lo_var = vec![vec![0i32; m]; r];
    let mut s_hi_var = vec![vec![0i32; m]; r];

    for t in 0..r {
        for slot in &mut m_var[t] {
            *slot = sat.new_var();
        }
        sat.encode_exactly_one(&m_var[t]);
        for slot in &mut s_lo_var[t] {
            *slot = sat.new_var();
        }
        sat.encode_exactly_one(&s_lo_var[t]);
        for slot in &mut s_hi_var[t] {
            *slot = sat.new_var();
        }
        sat.encode_exactly_one(&s_hi_var[t]);
        for slot in &mut lo_var[t] {
            *slot = sat.new_var();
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
            .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();
        for t in 0..r {
            encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
            // send[w] = is_lo[w] ? cur[w, s_lo] : cur[w, s_hi]  (O(M) clauses, not O(M^2)!)
            let mut send = Vec::with_capacity(w_lanes);
            for w in 0..w_lanes {
                let sv = FLit::Lit(sat.new_var());
                let is_lo = FLit::Lit(lo_var[t][w]);
                for sl in 0..m {
                    let cv = cur[w * m + sl];
                    let slo = FLit::Lit(s_lo_var[t][sl]);
                    let shi = FLit::Lit(s_hi_var[t][sl]);
                    sat.add_fclause(&[slo.neg(), is_lo.neg(), sv.neg(), cv]);
                    sat.add_fclause(&[slo.neg(), is_lo.neg(), sv, cv.neg()]);
                    sat.add_fclause(&[shi.neg(), is_lo, sv.neg(), cv]);
                    sat.add_fclause(&[shi.neg(), is_lo, sv, cv.neg()]);
                }
                send.push(sv);
            }
            let mut recv = Vec::with_capacity(w_lanes);
            for w in 0..w_lanes {
                let rv = FLit::Lit(sat.new_var());
                for (mi, &mask) in masks.iter().enumerate() {
                    sat.encode_imp_eq(FLit::Lit(m_var[t][mi]), rv, send[w ^ mask]);
                }
                recv.push(rv);
            }
            // Active slot updates + O(1) 2-clause pass-through for untouched slots!
            let mut nxt = Vec::with_capacity(n);
            for w in 0..w_lanes {
                let is_lo = FLit::Lit(lo_var[t][w]);
                let rv = recv[w];
                for sl in 0..m {
                    let ov = FLit::Lit(sat.new_var());
                    let cv = cur[w * m + sl];
                    let slo = FLit::Lit(s_lo_var[t][sl]);
                    let shi = FLit::Lit(s_hi_var[t][sl]);
                    // is_lo & slo -> ov == cv & rv
                    sat.add_fclause(&[slo.neg(), is_lo.neg(), ov.neg(), cv]);
                    sat.add_fclause(&[slo.neg(), is_lo.neg(), ov.neg(), rv]);
                    sat.add_fclause(&[slo.neg(), is_lo.neg(), ov, cv.neg(), rv.neg()]);
                    // is_lo & !slo -> ov == cv
                    sat.add_fclause(&[slo, is_lo.neg(), ov.neg(), cv]);
                    sat.add_fclause(&[slo, is_lo.neg(), ov, cv.neg()]);
                    // !is_lo & shi -> ov == cv | rv
                    sat.add_fclause(&[shi.neg(), is_lo, ov, cv.neg()]);
                    sat.add_fclause(&[shi.neg(), is_lo, ov, rv.neg()]);
                    sat.add_fclause(&[shi.neg(), is_lo, ov.neg(), cv, rv]);
                    // !is_lo & !shi -> ov == cv
                    sat.add_fclause(&[shi, is_lo, ov.neg(), cv]);
                    sat.add_fclause(&[shi, is_lo, ov, cv.neg()]);
                    nxt.push(ov);
                }
            }
            cur = nxt;
        }
        encode_local_sort(sat, w_lanes, m, &local_ces, &mut cur);
        encode_warp_postcond(w_lanes, m, cfg.task, cfg.striped_topk, sat, x, &cur);
    };

    let seeds = make_seeds(n, 28, 0x5555aaaa12345678);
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
            let mut flat_ces = Vec::new();
            let mut round_info = Vec::with_capacity(r);
            for t in 0..r {
                push_local_sort_ces(&mut flat_ces, w_lanes, m, &local_ces);
                let chosen_m = masks
                    .iter()
                    .enumerate()
                    .find_map(|(mi, &mk)| sat.val_true(m_var[t][mi]).then_some(mk))
                    .unwrap_or(masks[0]);
                let s_lo = (0..m).find(|&sl| sat.val_true(s_lo_var[t][sl])).unwrap_or(m - 1);
                let s_hi = (0..m).find(|&sl| sat.val_true(s_hi_var[t][sl])).unwrap_or(0);
                let mut lo_mask = 0u64;
                for (w, &lv) in lo_var[t].iter().enumerate().take(w_lanes) {
                    if sat.val_true(lv) {
                        lo_mask |= 1u64 << w;
                        flat_ces.push((w * m + s_lo, (w ^ chosen_m) * m + s_hi));
                    }
                }
                round_info.push((chosen_m, lo_mask, (s_lo, s_hi)));
            }
            push_local_sort_ces(&mut flat_ces, w_lanes, m, &local_ces);
            (round_info, flat_ces)
        },
        |(_, flat_ces)| {
            let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
            verify_warp_ces(w_lanes, m, cfg.task, cfg.striped_topk, flat_ces, rem_ms)
        },
        |sat, x| {
            add_example(sat, x);
            total_ex += 1;
        },
    );

    match outcome {
        SatOutcome::Sat((round_info, _)) => {
            let ms: Vec<usize> = round_info.iter().map(|&(mk, _, _)| mk).collect();
            let ss: Vec<(usize, usize)> = round_info.iter().map(|&(_, _, sp)| sp).collect();
            eprintln!(
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] VERIFIED ALL 2^{n}! masks={ms:?} slots={ss:?} ({:.2}s, {iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(ref path) = cfg.out_path {
                save_warp_tier_json(Path::new(path), w_lanes, m, cfg.task, cfg.striped_topk, &round_info);
            }
            true
        }
        SatOutcome::Unsat => {
            eprintln!(
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] PROVEN UNSAT in {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            false
        }
        SatOutcome::Timeout => {
            eprintln!(
                "[tier-forge warp-tier {w_lanes}x{m}={n} {} shfl={r}] TIMEOUT after {:.2}s ({iters} iters, {total_ex} ex)",
                cfg.task.label(),
                t0.elapsed().as_secs_f64()
            );
            false
        }
    }
}

fn save_warp_tier_json(
    path: &Path,
    w_lanes: usize,
    m: usize,
    task: TierTask,
    striped: bool,
    rounds: &[WarpRound],
) {
    let mut s = format!(
        "{{\n  \"model\": \"warp-tier\",\n  \"lanes\": {w_lanes},\n  \"items_per_lane\": {m},\n  \"n\": {},\n  \"task\": \"{}\",\n  \"striped_output\": {striped},\n  \"total_shuffles\": {},\n  \"rounds\": [\n",
        w_lanes * m,
        task.label(),
        rounds.len()
    );
    for (ri, &(mask, lo_mask, (slo, shi))) in rounds.iter().enumerate() {
        let comma = if ri + 1 < rounds.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"round\": {ri}, \"xor_mask\": {mask}, \"lo_lane_mask\": \"0x{lo_mask:x}\", \"slot_lo\": {slo}, \"slot_hi\": {shi}}}{comma}\n"
        ));
    }
    s.push_str("  ]\n}\n");
    write_file_creating_parents(path, &s).expect("failed to write warp-tier JSON");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zero_blend_1cross_cyclic_topk8_exhaustive() {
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
        let bad = verify_simd_2reg_outcome(8, TierTask::TopK(8), &perms, &dirs, 1, 10_000).unwrap();
        assert!(bad.is_empty(), "1-cross-lane cyclic Top-8 failed on {bad:?}");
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
        let bad = verify_simd_2reg_outcome(4, TierTask::Sort, &perms, &dirs, 1, 10_000).unwrap();
        assert!(bad.is_empty(), "2x4 6-shuffle sort failed on {bad:?}");
    }
}
