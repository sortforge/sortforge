//! Constant-Stride Comparator Network Synthesizer (`stride-forge`) for CKKS SIMD FHE:
//! Synthesizes and formally verifies (exact 2^N via CaDiCaL UNSAT) comparator networks where
//! EVERY parallel layer uses a single constant stride `d in 1..(N - 1)`:
//!
//!   - Every active pair `(i, i + d)` in layer `k` shares the SAME rotation offset `d`.
//!   - In CKKS SIMD FHE, an entire layer (with arbitrary disjoint active subset and arbitrary
//!     per-pair ascending/descending directions) executes with 1 `EvalSign(ct - rot(+d))`
//!     and 2 Galois rotations (`+d`, `-d`).
//!   - Strictly generalizes Bitonic Sort (`d = 2^j`), `Pow2Xor`, and Batcher Odd-Even Merge
//!     to arbitrary strides `d in 1..(N - 1)` and arbitrary (even non-power-of-2) `N`.

use crate::forge::common::{low_mask_u64, parallel_scan_schedules, scan_exhaustive_64, SatOutcome};
use crate::forge::xor::{
    check_task_bad_64, enum_block_sorted_vecs, solve_xor_task_tseitin, swar_random_prefilter_64,
    MultiVerify, XorTask,
};
use crate::json::write_file_creating_parents;
use crate::network::Rng;
use crate::sat::{FLit, Sat};
use std::collections::HashSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
struct StrideLayer {
    stride: usize,
    /// Bit `i` is 1 iff comparator `(i, i + stride)` is active.
    active_lo: u64,
    /// Bit `i` is 1 iff active comparator `(i, i + stride)` is descending (`i -> max, i+d -> min`).
    flip_lo: u64,
}

#[inline]
fn eval_stride_u64(n: usize, mut x: u64, layers: &[StrideLayer]) -> u64 {
    for ly in layers {
        let d = ly.stride;
        let mut y = x;
        let mut m = ly.active_lo;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let j = i + d;
            debug_assert!(j < n);
            let bi = (x >> i) & 1;
            let bj = (x >> j) & 1;
            let (out_i, out_j) = if ((ly.flip_lo >> i) & 1) != 0 {
                (bi | bj, bi & bj)
            } else {
                (bi & bj, bi | bj)
            };
            y = (y & !(1u64 << i) & !(1u64 << j)) | (out_i << i) | (out_j << j);
        }
        x = y;
    }
    x
}

fn eval_stride_64(n: usize, layers: &[StrideLayer], inp: &[u64], out: &mut [u64]) {
    out[..n].copy_from_slice(&inp[..n]);
    for ly in layers {
        let d = ly.stride;
        let mut m = ly.active_lo;
        let flip = ly.flip_lo;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let j = i + d;
            let (a, b) = (out[i], out[j]);
            let (mn, mx) = (a & b, a | b);
            if ((flip >> i) & 1) != 0 {
                out[i] = mx;
                out[j] = mn;
            } else {
                out[i] = mn;
                out[j] = mx;
            }
        }
    }
}

fn verify_stride_exact(
    n: usize,
    task: XorTask,
    layers: &[StrideLayer],
    timeout_ms: u64,
    stop: Option<&Arc<AtomicBool>>,
) -> MultiVerify {
    for ly in layers {
        assert!(ly.stride >= 1 && ly.stride < n);
        assert_eq!(
            ly.active_lo & (ly.active_lo << ly.stride),
            0,
            "bug: overlapping pairs in StrideLayer d={}",
            ly.stride
        );
        assert_eq!(ly.flip_lo & !ly.active_lo, 0);
        assert_eq!(ly.active_lo & !low_mask_u64(n - ly.stride), 0);
    }

    if n <= 16 {
        let bad = scan_exhaustive_64(
            n,
            16,
            |inp, out| eval_stride_64(n, layers, inp, out),
            |inp, out| check_task_bad_64(n, task, inp, out),
        );
        return if bad.is_empty() {
            MultiVerify::Valid
        } else {
            MultiVerify::Cex(bad)
        };
    }

    // Fast 64-way SWAR random pre-filter for N > 16 before calling CaDiCaL Tseitin!
    let pre = swar_random_prefilter_64(
        n,
        task,
        128,
        0x517cc1b727220a95 ^ (layers.len() as u64),
        16,
        |inp, out| eval_stride_64(n, layers, inp, out),
    );
    if !pre.is_empty() {
        return MultiVerify::Cex(pre);
    }

    let mut sat = Sat::new(timeout_ms.clamp(1, 30_000));
    if let Some(s) = stop {
        sat.set_stop_flag(Arc::clone(s));
    }
    let x_vars: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    let mut cur = x_vars.clone();
    for ly in layers {
        let d = ly.stride;
        let mut nxt = cur.clone();
        let mut m = ly.active_lo;
        while m != 0 {
            let i = m.trailing_zeros() as usize;
            m &= m - 1;
            let j = i + d;
            let (a, b) = (cur[i], cur[j]);
            let lo = sat.new_var();
            let hi = sat.new_var();
            sat.add_clause(&[-lo, a]);
            sat.add_clause(&[-lo, b]);
            sat.add_clause(&[lo, -a, -b]);
            sat.add_clause(&[-hi, a, b]);
            sat.add_clause(&[hi, -a]);
            sat.add_clause(&[hi, -b]);
            if ((ly.flip_lo >> i) & 1) != 0 {
                nxt[i] = hi;
                nxt[j] = lo;
            } else {
                nxt[i] = lo;
                nxt[j] = hi;
            }
        }
        cur = nxt;
    }
    solve_xor_task_tseitin(n, task, &mut sat, &x_vars, &cur)
}

fn format_stride_json(n: usize, task: XorTask, layers: &[StrideLayer]) -> String {
    let is_standard = layers.iter().all(|l| l.flip_lo == 0);
    let total_ces: usize = layers.iter().map(|l| l.active_lo.count_ones() as usize).sum();
    let mut s = format!(
        "{{\n  \"N\": {n},\n  \"task\": \"{}\",\n  \"D\": {},\n  \"L\": {total_ces},\n  \"ckks_rotations\": {},\n  \"standard\": {is_standard},\n  \"layers\": [\n",
        task.name(),
        layers.len(),
        layers.len() * 2
    );
    for (idx, ly) in layers.iter().enumerate() {
        let comma = if idx + 1 < layers.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"stride\": {}, \"active_lo\": \"0x{:016x}\", \"flip_lo\": \"0x{:016x}\"}}{comma}\n",
            ly.stride, ly.active_lo, ly.flip_lo
        ));
    }
    s.push_str("  ]\n}\n");
    s
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StridePrefix {
    None,
    Hypercube,
    Sorted2,
    Sorted4,
    Sorted4Std,
    Sorted5,
    Sorted8,
    Sorted8Std,
}

impl StridePrefix {
    pub fn parse(s: &str) -> Self {
        match s {
            "none" => Self::None,
            "hypercube" | "hc" => Self::Hypercube,
            "sorted2" | "s2" => Self::Sorted2,
            "sorted4" | "s4" => Self::Sorted4,
            "sorted4-std" | "s4-std" => Self::Sorted4Std,
            "sorted5" | "s5" => Self::Sorted5,
            "sorted8" | "s8" => Self::Sorted8,
            "sorted8-std" | "s8-std" => Self::Sorted8Std,
            _ => panic!("unknown stride prefix: {s}"),
        }
    }

    fn tag(self) -> &'static str {
        match self {
            Self::None => "free",
            Self::Hypercube => "hc",
            Self::Sorted2 => "s2",
            Self::Sorted4 => "s4",
            Self::Sorted4Std => "s4std",
            Self::Sorted5 => "s5",
            Self::Sorted8 => "s8",
            Self::Sorted8Std => "s8std",
        }
    }

    fn block_info(self) -> Option<(usize, bool)> {
        match self {
            Self::Sorted2 => Some((2, true)),
            Self::Sorted4 => Some((4, true)),
            Self::Sorted4Std => Some((4, false)),
            Self::Sorted5 => Some((5, true)),
            Self::Sorted8 => Some((8, true)),
            Self::Sorted8Std => Some((8, false)),
            Self::None | Self::Hypercube => None,
        }
    }
}

/// Build tiled block-sorting prefix layers for block size `bsz in {2, 4, 5, 8}`.
fn block_sort_prefix(n: usize, bsz: usize, alternating: bool) -> Vec<StrideLayer> {
    assert_eq!(n % bsz, 0, "N={n} must be divisible by block size {bsz}");
    let nb = n / bsz;
    let template: Vec<(usize, Vec<usize>)> = match bsz {
        2 => vec![(1, vec![0])],
        4 => vec![(1, vec![0, 2]), (2, vec![0, 1]), (1, vec![1])],
        5 => vec![
            (1, vec![0, 2]),
            (1, vec![1, 3]),
            (1, vec![0, 2]),
            (1, vec![1, 3]),
            (1, vec![0, 2]),
        ],
        8 => vec![
            (2, vec![0, 1, 4, 5]),
            (4, vec![0, 1, 2, 3]),
            (1, vec![0, 2, 4, 6]),
            (2, vec![2, 3]),
            (3, vec![1, 3]),
            (1, vec![1, 3, 5]),
        ],
        _ => unreachable!(),
    };
    template
        .into_iter()
        .map(|(d, los)| {
            let mut active = 0u64;
            let mut flip = 0u64;
            for b in 0..nb {
                let base = b * bsz;
                let desc = alternating && ((b & 1) == 1);
                for &lo in &los {
                    active |= 1u64 << (base + lo);
                    if desc {
                        flip |= 1u64 << (base + lo);
                    }
                }
            }
            StrideLayer {
                stride: d,
                active_lo: active,
                flip_lo: flip,
            }
        })
        .collect()
}

/// Build the `b`-layer Green hypercube prefix `[1, 2, 4, ..., 2^{b-1}]` (all pairs ascending) for `N = 2^b`.
fn hypercube_prefix(n: usize) -> Vec<StrideLayer> {
    assert!(n.is_power_of_two() && n <= 64);
    let b = n.trailing_zeros() as usize;
    (0..b)
        .map(|j| {
            let d = 1usize << j;
            let mut active = 0u64;
            for i in 0..n {
                if ((i >> j) & 1) == 0 {
                    active |= 1u64 << i;
                }
            }
            StrideLayer {
                stride: d,
                active_lo: active,
                flip_lo: 0,
            }
        })
        .collect()
}

fn build_prefix(n: usize, pref: StridePrefix) -> Vec<StrideLayer> {
    match pref {
        StridePrefix::None => Vec::new(),
        StridePrefix::Hypercube => hypercube_prefix(n),
        StridePrefix::Sorted2 => block_sort_prefix(n, 2, true),
        StridePrefix::Sorted4 => block_sort_prefix(n, 4, true),
        StridePrefix::Sorted4Std => block_sort_prefix(n, 4, false),
        StridePrefix::Sorted5 => block_sort_prefix(n, 5, true),
        StridePrefix::Sorted8 => block_sort_prefix(n, 8, true),
        StridePrefix::Sorted8Std => block_sort_prefix(n, 8, false),
    }
}

pub struct StrideForgeConfig {
    pub n: usize,
    pub task: XorTask,
    pub depth: usize,
    pub std_only: bool,
    pub prefix: StridePrefix,
    pub fixed_strides: Option<Vec<usize>>,
    pub scan_trials: usize,
    pub timeout_sec: f64,
    pub out_dir: PathBuf,
}

fn validate_stride_cfg(cfg: &StrideForgeConfig, fixed_strides: Option<&[usize]>) -> Vec<StrideLayer> {
    let n = cfg.n;
    assert!((4..=64).contains(&n), "stride-forge requires 4 <= N <= 64, got {n}");
    cfg.task.validate(n);
    let prefix = build_prefix(n, cfg.prefix);
    assert!(
        cfg.depth >= prefix.len(),
        "depth {} must be >= prefix depth {}",
        cfg.depth,
        prefix.len()
    );
    let d_rem = cfg.depth - prefix.len();
    if let Some(fs) = fixed_strides {
        assert_eq!(fs.len(), d_rem, "--strides length must match remaining depth {d_rem}");
        for &d in fs {
            assert!(d >= 1 && d < n, "invalid stride {d} for N={n} (requires 1 <= d < N)");
        }
    }
    prefix
}

fn solve_stride_once(
    cfg: &StrideForgeConfig,
    fixed_strides: Option<&[usize]>,
    deadline: Instant,
    stop: Option<Arc<AtomicBool>>,
    quiet: bool,
) -> (SatOutcome<Vec<StrideLayer>>, usize, usize) {
    let prefix = validate_stride_cfg(cfg, fixed_strides);
    let (n, task, depth, std_only) = (cfg.n, cfg.task, cfg.depth, cfg.std_only);
    if !quiet && std_only && prefix.iter().any(|l| l.flip_lo != 0) {
        eprintln!(
            "warning: --std with alternating prefix '{}' includes descending prefix gates; output will be labeled standard=false",
            cfg.prefix.tag()
        );
    }
    let d_rem = depth - prefix.len();

    // Fast path: depth == prefix.len() -> just verify the prefix directly!
    if d_rem == 0 {
        let ver_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
        return match verify_stride_exact(n, task, &prefix, ver_ms, stop.as_ref()) {
            MultiVerify::Valid => (SatOutcome::Sat(prefix), 1, 0),
            MultiVerify::Cex(_) => (SatOutcome::Unsat, 1, 0),
            MultiVerify::Timeout => (SatOutcome::Timeout, 1, 0),
        };
    }

    let per_layer_strides: Vec<Vec<usize>> = if let Some(fs) = fixed_strides {
        fs.iter().map(|&d| vec![d]).collect()
    } else {
        vec![(1..n).collect(); d_rem]
    };

    if !quiet {
        println!(
            "=== stride-forge {} (N={n}, D={depth}, d_rem={d_rem}, std={std_only}, prefix={}) ===",
            task.name(),
            cfg.prefix.tag()
        );
    }

    let rem0 = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
    let mut sat = Sat::new(rem0);
    if let Some(ref s) = stop {
        sat.set_stop_flag(Arc::clone(s));
    }

    let mut sel: Vec<Vec<FLit>> = Vec::with_capacity(d_rem);
    let mut g_asc = vec![vec![vec![FLit::False; n]; n]; d_rem];
    let mut g_desc = vec![vec![vec![FLit::False; n]; n]; d_rem];

    for (k, ss) in per_layer_strides.iter().enumerate() {
        let srow = if ss.len() == 1 {
            vec![FLit::True]
        } else {
            let raw: Vec<i32> = (0..ss.len()).map(|_| sat.new_var()).collect();
            sat.encode_exactly_one(&raw);
            raw.into_iter().map(FLit::Lit).collect()
        };

        for (si, &d) in ss.iter().enumerate() {
            let s = srow[si];
            for i in 0..(n - d) {
                let j = i + d;
                let va = sat.new_var();
                g_asc[k][i][j] = FLit::Lit(va);
                if s != FLit::True {
                    sat.add_fclause(&[FLit::Lit(-va), s]);
                }
                if !std_only {
                    let vd = sat.new_var();
                    g_desc[k][i][j] = FLit::Lit(vd);
                    if s != FLit::True {
                        sat.add_fclause(&[FLit::Lit(-vd), s]);
                    }
                    sat.add_clause(&[-va, -vd]);
                }
            }
            for i in d..(n - d) {
                let prev = [g_asc[k][i - d][i], g_desc[k][i - d][i]];
                let next = [g_asc[k][i][i + d], g_desc[k][i][i + d]];
                for &p in &prev {
                    if p == FLit::False {
                        continue;
                    }
                    for &q in &next {
                        if q != FLit::False {
                            sat.add_fclause(&[p.neg(), q.neg()]);
                        }
                    }
                }
            }
        }
        sel.push(srow);
    }

    let mut busy = vec![vec![FLit::False; n]; d_rem];
    let mut inc_hi: Vec<Vec<Vec<(usize, FLit, FLit)>>> = vec![vec![Vec::new(); n]; d_rem];
    let mut inc_lo: Vec<Vec<Vec<(usize, FLit, FLit)>>> = vec![vec![Vec::new(); n]; d_rem];
    for k in 0..d_rem {
        for w in 0..n {
            let mut inc = Vec::new();
            for j in (w + 1)..n {
                let (ga, gd) = (g_asc[k][w][j], g_desc[k][w][j]);
                if ga != FLit::False || gd != FLit::False {
                    inc_hi[k][w].push((j, ga, gd));
                    if ga != FLit::False {
                        inc.push(ga);
                    }
                    if gd != FLit::False {
                        inc.push(gd);
                    }
                }
            }
            for i in 0..w {
                let (ga, gd) = (g_asc[k][i][w], g_desc[k][i][w]);
                if ga != FLit::False || gd != FLit::False {
                    inc_lo[k][w].push((i, ga, gd));
                    if ga != FLit::False {
                        inc.push(ga);
                    }
                    if gd != FLit::False {
                        inc.push(gd);
                    }
                }
            }
            if inc.len() == 1 {
                busy[k][w] = inc[0];
            } else if !inc.is_empty() {
                let bv = sat.new_var();
                let mut cl = vec![-bv];
                for &lit in &inc {
                    if let FLit::Lit(v) = lit {
                        sat.add_clause(&[-v, bv]);
                        cl.push(v);
                    }
                }
                sat.add_clause(&cl);
                busy[k][w] = FLit::Lit(bv);
            }
        }
    }

    // Takes an ALREADY post-prefix vector `x` (avoids redundant prefix evaluation!).
    let add_vec_post = |sat: &mut Sat, x: u64| {
        let w = (x & low_mask_u64(n)).count_ones() as usize;
        let mut cur: Vec<FLit> = (0..n)
            .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();

        for k in 0..d_rem {
            let mut nxt: Vec<FLit> = Vec::with_capacity(n);
            for i in 0..n {
                let (vi, b) = (cur[i], busy[k][i]);
                if b == FLit::False {
                    nxt.push(vi);
                    continue;
                }
                let vn = FLit::Lit(sat.new_var());
                sat.encode_imp_eq(b.neg(), vn, vi);
                for &(j, ga, gd) in &inc_hi[k][i] {
                    let vj = cur[j];
                    if ga != FLit::False {
                        sat.encode_imp_and(ga, vn, vi, vj);
                    }
                    if gd != FLit::False {
                        sat.encode_imp_or(gd, vn, vi, vj);
                    }
                }
                for &(j, ga, gd) in &inc_lo[k][i] {
                    let vj = cur[j];
                    if ga != FLit::False {
                        sat.encode_imp_or(ga, vn, vj, vi);
                    }
                    if gd != FLit::False {
                        sat.encode_imp_and(gd, vn, vj, vi);
                    }
                }
                nxt.push(vn);
            }
            cur = nxt;
        }
        task.encode_postcond(n, sat, w, &cur);
    };

    let mut seen: HashSet<u64> = HashSet::new();
    let mut seeded_any = false;
    if let Some((bsz, alt)) = cfg.prefix.block_info() {
        // enum_block_sorted_vecs already yields post-prefix outputs — zero prefix re-evaluation!
        if let Some(all_vecs) =
            enum_block_sorted_vecs(n, bsz, alt, |w| task.weight_ok(n, w), 800)
        {
            for post_x in all_vecs {
                if seen.insert(post_x) {
                    add_vec_post(&mut sat, post_x);
                }
                seeded_any = true;
            }
        }
    }

    let mut seed_raw = |sat: &mut Sat, x_in: u64| {
        let post_x = if prefix.is_empty() {
            x_in
        } else {
            eval_stride_u64(n, x_in, &prefix)
        };
        if seen.insert(post_x) {
            add_vec_post(sat, post_x);
        }
    };

    if !seeded_any && n <= 16 && cfg.prefix == StridePrefix::Hypercube {
        for x in 1u64..low_mask_u64(n) {
            if task.weight_ok(n, x.count_ones() as usize) {
                seed_raw(&mut sat, x);
                seeded_any = true;
            }
        }
    }

    if !seeded_any {
        let mut rng = Rng::new(0x517cc1b727220a95 ^ (n as u64));
        let target_ws: Vec<usize> = match task {
            XorTask::Sort => (1..n).collect(),
            XorTask::TopK(k) => vec![k],
            XorTask::SortedTopK(k) => (1..=k).collect(),
            XorTask::Median => {
                let m = n >> 1;
                if (n & 1) == 1 { vec![m, m + 1] } else { vec![m - 1, m + 1] }
            }
            XorTask::Trimmed(t) => vec![t, n - t],
        };
        for &tw in &target_ws {
            for _ in 0..(24usize / target_ws.len().max(1)).max(4) {
                let mut x = 0u64;
                let mut cnt = 0;
                while cnt < tw {
                    let b = rng.usize(n);
                    if ((x >> b) & 1) == 0 {
                        x |= 1u64 << b;
                        cnt += 1;
                    }
                }
                seed_raw(&mut sat, x);
            }
        }
    }

    let mut round = 0usize;
    loop {
        if stop.as_ref().is_some_and(|s| s.load(Ordering::Relaxed)) || Instant::now() >= deadline {
            return (SatOutcome::Timeout, round, seen.len());
        }
        let rem_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
        sat.set_timeout_ms(rem_ms);
        round += 1;
        match sat.solve() {
            20 => return (SatOutcome::Unsat, round, seen.len()),
            10 => {}
            _ => return (SatOutcome::Timeout, round, seen.len()),
        }

        let mut layers = prefix.clone();
        for (k, ss) in per_layer_strides.iter().enumerate() {
            let mut chosen_d = ss[0];
            for (si, &d) in ss.iter().enumerate() {
                match sel[k][si] {
                    FLit::True => {
                        chosen_d = d;
                        break;
                    }
                    FLit::Lit(v) if sat.val_true(v) => {
                        chosen_d = d;
                        break;
                    }
                    _ => {}
                }
            }
            let mut active_lo = 0u64;
            let mut flip_lo = 0u64;
            for i in 0..(n - chosen_d) {
                let j = i + chosen_d;
                let is_asc = matches!(g_asc[k][i][j], FLit::Lit(v) if sat.val_true(v));
                let is_desc = matches!(g_desc[k][i][j], FLit::Lit(v) if sat.val_true(v));
                if is_asc {
                    active_lo |= 1u64 << i;
                } else if is_desc {
                    active_lo |= 1u64 << i;
                    flip_lo |= 1u64 << i;
                }
            }
            layers.push(StrideLayer {
                stride: chosen_d,
                active_lo,
                flip_lo,
            });
        }

        let ver_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
        match verify_stride_exact(n, task, &layers, ver_ms, stop.as_ref()) {
            MultiVerify::Valid => return (SatOutcome::Sat(layers), round, seen.len()),
            MultiVerify::Timeout => return (SatOutcome::Timeout, round, seen.len()),
            MultiVerify::Cex(bad) => {
                for bx in bad {
                    seed_raw(&mut sat, bx);
                }
            }
        }
    }
}

fn save_stride_winner(
    cfg: &StrideForgeConfig,
    layers: &[StrideLayer],
    elapsed: f64,
    round: usize,
    vecs: usize,
) {
    let is_standard = layers.iter().all(|l| l.flip_lo == 0);
    let json = format_stride_json(cfg.n, cfg.task, layers);
    let kind = if is_standard { "std" } else { "dir" };
    let fname = format!("{}_stride_{kind}_N{}_D{}.json", cfg.task.name(), cfg.n, cfg.depth);
    let path = cfg.out_dir.join(&fname);
    write_file_creating_parents(&path, &json).expect("write stride json");
    let stride_seq: Vec<usize> = layers.iter().map(|l| l.stride).collect();
    let ces: usize = layers.iter().map(|l| l.active_lo.count_ones() as usize).sum();
    println!(
        "=== RESULT ({elapsed:.2}s, {round} rounds, {vecs} vecs): *** VERIFIED 2^{} SAT! *** {} StrideNet N={} D={} L={ces} CKKS_rots={} strides={stride_seq:?} -> {} ===",
        cfg.n,
        cfg.task.name(),
        cfg.n,
        cfg.depth,
        cfg.depth * 2,
        path.display()
    );
}

pub fn run_stride_forge(cfg: StrideForgeConfig) {
    let t0 = Instant::now();
    if cfg.fixed_strides.is_some() || cfg.scan_trials == 0 {
        let deadline = Instant::now() + Duration::from_secs_f64(cfg.timeout_sec.max(0.001));
        let (out, round, vecs) =
            solve_stride_once(&cfg, cfg.fixed_strides.as_deref(), deadline, None, false);
        match out {
            SatOutcome::Sat(layers) => {
                save_stride_winner(&cfg, &layers, t0.elapsed().as_secs_f64(), round, vecs);
            }
            SatOutcome::Unsat => {
                println!(
                    "=== RESULT ({:.2}s, {round} rounds, {vecs} vecs): *** PROVEN UNSAT *** NO {} StrideNet at N={}, D={}! ===",
                    t0.elapsed().as_secs_f64(),
                    cfg.task.name(),
                    cfg.n,
                    cfg.depth
                );
            }
            SatOutcome::Timeout => {
                println!(
                    "=== RESULT ({:.2}s, {round} rounds, {vecs} vecs): TIMEOUT ===",
                    t0.elapsed().as_secs_f64()
                );
            }
        }
        return;
    }

    let prefix = validate_stride_cfg(&cfg, None);
    let n = cfg.n;
    let d_rem = cfg.depth - prefix.len();
    if d_rem == 0 {
        let deadline = Instant::now() + Duration::from_secs_f64(cfg.timeout_sec.max(0.001));
        let (out, round, vecs) = solve_stride_once(&cfg, Some(&[]), deadline, None, false);
        if let SatOutcome::Sat(layers) = out {
            save_stride_winner(&cfg, &layers, t0.elapsed().as_secs_f64(), round, vecs);
        }
        return;
    }

    let mut schedules: Vec<Vec<usize>> = Vec::with_capacity(cfg.scan_trials);
    let mut rng = Rng::new(0xabcdef1234567891 ^ (n as u64) ^ ((cfg.depth as u64) << 16));
    while schedules.len() < cfg.scan_trials {
        let mut sched = Vec::with_capacity(d_rem);
        let mut prev = 0usize;
        for _ in 0..d_rem {
            loop {
                let d = 1 + rng.usize(n - 1);
                if d != prev || n == 2 {
                    sched.push(d);
                    prev = d;
                    break;
                }
            }
        }
        schedules.push(sched);
    }

    let threads = std::thread::available_parallelism()
        .map(|t| t.get())
        .unwrap_or(4)
        .min(schedules.len().max(1));
    println!(
        "=== stride-forge SCAN {} (N={n}, D={}, d_rem={d_rem}, {} schedules, {:.1}s budget, {threads} threads) ===",
        cfg.task.name(),
        cfg.depth,
        schedules.len(),
        cfg.timeout_sec
    );
    let unsat = AtomicUsize::new(0);
    let to = AtomicUsize::new(0);
    let total_timeout = (cfg.timeout_sec.ceil() as u64).max(1);
    let winner = parallel_scan_schedules(schedules.len(), threads, total_timeout, |idx, stop, deadline| {
        let sched = &schedules[idx];
        let (out, round, vecs) =
            solve_stride_once(&cfg, Some(sched), deadline, Some(Arc::clone(stop)), true);
        match out {
            SatOutcome::Sat(layers) => Some((idx, layers, round, vecs)),
            SatOutcome::Unsat => {
                unsat.fetch_add(1, Ordering::Relaxed);
                None
            }
            SatOutcome::Timeout => {
                to.fetch_add(1, Ordering::Relaxed);
                None
            }
        }
    });

    if let Some((idx, layers, round, vecs)) = winner {
        println!(
            "  [SCAN {}/{}] FOUND VERIFIED StrideNet on strides={:?}!",
            idx + 1,
            schedules.len(),
            schedules[idx]
        );
        save_stride_winner(&cfg, &layers, t0.elapsed().as_secs_f64(), round, vecs);
    } else {
        println!(
            "=== SCAN DONE {} (N={n}, D={}): 0 SAT ({} UNSAT, {} timeout) ===",
            cfg.task.name(),
            cfg.depth,
            unsat.load(Ordering::Relaxed),
            to.load(Ordering::Relaxed)
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stride_trimmed_terminates_and_verifies() {
        // Previously caused infinite CEGIS loop because w <= t and w >= n-t clauses were missing!
        let cfg = StrideForgeConfig {
            n: 6,
            task: XorTask::Trimmed(2),
            depth: 4,
            std_only: true,
            prefix: StridePrefix::None,
            fixed_strides: None,
            scan_trials: 0,
            timeout_sec: 15.0,
            out_dir: PathBuf::from("/tmp/sf_stride_test_unused"),
        };
        let deadline = Instant::now() + Duration::from_secs(15);
        let (out, rounds, _) = solve_stride_once(&cfg, None, deadline, None, true);
        let layers = match out {
            SatOutcome::Sat(l) => l,
            other => panic!("expected SAT for Trimmed(2) N=6 D=4, got {:?}", other.is_unsat()),
        };
        assert!(rounds < 50, "CEGIS took too many rounds ({rounds})");
        assert!(matches!(
            verify_stride_exact(6, XorTask::Trimmed(2), &layers, 5_000, None),
            MultiVerify::Valid
        ));
    }

    #[test]
    fn test_stride_std_alternating_prefix_truthful_label() {
        // Alternating Sorted2 prefix has flip_lo != 0, so even with std_only=true JSON MUST say standard: false.
        let cfg_alt = StrideForgeConfig {
            n: 4,
            task: XorTask::Sort,
            depth: 3,
            std_only: true,
            prefix: StridePrefix::Sorted2,
            fixed_strides: None,
            scan_trials: 0,
            timeout_sec: 10.0,
            out_dir: PathBuf::from("/tmp/sf_stride_test_unused"),
        };
        let deadline = Instant::now() + Duration::from_secs(10);
        let (out, _, _) = solve_stride_once(&cfg_alt, None, deadline, None, true);
        let layers = out.into_option().expect("Sort N=4 D=3 with Sorted2 prefix should be SAT");
        let json = format_stride_json(4, XorTask::Sort, &layers);
        assert!(
            json.contains("\"standard\": false"),
            "alternating prefix must not be labeled standard=true:\n{json}"
        );

        // Pure standard (no alternating prefix) MUST say standard: true.
        let cfg_std = StrideForgeConfig {
            n: 4,
            task: XorTask::Sort,
            depth: 3,
            std_only: true,
            prefix: StridePrefix::None,
            fixed_strides: None,
            scan_trials: 0,
            timeout_sec: 10.0,
            out_dir: PathBuf::from("/tmp/sf_stride_test_unused"),
        };
        let (out2, _, _) = solve_stride_once(&cfg_std, None, deadline, None, true);
        let layers2 = out2.into_option().expect("Sort N=4 D=3 std should be SAT");
        let json2 = format_stride_json(4, XorTask::Sort, &layers2);
        assert!(
            json2.contains("\"standard\": true"),
            "pure standard net must be labeled standard=true:\n{json2}"
        );
    }
}
