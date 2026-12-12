//! Hardware-Topology-Constrained Comparator Network Synthesizer (`xor-forge`):
//! Synthesizes and formally verifies (exact 2^N via CaDiCaL UNSAT) **Pure-XOR**
//! comparator networks where EVERY parallel layer is a single uniform XOR butterfly
//! `lane <-> lane ^ mask` with per-pair direction mask `dir_mask`:
//!
//!   - **CUDA GPU Warp (`N <= 32`)**: 1 single `__shfl_xor_sync(0xffffffff, val, mask)` per layer!
//!   - **CKKS SIMD FHE (`Pow2Xor`)**: 2 SIMD slot rotations (`rot(+2^j)`, `rot(-2^j)`) per layer!
//!   - **Multi-register Warp (`N = 64, 128`)**: 2-4 elements/lane + 1 `__shfl_xor_sync` per cross-lane layer!
//!
//! Supports `Sort`, `Median`, `TopK(k)` (unordered MoE routing), `SortedTopK(k)`, and `Trimmed(t)`.

use crate::forge::common::{low_mask_u64, parallel_scan_schedules, scan_exhaustive_64, SatOutcome};
use crate::json::write_file_creating_parents;
use crate::network::Rng;
use crate::sat::{FLit, Sat};
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum XorTask {
    Sort,
    Median,
    TopK(usize),
    SortedTopK(usize),
    Trimmed(usize),
}

impl XorTask {
    pub fn parse(s: &str) -> Self {
        if s == "sort" {
            return XorTask::Sort;
        }
        if s == "median" {
            return XorTask::Median;
        }
        if let Some(r) = s.strip_prefix("topk:") {
            return XorTask::TopK(r.parse().expect("invalid topk:K"));
        }
        if let Some(r) = s.strip_prefix("sorted-topk:") {
            return XorTask::SortedTopK(r.parse().expect("invalid sorted-topk:K"));
        }
        if let Some(r) = s.strip_prefix("trimmed:") {
            return XorTask::Trimmed(r.parse().expect("invalid trimmed:T"));
        }
        panic!("unknown xor task: {s} (use sort | median | topk:K | sorted-topk:K | trimmed:T)");
    }

    pub fn name(&self) -> String {
        match *self {
            XorTask::Sort => "Sort".into(),
            XorTask::Median => "Median".into(),
            XorTask::TopK(k) => format!("TopK{k}"),
            XorTask::SortedTopK(k) => format!("SortedTopK{k}"),
            XorTask::Trimmed(t) => format!("Trimmed{t}"),
        }
    }

    pub(crate) fn validate(self, n: usize) {
        assert!((2..=64).contains(&n), "XorTask requires 2 <= N <= 64, got {n}");
        match self {
            XorTask::Sort | XorTask::Median => {}
            XorTask::TopK(k) | XorTask::SortedTopK(k) => {
                assert!(k > 0 && k < n, "TopK({k}) requires 1 <= k < N={n}");
            }
            XorTask::Trimmed(t) => {
                assert!(t > 0 && 2 * t <= n, "Trimmed({t}) requires 1 <= t and 2*t <= N={n}");
            }
        }
    }

    pub(crate) fn weight_ok(self, n: usize, w: usize) -> bool {
        let mid = n >> 1;
        match self {
            XorTask::Sort => w >= 1 && w < n,
            XorTask::TopK(k) => w == k,
            XorTask::SortedTopK(k) => w >= 1 && w <= k,
            XorTask::Median => {
                if (n & 1) == 1 {
                    w == mid || w == mid + 1
                } else {
                    w == mid - 1 || w == mid + 1
                }
            }
            XorTask::Trimmed(t) => w == t || w == n - t,
        }
    }

    /// Encode exact output postcondition on `out[0..n]` for an input of Hamming weight `w`.
    pub(crate) fn encode_postcond(self, n: usize, sat: &mut Sat, w: usize, out: &[FLit]) {
        match self {
            XorTask::Sort => {
                for (i, &lit) in out.iter().enumerate().take(n) {
                    sat.add_fclause(&[if i < n - w { lit.neg() } else { lit }]);
                }
            }
            XorTask::Median => {
                let mid = n >> 1;
                if (n & 1) == 1 {
                    sat.add_fclause(&[if w <= mid { out[mid].neg() } else { out[mid] }]);
                } else if w < mid {
                    sat.add_fclause(&[out[mid - 1].neg()]);
                    sat.add_fclause(&[out[mid].neg()]);
                } else if w > mid {
                    sat.add_fclause(&[out[mid - 1]]);
                    sat.add_fclause(&[out[mid]]);
                }
            }
            XorTask::TopK(k) => {
                if w <= k {
                    for &lit in out.iter().take(n - k) {
                        sat.add_fclause(&[lit.neg()]);
                    }
                }
                if w >= k {
                    for &lit in out.iter().take(n).skip(n - k) {
                        sat.add_fclause(&[lit]);
                    }
                }
            }
            XorTask::SortedTopK(k) => {
                if w <= k {
                    for &lit in out.iter().take(n - k) {
                        sat.add_fclause(&[lit.neg()]);
                    }
                    for (i, &lit) in out.iter().enumerate().take(n).skip(n - k) {
                        sat.add_fclause(&[if i < n - w { lit.neg() } else { lit }]);
                    }
                } else {
                    for &lit in out.iter().take(n).skip(n - k) {
                        sat.add_fclause(&[lit]);
                    }
                }
            }
            XorTask::Trimmed(t) => {
                if w <= n - t {
                    for &lit in out.iter().take(t) {
                        sat.add_fclause(&[lit.neg()]);
                    }
                }
                if w >= n - t {
                    for &lit in out.iter().take(n).skip(t) {
                        sat.add_fclause(&[lit]);
                    }
                }
                if w >= t {
                    for &lit in out.iter().take(n).skip(n - t) {
                        sat.add_fclause(&[lit]);
                    }
                }
                if w <= t {
                    for &lit in out.iter().take(n - t) {
                        sat.add_fclause(&[lit.neg()]);
                    }
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
struct XorLayer {
    mask: usize,
    /// Bit `i` is 1 iff lane `i` takes `max(v[i], v[i ^ mask])`, 0 iff `min`.
    dir_mask: u64,
}

/// Bit-parallel 64-lane validity mask for `sorted_blocks` and `stream_k` input preconditions.
#[inline]
fn precond_valid_64(n: usize, inp: &[u64], sorted_blocks: usize, stream_k: usize) -> u64 {
    let mut bad = 0u64;
    if sorted_blocks > 1 {
        for b in 0..(n / sorted_blocks) {
            let (base, desc) = (b * sorted_blocks, (b & 1) == 1);
            for i in 0..(sorted_blocks - 1) {
                bad |= if desc {
                    !inp[base + i] & inp[base + i + 1]
                } else {
                    inp[base + i] & !inp[base + i + 1]
                };
            }
        }
    }
    if stream_k > 1 {
        for i in 0..(stream_k - 1) {
            bad |= inp[i] & !inp[i + 1];
        }
    }
    !bad
}

/// Enumerate all binary vectors with `n / bsz` sorted blocks (alternating asc/desc if `alternating`,
/// else all ascending) whose total Hamming weight passes `weight_ok`, up to `limit` vectors.
pub(crate) fn enum_block_sorted_vecs(
    n: usize,
    bsz: usize,
    alternating: bool,
    weight_ok: impl Fn(usize) -> bool,
    limit: usize,
) -> Option<Vec<u64>> {
    assert!(bsz > 0 && n.is_multiple_of(bsz), "N={n} must be divisible by block size {bsz}");
    let nb = n / bsz;
    let mut out = Vec::new();
    let mut counts = vec![0usize; nb];
    #[allow(clippy::too_many_arguments)]
    fn rec(
        idx: usize,
        bsz: usize,
        alt: bool,
        counts: &mut [usize],
        sum: usize,
        weight_ok: &impl Fn(usize) -> bool,
        limit: usize,
        out: &mut Vec<u64>,
    ) -> bool {
        if idx == counts.len() {
            if weight_ok(sum) {
                let mut x = 0u64;
                for (b, &c) in counts.iter().enumerate() {
                    let base = b * bsz;
                    let desc = alt && ((b & 1) == 1);
                    for j in 0..c {
                        let bit = if desc { base + j } else { base + bsz - 1 - j };
                        x |= 1u64 << bit;
                    }
                }
                out.push(x);
                if out.len() > limit {
                    return false;
                }
            }
            return true;
        }
        for c in 0..=bsz {
            counts[idx] = c;
            if !rec(idx + 1, bsz, alt, counts, sum + c, weight_ok, limit, out) {
                return false;
            }
        }
        true
    }
    if rec(0, bsz, alternating, &mut counts, 0, &weight_ok, limit, &mut out) {
        Some(out)
    } else {
        None
    }
}

/// Bit-parallel 64-lane bad-lane mask for `XorTask` given 64-lane input `inp[0..n]` and output `out[0..n]`.
#[inline]
pub(crate) fn check_task_bad_64(n: usize, task: XorTask, inp: &[u64], out: &[u64]) -> u64 {
    match task {
        XorTask::Sort => {
            let mut acc = 0u64;
            for i in 0..n.saturating_sub(1) {
                acc |= out[i] & !out[i + 1];
            }
            acc
        }
        XorTask::TopK(k) => {
            let any_lo_one = out[..(n - k)].iter().fold(0u64, |a, &w| a | w);
            let all_hi_one = out[(n - k)..n].iter().fold(!0u64, |a, &w| a & w);
            any_lo_one & !all_hi_one
        }
        XorTask::SortedTopK(k) => {
            let any_lo_one = out[..(n - k)].iter().fold(0u64, |a, &w| a | w);
            let all_hi_one = out[(n - k)..n].iter().fold(!0u64, |a, &w| a & w);
            let mut acc = any_lo_one & !all_hi_one;
            for i in (n - k)..n.saturating_sub(1) {
                acc |= out[i] & !out[i + 1];
            }
            acc
        }
        XorTask::Trimmed(t) => {
            let any_bot_one = out[..t].iter().fold(0u64, |a, &w| a | w);
            let all_rest_one = out[t..n].iter().fold(!0u64, |a, &w| a & w);
            let any_pre_one = out[..(n - t)].iter().fold(0u64, |a, &w| a | w);
            let all_top_one = out[(n - t)..n].iter().fold(!0u64, |a, &w| a & w);
            (any_bot_one & !all_rest_one) | (any_pre_one & !all_top_one)
        }
        XorTask::Median => {
            let mut s = [0u64; 7];
            for &x in &inp[..n] {
                let mut c = x;
                for bit in &mut s {
                    let nc = *bit & c;
                    *bit ^= c;
                    c = nc;
                }
            }
            let mid = n >> 1;
            let mut gt_m = 0u64;
            let mut eq = !0u64;
            let mut lt_m = 0u64;
            for b in (0..7).rev() {
                let cb = ((mid >> b) & 1) != 0;
                if cb {
                    lt_m |= eq & !s[b];
                    eq &= s[b];
                } else {
                    gt_m |= eq & s[b];
                    eq &= !s[b];
                }
            }
            if (n & 1) == 1 {
                out[mid] ^ gt_m
            } else {
                let b0 = out[mid - 1];
                let b1 = out[mid];
                (lt_m & (b0 | b1)) | (gt_m & (!b0 | !b1))
            }
        }
    }
}

/// Fast 64-way random SWAR pre-filter for unconstrained `N > 16` networks (0 bit-matrix transpose!).
pub(crate) fn swar_random_prefilter_64(
    n: usize,
    task: XorTask,
    chunks: usize,
    seed: u64,
    max_cex: usize,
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
        let mut bm = check_task_bad_64(n, task, &inp, &out);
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
            if bad.len() >= max_cex {
                return bad;
            }
        }
    }
    bad
}

/// Multi-counterexample Tseitin verification outcome (never panics on timeout).
pub(crate) enum MultiVerify {
    Valid,
    Cex(Vec<u64>),
    Timeout,
}

/// Shared Tseitin invalid-output assertion + multi-CE extraction for `XorTask` (used by `xor` and `stride`).
pub(crate) fn solve_xor_task_tseitin(
    n: usize,
    task: XorTask,
    sat: &mut Sat,
    x_vars: &[i32],
    cur: &[i32],
) -> MultiVerify {
    match task {
        XorTask::Sort => {
            let mut inv = Vec::with_capacity(n - 1);
            for i in 0..(n - 1) {
                let v = sat.new_var();
                sat.add_clause(&[-v, cur[i]]);
                sat.add_clause(&[-v, -cur[i + 1]]);
                inv.push(v);
            }
            sat.add_clause(&inv);
        }
        XorTask::TopK(k) => {
            let lo_one: Vec<i32> = cur[..(n - k)].to_vec();
            let hi_zero: Vec<i32> = cur[(n - k)..n].iter().map(|&v| -v).collect();
            sat.add_clause(&lo_one);
            sat.add_clause(&hi_zero);
        }
        XorTask::SortedTopK(k) => {
            let v_part = sat.new_var();
            let lo_one = sat.new_var();
            let hi_zero = sat.new_var();
            let mut c_lo = vec![-lo_one];
            c_lo.extend_from_slice(&cur[..(n - k)]);
            sat.add_clause(&c_lo);
            let mut c_hi = vec![-hi_zero];
            c_hi.extend(cur[(n - k)..n].iter().map(|&v| -v));
            sat.add_clause(&c_hi);
            sat.add_clause(&[-v_part, lo_one]);
            sat.add_clause(&[-v_part, hi_zero]);
            let mut dis = vec![v_part];
            for i in (n - k)..(n - 1) {
                let v = sat.new_var();
                sat.add_clause(&[-v, cur[i]]);
                sat.add_clause(&[-v, -cur[i + 1]]);
                dis.push(v);
            }
            sat.add_clause(&dis);
        }
        XorTask::Median => {
            let mid = n >> 1;
            let neg_x: Vec<i32> = x_vars.iter().map(|&v| -v).collect();
            let col_pos = sat.build_sinz_counter(x_vars, mid + 1);
            let col_neg = sat.build_sinz_counter(&neg_x, mid + 1);
            let b1 = sat.new_var();
            let b2 = sat.new_var();
            if (n & 1) == 1 {
                sat.add_clause(&[-b1, -col_pos[mid]]);
                sat.add_clause(&[-b1, cur[mid]]);
                sat.add_clause(&[-b2, -col_neg[mid]]);
                sat.add_clause(&[-b2, -cur[mid]]);
            } else {
                sat.add_clause(&[-b1, -col_pos[mid - 1]]);
                sat.add_clause(&[-b1, cur[mid - 1], cur[mid]]);
                sat.add_clause(&[-b2, -col_neg[mid - 1]]);
                sat.add_clause(&[-b2, -cur[mid - 1], -cur[mid]]);
            }
            sat.add_clause(&[b1, b2]);
        }
        XorTask::Trimmed(t) => {
            let b1 = sat.new_var();
            let mut c1 = vec![-b1];
            c1.extend_from_slice(&cur[..t]);
            sat.add_clause(&c1);
            let mut c2 = vec![-b1];
            c2.extend(cur[t..n].iter().map(|&v| -v));
            sat.add_clause(&c2);
            let b2 = sat.new_var();
            let mut c3 = vec![-b2];
            c3.extend(cur[(n - t)..n].iter().map(|&v| -v));
            sat.add_clause(&c3);
            let mut c4 = vec![-b2];
            c4.extend_from_slice(&cur[..(n - t)]);
            sat.add_clause(&c4);
            sat.add_clause(&[b1, b2]);
        }
    }

    let mut bad = Vec::new();
    for _ in 0..8 {
        match sat.solve() {
            20 => {
                return if bad.is_empty() {
                    MultiVerify::Valid
                } else {
                    MultiVerify::Cex(bad)
                };
            }
            10 => {
                let mut x = 0u64;
                let mut block = Vec::with_capacity(n);
                for (i, &xv) in x_vars.iter().enumerate() {
                    if sat.val_true(xv) {
                        x |= 1u64 << i;
                        block.push(-xv);
                    } else {
                        block.push(xv);
                    }
                }
                bad.push(x);
                sat.add_clause(&block);
            }
            _ => break,
        }
    }
    if bad.is_empty() {
        MultiVerify::Timeout
    } else {
        MultiVerify::Cex(bad)
    }
}

fn eval_xor_64(n: usize, layers: &[XorLayer], inp: &[u64], out: &mut [u64]) {
    out[..n].copy_from_slice(&inp[..n]);
    for ly in layers {
        let m = ly.mask;
        let dm = ly.dir_mask;
        for i in 0..n {
            let j = i ^ m;
            if i < j {
                let (a, b) = (out[i], out[j]);
                let (mn, mx) = (a & b, a | b);
                if ((dm >> i) & 1) != 0 {
                    out[i] = mx;
                    out[j] = mn;
                } else {
                    out[i] = mn;
                    out[j] = mx;
                }
            }
        }
    }
}

/// Exact `2^N` verifier for a Pure-XOR network (64-way SWAR for `N <= 16`, SWAR pre-filter + CaDiCaL Tseitin for `N > 16`).
fn verify_xor_exact_ce(
    n: usize,
    task: XorTask,
    sorted_blocks: usize,
    stream_k: usize,
    layers: &[XorLayer],
    timeout_ms: u64,
    stop: Option<&Arc<AtomicBool>>,
) -> MultiVerify {
    if n <= 16 {
        let bad = scan_exhaustive_64(
            n,
            16,
            |inp, out| eval_xor_64(n, layers, inp, out),
            |inp, out| {
                check_task_bad_64(n, task, inp, out)
                    & precond_valid_64(n, inp, sorted_blocks, stream_k)
            },
        );
        return if bad.is_empty() {
            MultiVerify::Valid
        } else {
            MultiVerify::Cex(bad)
        };
    }

    if sorted_blocks <= 1 && stream_k <= 1 {
        let pre = swar_random_prefilter_64(n, task, 128, 0x9e3779b97f4a7c15 ^ (layers.len() as u64), 16, |inp, out| {
            eval_xor_64(n, layers, inp, out);
        });
        if !pre.is_empty() {
            return MultiVerify::Cex(pre);
        }
    }

    let mut sat = Sat::new(timeout_ms.clamp(1, 30_000));
    if let Some(s) = stop {
        sat.set_stop_flag(Arc::clone(s));
    }
    let x_vars: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
    if sorted_blocks > 1 {
        let nb = n / sorted_blocks;
        for b in 0..nb {
            let base = b * sorted_blocks;
            let desc = (b & 1) == 1;
            for i in 0..(sorted_blocks - 1) {
                if desc {
                    sat.add_clause(&[-x_vars[base + i + 1], x_vars[base + i]]);
                } else {
                    sat.add_clause(&[-x_vars[base + i], x_vars[base + i + 1]]);
                }
            }
        }
    }
    if stream_k > 1 {
        for i in 0..(stream_k - 1) {
            sat.add_clause(&[-x_vars[i], x_vars[i + 1]]);
        }
    }
    let mut cur = x_vars.clone();
    for ly in layers {
        let mut nxt = vec![0i32; n];
        for i in 0..n {
            let j = i ^ ly.mask;
            if i < j {
                let (a, b) = (cur[i], cur[j]);
                let mn = sat.new_var();
                let mx = sat.new_var();
                sat.add_clause(&[-mn, a]);
                sat.add_clause(&[-mn, b]);
                sat.add_clause(&[mn, -a, -b]);
                sat.add_clause(&[mx, -a]);
                sat.add_clause(&[mx, -b]);
                sat.add_clause(&[-mx, a, b]);
                if ((ly.dir_mask >> i) & 1) != 0 {
                    nxt[i] = mx;
                    nxt[j] = mn;
                } else {
                    nxt[i] = mn;
                    nxt[j] = mx;
                }
            }
        }
        cur = nxt;
    }
    solve_xor_task_tseitin(n, task, &mut sat, &x_vars, &cur)
}

fn format_xor_json(n: usize, task: XorTask, layers: &[XorLayer]) -> String {
    let mut s = format!(
        "{{\n  \"N\": {n},\n  \"task\": \"{}\",\n  \"D\": {},\n  \"layers\": [\n",
        task.name(),
        layers.len()
    );
    for (idx, ly) in layers.iter().enumerate() {
        let comma = if idx + 1 < layers.len() { "," } else { "" };
        s.push_str(&format!(
            "    {{\"mask\": {}, \"dir_mask\": \"0x{:016x}\"}}{comma}\n",
            ly.mask, ly.dir_mask
        ));
    }
    s.push_str("  ]\n}\n");
    s
}

pub struct XorForgeConfig {
    pub n: usize,
    pub task: XorTask,
    pub depth: usize,
    pub pow2_only: bool,
    pub sorted_blocks: usize,
    pub stream_k: usize,
    pub fixed_masks: Option<Vec<usize>>,
    pub scan_trials: usize,
    pub timeout_sec: f64,
    pub out_dir: std::path::PathBuf,
}

fn validate_xor_cfg(cfg: &XorForgeConfig, fixed_masks: Option<&[usize]>) {
    let n = cfg.n;
    assert!(
        n.is_power_of_two() && (4..=64).contains(&n),
        "N must be power of 2 in 4..=64, got {n}"
    );
    cfg.task.validate(n);
    assert!(cfg.depth >= 1, "xor-forge requires depth >= 1");
    assert!(
        cfg.sorted_blocks <= 1 || (cfg.sorted_blocks <= n && n.is_multiple_of(cfg.sorted_blocks)),
        "--sorted-blocks {} must divide N={n}",
        cfg.sorted_blocks
    );
    assert!(
        cfg.stream_k < n,
        "--stream-k {} must be < N={n}",
        cfg.stream_k
    );
    if let Some(fm) = fixed_masks {
        assert_eq!(fm.len(), cfg.depth, "--masks length must match depth {}", cfg.depth);
        for &m in fm {
            assert!(m >= 1 && m < n, "invalid XOR mask {m} for N={n} (requires 1 <= m < N)");
        }
    }
}

/// Synthesize a Pure-XOR network of exact depth `depth` using CEGIS + CaDiCaL.
fn solve_xor_once(
    cfg: &XorForgeConfig,
    fixed_masks: Option<&[usize]>,
    deadline: Instant,
    stop: Option<Arc<AtomicBool>>,
    quiet: bool,
) -> (SatOutcome<Vec<XorLayer>>, usize, usize) {
    validate_xor_cfg(cfg, fixed_masks);
    let n = cfg.n;
    let task = cfg.task;
    let depth = cfg.depth;
    let t0 = Instant::now();

    let per_layer_masks: Vec<Vec<usize>> = if let Some(fm) = fixed_masks {
        fm.iter().map(|&m| vec![m]).collect()
    } else if cfg.pow2_only {
        let base: Vec<usize> = (0..n.trailing_zeros()).map(|b| 1usize << b).collect();
        vec![base; depth]
    } else {
        let base: Vec<usize> = (1..n).collect();
        vec![base; depth]
    };

    if !quiet {
        println!(
            "=== xor-forge {} (N={n}, D={depth}, {}) ===",
            task.name(),
            if let Some(fm) = fixed_masks {
                format!("fixed masks={fm:?}")
            } else if cfg.pow2_only {
                format!("masks={} [Pow2Xor: GPU+CKKS]", per_layer_masks[0].len())
            } else {
                format!("masks={} [FullXor: CUDA __shfl_xor_sync]", per_layer_masks[0].len())
            }
        );
    }

    let rem0 = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
    let mut sat = Sat::new(rem0);
    if let Some(ref s) = stop {
        sat.set_stop_flag(Arc::clone(s));
    }

    let mut sel: Vec<Vec<FLit>> = Vec::with_capacity(depth);
    let mut dir: Vec<Vec<FLit>> = vec![vec![FLit::False; n]; depth];

    for k in 0..depth {
        let ms = &per_layer_masks[k];
        if ms.len() == 1 {
            sel.push(vec![FLit::True]);
            let m = ms[0];
            for i in 0..n {
                let j = i ^ m;
                if i < j {
                    if k == depth - 1 && task == XorTask::Sort {
                        dir[k][i] = FLit::False;
                        dir[k][j] = FLit::True;
                    } else {
                        let d = FLit::Lit(sat.new_var());
                        dir[k][i] = d;
                        dir[k][j] = d.neg();
                    }
                }
            }
        } else {
            let raw: Vec<i32> = (0..ms.len()).map(|_| sat.new_var()).collect();
            let srow: Vec<FLit> = raw.iter().map(|&v| FLit::Lit(v)).collect();
            sat.encode_exactly_one(&raw);
            for slot in dir[k].iter_mut().take(n) {
                *slot = FLit::Lit(sat.new_var());
            }
            for (mi, &m) in ms.iter().enumerate() {
                let s = srow[mi];
                for i in 0..n {
                    let j = i ^ m;
                    if i < j {
                        if k == depth - 1 && task == XorTask::Sort {
                            sat.add_fclause(&[s.neg(), dir[k][i].neg()]);
                            sat.add_fclause(&[s.neg(), dir[k][j]]);
                        } else {
                            sat.add_fclause(&[s.neg(), dir[k][i], dir[k][j]]);
                            sat.add_fclause(&[s.neg(), dir[k][i].neg(), dir[k][j].neg()]);
                        }
                    }
                }
            }
            if k > 0 && per_layer_masks[k - 1].len() == ms.len() {
                for mi in 0..ms.len() {
                    sat.add_fclause(&[sel[k - 1][mi].neg(), srow[mi].neg()]);
                }
            }
            sel.push(srow);
        }
    }

    let add_ce_vector = |sat: &mut Sat, x: u64| {
        let w = (x & low_mask_u64(n)).count_ones() as usize;
        let one_sided: u8 = match task {
            XorTask::Median => {
                let mid = n >> 1;
                if w < mid {
                    1
                } else if w > mid {
                    2
                } else {
                    0
                }
            }
            _ => 0,
        };
        let mut cur: Vec<FLit> = (0..n)
            .map(|i| if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False })
            .collect();

        let emit_dir = |sat: &mut Sat, guard: FLit, d: FLit, vi: FLit, vj: FLit, vn: FLit| {
            let gn = guard.neg();
            if one_sided != 2 {
                sat.add_fclause(&[gn, d, vi.neg(), vj.neg(), vn]);
                sat.add_fclause(&[gn, d.neg(), vi.neg(), vn]);
                sat.add_fclause(&[gn, d.neg(), vj.neg(), vn]);
            }
            if one_sided != 1 {
                sat.add_fclause(&[gn, d, vi, vn.neg()]);
                sat.add_fclause(&[gn, d, vj, vn.neg()]);
                sat.add_fclause(&[gn, d.neg(), vi, vj, vn.neg()]);
            }
        };

        for k in 0..depth {
            let ms = &per_layer_masks[k];
            let mut nxt = vec![FLit::False; n];
            if ms.len() == 1 {
                let m = ms[0];
                for i in 0..n {
                    let j = i ^ m;
                    if i >= j {
                        continue;
                    }
                    let (vi, vj) = (cur[i], cur[j]);
                    if vi == vj {
                        nxt[i] = vi;
                        nxt[j] = vj;
                    } else if matches!((vi, vj), (FLit::False, FLit::True) | (FLit::True, FLit::False)) {
                        nxt[i] = dir[k][i];
                        nxt[j] = dir[k][j];
                    } else if dir[k][i] == FLit::False {
                        nxt[i] = sat.mk_and(vi, vj);
                        nxt[j] = sat.mk_or(vi, vj);
                    } else {
                        let (ni, nj) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                        emit_dir(sat, FLit::True, dir[k][i], vi, vj, ni);
                        emit_dir(sat, FLit::True, dir[k][j], vi, vj, nj);
                        nxt[i] = ni;
                        nxt[j] = nj;
                    }
                }
            } else {
                for slot in &mut nxt {
                    *slot = FLit::Lit(sat.new_var());
                }
                for (mi, &m) in ms.iter().enumerate() {
                    let s = sel[k][mi];
                    for i in 0..n {
                        emit_dir(sat, s, dir[k][i], cur[i], cur[i ^ m], nxt[i]);
                    }
                }
            }
            cur = nxt;
        }
        task.encode_postcond(n, sat, w, &cur);
    };

    let mut seen = HashSet::<u64>::new();
    let mut seeds: Vec<u64> = Vec::new();
    let mask_all = low_mask_u64(n);

    if cfg.sorted_blocks > 1 {
        if let Some(all_vecs) =
            enum_block_sorted_vecs(n, cfg.sorted_blocks, true, |w| task.weight_ok(n, w), 1000)
        {
            seeds.extend(all_vecs);
        }
    }

    if seeds.is_empty() {
        let mut rng = Rng::new(0x9e3779b97f4a7c15);
        let pick_w = |rng: &mut Rng| -> usize {
            match task {
                XorTask::Sort => rng.usize(n - 1) + 1,
                XorTask::TopK(k) => k,
                XorTask::SortedTopK(k) => rng.usize(k) + 1,
                XorTask::Median => {
                    if (rng.next() & 1) == 0 {
                        n / 2 - 1
                    } else {
                        n / 2 + 1
                    }
                }
                XorTask::Trimmed(t) => {
                    if (rng.next() & 1) == 0 {
                        t
                    } else {
                        n - t
                    }
                }
            }
        };
        if cfg.stream_k > 1 {
            let sk = cfg.stream_k;
            for _ in 0..36 {
                let w = pick_w(&mut rng);
                let w_lo_max = w.min(sk);
                let w_lo_min = w.saturating_sub(n - sk);
                let w_lo = w_lo_min + rng.usize(w_lo_max - w_lo_min + 1);
                let mut x = if w_lo == 0 {
                    0u64
                } else {
                    low_mask_u64(w_lo) << (sk - w_lo)
                };
                let mut rem = w - w_lo;
                while rem > 0 {
                    let b = sk + rng.usize(n - sk);
                    if ((x >> b) & 1) == 0 {
                        x |= 1u64 << b;
                        rem -= 1;
                    }
                }
                seeds.push(x);
            }
        } else if cfg.sorted_blocks > 1 {
            let bsz = cfg.sorted_blocks;
            let nb = n / bsz;
            for _ in 0..48 {
                let mut x = 0u64;
                for b in 0..nb {
                    let c = rng.usize(bsz + 1);
                    let base = b * bsz;
                    let desc = (b & 1) == 1;
                    for j in 0..c {
                        let bit = if desc { base + j } else { base + bsz - 1 - j };
                        x |= 1u64 << bit;
                    }
                }
                if x != 0 && x != mask_all {
                    seeds.push(x);
                }
            }
        } else {
            let target_w = match task {
                XorTask::TopK(k) | XorTask::SortedTopK(k) => k,
                XorTask::Median => n / 2 - 1,
                XorTask::Trimmed(t) => t,
                XorTask::Sort => n / 2,
            };
            let base = low_mask_u64(target_w) & mask_all;
            seeds.push(base);
            seeds.push(mask_all ^ base);
            for _ in 0..24 {
                let mut x = 0u64;
                let mut rem = pick_w(&mut rng);
                while rem > 0 {
                    let b = rng.usize(n);
                    if ((x >> b) & 1) == 0 {
                        x |= 1u64 << b;
                        rem -= 1;
                    }
                }
                seeds.push(x);
            }
        }
    }
    for x in seeds {
        if seen.insert(x) {
            add_ce_vector(&mut sat, x);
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

        let mut layers = Vec::with_capacity(depth);
        for k in 0..depth {
            let mut chosen_m = per_layer_masks[k][0];
            for (mi, &m) in per_layer_masks[k].iter().enumerate() {
                match sel[k][mi] {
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
            let mut dm = 0u64;
            for (i, &lit) in dir[k].iter().enumerate().take(n) {
                let is_max = match lit {
                    FLit::True => true,
                    FLit::False => false,
                    FLit::Lit(v) if v > 0 => sat.val_true(v),
                    FLit::Lit(v) => !sat.val_true(-v),
                };
                if is_max {
                    dm |= 1u64 << i;
                }
            }
            for i in 0..n {
                assert_ne!(
                    (dm >> i) & 1,
                    (dm >> (i ^ chosen_m)) & 1,
                    "bug: non-complementary dir_mask on pair ({i}, {})",
                    i ^ chosen_m
                );
            }
            layers.push(XorLayer {
                mask: chosen_m,
                dir_mask: dm,
            });
        }

        let ver_ms = deadline.saturating_duration_since(Instant::now()).as_millis().max(1) as u64;
        match verify_xor_exact_ce(
            n,
            task,
            cfg.sorted_blocks,
            cfg.stream_k,
            &layers,
            ver_ms,
            stop.as_ref(),
        ) {
            MultiVerify::Valid => return (SatOutcome::Sat(layers), round, seen.len()),
            MultiVerify::Timeout => return (SatOutcome::Timeout, round, seen.len()),
            MultiVerify::Cex(bad) => {
                let mut added = 0;
                for bx in bad {
                    if seen.insert(bx) {
                        add_ce_vector(&mut sat, bx);
                        added += 1;
                    }
                }
                if !quiet && (round.is_multiple_of(10) || t0.elapsed().as_secs_f64() > 5.0) {
                    let mask_seq: Vec<usize> = layers.iter().map(|l| l.mask).collect();
                    println!(
                        "  [R{round:03}] +{added} CEs (total={} vecs, masks={mask_seq:?}, {:.1}s)",
                        seen.len(),
                        t0.elapsed().as_secs_f64()
                    );
                }
            }
        }
    }
}

fn save_xor_winner(cfg: &XorForgeConfig, layers: &[XorLayer], elapsed: f64, round: usize, vecs: usize) {
    let json = format_xor_json(cfg.n, cfg.task, layers);
    let kind = if cfg.pow2_only { "pow2xor" } else { "fullxor" };
    let ptag = if cfg.sorted_blocks > 1 {
        format!("_blk{}", cfg.sorted_blocks)
    } else if cfg.stream_k > 1 {
        format!("_stream{}", cfg.stream_k)
    } else {
        String::new()
    };
    let fname = format!("{}_{kind}{ptag}_N{}_D{}.json", cfg.task.name(), cfg.n, cfg.depth);
    let path = cfg.out_dir.join(&fname);
    write_file_creating_parents(&path, &json).expect("write xor json");
    let mask_seq: Vec<usize> = layers.iter().map(|l| l.mask).collect();
    println!(
        "=== RESULT ({elapsed:.2}s, {round} rounds, {vecs} vectors): *** VERIFIED 2^{} SAT! *** {} N={} D={} masks={mask_seq:?} -> {} ===",
        cfg.n,
        cfg.task.name(),
        cfg.n,
        cfg.depth,
        path.display()
    );
}

pub fn run_xor_forge(cfg: XorForgeConfig) {
    let t0 = Instant::now();
    if cfg.fixed_masks.is_some() || cfg.scan_trials == 0 {
        let deadline = Instant::now() + Duration::from_secs_f64(cfg.timeout_sec.max(0.001));
        let (outcome, round, vecs) =
            solve_xor_once(&cfg, cfg.fixed_masks.as_deref(), deadline, None, false);
        match outcome {
            SatOutcome::Sat(layers) => {
                save_xor_winner(&cfg, &layers, t0.elapsed().as_secs_f64(), round, vecs);
            }
            SatOutcome::Unsat => {
                println!(
                    "=== RESULT ({:.2}s, {round} CEGIS rounds, {vecs} vectors): *** PROVEN UNSAT *** NO {} Pure-XOR at N={}, D={}! ===",
                    t0.elapsed().as_secs_f64(),
                    cfg.task.name(),
                    cfg.n,
                    cfg.depth,
                );
            }
            SatOutcome::Timeout => {
                println!(
                    "=== RESULT ({:.2}s, {round} CEGIS rounds, {vecs} vectors): TIMEOUT ===",
                    t0.elapsed().as_secs_f64()
                );
            }
        }
        return;
    }

    validate_xor_cfg(&cfg, None);
    let (n, task, depth) = (cfg.n, cfg.task, cfg.depth);
    let pool: Vec<usize> = if cfg.pow2_only {
        (0..n.trailing_zeros()).map(|b| 1usize << b).collect()
    } else {
        (1..n).collect()
    };
    let bits = n.trailing_zeros() as usize;
    let mut schedules: Vec<Vec<usize>> = Vec::new();

    let mut cyc_up = Vec::with_capacity(depth);
    let mut cyc_dn = Vec::with_capacity(depth);
    for k in 0..depth {
        cyc_up.push(1usize << (k % bits));
        cyc_dn.push(1usize << ((bits - 1 - (k % bits)) % bits));
    }
    schedules.push(cyc_up);
    schedules.push(cyc_dn);

    let mut bitonic = Vec::new();
    for s in 0..bits {
        for j in (0..=s).rev() {
            bitonic.push(1usize << j);
        }
    }
    if bitonic.len() >= depth {
        schedules.push(bitonic[bitonic.len() - depth..].to_vec());
        schedules.push(bitonic[..depth].to_vec());
        if depth + 1 == bitonic.len() {
            for skip in 0..bitonic.len() {
                let v: Vec<usize> = bitonic
                    .iter()
                    .enumerate()
                    .filter(|&(idx, _)| idx != skip)
                    .map(|(_, &m)| m)
                    .collect();
                if v.windows(2).all(|w| w[0] != w[1]) {
                    schedules.push(v);
                }
            }
        }
    }

    let mut rng = Rng::new(0x123456789abcdef1 ^ (n as u64) ^ ((depth as u64) << 16));
    while schedules.len() < cfg.scan_trials {
        let mut sched = Vec::with_capacity(depth);
        let mut prev = 0usize;
        for _ in 0..depth {
            loop {
                let m = pool[rng.usize(pool.len())];
                if m != prev || pool.len() == 1 {
                    sched.push(m);
                    prev = m;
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
        "=== xor-forge SCAN {} (N={n}, D={depth}, {} schedules, {:.1}s budget, {threads} threads) ===",
        task.name(),
        schedules.len(),
        cfg.timeout_sec
    );
    let unsat_cnt = AtomicUsize::new(0);
    let to_cnt = AtomicUsize::new(0);
    let total_timeout = (cfg.timeout_sec.ceil() as u64).max(1);
    let winner = parallel_scan_schedules(schedules.len(), threads, total_timeout, |idx, stop, deadline| {
        let sched = &schedules[idx];
        let (out, round, vecs) = solve_xor_once(&cfg, Some(sched), deadline, Some(Arc::clone(stop)), true);
        match out {
            SatOutcome::Sat(layers) => Some((idx, layers, round, vecs)),
            SatOutcome::Unsat => {
                unsat_cnt.fetch_add(1, Ordering::Relaxed);
                None
            }
            SatOutcome::Timeout => {
                to_cnt.fetch_add(1, Ordering::Relaxed);
                None
            }
        }
    });

    if let Some((idx, layers, round, vecs)) = winner {
        println!(
            "  [SCAN {}/{}] FOUND VERIFIED CIRCUIT on schedule {:?}!",
            idx + 1,
            schedules.len(),
            schedules[idx]
        );
        save_xor_winner(&cfg, &layers, t0.elapsed().as_secs_f64(), round, vecs);
    } else {
        println!(
            "=== SCAN DONE {} (N={n}, D={depth}): 0 SAT ({} UNSAT, {} timeout out of {}) ===",
            task.name(),
            unsat_cnt.load(Ordering::Relaxed),
            to_cnt.load(Ordering::Relaxed),
            schedules.len()
        );
    }
}
