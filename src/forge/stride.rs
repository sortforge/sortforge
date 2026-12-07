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

use crate::forge::xor::{check_task_bad_64, XorTask};
use crate::sat::{FLit, Sat};
use std::collections::HashSet;
use std::path::PathBuf;
use std::time::Instant;

const BASIS_64: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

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
            let flip = ((ly.flip_lo >> i) & 1) != 0;
            let (out_i, out_j) = if flip {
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

#[allow(dead_code)]
fn check_stride_output_ok(n: usize, task: XorTask, x: u64, y: u64) -> bool {
    let w = x.count_ones() as usize;
    match task {
        XorTask::Sort => {
            let expected = if w == 0 {
                0u64
            } else if w == 64 {
                u64::MAX
            } else {
                ((1u64 << w) - 1) << (n - w)
            };
            y == expected
        }
        XorTask::Median => {
            let mid = n >> 1;
            if (n & 1) == 1 {
                let want = if w > mid { 1 } else { 0 };
                ((y >> mid) & 1) == want
            } else if w < mid {
                (((y >> (mid - 1)) | (y >> mid)) & 1) == 0
            } else if w > mid {
                (((y >> (mid - 1)) & (y >> mid)) & 1) == 1
            } else {
                true
            }
        }
        XorTask::TopK(k) => {
            let lo_mask = (1u64 << (n - k)) - 1;
            let hi_mask = if n == 64 {
                u64::MAX ^ lo_mask
            } else {
                ((1u64 << n) - 1) ^ lo_mask
            };
            if w <= k && (y & lo_mask) != 0 {
                return false;
            }
            if w >= k && (y & hi_mask) != hi_mask {
                return false;
            }
            true
        }
        XorTask::SortedTopK(k) => {
            for i in (n - k)..n {
                let want = if i >= n - w { 1u64 } else { 0u64 };
                if ((y >> i) & 1) != want {
                    return false;
                }
            }
            true
        }
        XorTask::Trimmed(t) => {
            let bot_mask = (1u64 << t) - 1;
            let top_mask = ((1u64 << t) - 1) << (n - t);
            if w <= n - t && (y & bot_mask) != 0 {
                return false;
            }
            if w >= t && (y & top_mask) != top_mask {
                return false;
            }
            true
        }
    }
}

fn verify_stride_exact(n: usize, task: XorTask, layers: &[StrideLayer]) -> Result<(), Vec<u64>> {
    // Sanity check disjointness invariant on every layer
    for ly in layers {
        assert!(ly.stride >= 1 && ly.stride < n);
        assert_eq!(
            ly.active_lo & (ly.active_lo << ly.stride),
            0,
            "bug: overlapping pairs in StrideLayer d={}",
            ly.stride
        );
        assert_eq!(ly.flip_lo & !ly.active_lo, 0);
        assert!(ly.active_lo < (1u64 << (n - ly.stride)));
    }

    // Fast path for N <= 16: 64-way bit-parallel SWAR exhaustive 2^N scan!
    if n <= 16 {
        let mut bad = Vec::new();
        let mut wires = [0u64; 64];
        let eval_layers = |wires: &mut [u64; 64]| {
            for ly in layers {
                let d = ly.stride;
                let mut m = ly.active_lo;
                let flip = ly.flip_lo;
                while m != 0 {
                    let i = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let j = i + d;
                    let a = wires[i];
                    let b = wires[j];
                    let mn = a & b;
                    let mx = a | b;
                    if ((flip >> i) & 1) != 0 {
                        wires[i] = mx;
                        wires[j] = mn;
                    } else {
                        wires[i] = mn;
                        wires[j] = mx;
                    }
                }
            }
        };
        if n < 6 {
            let valid = (1u64 << (1usize << n)) - 1;
            for (w, slot) in wires.iter_mut().enumerate().take(n) {
                *slot = BASIS_64[w] & valid;
            }
            eval_layers(&mut wires);
            let mut bm = check_task_bad_64(n, task, &wires, 0, valid);
            while bm != 0 && bad.len() < 16 {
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
                eval_layers(&mut wires);
                let mut bm = check_task_bad_64(n, task, &wires, hi, !0u64);
                while bm != 0 && bad.len() < 16 {
                    let lane = bm.trailing_zeros() as u64;
                    bm &= bm - 1;
                    bad.push((hi << 6) | lane);
                }
                if bad.len() >= 16 {
                    break;
                }
            }
        }
        return if bad.is_empty() { Ok(()) } else { Err(bad) };
    }

    let mut sat = Sat::new(30_000);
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
            let a = cur[i];
            let b = cur[j];
            let lo = sat.new_var();
            let hi = sat.new_var();
            // lo = a & b
            sat.add_clause(&[-lo, a]);
            sat.add_clause(&[-lo, b]);
            sat.add_clause(&[lo, -a, -b]);
            // hi = a | b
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

    match task {
        XorTask::Sort => {
            let mut inv = Vec::new();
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
            let col_pos = sat.build_sinz_counter(&x_vars, mid + 1);
            let col_neg = sat.build_sinz_counter(&neg_x, mid + 1);
            if (n & 1) == 1 {
                let b1 = sat.new_var();
                let b2 = sat.new_var();
                sat.add_clause(&[-b1, -col_pos[mid]]);
                sat.add_clause(&[-b1, cur[mid]]);
                sat.add_clause(&[-b2, -col_neg[mid]]);
                sat.add_clause(&[-b2, -cur[mid]]);
                sat.add_clause(&[b1, b2]);
            } else {
                let b1 = sat.new_var();
                let b2 = sat.new_var();
                sat.add_clause(&[-b1, -col_pos[mid - 1]]);
                sat.add_clause(&[-b1, cur[mid - 1], cur[mid]]);
                sat.add_clause(&[-b2, -col_neg[mid - 1]]);
                sat.add_clause(&[-b2, -cur[mid - 1], -cur[mid]]);
                sat.add_clause(&[b1, b2]);
            }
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
            20 => return if bad.is_empty() { Ok(()) } else { Err(bad) },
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
        panic!("stride verifier timed out");
    }
    Err(bad)
}

fn format_stride_json(n: usize, task: XorTask, std_only: bool, layers: &[StrideLayer]) -> String {
    let total_ces: usize = layers
        .iter()
        .map(|l| l.active_lo.count_ones() as usize)
        .sum();
    let mut s = format!(
        "{{\n  \"N\": {n},\n  \"task\": \"{}\",\n  \"D\": {},\n  \"L\": {total_ces},\n  \"ckks_rotations\": {},\n  \"standard\": {std_only},\n  \"layers\": [\n",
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

fn enum_block_outputs(
    n: usize,
    bsz: usize,
    alternating: bool,
    weight_ok: impl Fn(usize) -> bool,
    limit: usize,
) -> Option<Vec<u64>> {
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
    if rec(
        0,
        bsz,
        alternating,
        &mut counts,
        0,
        &weight_ok,
        limit,
        &mut out,
    ) {
        Some(out)
    } else {
        None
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

fn solve_stride_once(
    cfg: &StrideForgeConfig,
    fixed_strides: Option<&[usize]>,
    quiet: bool,
) -> Option<bool> {
    let n = cfg.n;
    let task = cfg.task;
    let depth = cfg.depth;
    let std_only = cfg.std_only;
    assert!((4..=64).contains(&n));
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    let t0 = Instant::now();

    let prefix: Vec<StrideLayer> = build_prefix(n, cfg.prefix);
    assert!(
        depth > prefix.len(),
        "depth {depth} must exceed prefix depth {}",
        prefix.len()
    );
    let d_rem = depth - prefix.len();

    let per_layer_strides: Vec<Vec<usize>> = if let Some(fs) = fixed_strides {
        assert_eq!(
            fs.len(),
            d_rem,
            "--strides length must match remaining depth {d_rem}"
        );
        fs.iter().map(|&d| vec![d]).collect()
    } else {
        let all: Vec<usize> = (1..n).collect();
        vec![all; d_rem]
    };

    if !quiet {
        println!(
            "=== stride-forge {} (N={n}, D={depth}, d_rem={d_rem}, std={std_only}, prefix={}) ===",
            task.name(),
            cfg.prefix.tag()
        );
    }

    let mut sat = Sat::new((cfg.timeout_sec * 1000.0) as u64);

    // Per-layer stride selector `sel[k][si]` and pair variables `g_asc[k][i][j]`, `g_desc[k][i][j]`.
    let mut sel: Vec<Vec<FLit>> = Vec::with_capacity(d_rem);
    let mut g_asc = vec![vec![vec![FLit::False; n]; n]; d_rem];
    let mut g_desc = vec![vec![vec![FLit::False; n]; n]; d_rem];

    for (k, ss) in per_layer_strides.iter().enumerate() {
        let mut srow = Vec::with_capacity(ss.len());
        if ss.len() == 1 {
            srow.push(FLit::True);
        } else {
            let mut raw = Vec::with_capacity(ss.len());
            for _ in ss {
                let v = sat.new_var();
                srow.push(FLit::Lit(v));
                raw.push(v);
            }
            sat.add_clause(&raw);
            if raw.len() <= 8 {
                for a in 0..raw.len() {
                    for b in (a + 1)..raw.len() {
                        sat.add_clause(&[-raw[a], -raw[b]]);
                    }
                }
            } else {
                let mut sp = sat.new_var();
                sat.add_clause(&[-raw[0], sp]);
                for &vk in &raw[1..(raw.len() - 1)] {
                    let sc = sat.new_var();
                    sat.add_clause(&[-vk, sc]);
                    sat.add_clause(&[-sp, sc]);
                    sat.add_clause(&[-vk, -sp]);
                    sp = sc;
                }
                sat.add_clause(&[-raw[raw.len() - 1], -sp]);
            }
        }

        // Allocate pair variables only for strides in `ss`, tying each to its stride selector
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
            // Same-stride disjointness: wire `i` cannot pair both `(i - d, i)` and `(i, i + d)`.
            for i in d..(n - d) {
                let prev_a = g_asc[k][i - d][i];
                let prev_d = g_desc[k][i - d][i];
                let next_a = g_asc[k][i][i + d];
                let next_d = g_desc[k][i][i + d];
                for &p in &[prev_a, prev_d] {
                    if p == FLit::False {
                        continue;
                    }
                    for &q in &[next_a, next_d] {
                        if q != FLit::False {
                            sat.add_fclause(&[p.neg(), q.neg()]);
                        }
                    }
                }
            }
        }
        sel.push(srow);
    }

    // Helper: `busy[k][w]` = OR of all incident `g_asc`/`g_desc` on wire `w` in layer `k`.
    // Also pre-record sparse incident neighbor lists so `add_vec` avoids scanning all `n` wires!
    let mut busy = vec![vec![FLit::False; n]; d_rem];
    let mut inc_hi: Vec<Vec<Vec<(usize, FLit, FLit)>>> = vec![vec![Vec::new(); n]; d_rem];
    let mut inc_lo: Vec<Vec<Vec<(usize, FLit, FLit)>>> = vec![vec![Vec::new(); n]; d_rem];
    for k in 0..d_rem {
        for w in 0..n {
            let mut inc = Vec::new();
            for j in (w + 1)..n {
                let ga = g_asc[k][w][j];
                let gd = g_desc[k][w][j];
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
                let ga = g_asc[k][i][w];
                let gd = g_desc[k][i][w];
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

    let add_vec = |sat: &mut Sat, x_in: u64| {
        let x = if prefix.is_empty() {
            x_in
        } else {
            eval_stride_u64(n, x_in, &prefix)
        };
        let w = x.count_ones() as usize;
        let mut cur: Vec<FLit> = (0..n)
            .map(|i| {
                if ((x >> i) & 1) != 0 {
                    FLit::True
                } else {
                    FLit::False
                }
            })
            .collect();

        for k in 0..d_rem {
            let mut nxt: Vec<FLit> = Vec::with_capacity(n);
            for i in 0..n {
                let vi = cur[i];
                let b = busy[k][i];
                if b == FLit::False {
                    nxt.push(vi);
                    continue;
                }
                let vn = FLit::Lit(sat.new_var());
                // If idle (!busy[k][i]): vn == vi
                sat.add_fclause(&[b, vi.neg(), vn]);
                sat.add_fclause(&[b, vi, vn.neg()]);

                // Pairs (i, j) with j > i:
                // - asc (i -> min): vn = vi & vj
                // - desc (i -> max): vn = vi | vj
                for &(j, ga, gd) in &inc_hi[k][i] {
                    let vj = cur[j];
                    if ga != FLit::False {
                        sat.add_fclause(&[ga.neg(), vi, vn.neg()]);
                        sat.add_fclause(&[ga.neg(), vj, vn.neg()]);
                        sat.add_fclause(&[ga.neg(), vi.neg(), vj.neg(), vn]);
                    }
                    if gd != FLit::False {
                        sat.add_fclause(&[gd.neg(), vi.neg(), vn]);
                        sat.add_fclause(&[gd.neg(), vj.neg(), vn]);
                        sat.add_fclause(&[gd.neg(), vi, vj, vn.neg()]);
                    }
                }
                // Pairs (j, i) with j < i:
                // - asc (i -> max): vn = vj | vi
                // - desc (i -> min): vn = vj & vi
                for &(j, ga, gd) in &inc_lo[k][i] {
                    let vj = cur[j];
                    if ga != FLit::False {
                        sat.add_fclause(&[ga.neg(), vj.neg(), vn]);
                        sat.add_fclause(&[ga.neg(), vi.neg(), vn]);
                        sat.add_fclause(&[ga.neg(), vj, vi, vn.neg()]);
                    }
                    if gd != FLit::False {
                        sat.add_fclause(&[gd.neg(), vj, vn.neg()]);
                        sat.add_fclause(&[gd.neg(), vi, vn.neg()]);
                        sat.add_fclause(&[gd.neg(), vj.neg(), vi.neg(), vn]);
                    }
                }
                nxt.push(vn);
            }
            cur = nxt;
        }

        // Enforce exact output specification on `cur`
        match task {
            XorTask::Sort => {
                for (i, &c) in cur.iter().enumerate() {
                    sat.add_fclause(&[if i < n - w { c.neg() } else { c }]);
                }
            }
            XorTask::TopK(k) => {
                if w <= k {
                    for &c in &cur[..(n - k)] {
                        sat.add_fclause(&[c.neg()]);
                    }
                }
                if w >= k {
                    for &c in &cur[(n - k)..n] {
                        sat.add_fclause(&[c]);
                    }
                }
            }
            XorTask::SortedTopK(k) => {
                if w <= k {
                    for &c in &cur[..(n - k)] {
                        sat.add_fclause(&[c.neg()]);
                    }
                    for (i, &c) in cur.iter().enumerate().skip(n - k) {
                        sat.add_fclause(&[if i < n - w { c.neg() } else { c }]);
                    }
                } else {
                    for &c in &cur[(n - k)..n] {
                        sat.add_fclause(&[c]);
                    }
                }
            }
            XorTask::Median => {
                let mid = n >> 1;
                if (n & 1) == 1 {
                    sat.add_fclause(&[if w <= mid { cur[mid].neg() } else { cur[mid] }]);
                } else if w < mid {
                    sat.add_fclause(&[cur[mid - 1].neg()]);
                    sat.add_fclause(&[cur[mid].neg()]);
                } else if w > mid {
                    sat.add_fclause(&[cur[mid - 1]]);
                    sat.add_fclause(&[cur[mid]]);
                }
            }
            XorTask::Trimmed(t) => {
                if w <= n - t {
                    for &c in &cur[..t] {
                        sat.add_fclause(&[c.neg()]);
                    }
                }
                if w >= t {
                    for &c in &cur[(n - t)..n] {
                        sat.add_fclause(&[c]);
                    }
                }
            }
        }
    };

    // Seed initial CEGIS vectors (deduplicated after hypercube prefix!)
    let mut seen: HashSet<u64> = HashSet::new();
    let mut seed_vec = |sat: &mut Sat, x: u64| {
        let key = if prefix.is_empty() {
            x
        } else {
            eval_stride_u64(n, x, &prefix)
        };
        if seen.insert(key) {
            add_vec(sat, x);
        }
    };

    let weight_relevant = |w: usize| -> bool {
        let mid = n >> 1;
        match task {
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
    };

    let mut seeded_any = false;
    if let Some((bsz, alt)) = cfg.prefix.block_info() {
        // Exact O(#distinct states) enumeration of ALL block-sorted outputs (works up to N=64!)
        if let Some(all_vecs) = enum_block_outputs(n, bsz, alt, weight_relevant, 800) {
            for x in all_vecs {
                seed_vec(&mut sat, x);
                seeded_any = true;
            }
        }
    } else if n <= 16 && cfg.prefix == StridePrefix::Hypercube {
        // After the 4-layer hypercube on N=16, there are ONLY <= 167 distinct vectors total!
        for x in 1u64..((1u64 << n) - 1) {
            if weight_relevant(x.count_ones() as usize) {
                seed_vec(&mut sat, x);
                seeded_any = true;
            }
        }
    }

    if !seeded_any {
        // Smart diverse initial seeds for CEGIS
        let mut rng: u64 = 0x517cc1b727220a95 ^ (n as u64);
        let mut next_u64 = || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let target_ws: Vec<usize> = match task {
            XorTask::Sort => (1..n).collect(),
            XorTask::TopK(k) => vec![k],
            XorTask::SortedTopK(k) => (1..=k).collect(),
            XorTask::Median => {
                let m = n >> 1;
                if (n & 1) == 1 {
                    vec![m, m + 1]
                } else {
                    vec![m - 1, m + 1]
                }
            }
            XorTask::Trimmed(t) => vec![t, n - t],
        };
        for &tw in &target_ws {
            for _ in 0..(24usize / target_ws.len().max(1)).max(4) {
                let mut x = 0u64;
                let mut cnt = 0;
                while cnt < tw {
                    let b = (next_u64() as usize) % n;
                    if ((x >> b) & 1) == 0 {
                        x |= 1u64 << b;
                        cnt += 1;
                    }
                }
                seed_vec(&mut sat, x);
            }
        }
    }

    let mut round = 0usize;
    loop {
        round += 1;
        match sat.solve() {
            20 => {
                if !quiet {
                    println!(
                        "=== RESULT ({:.2}s, {round} rounds, {} vecs): *** PROVEN UNSAT *** NO {} StrideNet at N={n}, D={depth}! ===",
                        t0.elapsed().as_secs_f64(),
                        seen.len(),
                        task.name()
                    );
                }
                return Some(false);
            }
            10 => {}
            _ => {
                if !quiet {
                    println!(
                        "=== RESULT ({:.2}s, {round} rounds, {} vecs): TIMEOUT ===",
                        t0.elapsed().as_secs_f64(),
                        seen.len()
                    );
                }
                return None;
            }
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

        match verify_stride_exact(n, task, &layers) {
            Ok(()) => {
                let elapsed = t0.elapsed().as_secs_f64();
                let json = format_stride_json(n, task, std_only, &layers);
                let kind = if std_only { "std" } else { "dir" };
                let fname = format!("{}_stride_{kind}_N{n}_D{depth}.json", task.name());
                let path = cfg.out_dir.join(&fname);
                let _ = std::fs::write(&path, &json);
                let stride_seq: Vec<usize> = layers.iter().map(|l| l.stride).collect();
                let ces: usize = layers
                    .iter()
                    .map(|l| l.active_lo.count_ones() as usize)
                    .sum();
                println!(
                    "=== RESULT ({elapsed:.2}s, {round} rounds, {} vecs): *** VERIFIED 2^{n} SAT! *** {} StrideNet N={n} D={depth} L={ces} CKKS_rots={} strides={stride_seq:?} -> {} ===",
                    seen.len(),
                    task.name(),
                    depth * 2,
                    path.display()
                );
                return Some(true);
            }
            Err(bad) => {
                for bx in bad {
                    seed_vec(&mut sat, bx);
                }
            }
        }
    }
}

pub fn run_stride_forge(cfg: StrideForgeConfig) {
    if cfg.fixed_strides.is_some() || cfg.scan_trials == 0 {
        solve_stride_once(&cfg, cfg.fixed_strides.as_deref(), false);
        return;
    }

    let n = cfg.n;
    let pref_len = build_prefix(n, cfg.prefix).len();
    let d_rem = cfg.depth - pref_len;
    let mut schedules: Vec<Vec<usize>> = Vec::new();
    let mut rng: u64 = 0xabcdef1234567891 ^ (n as u64) ^ ((cfg.depth as u64) << 16);
    let mut next_u64 = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    while schedules.len() < cfg.scan_trials {
        let mut sched = Vec::with_capacity(d_rem);
        let mut prev = 0usize;
        for _ in 0..d_rem {
            loop {
                let d = 1 + ((next_u64() as usize) % (n - 1));
                if d != prev {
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
        "=== stride-forge SCAN {} (N={n}, D={}, d_rem={d_rem}, {} schedules, {:.1}s each, {threads} threads) ===",
        cfg.task.name(),
        cfg.depth,
        schedules.len(),
        cfg.timeout_sec
    );
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let next_idx = AtomicUsize::new(0);
    let found = AtomicBool::new(false);
    let unsat = AtomicUsize::new(0);
    let to = AtomicUsize::new(0);
    let sched_ref = &schedules;
    let cfg_ref = &cfg;
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                if found.load(Ordering::Relaxed) {
                    break;
                }
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= sched_ref.len() {
                    break;
                }
                let sched = &sched_ref[idx];
                match solve_stride_once(cfg_ref, Some(sched), true) {
                    Some(true) => {
                        if !found.swap(true, Ordering::SeqCst) {
                            println!(
                                "  [SCAN {}/{}] FOUND VERIFIED StrideNet on strides={sched:?}!",
                                idx + 1,
                                sched_ref.len()
                            );
                        }
                        break;
                    }
                    Some(false) => {
                        unsat.fetch_add(1, Ordering::Relaxed);
                    }
                    None => {
                        to.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    if !found.load(Ordering::Relaxed) {
        println!(
            "=== SCAN DONE {} (N={n}, D={}): 0 SAT ({} UNSAT, {} timeout) ===",
            cfg.task.name(),
            cfg.depth,
            unsat.load(Ordering::Relaxed),
            to.load(Ordering::Relaxed)
        );
    }
}
