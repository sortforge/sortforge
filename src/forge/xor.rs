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

use crate::sat::{FLit, Sat};
use std::time::Instant;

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
}

#[derive(Clone, Debug)]
struct XorLayer {
    mask: usize,
    /// Bit `i` is 1 iff lane `i` takes `max(v[i], v[i ^ mask])`, 0 iff `min`.
    dir_mask: u64,
}

#[inline]
fn eval_xor_u64(n: usize, mut x: u64, layers: &[XorLayer]) -> u64 {
    for ly in layers {
        let mut y = 0u64;
        for i in 0..n {
            let j = i ^ ly.mask;
            let bi = (x >> i) & 1;
            let bj = (x >> j) & 1;
            let out = if ((ly.dir_mask >> i) & 1) != 0 {
                bi | bj
            } else {
                bi & bj
            };
            y |= out << i;
        }
        x = y;
    }
    x
}

/// Check if a single Boolean input `x` produces a valid output for `task`.
#[inline]
fn check_output_ok(n: usize, task: XorTask, x: u64, y: u64) -> bool {
    let w = x.count_ones() as usize;
    match task {
        XorTask::Sort => {
            // Expected sorted: 0^(n-w) 1^w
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
            // Unordered top-k land in lanes (n-k)..n:
            // if w <= k: all lanes 0..(n-k) must be 0
            // if w >= k: all lanes (n-k)..n must be 1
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
            // Top-k lanes (n-k)..n are sorted: lane i (i >= n-k) must equal 1 iff i >= n - w
            for i in (n - k)..n {
                let want = if i >= n - w { 1u64 } else { 0u64 };
                if ((y >> i) & 1) != want {
                    return false;
                }
            }
            true
        }
        XorTask::Trimmed(t) => {
            // Bottom t in 0..t, top t in (n-t)..n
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

/// Check whether binary input `x` satisfies the input precondition (`sorted_blocks` or `stream_k`).
fn input_satisfies_precond(n: usize, x: u64, sorted_blocks: usize, stream_k: usize) -> bool {
    if sorted_blocks > 1 {
        let nb = n / sorted_blocks;
        for b in 0..nb {
            let base = b * sorted_blocks;
            let desc = (b & 1) == 1;
            for i in 0..(sorted_blocks - 1) {
                let a = (x >> (base + i)) & 1;
                let c = (x >> (base + i + 1)) & 1;
                if (!desc && a > c) || (desc && a < c) {
                    return false;
                }
            }
        }
    }
    if stream_k > 1 {
        for i in 0..(stream_k - 1) {
            if ((x >> i) & 1) > ((x >> (i + 1)) & 1) {
                return false;
            }
        }
    }
    true
}

/// Enumerate all binary vectors with `n / bsz` alternating sorted blocks whose total weight
/// passes `weight_ok`, up to `limit` vectors.
fn enum_block_sorted_vecs(
    n: usize,
    bsz: usize,
    weight_ok: impl Fn(usize) -> bool,
    limit: usize,
) -> Option<Vec<u64>> {
    let nb = n / bsz;
    assert_eq!(nb * bsz, n);
    let mut out = Vec::new();
    let mut counts = vec![0usize; nb];
    fn rec(
        idx: usize,
        bsz: usize,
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
                    let desc = (b & 1) == 1;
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
            if !rec(idx + 1, bsz, counts, sum + c, weight_ok, limit, out) {
                return false;
            }
        }
        true
    }
    if rec(0, bsz, &mut counts, 0, &weight_ok, limit, &mut out) {
        Some(out)
    } else {
        None
    }
}

const BASIS_64: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA,
    0xCCCC_CCCC_CCCC_CCCC,
    0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00,
    0xFFFF_0000_FFFF_0000,
    0xFFFF_FFFF_0000_0000,
];

/// Bit-parallel 64-lane bad-lane mask for `XorTask` on `wires[0..n]` after evaluating `layers`.
/// For `Median`, uses `hi` (upper bits `6..n`) to inspect only the 1 or 2 median wire(s).
#[inline]
pub(crate) fn check_task_bad_64(
    n: usize,
    task: XorTask,
    wires: &[u64; 64],
    hi: u64,
    valid: u64,
) -> u64 {
    let bad = match task {
        XorTask::Sort => {
            let mut acc = 0u64;
            for i in 0..(n - 1) {
                acc |= wires[i] & !wires[i + 1];
            }
            acc
        }
        XorTask::TopK(k) => {
            let mut any_lo_one = 0u64;
            for &w in &wires[..(n - k)] {
                any_lo_one |= w;
            }
            let mut all_hi_one = !0u64;
            for &w in &wires[(n - k)..n] {
                all_hi_one &= w;
            }
            any_lo_one & !all_hi_one
        }
        XorTask::SortedTopK(k) => {
            let mut any_lo_one = 0u64;
            for &w in &wires[..(n - k)] {
                any_lo_one |= w;
            }
            let mut all_hi_one = !0u64;
            for &w in &wires[(n - k)..n] {
                all_hi_one &= w;
            }
            let mut acc = any_lo_one & !all_hi_one;
            for i in (n - k)..(n - 1) {
                acc |= wires[i] & !wires[i + 1];
            }
            acc
        }
        XorTask::Trimmed(t) => {
            let mut any_bot_one = 0u64;
            for &w in &wires[..t] {
                any_bot_one |= w;
            }
            let mut all_rest_one = !0u64;
            for &w in &wires[t..n] {
                all_rest_one &= w;
            }
            let mut any_pre_one = 0u64;
            for &w in &wires[..(n - t)] {
                any_pre_one |= w;
            }
            let mut all_top_one = !0u64;
            for &w in &wires[(n - t)..n] {
                all_top_one &= w;
            }
            (any_bot_one & !all_rest_one) | (any_pre_one & !all_top_one)
        }
        XorTask::Median => {
            let mid = n >> 1;
            let hi_w = hi.count_ones() as usize;
            let mut acc = 0u64;
            let lanes = if valid == !0u64 {
                64
            } else {
                valid.count_ones() as usize
            };
            if (n & 1) == 1 {
                let wm = wires[mid];
                for lane in 0..lanes {
                    let w = hi_w + (lane as u32).count_ones() as usize;
                    let want = u64::from(w > mid);
                    if ((wm >> lane) & 1) != want {
                        acc |= 1u64 << lane;
                    }
                }
            } else {
                let w0 = wires[mid - 1];
                let w1 = wires[mid];
                let or_m = w0 | w1;
                let and_m = w0 & w1;
                for lane in 0..lanes {
                    let w = hi_w + (lane as u32).count_ones() as usize;
                    if w < mid {
                        if ((or_m >> lane) & 1) != 0 {
                            acc |= 1u64 << lane;
                        }
                    } else if w > mid && ((and_m >> lane) & 1) == 0 {
                        acc |= 1u64 << lane;
                    }
                }
            }
            acc
        }
    };
    bad & valid
}

/// Exact `2^N` CaDiCaL Tseitin verifier for a Pure-XOR network.
/// Returns `Ok(())` if PROVEN 100% valid on ALL valid inputs, or `Err(counterexample_x)` if buggy!
fn verify_xor_exact_ce(
    n: usize,
    task: XorTask,
    sorted_blocks: usize,
    stream_k: usize,
    layers: &[XorLayer],
) -> Result<(), Vec<u64>> {
    // Fast path for N <= 16: 64-way bit-parallel SWAR exhaustive 2^N scan!
    if n <= 16 && sorted_blocks <= 1 && stream_k <= 1 {
        let mut bad = Vec::new();
        let mut wires = [0u64; 64];
        let eval_layers = |wires: &mut [u64; 64]| {
            for ly in layers {
                let m = ly.mask;
                let dm = ly.dir_mask;
                for i in 0..n {
                    let j = i ^ m;
                    if i < j {
                        let a = wires[i];
                        let b = wires[j];
                        let mn = a & b;
                        let mx = a | b;
                        if ((dm >> i) & 1) != 0 {
                            wires[i] = mx;
                            wires[j] = mn;
                        } else {
                            wires[i] = mn;
                            wires[j] = mx;
                        }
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
    if n <= 16 {
        let mut bad = Vec::new();
        for x in 0u64..(1u64 << n) {
            if !input_satisfies_precond(n, x, sorted_blocks, stream_k) {
                continue;
            }
            let y = eval_xor_u64(n, x, layers);
            if !check_output_ok(n, task, x, y) {
                bad.push(x);
                if bad.len() >= 16 {
                    break;
                }
            }
        }
        return if bad.is_empty() { Ok(()) } else { Err(bad) };
    }

    // Exact Tseitin SAT verification for N > 16 (handles N = 32, 64 in milliseconds!)
    let mut sat = Sat::new(30_000);
    let mut x_vars = Vec::with_capacity(n);
    for _ in 0..n {
        x_vars.push(sat.new_var());
    }
    if sorted_blocks > 1 {
        let nb = n / sorted_blocks;
        for b in 0..nb {
            let base = b * sorted_blocks;
            let desc = (b & 1) == 1;
            for i in 0..(sorted_blocks - 1) {
                if desc {
                    // x[base+i] >= x[base+i+1]  <=>  !x[base+i+1] | x[base+i]
                    sat.add_clause(&[-x_vars[base + i + 1], x_vars[base + i]]);
                } else {
                    // x[base+i] <= x[base+i+1]  <=>  !x[base+i] | x[base+i+1]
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
    let mut cur: Vec<i32> = x_vars.clone();
    for ly in layers {
        let mut nxt = vec![0i32; n];
        for i in 0..n {
            let j = i ^ ly.mask;
            if i < j {
                let a = cur[i];
                let b = cur[j];
                let mn = sat.new_var();
                let mx = sat.new_var();
                // mn = a AND b
                sat.add_clause(&[-mn, a]);
                sat.add_clause(&[-mn, b]);
                sat.add_clause(&[mn, -a, -b]);
                // mx = a OR b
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

    // Encode "output is INVALID" (exists a pair or weight violation)
    match task {
        XorTask::Sort => {
            // Invalid iff exists i < n-1 with cur[i]=1 and cur[i+1]=0
            let mut inv_lits = Vec::with_capacity(n - 1);
            for i in 0..(n - 1) {
                let v = sat.new_var();
                sat.add_clause(&[-v, cur[i]]);
                sat.add_clause(&[-v, -cur[i + 1]]);
                sat.add_clause(&[v, -cur[i], cur[i + 1]]);
                inv_lits.push(v);
            }
            sat.add_clause(&inv_lits);
        }
        XorTask::TopK(k) => {
            // Invalid iff exists lo in 0..(n-k) and hi in (n-k)..n with cur[lo]=1 and cur[hi]=0!
            // (Equivalently: some 1 is in bottom (n-k) while some 0 is in top k!)
            let any_lo_one: Vec<i32> = cur[..(n - k)].to_vec();
            let any_hi_zero: Vec<i32> = cur[(n - k)..n].iter().map(|&v| -v).collect();
            sat.add_clause(&any_lo_one);
            sat.add_clause(&any_hi_zero);
        }
        XorTask::SortedTopK(k) => {
            // Invalid iff (exists lo < n-k with cur[lo]=1 AND hi >= n-k with cur[hi]=0)
            // OR (exists i in (n-k)..(n-1) with cur[i]=1 and cur[i+1]=0)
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
            // Sound bidirectional weight bounds using TWO one-sided Sinz counters:
            //   -col_pos[K] => sum(x) <= K
            //   -col_neg[K] => sum(!x) <= K <=> sum(x) >= n - K
            let neg_x: Vec<i32> = x_vars.iter().map(|&v| -v).collect();
            let col_pos = sat.build_sinz_counter(&x_vars, mid + 1);
            let col_neg = sat.build_sinz_counter(&neg_x, mid + 1);
            if (n & 1) == 1 {
                let b1 = sat.new_var();
                let b2 = sat.new_var();
                // b1 => w <= mid AND cur[mid] == 1
                sat.add_clause(&[-b1, -col_pos[mid]]);
                sat.add_clause(&[-b1, cur[mid]]);
                // b2 => w >= mid + 1 (sum(!x) <= mid) AND cur[mid] == 0
                sat.add_clause(&[-b2, -col_neg[mid]]);
                sat.add_clause(&[-b2, -cur[mid]]);
                sat.add_clause(&[b1, b2]);
            } else {
                let b1 = sat.new_var();
                let b2 = sat.new_var();
                // b1 => w <= mid - 1 AND (cur[mid-1] OR cur[mid])
                sat.add_clause(&[-b1, -col_pos[mid - 1]]);
                sat.add_clause(&[-b1, cur[mid - 1], cur[mid]]);
                // b2 => w >= mid + 1 (sum(!x) <= mid - 1) AND (!cur[mid-1] OR !cur[mid])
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
            20 => {
                return if bad.is_empty() { Ok(()) } else { Err(bad) };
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
                if !check_output_ok(n, task, x, eval_xor_u64(n, x, layers)) {
                    bad.push(x);
                }
                sat.add_clause(&block);
            }
            _ => break,
        }
    }
    if bad.is_empty() {
        panic!("verifier timed out before proving UNSAT");
    }
    Err(bad)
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

/// Synthesize a Pure-XOR network of exact depth `depth` using CEGIS + CaDiCaL.
fn solve_xor_once(
    cfg: &XorForgeConfig,
    fixed_masks: Option<&[usize]>,
    quiet: bool,
) -> Option<bool> {
    let n = cfg.n;
    let task = cfg.task;
    let depth = cfg.depth;
    let pow2_only = cfg.pow2_only;
    let timeout_sec = cfg.timeout_sec;
    let out_dir = cfg.out_dir.as_path();
    assert!(
        n.is_power_of_two() && (4..=64).contains(&n),
        "N must be power of 2 in 4..=64"
    );
    let t0 = Instant::now();
    let _ = std::fs::create_dir_all(out_dir);

    let per_layer_masks: Vec<Vec<usize>> = if let Some(fm) = fixed_masks {
        assert_eq!(fm.len(), depth);
        fm.iter().map(|&m| vec![m]).collect()
    } else if pow2_only {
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
            } else if pow2_only {
                format!("masks={} [Pow2Xor: GPU+CKKS]", per_layer_masks[0].len())
            } else {
                format!(
                    "masks={} [FullXor: CUDA __shfl_xor_sync]",
                    per_layer_masks[0].len()
                )
            }
        );
    }

    let mut sat = Sat::new((timeout_sec * 1000.0) as u64);

    // sel[k][mi] = FLit::True if fixed mask, else SAT var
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
                        // 100%-sound last-layer Sort orientation: min on smaller lane, max on larger!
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
            let mut srow = Vec::with_capacity(ms.len());
            let mut raw = Vec::with_capacity(ms.len());
            for _ in 0..ms.len() {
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
        let w = x.count_ones() as usize;
        // One-sided monotonicity optimization for Median (2x fewer clauses, 100% equisatisfiable!)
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
        let mut v = vec![vec![FLit::False; n]; depth + 1];
        for (i, slot) in v[0].iter_mut().enumerate().take(n) {
            *slot = if ((x >> i) & 1) != 0 {
                FLit::True
            } else {
                FLit::False
            };
        }
        for row in v.iter_mut().skip(1) {
            for slot in row.iter_mut().take(n) {
                *slot = FLit::Lit(sat.new_var());
            }
        }
        for k in 0..depth {
            for (mi, &m) in per_layer_masks[k].iter().enumerate() {
                let s = sel[k][mi];
                for i in 0..n {
                    let j = i ^ m;
                    let d = dir[k][i];
                    let vi = v[k][i];
                    let vj = v[k][j];
                    let vn = v[k + 1][i];
                    if one_sided != 2 {
                        // 1-propagation (required for exact AND for ck==1 upper-bound)
                        sat.add_fclause(&[s.neg(), d, vi.neg(), vj.neg(), vn]);
                        sat.add_fclause(&[s.neg(), d.neg(), vi.neg(), vn]);
                        sat.add_fclause(&[s.neg(), d.neg(), vj.neg(), vn]);
                    }
                    if one_sided != 1 {
                        // 0-propagation (required for exact AND for ck==2 lower-bound)
                        sat.add_fclause(&[s.neg(), d, vi, vn.neg()]);
                        sat.add_fclause(&[s.neg(), d, vj, vn.neg()]);
                        sat.add_fclause(&[s.neg(), d.neg(), vi, vj, vn.neg()]);
                    }
                }
            }
        }
        let out = &v[depth];
        match task {
            XorTask::Sort => {
                for (i, &lit) in out.iter().enumerate().take(n) {
                    if i < n - w {
                        sat.add_fclause(&[lit.neg()]);
                    } else {
                        sat.add_fclause(&[lit]);
                    }
                }
            }
            XorTask::Median => {
                let mid = n >> 1;
                if w < mid {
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
                for (i, &lit) in out.iter().enumerate().take(n).skip(n - k) {
                    if i < n - w {
                        sat.add_fclause(&[lit.neg()]);
                    } else {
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
                if w >= t {
                    for &lit in out.iter().take(n).skip(n - t) {
                        sat.add_fclause(&[lit]);
                    }
                }
            }
        }
    };

    let mut seen = std::collections::HashSet::<u64>::new();
    let mut seeds: Vec<u64> = Vec::new();
    let mask_all = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };

    let weight_ok = |w: usize| -> bool {
        match task {
            XorTask::Sort => w >= 1 && w < n,
            XorTask::TopK(k) => w == k,
            XorTask::SortedTopK(k) => w >= 1 && w <= k,
            XorTask::Median => {
                let mid = n >> 1;
                if (n & 1) == 1 {
                    w == mid || w == mid + 1
                } else {
                    w == mid - 1 || w == mid + 1
                }
            }
            XorTask::Trimmed(t) => w == t || w == n - t,
        }
    };

    if cfg.sorted_blocks > 1 {
        if let Some(all_vecs) = enum_block_sorted_vecs(n, cfg.sorted_blocks, weight_ok, 1000) {
            seeds.extend(all_vecs);
        }
    }

    if seeds.is_empty() {
        let mut rng: u64 = 0x9e3779b97f4a7c15;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        if cfg.stream_k > 1 {
            let sk = cfg.stream_k;
            for _ in 0..36 {
                let w = match task {
                    XorTask::Sort => (next_u64() as usize) % (n - 1) + 1,
                    XorTask::TopK(k) => k,
                    XorTask::SortedTopK(k) => (next_u64() as usize) % k + 1,
                    XorTask::Median => {
                        if (next_u64() & 1) == 0 {
                            n / 2 - 1
                        } else {
                            n / 2 + 1
                        }
                    }
                    XorTask::Trimmed(t) => {
                        if (next_u64() & 1) == 0 {
                            t
                        } else {
                            n - t
                        }
                    }
                };
                let w_lo_max = w.min(sk);
                let w_lo_min = w.saturating_sub(n - sk);
                let w_lo = w_lo_min + ((next_u64() as usize) % (w_lo_max - w_lo_min + 1));
                let mut x = if w_lo == 0 {
                    0u64
                } else {
                    ((1u64 << w_lo) - 1) << (sk - w_lo)
                };
                let mut rem = w - w_lo;
                while rem > 0 {
                    let b = sk + ((next_u64() as usize) % (n - sk));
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
                    let c = (next_u64() as usize) % (bsz + 1);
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
            let base = ((1u64 << target_w) - 1) & mask_all;
            seeds.push(base);
            seeds.push(mask_all ^ base);
            for _ in 0..24 {
                let mut x = 0u64;
                let w = match task {
                    XorTask::Sort => (next_u64() as usize) % (n - 1) + 1,
                    XorTask::TopK(k) => k,
                    XorTask::SortedTopK(k) => (next_u64() as usize) % k + 1,
                    XorTask::Median => {
                        if (next_u64() & 1) == 0 {
                            n / 2 - 1
                        } else {
                            n / 2 + 1
                        }
                    }
                    XorTask::Trimmed(t) => {
                        if (next_u64() & 1) == 0 {
                            t
                        } else {
                            n - t
                        }
                    }
                };
                let mut rem = w;
                while rem > 0 {
                    let b = (next_u64() as usize) % n;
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
        round += 1;
        match sat.solve() {
            20 => {
                if !quiet {
                    println!(
                        "=== RESULT ({:.2}s, {} CEGIS rounds, {} vectors): *** PROVEN UNSAT *** NO {} Pure-XOR at N={n}, D={depth}! ===",
                        t0.elapsed().as_secs_f64(),
                        round,
                        seen.len(),
                        task.name(),
                    );
                }
                return Some(false);
            }
            10 => {}
            _ => {
                if !quiet {
                    println!(
                        "=== RESULT ({:.2}s, {} CEGIS rounds, {} vectors): TIMEOUT ===",
                        t0.elapsed().as_secs_f64(),
                        round,
                        seen.len()
                    );
                }
                return None;
            }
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

        match verify_xor_exact_ce(n, task, cfg.sorted_blocks, cfg.stream_k, &layers) {
            Ok(()) => {
                let elapsed = t0.elapsed().as_secs_f64();
                let json = format_xor_json(n, task, &layers);
                let kind = if pow2_only { "pow2xor" } else { "fullxor" };
                let ptag = if cfg.sorted_blocks > 1 {
                    format!("_blk{}", cfg.sorted_blocks)
                } else if cfg.stream_k > 1 {
                    format!("_stream{}", cfg.stream_k)
                } else {
                    String::new()
                };
                let fname = format!("{}_{kind}{ptag}_N{n}_D{depth}.json", task.name());
                let path = out_dir.join(&fname);
                let _ = std::fs::write(&path, &json);
                let mask_seq: Vec<usize> = layers.iter().map(|l| l.mask).collect();
                println!(
                    "=== RESULT ({elapsed:.2}s, {round} rounds, {} vectors): *** VERIFIED 2^{n} SAT! *** {} N={n} D={depth} masks={mask_seq:?} -> {} ===",
                    seen.len(),
                    task.name(),
                    path.display()
                );
                return Some(true);
            }
            Err(bad) => {
                let mut added = 0;
                for bx in bad {
                    if seen.insert(bx) {
                        add_ce_vector(&mut sat, bx);
                        added += 1;
                    }
                }
                if !quiet && (round % 10 == 0 || t0.elapsed().as_secs_f64() > 5.0) {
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

pub fn run_xor_forge(cfg: XorForgeConfig) {
    if cfg.fixed_masks.is_some() || cfg.scan_trials == 0 {
        solve_xor_once(&cfg, cfg.fixed_masks.as_deref(), false);
        return;
    }

    let n = cfg.n;
    let task = cfg.task;
    let depth = cfg.depth;
    let pow2_only = cfg.pow2_only;
    let scan_trials = cfg.scan_trials;
    let timeout_sec = cfg.timeout_sec;

    // Smart fast mask-schedule scan: tries structured butterfly/bitonic-derived schedules + random schedules!
    let pool: Vec<usize> = if pow2_only {
        (0..n.trailing_zeros()).map(|b| 1usize << b).collect()
    } else {
        (1..n).collect()
    };
    let bits = n.trailing_zeros() as usize;
    let mut schedules: Vec<Vec<usize>> = Vec::new();

    // Structured schedules: cyclic butterflies & bitonic-prefix/suffix variants
    let mut cyc_up = Vec::with_capacity(depth);
    let mut cyc_dn = Vec::with_capacity(depth);
    for k in 0..depth {
        cyc_up.push(1usize << (k % bits));
        cyc_dn.push(1usize << ((bits - 1 - (k % bits)) % bits));
    }
    schedules.push(cyc_up);
    schedules.push(cyc_dn);

    // Bitonic-style triangles truncated/pruned to exact `depth`
    let mut bitonic = Vec::new();
    for s in 0..bits {
        for j in (0..=s).rev() {
            bitonic.push(1usize << j);
        }
    }
    if bitonic.len() >= depth {
        // Suffix of length `depth` and prefix of length `depth`
        schedules.push(bitonic[bitonic.len() - depth..].to_vec());
        schedules.push(bitonic[..depth].to_vec());
        // If depth == bitonic.len() - 1, try EVERY single 1-layer deletion of Bitonic!
        if depth + 1 == bitonic.len() {
            for skip in 0..bitonic.len() {
                let mut v: Vec<usize> = bitonic
                    .iter()
                    .enumerate()
                    .filter(|&(idx, _)| idx != skip)
                    .map(|(_, &m)| m)
                    .collect();
                // Skip if consecutive duplicate
                if v.windows(2).all(|w| w[0] != w[1]) {
                    schedules.push(v);
                } else {
                    v.clear();
                }
            }
        }
    }

    // Random non-repeating schedules covering every bit at least once
    let mut rng: u64 = 0x123456789abcdef1 ^ (n as u64) ^ ((depth as u64) << 16);
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    while schedules.len() < scan_trials {
        let mut sched = Vec::with_capacity(depth);
        let mut prev = 0usize;
        for _ in 0..depth {
            loop {
                let m = pool[(next_u64() as usize) % pool.len()];
                if m != prev {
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
        "=== xor-forge SCAN {} (N={n}, D={depth}, {} schedules, {:.1}s each, {threads} threads) ===",
        task.name(),
        schedules.len(),
        timeout_sec
    );
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    let next_idx = AtomicUsize::new(0);
    let found = AtomicBool::new(false);
    let unsat_cnt = AtomicUsize::new(0);
    let to_cnt = AtomicUsize::new(0);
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
                match solve_xor_once(cfg_ref, Some(sched), true) {
                    Some(true) => {
                        if !found.swap(true, Ordering::SeqCst) {
                            println!(
                                "  [SCAN {}/{}] FOUND VERIFIED CIRCUIT on schedule {sched:?}!",
                                idx + 1,
                                sched_ref.len()
                            );
                        }
                        break;
                    }
                    Some(false) => {
                        unsat_cnt.fetch_add(1, Ordering::Relaxed);
                    }
                    None => {
                        to_cnt.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    if !found.load(Ordering::Relaxed) {
        println!(
            "=== SCAN DONE {} (N={n}, D={depth}): 0 SAT ({} UNSAT, {} timeout out of {}) ===",
            task.name(),
            unsat_cnt.load(Ordering::Relaxed),
            to_cnt.load(Ordering::Relaxed),
            schedules.len()
        );
    }
}
