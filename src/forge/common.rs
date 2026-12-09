//! Shared selection task specifications, 64-way SWAR scanners, SAT/CEGIS drivers,
//! parallel schedule scanners, and exact CaDiCaL Tseitin verifiers across all forges.

#[cfg(feature = "sat")]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[cfg(feature = "sat")]
use std::sync::{Arc, Mutex};
#[cfg(feature = "sat")]
use std::time::{Duration, Instant};

#[cfg(feature = "sat")]
use crate::sat::{FLit, Sat};

/// 6-bit basis columns for exhaustive 64-way bit-parallel SWAR evaluation of `N <= 64` inputs.
pub const BASIS_64: [u64; 6] = [
    0xAAAAAAAAAAAAAAAAu64,
    0xCCCCCCCCCCCCCCCCu64,
    0xF0F0F0F0F0F0F0F0u64,
    0xFF00FF00FF00FF00u64,
    0xFFFF0000FFFF0000u64,
    0xFFFFFFFF00000000u64,
];

/// Outcome of a bounded SAT synthesis / verification call (never conflates UNSAT with timeout).
#[cfg(feature = "sat")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatOutcome<T> {
    Sat(T),
    Unsat,
    Timeout,
}

#[cfg(feature = "sat")]
impl<T> SatOutcome<T> {
    pub fn into_option(self) -> Option<T> {
        match self {
            Self::Sat(v) => Some(v),
            _ => None,
        }
    }

    #[cfg(test)]
    pub fn is_unsat(&self) -> bool {
        matches!(self, Self::Unsat)
    }
}

/// Outcome of an exact Tseitin verifier call.
#[cfg(feature = "sat")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyOutcome {
    Valid,
    Cex(u64),
    Timeout,
}

/// Safe `(1u64 << k) - 1` for `k in 0..=64`.
#[inline(always)]
pub const fn low_mask_u64(k: usize) -> u64 {
    if k == 0 {
        0
    } else if k >= 64 {
        u64::MAX
    } else {
        (1u64 << k) - 1
    }
}

/// Canonical selection/sorting target for `N <= 64` wire networks.
///
/// Convention: `0`s are placed on low wires (`0..`), so `TopK(k)` places the `k` smallest
/// elements (ascending / min-distance Top-K) in wires `0..k`.
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionTask {
    Sort,
    TopK(usize),
    SortedTopK(usize),
    Median,
    Trimmed(usize),
}

#[allow(dead_code)]
impl SelectionTask {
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
        if let Some(r) = s
            .strip_prefix("sorted-topk:")
            .or_else(|| s.strip_prefix("sorted_topk:"))
            .or_else(|| s.strip_prefix("stopk:"))
        {
            return Self::SortedTopK(r.parse().expect("invalid sorted-topk:K"));
        }
        if let Some(r) = s.strip_prefix("trimmed:") {
            return Self::Trimmed(r.parse().expect("invalid trimmed:T"));
        }
        panic!(
            "unknown selection task: {s} (use sort | median | topk:K | sorted-topk:K | stopk:K | trimmed:T)"
        );
    }

    pub fn validate(self, n: usize) {
        assert!((2..=64).contains(&n), "SelectionTask requires 2 <= N <= 64, got {n}");
        match self {
            Self::Sort | Self::Median => {}
            Self::TopK(k) | Self::SortedTopK(k) => {
                assert!(k > 0 && k <= n, "TopK({k}) requires 1 <= k <= N={n}");
            }
            Self::Trimmed(t) => {
                assert!(t > 0 && 2 * t <= n, "Trimmed({t}) requires 1 <= t and 2*t <= N={n}");
            }
        }
    }

    pub fn label(self) -> String {
        match self {
            Self::Sort => "sort".into(),
            Self::Median => "median".into(),
            Self::TopK(k) => format!("topk{k}"),
            Self::SortedTopK(k) => format!("stopk{k}"),
            Self::Trimmed(t) => format!("trimmed{t}"),
        }
    }

    #[inline(always)]
    pub fn check_output(self, n: usize, x: u64, y: u64) -> bool {
        let mask = low_mask_u64(n);
        let ones = (x & mask).count_ones() as usize;
        let zeros = n - ones;
        match self {
            Self::Sort => {
                let want = if ones == 0 {
                    0u64
                } else {
                    low_mask_u64(ones) << zeros
                };
                (y & mask) == want
            }
            Self::TopK(k) => {
                let km = low_mask_u64(k);
                let z_in_k = k - (y & km).count_ones() as usize;
                z_in_k == zeros.min(k)
            }
            Self::SortedTopK(k) => {
                let wz = zeros.min(k);
                let wo = k - wz;
                let want = if wo == 0 { 0u64 } else { low_mask_u64(wo) << wz };
                (y & low_mask_u64(k)) == want
            }
            Self::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    (((y >> m) & 1) != 0) == (ones > m)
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
            Self::Trimmed(t) => {
                let lo_m = low_mask_u64(t);
                let hi_m = low_mask_u64(t) << (n - t);
                let z_lo = t - (y & lo_m).count_ones() as usize;
                let o_hi = (y & hi_m).count_ones() as usize;
                z_lo == zeros.min(t) && o_hi == ones.min(t)
            }
        }
    }

    /// 64-way bit-parallel bad-lane mask (`bit b == 1` iff lane `b` violates `self`).
    /// `inp` is only needed for `Median` (to count input ones bit-parallelly).
    #[inline]
    pub fn check_bad_64(self, n: usize, inp: &[u64], out: &[u64]) -> u64 {
        match self {
            Self::Sort => {
                let mut bad = 0u64;
                for i in 0..n.saturating_sub(1) {
                    bad |= out[i] & !out[i + 1];
                }
                bad
            }
            Self::TopK(k) => {
                let mut any_lo_one = 0u64;
                for &w in &out[..k] {
                    any_lo_one |= w;
                }
                let mut any_hi_zero = 0u64;
                for &w in &out[k..n] {
                    any_hi_zero |= !w;
                }
                any_lo_one & any_hi_zero
            }
            Self::SortedTopK(k) => {
                let mut bad = self.check_bad_64_inner_topk(n, k, out);
                for i in 0..k.saturating_sub(1) {
                    bad |= out[i] & !out[i + 1];
                }
                bad
            }
            Self::Median => {
                // Bit-parallel popcount across 64 lanes via 7-bit binary adder (`N <= 64`).
                let mut s = [0u64; 7];
                for &x in &inp[..n] {
                    let mut c = x;
                    for bit in &mut s {
                        let nc = *bit & c;
                        *bit ^= c;
                        c = nc;
                    }
                }
                let m = n / 2;
                let gt_m = cmp_gt_const_64(&s, m);
                if n % 2 == 1 {
                    out[m] ^ gt_m
                } else {
                    let lt_m = cmp_lt_const_64(&s, m);
                    let b0 = out[m - 1];
                    let b1 = out[m];
                    (lt_m & (b0 | b1)) | (gt_m & (!b0 | !b1)) | (!(lt_m | gt_m) & !(b0 ^ b1))
                }
            }
            Self::Trimmed(t) => {
                let mut lo_one = 0u64;
                for &w in &out[..t] {
                    lo_one |= w;
                }
                let mut mid_zero = 0u64;
                for &w in &out[t..n] {
                    mid_zero |= !w;
                }
                let mut mid_one = 0u64;
                for &w in &out[..(n - t)] {
                    mid_one |= w;
                }
                let mut hi_zero = 0u64;
                for &w in &out[(n - t)..n] {
                    hi_zero |= !w;
                }
                (lo_one & mid_zero) | (mid_one & hi_zero)
            }
        }
    }

    #[inline(always)]
    fn check_bad_64_inner_topk(self, n: usize, k: usize, out: &[u64]) -> u64 {
        let mut any_lo_one = 0u64;
        for &w in &out[..k] {
            any_lo_one |= w;
        }
        let mut any_hi_zero = 0u64;
        for &w in &out[k..n] {
            any_hi_zero |= !w;
        }
        any_lo_one & any_hi_zero
    }

    #[cfg(feature = "sat")]
    pub fn encode_postcond(self, n: usize, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let ones = (x & low_mask_u64(n)).count_ones() as usize;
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
            Self::Trimmed(t) => {
                if zeros >= t {
                    for &w in out_w.iter().take(t) {
                        sat.add_fclause(&[w.neg()]);
                    }
                }
                if zeros <= t {
                    for &w in out_w.iter().take(n).skip(t) {
                        sat.add_fclause(&[w]);
                    }
                }
                if ones >= t {
                    for &w in out_w.iter().take(n).skip(n - t) {
                        sat.add_fclause(&[w]);
                    }
                }
                if ones <= t {
                    for &w in out_w.iter().take(n - t) {
                        sat.add_fclause(&[w.neg()]);
                    }
                }
            }
        }
    }
}

/// Bit-parallel unsigned comparison `sum(bits) > c` across 64 lanes.
#[inline(always)]
fn cmp_gt_const_64(bits: &[u64; 7], c: usize) -> u64 {
    let mut gt = 0u64;
    let mut eq = !0u64;
    for b in (0..7).rev() {
        let cb = ((c >> b) & 1) != 0;
        if cb {
            eq &= bits[b];
        } else {
            gt |= eq & bits[b];
            eq &= !bits[b];
        }
    }
    gt
}

/// Bit-parallel unsigned comparison `sum(bits) < c` across 64 lanes.
#[inline(always)]
fn cmp_lt_const_64(bits: &[u64; 7], c: usize) -> u64 {
    let mut lt = 0u64;
    let mut eq = !0u64;
    for b in (0..7).rev() {
        let cb = ((c >> b) & 1) != 0;
        if cb {
            lt |= eq & !bits[b];
            eq &= bits[b];
        } else {
            eq &= !bits[b];
        }
    }
    lt
}

/// Exhaustive 64-way SWAR scanner over all `2^n` inputs (`n <= 24`, typically `n <= 16`).
/// `eval` transforms `inp` (`n` bit-planes) into `out` (`n` bit-planes); `bad_mask` returns a
/// 64-bit mask of violating lanes. Returns up to `max_cex` failing input bitvectors.
pub fn scan_exhaustive_64<E, B>(
    n: usize,
    max_cex: usize,
    mut eval: E,
    mut bad_mask: B,
) -> Vec<u64>
where
    E: FnMut(&[u64], &mut [u64]),
    B: FnMut(&[u64], &[u64]) -> u64,
{
    assert!((1..=24).contains(&n), "scan_exhaustive_64 requires 1 <= n <= 24, got {n}");
    let mut cexs = Vec::new();
    let low_bits = n.min(6);
    let lane_valid = low_mask_u64(1usize << low_bits);
    let hi_count = if n > 6 { 1usize << (n - 6) } else { 1 };
    let mut inp = vec![0u64; n];
    let mut out = vec![0u64; n];
    for hi in 0..hi_count {
        inp[..low_bits].copy_from_slice(&BASIS_64[..low_bits]);
        for (j, slot) in inp.iter_mut().enumerate().take(n).skip(low_bits) {
            *slot = if ((hi >> (j - 6)) & 1) != 0 { !0u64 } else { 0u64 };
        }
        eval(&inp, &mut out);
        let mut bm = bad_mask(&inp, &out) & lane_valid;
        while bm != 0 {
            let lane = bm.trailing_zeros() as usize;
            bm &= bm - 1;
            let x = (lane as u64) | ((hi as u64) << 6);
            cexs.push(x);
            if cexs.len() >= max_cex {
                return cexs;
            }
        }
    }
    cexs
}

/// Shared multi-threaded schedule scanner with immediate cross-thread SAT cancellation and
/// race-free single-winner selection.
#[cfg(feature = "sat")]
pub fn parallel_scan_schedules<T, W>(
    total_trials: usize,
    threads: usize,
    timeout_sec: u64,
    work: W,
) -> Option<T>
where
    T: Send,
    W: Fn(usize, &Arc<AtomicBool>, Instant) -> Option<T> + Sync,
{
    if total_trials == 0 {
        return None;
    }
    let n_threads = threads.max(1).min(total_trials);
    let deadline = Instant::now() + Duration::from_secs(timeout_sec);
    let found = Arc::new(AtomicBool::new(false));
    let next_idx = AtomicUsize::new(0);
    let winner: Mutex<Option<T>> = Mutex::new(None);
    std::thread::scope(|s| {
        for _ in 0..n_threads {
            let found_c = Arc::clone(&found);
            let next_ref = &next_idx;
            let win_ref = &winner;
            let work_ref = &work;
            s.spawn(move || loop {
                if found_c.load(Ordering::Relaxed) || Instant::now() >= deadline {
                    break;
                }
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= total_trials {
                    break;
                }
                if let Some(sol) = work_ref(idx, &found_c, deadline) {
                    if !found_c.swap(true, Ordering::SeqCst) {
                        *win_ref.lock().unwrap() = Some(sol);
                    }
                    break;
                }
            });
        }
    });
    winner.into_inner().unwrap()
}

/// Exact CaDiCaL Tseitin SAT verifier for any custom wire-network builder on `N <= 64` wires.
/// `build_wires(sat, &inputs)` returns the `n` output wire SAT variables.
/// Never panics on timeout: returns `VerifyOutcome::Timeout`.
#[cfg(feature = "sat")]
pub fn verify_wires_tseitin<F>(
    n: usize,
    task: SelectionTask,
    sorted_prefix: usize,
    timeout_ms: u64,
    mut build_wires: F,
) -> VerifyOutcome
where
    F: FnMut(&mut Sat, &[i32]) -> Vec<i32>,
{
    task.validate(n);
    let check_slice = |force_ones: Option<usize>,
                       expect_ones_median: bool,
                       trim_top: bool,
                       build_wires: &mut F|
     -> VerifyOutcome {
        let mut sat = Sat::new(timeout_ms);
        let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
        for i in 0..sorted_prefix.saturating_sub(1).min(n.saturating_sub(1)) {
            sat.add_clause(&[-inputs[i], inputs[i + 1]]);
        }
        let w = build_wires(&mut sat, &inputs);
        if let Some(wt) = force_ones {
            sat.encode_exact_weight(&inputs, wt);
        }
        match task {
            SelectionTask::Sort => {
                let mut viol = Vec::with_capacity(n.saturating_sub(1));
                for i in 0..n.saturating_sub(1) {
                    let b = sat.new_var();
                    sat.add_clause(&[-b, w[i]]);
                    sat.add_clause(&[-b, -w[i + 1]]);
                    viol.push(b);
                }
                sat.add_clause(&viol);
            }
            SelectionTask::TopK(k) => {
                if k == n {
                    return VerifyOutcome::Valid;
                }
                sat.add_clause(&w[..k]);
                let c2: Vec<i32> = w[k..n].iter().map(|&v| -v).collect();
                sat.add_clause(&c2);
            }
            SelectionTask::SortedTopK(k) => {
                let mut viol = Vec::new();
                for i in 0..k.saturating_sub(1) {
                    let b = sat.new_var();
                    sat.add_clause(&[-b, w[i]]);
                    sat.add_clause(&[-b, -w[i + 1]]);
                    viol.push(b);
                }
                if k < n {
                    let pv = sat.new_var();
                    let mut c1 = vec![-pv];
                    c1.extend_from_slice(&w[..k]);
                    sat.add_clause(&c1);
                    let mut c2 = vec![-pv];
                    c2.extend(w[k..n].iter().map(|&v| -v));
                    sat.add_clause(&c2);
                    viol.push(pv);
                }
                sat.add_clause(&viol);
            }
            SelectionTask::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    sat.add_clause(&[if expect_ones_median { -w[m] } else { w[m] }]);
                } else if expect_ones_median {
                    sat.add_clause(&[-w[m - 1], -w[m]]);
                } else {
                    sat.add_clause(&[w[m - 1], w[m]]);
                }
            }
            SelectionTask::Trimmed(t) => {
                if trim_top {
                    // Bottom-t separation: at least one 1 in 0..t and one 0 in t..n
                    sat.add_clause(&w[..t]);
                    let c2: Vec<i32> = w[t..n].iter().map(|&v| -v).collect();
                    sat.add_clause(&c2);
                } else {
                    // Top-t separation: at least one 1 in 0..(n-t) and one 0 in (n-t)..n
                    sat.add_clause(&w[..(n - t)]);
                    let c2: Vec<i32> = w[(n - t)..n].iter().map(|&v| -v).collect();
                    sat.add_clause(&c2);
                }
            }
        }
        match sat.solve() {
            20 => VerifyOutcome::Valid,
            10 => {
                let mut x = 0u64;
                for (i, &v) in inputs.iter().enumerate() {
                    if sat.val_true(v) {
                        x |= 1u64 << i;
                    }
                }
                VerifyOutcome::Cex(x)
            }
            _ => VerifyOutcome::Timeout,
        }
    };

    match task {
        SelectionTask::Median => {
            let m = n / 2;
            let slices = if n % 2 == 1 {
                [(m, false), (m + 1, true)]
            } else {
                [(m - 1, false), (m + 1, true)]
            };
            for (wt, exp) in slices {
                match check_slice(Some(wt), exp, false, &mut build_wires) {
                    VerifyOutcome::Valid => {}
                    other => return other,
                }
            }
            VerifyOutcome::Valid
        }
        SelectionTask::Trimmed(_) => {
            match check_slice(None, false, true, &mut build_wires) {
                VerifyOutcome::Valid => check_slice(None, false, false, &mut build_wires),
                other => other,
            }
        }
        _ => check_slice(None, false, false, &mut build_wires),
    }
}

/// Exact CaDiCaL Tseitin SAT verifier for any monotone 2-input CE sequence on `N <= 64` wires.
#[cfg(feature = "sat")]
pub fn verify_ces_tseitin_outcome(
    n: usize,
    task: SelectionTask,
    ces: &[(usize, usize)],
    sorted_prefix: usize,
    timeout_ms: u64,
) -> VerifyOutcome {
    verify_wires_tseitin(n, task, sorted_prefix, timeout_ms, |sat, inputs| {
        let mut w = inputs.to_vec();
        for &(lo, hi) in ces {
            let (a, b) = (w[lo], w[hi]);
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
        w
    })
}

/// Shared deadline-enforced CEGIS loop that never resets timeout past `deadline`.
#[cfg(feature = "sat")]
pub fn cegis_loop<T, E, V, A>(
    sat: &mut Sat,
    deadline: Instant,
    mut extract: E,
    mut verify: V,
    mut add_cex: A,
) -> SatOutcome<T>
where
    E: FnMut(&Sat) -> T,
    V: FnMut(&T) -> Result<Vec<u64>, ()>,
    A: FnMut(&mut Sat, u64),
{
    loop {
        let now = Instant::now();
        if now >= deadline {
            return SatOutcome::Timeout;
        }
        let rem_ms = deadline.saturating_duration_since(now).as_millis().max(1) as u64;
        sat.set_timeout_ms(rem_ms);
        match sat.solve() {
            20 => return SatOutcome::Unsat,
            10 => {
                let cand = extract(sat);
                match verify(&cand) {
                    Ok(cexs) if cexs.is_empty() => return SatOutcome::Sat(cand),
                    Ok(cexs) => {
                        for x in cexs {
                            add_cex(sat, x);
                        }
                    }
                    Err(()) => return SatOutcome::Timeout,
                }
            }
            _ => return SatOutcome::Timeout,
        }
    }
}
