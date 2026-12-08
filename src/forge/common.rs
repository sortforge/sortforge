//! Shared selection task specifications and exact CaDiCaL Tseitin verifiers used across
//! hardware-constrained forge synthesizers (`tier`, `crossbar`).

use crate::sat::{FLit, Sat};

/// Canonical ascending-order selection/sorting target for `N <= 64` wire networks.
///
/// Convention: `0`s are placed on low wires (`0..`), so `TopK(k)` places the `k` smallest
/// elements (minimum-distance / ascending Top-K) in wires `0..k`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionTask {
    Sort,
    TopK(usize),
    SortedTopK(usize),
    Median,
}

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
            .or_else(|| s.strip_prefix("stopk:"))
        {
            return Self::SortedTopK(r.parse().expect("invalid sorted-topk:K"));
        }
        panic!(
            "unknown selection task: {s} (use sort | median | topk:K | sorted-topk:K | stopk:K)"
        );
    }

    pub fn label(self) -> String {
        match self {
            Self::Sort => "sort".into(),
            Self::Median => "median".into(),
            Self::TopK(k) => format!("topk{k}"),
            Self::SortedTopK(k) => format!("stopk{k}"),
        }
    }

    #[inline(always)]
    pub fn check_output(self, n: usize, x: u64, y: u64) -> bool {
        let ones = x.count_ones() as usize;
        let zeros = n - ones;
        match self {
            Self::Sort => {
                let want = if ones == 0 {
                    0u64
                } else if ones == 64 {
                    u64::MAX
                } else {
                    ((1u64 << ones) - 1) << zeros
                };
                y == want
            }
            Self::TopK(k) => {
                let km = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                let z_in_k = k - (y & km).count_ones() as usize;
                z_in_k == zeros.min(k)
            }
            Self::SortedTopK(k) => {
                let wz = zeros.min(k);
                let wo = k - wz;
                let want = if wo == 0 {
                    0u64
                } else {
                    ((1u64 << wo) - 1) << wz
                };
                let km = if k == 64 { u64::MAX } else { (1u64 << k) - 1 };
                (y & km) == want
            }
            Self::Median => {
                let m = n / 2;
                if n % 2 == 1 {
                    let bit = ((y >> m) & 1) != 0;
                    bit == (ones > m)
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
        }
    }

    pub fn encode_postcond(self, n: usize, sat: &mut Sat, x: u64, out_w: &[FLit]) {
        let ones = x.count_ones() as usize;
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
        }
    }
}

/// Exact CaDiCaL Tseitin SAT verifier for any monotone 2-input CE sequence on `N <= 64` wires
/// with an optional sorted-prefix precondition (`inp[0] <= inp[1] <= ... <= inp[sorted_prefix - 1]`).
/// Returns `None` iff PROVEN VALID over all `2^N` conforming inputs, or `Some(counterexample)`.
pub fn verify_ces_tseitin(
    n: usize,
    task: SelectionTask,
    ces: &[(usize, usize)],
    sorted_prefix: usize,
) -> Option<u64> {
    let check_slice = |force_ones: Option<usize>, expect_ones_median: bool| -> Option<u64> {
        let mut sat = Sat::new(60_000);
        let inputs: Vec<i32> = (0..n).map(|_| sat.new_var()).collect();
        for i in 0..sorted_prefix.saturating_sub(1) {
            sat.add_clause(&[-inputs[i], inputs[i + 1]]);
        }
        let mut w = inputs.clone();
        for &(lo, hi) in ces {
            let a = w[lo];
            let b = w[hi];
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
                let pv = sat.new_var();
                let mut c1 = vec![-pv];
                c1.extend_from_slice(&w[..k]);
                sat.add_clause(&c1);
                let mut c2 = vec![-pv];
                c2.extend(w[k..n].iter().map(|&v| -v));
                sat.add_clause(&c2);
                viol.push(pv);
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
        }
        match sat.solve() {
            20 => None,
            10 => {
                let mut x = 0u64;
                for (i, &v) in inputs.iter().enumerate() {
                    if sat.val_true(v) {
                        x |= 1u64 << i;
                    }
                }
                Some(x)
            }
            code => panic!("Tseitin verifier failed with code {code}"),
        }
    };

    if task == SelectionTask::Median {
        let m = n / 2;
        if n % 2 == 1 {
            if let Some(cex) = check_slice(Some(m), false) {
                return Some(cex);
            }
            return check_slice(Some(m + 1), true);
        }
        if let Some(cex) = check_slice(Some(m - 1), false) {
            return Some(cex);
        }
        return check_slice(Some(m + 1), true);
    }
    check_slice(None, false)
}
