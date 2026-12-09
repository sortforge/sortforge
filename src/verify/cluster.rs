//! Exact `u64` connected-component output enumerator (`N <= 64`, Sort, Median, TopK, Trimmed)
//! with cached Hamming-weight histograms (`O(64)` merge estimation) and reachability pruning.

use crate::network::{rev_comp_u64, sorted_target_u64, split_layers, Mode, CE};

fn apply_ce_sorted_core(
    patterns: &mut Vec<u64>,
    ce: CE,
    swapped: &mut Vec<u64>,
    kept: &mut Vec<u64>,
    res: &mut Vec<u64>,
    mut wt_counts: Option<&mut [u32; 65]>,
) {
    let p = 1u64 << ce.i;
    let q = 1u64 << ce.j;
    let mask = p | q;
    swapped.clear();
    kept.clear();
    for &x in patterns.iter() {
        if (x & mask) == p {
            swapped.push(x ^ mask);
        } else {
            kept.push(x);
        }
    }
    if swapped.is_empty() {
        return;
    }
    // `swapped` stays strictly increasing because `x ^ mask = x - p + q` adds constant `q - p`.
    res.clear();
    res.reserve(kept.len() + swapped.len());
    let (mut i, mut j) = (0usize, 0usize);
    let mut last = u64::MAX;
    let mut has_last = false;
    let mut push_or_dec = |v: u64| {
        if !has_last || v != last {
            res.push(v);
            last = v;
            has_last = true;
        } else if let Some(ref mut wc) = wt_counts {
            wc[v.count_ones() as usize] -= 1;
        }
    };
    while i < kept.len() && j < swapped.len() {
        let v = if kept[i] < swapped[j] {
            let x = kept[i];
            i += 1;
            x
        } else {
            let x = swapped[j];
            j += 1;
            x
        };
        push_or_dec(v);
    }
    for &v in &kept[i..] {
        push_or_dec(v);
    }
    for &v in &swapped[j..] {
        push_or_dec(v);
    }
    std::mem::swap(patterns, res);
}

/// Linear-time comparator application on a sorted, deduplicated slice of `u64` bitvectors
/// reusing caller-provided scratch buffers to eliminate per-CE heap allocations.
#[cfg(feature = "sat")]
pub fn apply_ce_sorted_bufs(
    patterns: &mut Vec<u64>,
    ce: CE,
    swapped: &mut Vec<u64>,
    kept: &mut Vec<u64>,
    res: &mut Vec<u64>,
) {
    apply_ce_sorted_core(patterns, ce, swapped, kept, res, None);
}

/// Exact connected-component output tracker (`N <= 64`).
/// Optional `wt_range = Some((w_lo, w_hi))` prunes unreachable Hamming weights on every merge.
#[derive(Clone)]
struct ClusterGroup64 {
    n: usize,
    clusters: Vec<Vec<u64>>,
    wt_counts: Vec<[u32; 65]>,
    masks: Vec<u64>,
    owner: Vec<usize>,
    wt_range: Option<(usize, usize)>,
    max_cluster_cap: usize,
    pub overflowed: bool,
    scratch_swapped: Vec<u64>,
    scratch_kept: Vec<u64>,
    scratch_res: Vec<u64>,
}

impl ClusterGroup64 {
    pub fn new(n: usize) -> Self {
        let mut init_wc = [0u32; 65];
        init_wc[0] = 1;
        init_wc[1] = 1;
        Self {
            n,
            clusters: (0..n).map(|k| vec![0u64, 1u64 << k]).collect(),
            wt_counts: vec![init_wc; n],
            masks: (0..n).map(|k| 1u64 << k).collect(),
            owner: (0..n).collect(),
            wt_range: None,
            max_cluster_cap: 2_500_000,
            overflowed: false,
            scratch_swapped: Vec::new(),
            scratch_kept: Vec::new(),
            scratch_res: Vec::new(),
        }
    }

    pub fn new_weight_windowed(n: usize, w_lo: usize, w_hi: usize, max_cluster_cap: usize) -> Self {
        let mut cg = Self::new(n);
        cg.wt_range = Some((w_lo, w_hi));
        cg.max_cluster_cap = max_cluster_cap;
        cg
    }

    #[inline]
    fn same_cluster(&self, ce: CE) -> bool {
        self.owner[ce.i as usize] == self.owner[ce.j as usize]
    }

    #[inline]
    fn window_bounds(&self, cw: usize) -> Option<(usize, usize, usize, usize, usize)> {
        let (w_lo, w_hi) = self.wt_range?;
        let rem = self.n - cw;
        Some((w_lo, w_hi, rem, w_lo.saturating_sub(rem), w_hi.min(cw)))
    }

    /// `O(64)` exact post-merge cluster size estimate using cached Hamming-weight histograms.
    #[inline]
    fn est_merge_size(&self, ci: usize, cj: usize) -> u128 {
        let cw1 = self.masks[ci].count_ones() as usize;
        let cw2 = self.masks[cj].count_ones() as usize;
        let Some((_, _, _, min_w, max_w)) = self.window_bounds(cw1 + cw2) else {
            return (self.clusters[ci].len() as u128)
                .saturating_mul(self.clusters[cj].len() as u128);
        };
        let h1 = &self.wt_counts[ci];
        let h2 = &self.wt_counts[cj];
        let mut tot = 0u128;
        for (w1, &c1) in h1[..=cw1].iter().enumerate() {
            if c1 == 0 {
                continue;
            }
            let lo2 = min_w.saturating_sub(w1);
            let hi2 = max_w.saturating_sub(w1).min(cw2);
            if lo2 > hi2 {
                continue;
            }
            let c1 = c1 as u128;
            for (off, &c2) in h2[lo2..=hi2].iter().enumerate() {
                let w = w1 + lo2 + off;
                if w >= min_w && w <= max_w {
                    tot = tot.saturating_add(c1.saturating_mul(c2 as u128));
                }
            }
        }
        tot
    }

    pub fn apply_ce(&mut self, ce: CE) {
        if self.overflowed {
            return;
        }
        let (ci, cj) = (self.owner[ce.i as usize], self.owner[ce.j as usize]);
        if ci != cj {
            let est = self.est_merge_size(ci, cj);
            if est > self.max_cluster_cap as u128 {
                self.overflowed = true;
                return;
            }
            for o in &mut self.owner {
                if *o == cj {
                    *o = ci;
                }
            }
            let cw1 = self.masks[ci].count_ones() as usize;
            let cw2 = self.masks[cj].count_ones() as usize;
            self.masks[ci] |= self.masks[cj];
            self.masks[cj] = 0;
            let p1 = std::mem::take(&mut self.clusters[ci]);
            let p2 = std::mem::take(&mut self.clusters[cj]);
            let mut merged = Vec::with_capacity(est as usize);
            let mut new_wc = [0u32; 65];

            if let Some((w_lo, w_hi, rem, min_w, max_w)) = self.window_bounds(cw1 + cw2) {
                let mut b1 = vec![Vec::new(); cw1 + 1];
                let mut b2 = vec![Vec::new(); cw2 + 1];
                for x in p1 {
                    b1[x.count_ones() as usize].push(x);
                }
                for x in p2 {
                    b2[x.count_ones() as usize].push(x);
                }
                for (w1, s1) in b1.iter().enumerate() {
                    if s1.is_empty() {
                        continue;
                    }
                    let lo2 = min_w.saturating_sub(w1);
                    let hi2 = max_w.saturating_sub(w1).min(cw2);
                    if lo2 > hi2 {
                        continue;
                    }
                    for (off, s2) in b2[lo2..=hi2].iter().enumerate() {
                        let w = w1 + lo2 + off;
                        if w < min_w || w > max_w || s2.is_empty() {
                            continue;
                        }
                        // Even-N full-connected Median skips redundant middle weight `w_lo + 1`.
                        if rem == 0 && w_hi == w_lo + 2 && w == w_lo + 1 {
                            continue;
                        }
                        new_wc[w] += (s1.len() * s2.len()) as u32;
                        for &a in s1 {
                            for &b in s2 {
                                merged.push(a | b);
                            }
                        }
                    }
                }
            } else {
                for w1 in 0..=cw1 {
                    let c1 = self.wt_counts[ci][w1];
                    if c1 == 0 {
                        continue;
                    }
                    for w2 in 0..=cw2 {
                        let c2 = self.wt_counts[cj][w2];
                        if c2 != 0 {
                            new_wc[w1 + w2] += c1 * c2;
                        }
                    }
                }
                for &a in &p1 {
                    for &b in &p2 {
                        merged.push(a | b);
                    }
                }
            }
            merged.sort_unstable();
            self.clusters[ci] = merged;
            self.wt_counts[ci] = new_wc;
            self.wt_counts[cj] = [0u32; 65];
        }
        apply_ce_sorted_core(
            &mut self.clusters[ci],
            ce,
            &mut self.scratch_swapped,
            &mut self.scratch_kept,
            &mut self.scratch_res,
            Some(&mut self.wt_counts[ci]),
        );
    }

    /// Dependency-aware minimum-product cluster joining:
    /// drains all ready same-cluster CEs first, then picks the smallest cross-cluster merge.
    pub fn apply_prefix(&mut self, prefix: &[CE]) {
        let mut todo = prefix.to_vec();
        while !todo.is_empty() && !self.overflowed {
            loop {
                let mut progressed = false;
                let mut postponed = Vec::with_capacity(todo.len());
                let mut visited = 0u64;
                for &el in &todo {
                    let em = (1u64 << el.i) | (1u64 << el.j);
                    if (visited & em) == 0 && self.same_cluster(el) {
                        self.apply_ce(el);
                        progressed = true;
                    } else {
                        postponed.push(el);
                    }
                    visited |= em;
                }
                todo = postponed;
                if !progressed || todo.is_empty() {
                    break;
                }
            }
            if todo.is_empty() || self.overflowed {
                break;
            }

            let (mut visited, mut best_idx, mut best_prod) = (0u64, 0usize, u128::MAX);
            for (idx, &el) in todo.iter().enumerate() {
                let em = (1u64 << el.i) | (1u64 << el.j);
                if (visited & em) == 0 {
                    let prod =
                        self.est_merge_size(self.owner[el.i as usize], self.owner[el.j as usize]);
                    if prod < best_prod {
                        best_prod = prod;
                        best_idx = idx;
                    }
                }
                visited |= em;
            }
            let chosen = todo.remove(best_idx);
            self.apply_ce(chosen);
        }
    }

    pub fn materialize_all(&self, max_states: usize) -> Option<Vec<u64>> {
        let sz = (0..self.n)
            .filter(|&k| self.masks[k] != 0)
            .fold(1u128, |acc, k| {
                acc.saturating_mul(self.clusters[k].len() as u128)
            });
        if sz > max_states as u128 {
            return None;
        }
        let mut cur = vec![0u64];
        for k in 0..self.n {
            if self.masks[k] == 0 {
                continue;
            }
            let list = &self.clusters[k];
            let mut nxt = Vec::with_capacity(cur.len() * list.len());
            for &a in &cur {
                for &b in list {
                    nxt.push(a | b);
                }
            }
            cur = nxt;
        }
        cur.sort_unstable();
        Some(cur)
    }

    pub fn materialize_weight(&self, target_wt: usize, max_states: usize) -> Option<Vec<u64>> {
        let mut active: Vec<(usize, Vec<Vec<u64>>)> = (0..self.n)
            .filter(|&k| self.masks[k] != 0)
            .map(|k| {
                let cw = self.masks[k].count_ones() as usize;
                let mut by_wt = vec![Vec::new(); cw + 1];
                for &x in &self.clusters[k] {
                    by_wt[x.count_ones() as usize].push(x);
                }
                (cw, by_wt)
            })
            .collect();
        active.sort_by_key(|(cw, _)| *cw);

        let (mut cur_cw, mut cur_buckets) = (0usize, vec![vec![0u64]]);
        for (cw, by_wt) in active {
            let new_cw = cur_cw + cw;
            let min_w = target_wt.saturating_sub(self.n - new_cw);
            let max_w = target_wt.min(new_cw);
            let mut nxt = vec![Vec::new(); new_cw + 1];
            let mut tot = 0usize;
            for w in min_w..=max_w {
                for w0 in 0..cur_buckets.len() {
                    if w < w0 || w - w0 >= by_wt.len() {
                        continue;
                    }
                    let (s0, s1) = (&cur_buckets[w0], &by_wt[w - w0]);
                    if s0.is_empty() || s1.is_empty() {
                        continue;
                    }
                    tot = tot.saturating_add(s0.len().saturating_mul(s1.len()));
                    if tot > max_states {
                        return None;
                    }
                    for &a in s0 {
                        for &b in s1 {
                            nxt[w].push(a | b);
                        }
                    }
                }
            }
            cur_cw = new_cw;
            cur_buckets = nxt;
        }
        let mut out = cur_buckets.swap_remove(target_wt);
        out.sort_unstable();
        out.dedup();
        Some(out)
    }
}

/// True iff every parallel layer of `prefix` is closed under antipodal mirror `(i,j) <-> (n-1-j,n-1-i)`.
fn is_prefix_mirror_sym(n: usize, prefix: &[CE]) -> bool {
    split_layers(prefix).iter().all(|layer| {
        layer.iter().all(|&c| {
            let mirror = CE::new(n - 1 - c.j as usize, n - 1 - c.i as usize);
            layer.contains(&mirror)
        })
    })
}

/// Compute exact filtered prefix output states for `N <= 64` (Sort, Median, TopK, Trimmed).
pub fn compute_prefix_outputs_u64(
    n: usize,
    mode: Mode,
    sym: bool,
    prefix: &[CE],
    max_states: usize,
) -> Option<(Vec<u64>, Vec<u64>)> {
    assert!((2..=64).contains(&n), "compute_prefix_outputs_u64 requires 2 <= N <= 64, got {n}");
    match mode {
        Mode::Sort => {
            let mut cg = ClusterGroup64::new(n);
            cg.apply_prefix(prefix);
            if cg.overflowed {
                return None;
            }
            let states = cg.materialize_all(max_states)?;
            let is_sym = sym
                && n.is_multiple_of(2)
                && states
                    .iter()
                    .all(|&x| states.binary_search(&rev_comp_u64(n, x)).is_ok());
            let filtered = states
                .into_iter()
                .filter(|&x| {
                    let wt = x.count_ones() as usize;
                    wt > 0
                        && wt < n
                        && x != sorted_target_u64(n, wt)
                        && (!is_sym || x <= rev_comp_u64(n, x))
                })
                .collect();
            Some((filtered, Vec::new()))
        }
        Mode::Median => {
            let m = n / 2;
            let (w_lo, w_hi, need_hi) = if !n.is_multiple_of(2) {
                (m, m + 1, true)
            } else {
                // Only omit `w_hi` when `prefix` is provably mirror-symmetric!
                (m - 1, m + 1, !(sym && is_prefix_mirror_sym(n, prefix)))
            };
            let cap = max_states.saturating_mul(20).max(40_000_000);
            let mut cg = ClusterGroup64::new_weight_windowed(
                n,
                w_lo,
                if need_hi { w_hi } else { w_lo },
                cap,
            );
            cg.apply_prefix(prefix);
            if cg.overflowed {
                return None;
            }
            let s1 = cg.materialize_weight(w_lo, max_states)?;
            let s2 = if need_hi {
                cg.materialize_weight(w_hi, max_states)?
            } else {
                Vec::new()
            };
            Some((s1, s2))
        }
        Mode::TopK(k) => {
            assert!(k > 0 && k < n, "TopK requires 0 < k < n");
            let cap = max_states.saturating_mul(20).max(40_000_000);
            let mut cg = ClusterGroup64::new_weight_windowed(n, k, k, cap);
            cg.apply_prefix(prefix);
            if cg.overflowed {
                return None;
            }
            let s1 = cg.materialize_weight(k, max_states)?;
            Some((s1, Vec::new()))
        }
        Mode::Trimmed(t) => {
            assert!(t > 0 && 2 * t < n, "Trimmed requires 0 < 2*t < n");
            let w_lo = t;
            let w_hi = n - t;
            let need_hi = !(sym && is_prefix_mirror_sym(n, prefix));
            let cap = max_states.saturating_mul(20).max(40_000_000);
            let mut cg_lo = ClusterGroup64::new_weight_windowed(n, w_lo, w_lo, cap);
            cg_lo.apply_prefix(prefix);
            if cg_lo.overflowed {
                return None;
            }
            let s1 = cg_lo.materialize_weight(w_lo, max_states)?;
            let s2 = if need_hi {
                let mut cg_hi = ClusterGroup64::new_weight_windowed(n, w_hi, w_hi, cap);
                cg_hi.apply_prefix(prefix);
                if cg_hi.overflowed {
                    return None;
                }
                cg_hi.materialize_weight(w_hi, max_states)?
            } else {
                Vec::new()
            };
            Some((s1, s2))
        }
    }
}

/// Exact connected-component verification for selection networks (`Median`, `TopK`, `Trimmed`, `N <= 64`).
/// Returns `Some(true)` on exact pass, `Some(false)` on counterexample, or `None` on overflow/`Sort`.
pub fn verify_selection_cg64(n: usize, mode: Mode, nw: &[CE]) -> Option<bool> {
    if n > 64 || mode == Mode::Sort {
        return None;
    }
    let (s1, s2) = compute_prefix_outputs_u64(n, mode, false, nw, 2_000_000)?;
    match mode {
        Mode::Median => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let m = n / 2;
            let ok = if !n.is_multiple_of(2) {
                s1.iter().all(|&x| ((x >> m) & 1) == 0) && s2.iter().all(|&x| ((x >> m) & 1) == 1)
            } else {
                s1.iter()
                    .all(|&x| ((x >> (m - 1)) & 1) == 0 && ((x >> m) & 1) == 0)
                    && s2
                        .iter()
                        .all(|&x| ((x >> (m - 1)) & 1) == 1 && ((x >> m) & 1) == 1)
            };
            Some(ok)
        }
        Mode::TopK(k) => {
            if s1.is_empty() {
                return Some(false);
            }
            let target = (((1u128 << k) - 1) << (n - k)) as u64;
            Some(s1.iter().all(|&x| x == target))
        }
        Mode::Trimmed(t) => {
            if s1.is_empty() || s2.is_empty() {
                return Some(false);
            }
            let top_target = (((1u128 << t) - 1) << (n - t)) as u64;
            let bot_mask = ((1u128 << t) - 1) as u64;
            let mid_hi = (((1u128 << (n - t)) - 1) << t) as u64;
            let ok1 = s1.iter().all(|&x| x == top_target);
            let ok2 = s2
                .iter()
                .all(|&x| (x & bot_mask) == 0 && (x & mid_hi) == mid_hi);
            Some(ok1 && ok2)
        }
        Mode::Sort => None,
    }
}

/// Fast exact Median verifier using weight-windowed connected components with a strict cluster cap
/// so it never allocates huge buffers or stalls on large `N`.
/// Returns:
/// - `Some(Ok(()))` if BOTH exact median weight slices (`w_lo` and `w_hi`) are 100% valid
/// - `Some(Err(is_hi))` if slice `is_hi` (`false` = `w_lo`, `true` = `w_hi`) has a failing output
/// - `None` if `n > 64` or intermediate/materialized clusters exceeded `max_cluster_cap`.
pub fn verify_median_cg64_fast(
    n: usize,
    nw: &[CE],
    max_cluster_cap: usize,
    hi_first: bool,
) -> Option<Result<(), bool>> {
    if n <= 1 {
        return Some(Ok(()));
    }
    if n > 64 {
        return None;
    }
    let m = n / 2;
    let (w_lo, w_hi) = if n % 2 == 1 {
        (m, m + 1)
    } else {
        (m - 1, m + 1)
    };
    let mut cg = ClusterGroup64::new_weight_windowed(n, w_lo, w_hi, max_cluster_cap);
    cg.apply_prefix(nw);
    if cg.overflowed {
        return None;
    }
    let s1 = cg.materialize_weight(w_lo, max_cluster_cap)?;
    let s2 = cg.materialize_weight(w_hi, max_cluster_cap)?;
    if s1.is_empty() || s2.is_empty() {
        return None;
    }
    let check_lo = || -> bool {
        if n % 2 == 1 {
            s1.iter().all(|&x| ((x >> m) & 1) == 0)
        } else {
            s1.iter()
                .all(|&x| ((x >> (m - 1)) & 1) == 0 && ((x >> m) & 1) == 0)
        }
    };
    let check_hi = || -> bool {
        if n % 2 == 1 {
            s2.iter().all(|&x| ((x >> m) & 1) == 1)
        } else {
            s2.iter()
                .all(|&x| ((x >> (m - 1)) & 1) == 1 && ((x >> m) & 1) == 1)
        }
    };
    if hi_first {
        if !check_hi() {
            return Some(Err(true));
        }
        if !check_lo() {
            return Some(Err(false));
        }
    } else {
        if !check_lo() {
            return Some(Err(false));
        }
        if !check_hi() {
            return Some(Err(true));
        }
    }
    Some(Ok(()))
}

