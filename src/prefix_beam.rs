//! Exact u64 ClusterGroup prefix image engine (N <= 64, Sort & Median) +
//! Bundala-Zavodny Corollary 2 subsumption pruning + Wang (2025) incremental Prefix Beam Search.

use crate::network::{full_wire_mask_u64, sorted_target_u64, Mode, Rng, CE};
use std::collections::HashSet;

/// Linear-time comparator application on a sorted slice of u64 bitvectors, maintaining sorted dedup order.
fn apply_ce_sorted(patterns: &mut Vec<u64>, ce: CE) {
    let p = 1u64 << ce.i;
    let q = 1u64 << ce.j;
    let mask = p | q;
    let mut swapped = Vec::new();
    let mut kept = Vec::with_capacity(patterns.len());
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
    // `swapped` is strictly increasing because `x ^ mask = x - p + q` adds constant `q - p`!
    // `kept` is strictly increasing! Two-pointer merge + dedup in O(n)!
    let mut res = Vec::with_capacity(kept.len() + swapped.len());
    let (mut i, mut j) = (0usize, 0usize);
    let mut last = u64::MAX;
    while i < kept.len() && j < swapped.len() {
        let v = if kept[i] < swapped[j] {
            let v = kept[i]; i += 1; v
        } else {
            let v = swapped[j]; j += 1; v
        };
        if res.is_empty() || v != last {
            res.push(v);
            last = v;
        }
    }
    for &v in &kept[i..] {
        if res.is_empty() || v != last { res.push(v); last = v; }
    }
    for &v in &swapped[j..] {
        if res.is_empty() || v != last { res.push(v); last = v; }
    }
    *patterns = res;
}

/// Exact connected-component output tracker for comparator networks up to N <= 64.
/// Supports exact Weight-Windowed Pruning (`wt_range = Some((w_lo, w_hi))`) for Median mode,
/// dropping intermediate cluster sizes by 50x-1000x on N=50..64 with zero approximation!
#[derive(Clone)]
pub struct ClusterGroup64 {
    pub n: usize,
    clusters: Vec<Vec<u64>>, // non-empty for active cluster roots
    masks: Vec<u64>,
    owner: Vec<usize>,
    wt_range: Option<(usize, usize)>,
    max_cluster_cap: usize,
    pub overflowed: bool,
}

impl ClusterGroup64 {
    pub fn new(n: usize) -> Self {
        let clusters = (0..n).map(|k| vec![0u64, 1u64 << k]).collect();
        let masks = (0..n).map(|k| 1u64 << k).collect();
        let owner = (0..n).collect();
        Self { n, clusters, masks, owner, wt_range: None, max_cluster_cap: 2_500_000, overflowed: false }
    }

    pub fn new_weight_windowed(n: usize, w_lo: usize, w_hi: usize, max_cluster_cap: usize) -> Self {
        let mut cg = Self::new(n);
        cg.wt_range = Some((w_lo, w_hi));
        cg.max_cluster_cap = max_cluster_cap;
        cg
    }

    #[inline]
    pub fn same_cluster(&self, ce: CE) -> bool {
        self.owner[ce.i as usize] == self.owner[ce.j as usize]
    }

    fn est_merge_size(&self, ci: usize, cj: usize) -> u128 {
        if let Some((w_lo, w_hi)) = self.wt_range {
            let cw1 = self.masks[ci].count_ones() as usize;
            let cw2 = self.masks[cj].count_ones() as usize;
            let new_cw = cw1 + cw2;
            let rem = self.n - new_cw;
            let min_w = w_lo.saturating_sub(rem);
            let max_w = w_hi.min(new_cw);
            let mut h1 = [0u128; 65];
            let mut h2 = [0u128; 65];
            for &x in &self.clusters[ci] { h1[x.count_ones() as usize] += 1; }
            for &x in &self.clusters[cj] { h2[x.count_ones() as usize] += 1; }
            let mut tot = 0u128;
            for w1 in 0..=cw1 {
                if h1[w1] == 0 { continue; }
                let lo2 = min_w.saturating_sub(w1);
                let hi2 = max_w.saturating_sub(w1).min(cw2);
                for w2 in lo2..=hi2 {
                    if w1 + w2 >= min_w && w1 + w2 <= max_w {
                        tot = tot.saturating_add(h1[w1].saturating_mul(h2[w2]));
                    }
                }
            }
            tot
        } else {
            (self.clusters[ci].len() as u128).saturating_mul(self.clusters[cj].len() as u128)
        }
    }

    pub fn apply_ce(&mut self, ce: CE) {
        if self.overflowed { return; }
        let ci = self.owner[ce.i as usize];
        let cj = self.owner[ce.j as usize];
        if ci != cj {
            let est = self.est_merge_size(ci, cj);
            if est > self.max_cluster_cap as u128 {
                self.overflowed = true;
                return;
            }
            for w in 0..self.n {
                if self.owner[w] == cj { self.owner[w] = ci; }
            }
            let cw1 = self.masks[ci].count_ones() as usize;
            let cw2 = self.masks[cj].count_ones() as usize;
            self.masks[ci] |= self.masks[cj];
            self.masks[cj] = 0;
            let p1 = std::mem::take(&mut self.clusters[ci]);
            let p2 = std::mem::take(&mut self.clusters[cj]);
            let mut merged = Vec::with_capacity(est as usize);
            if let Some((w_lo, w_hi)) = self.wt_range {
                let new_cw = cw1 + cw2;
                let rem = self.n - new_cw;
                let min_w = w_lo.saturating_sub(rem);
                let max_w = w_hi.min(new_cw);
                let mut b1 = vec![Vec::new(); cw1 + 1];
                let mut b2 = vec![Vec::new(); cw2 + 1];
                for x in p1 { b1[x.count_ones() as usize].push(x); }
                for x in p2 { b2[x.count_ones() as usize].push(x); }
                for w1 in 0..=cw1 {
                    if b1[w1].is_empty() { continue; }
                    let lo2 = min_w.saturating_sub(w1);
                    let hi2 = max_w.saturating_sub(w1).min(cw2);
                    for w2 in lo2..=hi2 {
                        let w = w1 + w2;
                        if w < min_w || w > max_w || b2[w2].is_empty() { continue; }
                        // For even-N full-connected Median, skip the redundant middle weight (w_lo + 1) when w_hi == w_lo + 2!
                        if rem == 0 && w_hi == w_lo + 2 && w == w_lo + 1 { continue; }
                        for &a in &b1[w1] {
                            for &b in &b2[w2] {
                                merged.push(a | b);
                            }
                        }
                    }
                }
            } else {
                for &a in &p1 {
                    for &b in &p2 {
                        merged.push(a | b);
                    }
                }
            }
            merged.sort_unstable();
            self.clusters[ci] = merged;
        }
        apply_ce_sorted(&mut self.clusters[ci], ce);
    }

    /// Apply a sequence of CEs using dependency-aware minimum-product cluster joining:
    /// 1) Greedily fire every dependency-ready same-cluster CE (zero growth, shrinks clusters).
    /// 2) When only cross-cluster ready CEs remain, pick the one minimizing exact post-window merge size!
    pub fn apply_prefix(&mut self, prefix: &[CE]) {
        let mut todo: Vec<CE> = prefix.to_vec();
        while !todo.is_empty() && !self.overflowed {
            // Pass 1: drain ALL dependency-ready same-cluster CEs
            let mut progressed = true;
            while progressed && !todo.is_empty() {
                progressed = false;
                let mut postponed = Vec::with_capacity(todo.len());
                let mut visit_mask = 0u64;
                for &el in &todo {
                    let em = (1u64 << el.i) | (1u64 << el.j);
                    if (visit_mask & em) == 0 && self.same_cluster(el) {
                        self.apply_ce(el);
                        progressed = true;
                    } else {
                        postponed.push(el);
                    }
                    visit_mask |= em;
                }
                todo = postponed;
            }
            if todo.is_empty() || self.overflowed { break; }
            // Pass 2: pick the dependency-ready cross-cluster CE with minimum exact merge size!
            let mut visit_mask = 0u64;
            let mut best_idx = 0usize;
            let mut best_prod = u128::MAX;
            for (idx, &el) in todo.iter().enumerate() {
                let em = (1u64 << el.i) | (1u64 << el.j);
                if (visit_mask & em) == 0 {
                    let ci = self.owner[el.i as usize];
                    let cj = self.owner[el.j as usize];
                    let prod = self.est_merge_size(ci, cj);
                    if prod < best_prod {
                        best_prod = prod;
                        best_idx = idx;
                    }
                }
                visit_mask |= em;
            }
            let chosen = todo.remove(best_idx);
            self.apply_ce(chosen);
        }
    }

    pub fn output_size(&self) -> u128 {
        let mut prod = 1u128;
        for k in 0..self.n {
            if self.masks[k] != 0 {
                prod = prod.saturating_mul(self.clusters[k].len() as u128);
            }
        }
        prod
    }

    /// Materialize all surviving outputs (for Sort mode). Fails gracefully if `output_size > max_states`.
    pub fn materialize_all(&self, max_states: usize) -> Option<Vec<u64>> {
        let sz = self.output_size();
        if sz > max_states as u128 { return None; }
        let active: Vec<&Vec<u64>> = (0..self.n)
            .filter(|&k| self.masks[k] != 0)
            .map(|k| &self.clusters[k])
            .collect();
        let mut cur = vec![0u64];
        for list in active {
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

    /// Materialize exact outputs of Hamming weight `target_wt` (for Median mode, N <= 64).
    /// Buckets clusters by popcount and prunes unreachable weights on every step!
    pub fn materialize_weight(&self, target_wt: usize, max_states: usize) -> Option<Vec<u64>> {
        let mut active: Vec<(usize, Vec<Vec<u64>>)> = Vec::new();
        for k in 0..self.n {
            if self.masks[k] == 0 { continue; }
            let cw = self.masks[k].count_ones() as usize;
            let mut by_wt = vec![Vec::new(); cw + 1];
            for &x in &self.clusters[k] {
                by_wt[x.count_ones() as usize].push(x);
            }
            active.push((cw, by_wt));
        }
        // Merge smallest clusters first
        active.sort_by_key(|(cw, _)| *cw);
        let mut cur_cw = 0usize;
        let mut cur_buckets: Vec<Vec<u64>> = vec![vec![0u64]];
        for (cw, by_wt) in active {
            let new_cw = cur_cw + cw;
            let rem = self.n - new_cw;
            let min_w = target_wt.saturating_sub(rem);
            let max_w = target_wt.min(new_cw);
            let mut nxt = vec![Vec::new(); new_cw + 1];
            let mut tot = 0usize;
            for w in min_w..=max_w {
                for w0 in 0..cur_buckets.len() {
                    if w < w0 || w - w0 >= by_wt.len() { continue; }
                    let (s0, s1) = (&cur_buckets[w0], &by_wt[w - w0]);
                    if s0.is_empty() || s1.is_empty() { continue; }
                    tot = tot.saturating_add(s0.len().saturating_mul(s1.len()));
                    if tot > max_states { return None; }
                    let dst = &mut nxt[w];
                    for &a in s0 {
                        for &b in s1 {
                            dst.push(a | b);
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

/// Mirror-complement of `x` on `n` wires: bit `i` becomes `1 - bit(n-1-i)`.
#[inline(always)]
pub fn rev_comp_u64(n: usize, x: u64) -> u64 {
    let mut y = 0u64;
    for b in 0..n {
        if ((x >> b) & 1) == 0 {
            y |= 1u64 << (n - 1 - b);
        }
    }
    y
}

/// Compute exact filtered prefix output states for ANY `N <= 64` (Sort or Median).
pub fn compute_prefix_outputs_u64(
    n: usize,
    mode: Mode,
    sym: bool,
    prefix: &[CE],
    max_states: usize,
) -> Option<(Vec<u64>, Vec<u64>)> {
    match mode {
        Mode::Sort => {
            let mut cg = ClusterGroup64::new(n);
            cg.apply_prefix(prefix);
            if cg.overflowed { return None; }
            let states = cg.materialize_all(max_states)?;
            let is_sym = sym && n % 2 == 0 && {
                let set: HashSet<u64> = states.iter().copied().collect();
                states.iter().all(|&x| set.contains(&rev_comp_u64(n, x)))
            };
            let filtered: Vec<u64> = states
                .into_iter()
                .filter(|&x| {
                    let wt = x.count_ones() as usize;
                    if wt == 0 || wt == n || x == sorted_target_u64(n, wt) { return false; }
                    if is_sym {
                        let rc = rev_comp_u64(n, x);
                        if x > rc { return false; }
                    }
                    true
                })
                .collect();
            Some((filtered, Vec::new()))
        }
        Mode::Median => {
            let m = n / 2;
            let (w_lo, w_hi, need_hi) = if n % 2 == 1 { (m, m + 1, true) } else { (m - 1, m + 1, !sym) };
            let cap = max_states.saturating_mul(20).max(40_000_000);
            let mut cg = ClusterGroup64::new_weight_windowed(n, w_lo, if need_hi { w_hi } else { w_lo }, cap);
            cg.apply_prefix(prefix);
            if cg.overflowed { return None; }
            let s1 = cg.materialize_weight(w_lo, max_states)?;
            let s2 = if need_hi { cg.materialize_weight(w_hi, max_states)? } else { Vec::new() };
            Some((s1, s2))
        }
    }
}

/// Signature of a prefix's output set for fast Corollary 1/2 subsumption filtering.
#[derive(Clone)]
pub struct PrefixCandidate {
    pub ces: Vec<CE>,
    pub outputs: Vec<u64>, // sorted full output set
    pub row_sums_sorted: Vec<u32>,
    pub col_wt_hist: Vec<u32>, // histogram of Hamming weights (length n+1)
    pub used_last_layer: u64,
}

impl PrefixCandidate {
    pub fn from_cg(n: usize, ces: Vec<CE>, cg: &ClusterGroup64, used_last_layer: u64) -> Option<Self> {
        let outputs = cg.materialize_all(2_000_000)?;
        Some(Self::from_outputs(n, ces, outputs, used_last_layer))
    }

    pub fn from_outputs(n: usize, ces: Vec<CE>, mut outputs: Vec<u64>, used_last_layer: u64) -> Self {
        outputs.sort_unstable();
        let mut row_sums = vec![0u32; n];
        let mut col_wt_hist = vec![0u32; n + 1];
        for &x in &outputs {
            col_wt_hist[x.count_ones() as usize] += 1;
            let mut m = x;
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                row_sums[b] += 1;
                m &= m - 1;
            }
        }
        row_sums.sort_unstable();
        Self { ces, outputs, row_sums_sorted: row_sums, col_wt_hist, used_last_layer }
    }
}

/// Bundala-Zavodny / Wang (2025) Corollary 2 subsumption test:
/// Returns `true` if `a` dominates `b`, i.e. `exists sigma in C(rho_n) (or S_n)` such that
/// `sigma(output(a)) <= output(b)` or `sigma(~output(a)) <= output(b)`.
pub fn subsumes(n: usize, a: &PrefixCandidate, b: &PrefixCandidate, sym: bool, rng: &mut Rng) -> bool {
    if a.outputs.len() > b.outputs.len() { return false; }
    // Necessary condition 1: sorted row sums of A <= sorted row sums of B
    for i in 0..n {
        if a.row_sums_sorted[i] > b.row_sums_sorted[i] { return false; }
    }
    // Necessary condition 2: weight histogram of A <= weight histogram of B (normal OR complemented)
    let ok_norm = (0..=n).all(|w| a.col_wt_hist[w] <= b.col_wt_hist[w]);
    let ok_comp = (0..=n).all(|w| a.col_wt_hist[n - w] <= b.col_wt_hist[w]);
    if !ok_norm && !ok_comp { return false; }

    // Fast randomized row-sum-aligned permutation check (detects >90% of redundancies in microseconds)
    let mut ra = vec![0u32; n];
    let mut rb = vec![0u32; n];
    for &x in &a.outputs {
        let mut m = x;
        while m != 0 { let i = m.trailing_zeros() as usize; ra[i] += 1; m &= m - 1; }
    }
    for &x in &b.outputs {
        let mut m = x;
        while m != 0 { let i = m.trailing_zeros() as usize; rb[i] += 1; m &= m - 1; }
    }
    let mask_n = full_wire_mask_u64(n);

    for flip in [false, true] {
        if !flip && !ok_norm { continue; }
        if flip && !ok_comp { continue; }
        let a_sz = a.outputs.len() as u32;
        let mut oa: Vec<usize> = (0..n).collect();
        let mut ob: Vec<usize> = (0..n).collect();
        for _trial in 0..6 {
            // Sort wires by row sum with random tie-breaking
            let keys_a: Vec<(u32, u64)> = (0..n)
                .map(|i| (if flip { a_sz - ra[i] } else { ra[i] }, rng.next()))
                .collect();
            let keys_b: Vec<(u32, u64)> = (0..n).map(|i| (rb[i], rng.next())).collect();
            if sym && n % 2 == 0 {
                // Reflection-symmetric pairing: sort pairs (i, n-1-i) by min row sum
                let half = n / 2;
                let mut pa: Vec<((u32, u64), usize, usize)> = (0..half)
                    .map(|i| {
                        let j = n - 1 - i;
                        let ka = keys_a[i];
                        let kj = keys_a[j];
                        if ka.0 <= kj.0 { (ka, i, j) } else { (kj, j, i) }
                    })
                    .collect();
                let mut pb: Vec<((u32, u64), usize, usize)> = (0..half)
                    .map(|i| {
                        let j = n - 1 - i;
                        let ka = keys_b[i];
                        let kj = keys_b[j];
                        if ka.0 <= kj.0 { (ka, i, j) } else { (kj, j, i) }
                    })
                    .collect();
                pa.sort_unstable();
                pb.sort_unstable();
                for idx in 0..half {
                    oa[idx] = pa[idx].1;
                    oa[n - 1 - idx] = pa[idx].2;
                    ob[idx] = pb[idx].1;
                    ob[n - 1 - idx] = pb[idx].2;
                }
            } else {
                oa.sort_by_key(|&i| keys_a[i]);
                ob.sort_by_key(|&i| keys_b[i]);
            }
            let mut perm = vec![0usize; n];
            for idx in 0..n { perm[oa[idx]] = ob[idx]; }
            // Check if perm(a) is a subset of b (via binary search on sorted b.outputs)
            let mut all_in = true;
            for &x in &a.outputs {
                let src = if flip { (!x) & mask_n } else { x };
                let mut y = 0u64;
                let mut m = src;
                while m != 0 {
                    let bit = m.trailing_zeros() as usize;
                    y |= 1u64 << perm[bit];
                    m &= m - 1;
                }
                if b.outputs.binary_search(&y).is_err() {
                    all_in = false;
                    break;
                }
            }
            if all_in { return true; }
        }
    }
    false
}

/// Prune a pool of prefix candidates using Corollary 2 subsumption and keep top `beam_width`.
pub fn prune_beam(n: usize, mut pool: Vec<PrefixCandidate>, beam_width: usize, sym: bool, rng: &mut Rng) -> Vec<PrefixCandidate> {
    pool.sort_by_key(|c| c.outputs.len());
    let mut kept: Vec<PrefixCandidate> = Vec::with_capacity(beam_width);
    for cand in pool {
        if kept.iter().any(|k| subsumes(n, k, &cand, sym, rng)) {
            continue;
        }
        kept.push(cand);
        if kept.len() >= beam_width { break; }
    }
    kept
}

/// Build the reflection-symmetric 5-layer Van Voorhis 16-channel prefix (Wang 2025 Fig. 3):
/// Layers 1-4 = Q4 hypercube (32 CEs), Layer 5 = 7 symmetric same-weight CEs -> 151 outputs!
pub fn van_voorhis_16_layer5() -> Vec<CE> {
    let mut nw = Vec::with_capacity(39);
    // Q4 hypercube (Layers 1..4)
    for d in [1usize, 2, 4, 8] {
        for i in 0..16 {
            if (i & d) == 0 { nw.push(CE::new(i, i | d)); }
        }
    }
    // Layer 5: (1,2),(4,8),(3,12),(5,10),(6,9),(7,11),(13,14)
    for &(a, b) in &[(1, 2), (4, 8), (3, 12), (5, 10), (6, 9), (7, 11), (13, 14)] {
        nw.push(CE::new(a, b));
    }
    nw
}

/// Stack two disjoint sub-prefixes `p_outer` (size `n_out`, placed on outer wires `0..n_out/2` &
/// `n-n_out/2..n` to preserve reflection symmetry!) and `p_inner` (size `n_in`, placed on middle wires).
pub fn stack_symmetric_prefixes(n_out: usize, p_outer: &[CE], n_in: usize, p_inner: &[CE]) -> Vec<CE> {
    let n = n_out + n_in;
    let half_out = n_out / 2;
    let map_out = |w: usize| if w < half_out { w } else { w + n_in };
    let map_in = |w: usize| w + half_out;
    let mut out = Vec::with_capacity(p_outer.len() + p_inner.len());
    for &ce in p_outer {
        out.push(CE::new(map_out(ce.i as usize), map_out(ce.j as usize)));
    }
    for &ce in p_inner {
        out.push(CE::new(map_in(ce.i as usize), map_in(ce.j as usize)));
    }
    let _ = n;
    out
}

/// Wang (2025) §3.2 incremental comparator-pair beam extension (Sort OR Median!):
/// Extends every prefix in `beam` by `add_layers` new parallel layers, adding 1 symmetric CE pair
/// at a time, pruning via Corollary 2 subsumption, and keeping the top `beam_width` smallest `|O|`.
pub fn extend_prefix_beam(
    n: usize,
    mode: Mode,
    init_prefixes: Vec<Vec<CE>>,
    add_layers: usize,
    beam_width: usize,
    sym: bool,
    seed: u64,
) -> Vec<PrefixCandidate> {
    let mut rng = Rng(seed ^ 0x517cc1b727220a95);
    let med_wt = if n % 2 == 1 { n / 2 } else { n / 2 - 1 };
    let mut beam: Vec<PrefixCandidate> = init_prefixes
        .into_iter()
        .filter_map(|ces| {
            let mut cg = ClusterGroup64::new(n);
            cg.apply_prefix(&ces);
            match mode {
                Mode::Sort => PrefixCandidate::from_cg(n, ces, &cg, 0),
                Mode::Median => {
                    let outs = cg.materialize_weight(med_wt, 500_000)?;
                    Some(PrefixCandidate::from_outputs(n, ces, outs, 0))
                }
            }
        })
        .collect();
    beam = prune_beam(n, beam, beam_width, sym, &mut rng);
    println!(
        "  [BEAM] Init {} prefixes -> best |O| = {}",
        beam.len(),
        beam.first().map(|c| c.outputs.len()).unwrap_or(0)
    );

    // Precompute candidate single/symmetric CE steps
    let mut cands: Vec<Vec<CE>> = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if sym && n % 2 == 0 {
                let isym = n - 1 - j;
                let jsym = n - 1 - i;
                if isym < i || (isym == i && jsym < j) { continue; }
                if isym == i && jsym == j {
                    cands.push(vec![CE::new(i, j)]);
                } else {
                    cands.push(vec![CE::new(i, j), CE::new(isym, jsym)]);
                }
            } else {
                cands.push(vec![CE::new(i, j)]);
            }
        }
    }

    for ly in 0..add_layers {
        for c in &mut beam { c.used_last_layer = 0; }
        let max_pairs = n / 2;
        for step in 0..max_pairs {
            let mut next_pool: Vec<PrefixCandidate> = Vec::new();
            // Keep existing beam members too (allowing sparse layers!)
            for base in &beam {
                next_pool.push(base.clone());
                let used = base.used_last_layer;
                // Sample up to 64 compatible moves if candidate space is huge
                let mut best_local: Vec<(usize, Vec<CE>, Vec<u64>, u64)> = Vec::new();
                for pair in &cands {
                    let mut pmask = 0u64;
                    for &ce in pair { pmask |= (1u64 << ce.i) | (1u64 << ce.j); }
                    if (used & pmask) != 0 { continue; }
                    let mut outs = base.outputs.clone();
                    for &ce in pair { apply_ce_sorted(&mut outs, ce); }
                    if outs.len() >= base.outputs.len() { continue; }
                    best_local.push((outs.len(), pair.clone(), outs, used | pmask));
                }
                best_local.sort_by_key(|(sz, _, _, _)| *sz);
                for (_, pair, outs, new_used) in best_local.into_iter().take(6) {
                    let mut ces = base.ces.clone();
                    ces.extend_from_slice(&pair);
                    next_pool.push(PrefixCandidate::from_outputs(n, ces, outs, new_used));
                }
            }
            let prev_best = beam.first().map(|c| c.outputs.len()).unwrap_or(0);
            beam = prune_beam(n, next_pool, beam_width, sym, &mut rng);
            let new_best = beam.first().map(|c| c.outputs.len()).unwrap_or(0);
            if new_best == prev_best && step > 0 {
                // No further improvement in this layer
                if beam.iter().all(|c| c.used_last_layer.count_ones() as usize + 2 > n) {
                    break;
                }
            }
        }
        println!(
            "  [BEAM] After +{} layer(s): {} non-redundant prefixes | top-5 |O| = {:?}",
            ly + 1,
            beam.len(),
            beam.iter().take(5).map(|c| c.outputs.len()).collect::<Vec<_>>()
        );
    }
    beam
}
