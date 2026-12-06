//! Exact 2-slice prefix subsumption (Layer 2 or Layer 3) + parallel multi-core CaDiCaL prover
//! for Median selection network depth optimality `DM(N)` (with optional DRAT proof tracing).
//!
//! Mathematical soundness guarantees (zero heuristics):
//! 1. Knuth standardization + fixed sorted inputs pin the median wire(s) to `{m}` (odd) / `{m-1, m}` (even).
//! 2. Maximal Layer 1 `[(0,1), (2,3), ...]` is 100% lossless for depth optimality.
//! 3. Layer 2 enumerates ALL standard (`i < j`) non-L1 matchings (modulo exact fresh-pair symmetry).
//! 4. Optional Layer 3 expands every surviving Layer-2 prefix by ALL standard matchings using
//!    non-redundant (active on `O_lo U O_hi`) comparators.
//! 5. Exact 2-slice subsumption (`A <= B` iff `exists pi in S_N` such that
//!    `(pi(O_lo(A)) <= O_lo(B) and pi(O_hi(A)) <= O_hi(B))` or exact `0<->1` dual)
//!    is explicitly verified with a concrete permutation witness `pi` for every pruned prefix.
//! 6. Every surviving prefix is solved by exact Wang/Codish layer-parallel CaDiCaL SAT with
//!    100%-sound Median backward-cone pruning on the final two layers.

use crate::cluster::compute_prefix_outputs_u64;
use crate::network::{compute_depth, eval_ces_u64, full_wire_mask_u64, save_json, Mode, CE};
use crate::sat::{verify_cadical_exact, FLit, Sat};
use crate::super_sat::state_window;
use std::collections::{HashSet, VecDeque};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

#[derive(Clone)]
struct PrefixRec {
    nw: Vec<CE>,
    o_lo: Vec<u64>,
    o_hi: Vec<u64>,
    lo_set: HashSet<u64>,
    hi_set: HashSet<u64>,
    lo_col: [u32; 64],
    hi_col: [u32; 64],
    // Precomputed pairwise 2-bit pattern masks: bit ((bu<<1)|bv) set iff (bu, bv) occurs on (u, v)
    lo_pats: [[u8; 20]; 20],
    hi_pats: [[u8; 20]; 20],
    // Same for bit-complemented vectors (for 0<->1 dual subsumption): bit flip swaps 00<->11, 01<->10
    lo_comp_pats: [[u8; 20]; 20],
    hi_comp_pats: [[u8; 20]; 20],
    // Canonical multiset signature of (lo_col[i], hi_col[i]) for instant fast-path reject
    max_lo_col: u32,
}

#[inline(always)]
fn flip_pat4(m: u8) -> u8 {
    // 00 (bit 0) <-> 11 (bit 3), 01 (bit 1) <-> 10 (bit 2)
    ((m & 1) << 3) | ((m & 2) << 1) | ((m & 4) >> 1) | ((m & 8) >> 3)
}

impl PrefixRec {
    fn new(n: usize, nw: Vec<CE>, o_lo: Vec<u64>, o_hi: Vec<u64>) -> Self {
        assert!(n <= 20, "prove-depth currently supports N <= 20");
        let mut lo_col = [0u32; 64];
        let mut hi_col = [0u32; 64];
        let mut lo_set = HashSet::with_capacity(o_lo.len() * 2);
        let mut hi_set = HashSet::with_capacity(o_hi.len() * 2);
        let mut lo_pats = [[0u8; 20]; 20];
        let mut hi_pats = [[0u8; 20]; 20];

        for &x in &o_lo {
            lo_set.insert(x);
            let mut m = x;
            while m != 0 {
                lo_col[m.trailing_zeros() as usize] += 1;
                m &= m - 1;
            }
            for u in 0..n {
                let bu = ((x >> u) & 1) as u8;
                for v in (u + 1)..n {
                    let bv = ((x >> v) & 1) as u8;
                    lo_pats[u][v] |= 1u8 << ((bu << 1) | bv);
                }
            }
        }
        for &x in &o_hi {
            hi_set.insert(x);
            let mut m = x;
            while m != 0 {
                hi_col[m.trailing_zeros() as usize] += 1;
                m &= m - 1;
            }
            for u in 0..n {
                let bu = ((x >> u) & 1) as u8;
                for v in (u + 1)..n {
                    let bv = ((x >> v) & 1) as u8;
                    hi_pats[u][v] |= 1u8 << ((bu << 1) | bv);
                }
            }
        }
        // Symmetrize & precompute complement patterns
        let mut lo_comp_pats = [[0u8; 20]; 20];
        let mut hi_comp_pats = [[0u8; 20]; 20];
        for u in 0..n {
            for v in (u + 1)..n {
                let lp = lo_pats[u][v];
                let hp = hi_pats[u][v];
                // Transpose (u, v) -> (v, u): swaps bits 1 (01) and 2 (10)
                let lp_t = (lp & 9) | ((lp & 2) << 1) | ((lp & 4) >> 1);
                let hp_t = (hp & 9) | ((hp & 2) << 1) | ((hp & 4) >> 1);
                lo_pats[v][u] = lp_t;
                hi_pats[v][u] = hp_t;
                lo_comp_pats[u][v] = flip_pat4(lp);
                lo_comp_pats[v][u] = flip_pat4(lp_t);
                hi_comp_pats[u][v] = flip_pat4(hp);
                hi_comp_pats[v][u] = flip_pat4(hp_t);
            }
        }
        let max_lo_col = lo_col[..n].iter().copied().max().unwrap_or(0);

        Self {
            nw,
            o_lo,
            o_hi,
            lo_set,
            hi_set,
            lo_col,
            hi_col,
            lo_pats,
            hi_pats,
            lo_comp_pats,
            hi_comp_pats,
            max_lo_col,
        }
    }

    #[inline(always)]
    fn total_states(&self) -> usize {
        self.o_lo.len() + self.o_hi.len()
    }

    fn nw_key(&self) -> Vec<(u8, u8)> {
        self.nw.iter().map(|e| (e.i, e.j)).collect()
    }
}

#[inline(always)]
fn apply_perm_u64(n: usize, x: u64, perm: &[usize]) -> u64 {
    let mut y = 0u64;
    for (i, &pi) in perm[..n].iter().enumerate() {
        if ((x >> i) & 1) != 0 {
            y |= 1u64 << pi;
        }
    }
    y
}

#[inline(always)]
fn comp_u64(n: usize, x: u64) -> u64 {
    (!x) & full_wire_mask_u64(n)
}

/// Apply a single layer of comparators to a deduplicated slice of bitvectors.
fn apply_layer_vecs(vecs: &[u64], layer: &[CE]) -> Vec<u64> {
    let mut out = Vec::with_capacity(vecs.len());
    for &x in vecs {
        let mut y = x;
        for &ce in layer {
            y = ce.apply_u64(y);
        }
        out.push(y);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Exact backtracking check: does there exist `pi in S_N` such that
/// `pi(a_lo) <= b_lo` and `pi(a_hi) <= b_hi` (if `!dual`), or
/// `pi(comp(a_hi)) <= b_lo` and `pi(comp(a_lo)) <= b_hi` (if `dual`)?
fn find_subsumption_perm(n: usize, a: &PrefixRec, b: &PrefixRec, dual: bool) -> Option<Vec<usize>> {
    let (a_lo_len, a_hi_len) = if !dual {
        (a.o_lo.len(), a.o_hi.len())
    } else {
        (a.o_hi.len(), a.o_lo.len())
    };
    if a_lo_len > b.o_lo.len() || a_hi_len > b.o_hi.len() {
        return None;
    }
    if !dual && a.max_lo_col > b.max_lo_col {
        return None;
    }

    let mut cand = [0u64; 20];
    for i in 0..n {
        let (a_lo_1, a_lo_0, a_hi_1, a_hi_0) = if !dual {
            (
                a.lo_col[i],
                a.o_lo.len() as u32 - a.lo_col[i],
                a.hi_col[i],
                a.o_hi.len() as u32 - a.hi_col[i],
            )
        } else {
            (
                a.o_hi.len() as u32 - a.hi_col[i],
                a.hi_col[i],
                a.o_lo.len() as u32 - a.lo_col[i],
                a.lo_col[i],
            )
        };
        let mut m = 0u64;
        for j in 0..n {
            let b_lo_1 = b.lo_col[j];
            let b_lo_0 = b.o_lo.len() as u32 - b_lo_1;
            let b_hi_1 = b.hi_col[j];
            let b_hi_0 = b.o_hi.len() as u32 - b_hi_1;
            if a_lo_1 <= b_lo_1 && a_lo_0 <= b_lo_0 && a_hi_1 <= b_hi_1 && a_hi_0 <= b_hi_0 {
                m |= 1u64 << j;
            }
        }
        if m == 0 {
            return None;
        }
        cand[i] = m;
    }

    let (a_lo_pats, a_hi_pats) = if !dual {
        (&a.lo_pats, &a.hi_pats)
    } else {
        (&a.hi_comp_pats, &a.lo_comp_pats)
    };
    let (b_lo_pats, b_hi_pats) = (&b.lo_pats, &b.hi_pats);

    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| cand[i].count_ones());

    let mut perm = vec![usize::MAX; n];
    let mut assigned = Vec::with_capacity(n);

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        step: usize,
        n: usize,
        order: &[usize],
        cand: &[u64; 20],
        used: u64,
        perm: &mut [usize],
        assigned: &mut Vec<usize>,
        a_lo_pats: &[[u8; 20]; 20],
        a_hi_pats: &[[u8; 20]; 20],
        b_lo_pats: &[[u8; 20]; 20],
        b_hi_pats: &[[u8; 20]; 20],
        a: &PrefixRec,
        b: &PrefixRec,
        dual: bool,
    ) -> bool {
        if step == n {
            if !dual {
                for &x in &a.o_lo {
                    if !b.lo_set.contains(&apply_perm_u64(n, x, perm)) {
                        return false;
                    }
                }
                for &x in &a.o_hi {
                    if !b.hi_set.contains(&apply_perm_u64(n, x, perm)) {
                        return false;
                    }
                }
            } else {
                for &x in &a.o_hi {
                    if !b.lo_set.contains(&apply_perm_u64(n, comp_u64(n, x), perm)) {
                        return false;
                    }
                }
                for &x in &a.o_lo {
                    if !b.hi_set.contains(&apply_perm_u64(n, comp_u64(n, x), perm)) {
                        return false;
                    }
                }
            }
            return true;
        }
        let u = order[step];
        let mut m = cand[u] & !used;
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            m &= m - 1;
            let mut ok = true;
            for &prev_u in assigned.iter() {
                let prev_j = perm[prev_u];
                if (a_lo_pats[u][prev_u] & !b_lo_pats[j][prev_j]) != 0
                    || (a_hi_pats[u][prev_u] & !b_hi_pats[j][prev_j]) != 0
                {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            perm[u] = j;
            assigned.push(u);
            if dfs(
                step + 1,
                n,
                order,
                cand,
                used | (1u64 << j),
                perm,
                assigned,
                a_lo_pats,
                a_hi_pats,
                b_lo_pats,
                b_hi_pats,
                a,
                b,
                dual,
            ) {
                return true;
            }
            assigned.pop();
            perm[u] = usize::MAX;
        }
        false
    }

    if dfs(
        0,
        n,
        &order,
        &cand,
        0,
        &mut perm,
        &mut assigned,
        a_lo_pats,
        a_hi_pats,
        b_lo_pats,
        b_hi_pats,
        a,
        b,
        dual,
    ) {
        Some(perm)
    } else {
        None
    }
}

#[inline]
fn subsumes(n: usize, a: &PrefixRec, b: &PrefixRec) -> bool {
    find_subsumption_perm(n, a, b, false).is_some()
        || find_subsumption_perm(n, a, b, true).is_some()
}

/// Generate ALL standard Layer-2 matchings after a Layer 1 with `r` disjoint pairs
/// `[(0,1), (2,3), ..., (2r-2, 2r-1)]` (`r <= n/2`), modulo lossless fresh-pair and
/// fresh-singleton symmetry. When `r < n/2`, Layer-2 comparators between two Layer-1
/// singletons (`>= 2r`) are skipped because they can be pushed left into Layer 1 (`r+1`)
/// with identical size and depth (100% lossless!).
fn generate_layer2_matchings_r(n: usize, r: usize) -> Vec<Vec<CE>> {
    let l1: Vec<CE> = (0..r).map(|i| CE::new(2 * i, 2 * i + 1)).collect();
    let mut results = Vec::new();
    let mut cur = Vec::new();
    let w_limit = if r == n / 2 { n } else { 2 * r };

    fn rec(
        u: usize,
        n: usize,
        r: usize,
        w_limit: usize,
        used_wires: u64,
        touched_pairs: u64,
        l1: &[CE],
        cur: &mut Vec<CE>,
        results: &mut Vec<Vec<CE>>,
    ) {
        let mut w = u;
        while w < w_limit && ((used_wires >> w) & 1) != 0 {
            w += 1;
        }
        if w >= w_limit {
            let mut full = l1.to_vec();
            full.extend_from_slice(cur);
            results.push(full);
            return;
        }

        let pw = w / 2;
        let w_is_pair = pw < r;

        rec(
            w + 1,
            n,
            r,
            w_limit,
            used_wires,
            touched_pairs,
            l1,
            cur,
            results,
        );

        let mut used_fresh_pair_lo = false;
        let mut used_fresh_pair_hi = false;
        let mut used_fresh_single = false;
        for v in (w + 1)..n {
            if ((used_wires >> v) & 1) != 0 {
                continue;
            }
            let pv = v / 2;
            if w_is_pair && pv == pw {
                continue;
            }
            let v_is_pair = pv < r;
            if v_is_pair {
                let v_fresh = ((touched_pairs >> pv) & 1) == 0;
                if v_fresh {
                    if (v & 1) == 0 {
                        if used_fresh_pair_lo {
                            continue;
                        }
                        used_fresh_pair_lo = true;
                    } else {
                        if used_fresh_pair_hi {
                            continue;
                        }
                        used_fresh_pair_hi = true;
                    }
                }
            } else {
                // All unused Layer-1 singletons (`>= 2*r`) are mutually isomorphic!
                if used_fresh_single {
                    continue;
                }
                used_fresh_single = true;
            }
            let mut next_tp = touched_pairs;
            if w_is_pair {
                next_tp |= 1u64 << pw;
            }
            if v_is_pair {
                next_tp |= 1u64 << pv;
            }
            cur.push(CE::new(w, v));
            rec(
                w + 1,
                n,
                r,
                w_limit,
                used_wires | (1u64 << w) | (1u64 << v),
                next_tp,
                l1,
                cur,
                results,
            );
            cur.pop();
        }
    }

    rec(0, n, r, w_limit, 0, 0, &l1, &mut cur, &mut results);
    results
}

fn generate_layer2_matchings(n: usize, allow_non_maximal_l1: bool) -> Vec<Vec<CE>> {
    let k = n / 2;
    if !allow_non_maximal_l1 {
        return generate_layer2_matchings_r(n, k);
    }
    let mut all = Vec::new();
    for r in 1..=k {
        all.extend(generate_layer2_matchings_r(n, r));
    }
    all
}

/// Expand a single surviving prefix by ALL standard next-layer matchings using comparators that
/// actually flip at least one vector in `O_lo U O_hi` (100% lossless!).
fn expand_one_layer(n: usize, parent: &PrefixRec, size_bounded: bool) -> Vec<PrefixRec> {
    // Active standard pairs `(u, v)` (`u < v`): bit 2 = pattern (1, 0) appears on (u, v) in o_lo or o_hi!
    let mut active_adj = [0u64; 20];
    for u in 0..n {
        for v in (u + 1)..n {
            if ((parent.lo_pats[u][v] | parent.hi_pats[u][v]) & 4) != 0 {
                active_adj[u] |= 1u64 << v;
            }
        }
    }

    let mut children = Vec::new();
    let mut cur = Vec::new();

    fn rec(
        u: usize,
        n: usize,
        used: u64,
        active_adj: &[u64; 20],
        parent: &PrefixRec,
        cur: &mut Vec<CE>,
        children: &mut Vec<PrefixRec>,
    ) {
        let mut w = u;
        while w < n && ((used >> w) & 1) != 0 {
            w += 1;
        }
        if w >= n {
            if cur.is_empty() {
                // Empty next layer is trivially subsumed by any non-empty or parent with fewer layers;
                // keep it anyway for 100% formal completeness — subsumption will prune it automatically!
                children.push(parent.clone());
                return;
            }
            let o_lo = apply_layer_vecs(&parent.o_lo, cur);
            let o_hi = apply_layer_vecs(&parent.o_hi, cur);
            let mut nw = parent.nw.clone();
            nw.extend_from_slice(cur);
            children.push(PrefixRec::new(n, nw, o_lo, o_hi));
            return;
        }
        // Option 1: leave wire w unmatched
        rec(w + 1, n, used, active_adj, parent, cur, children);
        // Option 2: match w with an active unused partner v > w
        let mut m = active_adj[w] & !used;
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            cur.push(CE::new(w, v));
            rec(
                w + 1,
                n,
                used | (1u64 << w) | (1u64 << v),
                active_adj,
                parent,
                cur,
                children,
            );
            cur.pop();
        }
    }

    rec(0, n, 0, &active_adj, parent, &mut cur, &mut children);
    // Immediate local subsumption per parent before global merge (huge memory/time win!)
    prune_frontier(n, children, size_bounded)
}

/// Parallel chunked pre-prune + exact global minimal non-subsumed frontier (100% lossless
/// because 2-slice direct+dual subsumption (with optional `|A| <= |B|` size guard) is transitive).
fn prune_frontier_parallel(
    n: usize,
    mut recs: Vec<PrefixRec>,
    threads: usize,
    size_bounded: bool,
) -> Vec<PrefixRec> {
    if recs.len() < 400 || threads <= 1 {
        return prune_frontier(n, recs, size_bounded);
    }
    recs.sort_by_key(|r| r.nw_key());
    let chunk_size = (recs.len() + threads - 1) / threads;
    let chunks: Vec<Vec<PrefixRec>> = recs.chunks(chunk_size).map(|c| c.to_vec()).collect();
    let merged = Arc::new(Mutex::new(Vec::<PrefixRec>::new()));
    std::thread::scope(|s| {
        for chunk in chunks {
            let merged = Arc::clone(&merged);
            s.spawn(move || {
                let local = prune_frontier(n, chunk, size_bounded);
                merged.lock().unwrap().extend(local);
            });
        }
    });
    let combined = Arc::try_unwrap(merged).ok().unwrap().into_inner().unwrap();
    prune_frontier(n, combined, size_bounded)
}

/// Prune a list of prefixes to an exact minimal non-subsumed frontier (deterministic order).
fn prune_frontier(n: usize, mut recs: Vec<PrefixRec>, size_bounded: bool) -> Vec<PrefixRec> {
    if size_bounded {
        recs.sort_by_key(|r| (r.nw.len(), r.total_states(), r.nw_key()));
    } else {
        recs.sort_by_key(|r| (r.total_states(), r.nw.len(), r.nw_key()));
    }
    let mut kept: Vec<PrefixRec> = Vec::new();
    for cand in recs {
        let mut dominated = false;
        for k in &kept {
            if size_bounded {
                if k.nw.len() > cand.nw.len() {
                    break;
                }
                if k.total_states() > cand.total_states() {
                    continue;
                }
            } else if k.total_states() > cand.total_states() {
                break;
            }
            if subsumes(n, k, &cand) {
                dominated = true;
                break;
            }
        }
        if !dominated {
            kept.retain(|k| {
                if size_bounded && cand.nw.len() > k.nw.len() {
                    return true;
                }
                k.total_states() < cand.total_states() || !subsumes(n, &cand, k)
            });
            kept.push(cand);
        }
    }
    kept
}

fn or_flit(sat: &mut Sat, a: FLit, b: FLit) -> FLit {
    match (a, b) {
        (FLit::False, x) | (x, FLit::False) => x,
        (FLit::True, _) | (_, FLit::True) => FLit::True,
        _ => {
            let v = FLit::Lit(sat.new_var());
            sat.add_fclause(&[a.neg(), v]);
            sat.add_fclause(&[b.neg(), v]);
            sat.add_fclause(&[v.neg(), a, b]);
            v
        }
    }
}

#[derive(Clone, Default)]
struct CubeSpec {
    /// Forced comparators `(layer_k, u, v)` (`u < v`) on tail layers `0..d_rem`
    forced: Vec<(usize, usize, usize)>,
    /// Wires `(layer_k, w)` forced to have NO comparator on tail layer `layer_k`
    unmatched: Vec<(usize, usize)>,
}

/// Exact 100%-sound Wang/Codish Median tail solver for a fixed prefix (`d_rem` remaining layers),
/// with full multi-layer backward-cone pruning, Layer-0 active-pattern filtering, optional
/// exact Cube-and-Conquer constraints, and optional DRAT proof output.
fn solve_median_prefix_exact(
    n: usize,
    d_rem: usize,
    rec: &PrefixRec,
    max_ce: Option<usize>,
    cube: &CubeSpec,
    timeout_ms: u64,
    use_cegis: bool,
    drat_path: Option<&std::path::Path>,
) -> Option<Option<Vec<CE>>> {
    let o_lo = &rec.o_lo;
    let o_hi = &rec.o_hi;
    let mut sat = Sat::new(timeout_ms);
    sat.set_unsat_mode();
    if let Some(p) = drat_path {
        sat.enable_drat_proof(p);
    }
    let mid = n >> 1;

    let mut states: Vec<(u64, u8)> = Vec::with_capacity(o_lo.len() + o_hi.len());
    for &x in o_lo {
        states.push((x, 1));
    }
    for &x in o_hi {
        states.push((x, 2));
    }

    let mut pair_active = vec![vec![false; n]; n];
    for &(x, _) in &states {
        let (b, e) = state_window(n, x);
        for (i, row) in pair_active[..e].iter_mut().enumerate().skip(b) {
            for cell in &mut row[(i + 1)..e] {
                *cell = true;
            }
        }
    }

    let mut g = vec![vec![vec![FLit::False; n]; n]; d_rem];
    let mut g_allowed = vec![vec![vec![false; n]; n]; d_rem];
    for (k, ga) in g_allowed.iter_mut().enumerate() {
        for i in 0..n {
            for j in (i + 1)..n {
                if !pair_active[i][j] {
                    continue;
                }
                if k == 0 && ((rec.lo_pats[i][j] | rec.hi_pats[i][j]) & 4) == 0 {
                    continue;
                }
                if k == d_rem - 1 {
                    let touches_mid = if (n & 1) == 1 {
                        i == mid || j == mid
                    } else if i == mid - 1 && j == mid {
                        false
                    } else {
                        i == mid - 1 || i == mid || j == mid - 1 || j == mid
                    };
                    if !touches_mid {
                        continue;
                    }
                }
                ga[i][j] = true;
            }
        }
    }

    // Constant-fold exact Cube-and-Conquer forced/unmatched constraints BEFORE creating any SAT vars!
    let mut forced_cnt = 0usize;
    let mut busy_wire = vec![vec![false; n]; d_rem];
    for &(k, w) in &cube.unmatched {
        busy_wire[k][w] = true;
        for v in 0..n {
            if v != w {
                let (a, b) = if w < v { (w, v) } else { (v, w) };
                g_allowed[k][a][b] = false;
            }
        }
    }
    for &(k, u, v) in &cube.forced {
        if !g_allowed[k][u][v] || busy_wire[k][u] || busy_wire[k][v] {
            // Forced edge is impossible/conflicting => cube is trivially UNSAT!
            sat.add_clause(&[]);
            let res = sat.solve();
            sat.close_drat_proof();
            return if res == 20 { Some(None) } else { None };
        }
        g[k][u][v] = FLit::True;
        forced_cnt += 1;
        busy_wire[k][u] = true;
        busy_wire[k][v] = true;
        for w in 0..n {
            if w != u {
                let (a, b) = if u < w { (u, w) } else { (w, u) };
                g_allowed[k][a][b] = false;
            }
            if w != v {
                let (a, b) = if v < w { (v, w) } else { (w, v) };
                g_allowed[k][a][b] = false;
            }
        }
    }

    // Exact static backward-cone reachability pass: eliminate statically dead edges before allocating SAT vars!
    let mut static_live = vec![vec![false; n]; d_rem + 1];
    if (n & 1) == 1 {
        static_live[d_rem][mid] = true;
    } else {
        static_live[d_rem][mid - 1] = true;
        static_live[d_rem][mid] = true;
    }
    for k in (0..d_rem).rev() {
        for w in 0..n {
            static_live[k][w] = static_live[k + 1][w];
        }
        for a in 0..n {
            for b in (a + 1)..n {
                if !static_live[k + 1][a] && !static_live[k + 1][b] {
                    if g[k][a][b] == FLit::True {
                        // A forced edge is completely dead in the backward cone => still valid to keep,
                        // or mark its endpoints statically live so evaluation stays exact.
                        static_live[k][a] = true;
                        static_live[k][b] = true;
                    } else {
                        g_allowed[k][a][b] = false;
                    }
                } else if g[k][a][b] == FLit::True || g_allowed[k][a][b] {
                    static_live[k][a] = true;
                    static_live[k][b] = true;
                }
            }
        }
    }

    // Allocate SAT variables only for surviving undecided allowed edges
    let mut g_vars = Vec::new();
    for k in 0..d_rem {
        for i in 0..n {
            for j in (i + 1)..n {
                if g[k][i][j] == FLit::False && g_allowed[k][i][j] {
                    let v = sat.new_var();
                    g[k][i][j] = FLit::Lit(v);
                    g_vars.push(v);
                }
            }
        }
    }

    for gk in &g {
        for i in 0..n {
            let inc: Vec<FLit> = (0..n)
                .filter(|&j| j != i)
                .map(|j| if i < j { gk[i][j] } else { gk[j][i] })
                .filter(|&lit| lit != FLit::False)
                .collect();
            for a in 0..inc.len() {
                for b in (a + 1)..inc.len() {
                    sat.add_fclause(&[inc[a].neg(), inc[b].neg()]);
                }
            }
        }
    }

    // 100%-sound Dynamic Multi-Layer Median Backward-Cone Lemma across ALL tail layers (d_rem - 1 down to 0)
    if d_rem >= 2 {
        let mut live_after = vec![FLit::False; n];
        if (n & 1) == 1 {
            live_after[mid] = FLit::True;
        } else {
            live_after[mid - 1] = FLit::True;
            live_after[mid] = FLit::True;
        }
        for k in (1..d_rem).rev() {
            let mut live_before = live_after.clone();
            for w in 0..n {
                if live_before[w] == FLit::True {
                    continue;
                }
                let mut acc = live_after[w];
                for u in 0..n {
                    if u == w {
                        continue;
                    }
                    let lit = if w < u { g[k][w][u] } else { g[k][u][w] };
                    if lit != FLit::False {
                        acc = or_flit(&mut sat, acc, lit);
                    }
                }
                live_before[w] = acc;
            }
            for a in 0..n {
                for b in (a + 1)..n {
                    let lit = g[k - 1][a][b];
                    if lit != FLit::False {
                        sat.add_fclause(&[lit.neg(), live_before[a], live_before[b]]);
                    }
                }
            }
            live_after = live_before;
        }
    }

    let mut one_down = vec![vec![vec![FLit::False; n]; n]; d_rem];
    let mut one_up = vec![vec![vec![FLit::False; n]; n]; d_rem];
    for k in 0..d_rem {
        for i in 0..n {
            for j in (i + 1)..n {
                one_down[k][i][j] = or_flit(&mut sat, one_down[k][i][j - 1], g[k][i][j]);
            }
        }
        for j in 0..n {
            for i in (0..j).rev() {
                one_up[k][i][j] = or_flit(&mut sat, one_up[k][i + 1][j], g[k][i][j]);
            }
        }
    }

    if let Some(mc) = max_ce {
        if forced_cnt > mc {
            sat.add_clause(&[]);
            let res = sat.solve();
            sat.close_drat_proof();
            return if res == 20 { Some(None) } else { None };
        }
        let rem_mc = mc - forced_cnt;
        if rem_mc == 0 {
            for &v in &g_vars {
                sat.add_clause(&[-v]);
            }
        } else if rem_mc < g_vars.len() {
            let col = sat.build_sinz_counter(&g_vars, rem_mc + 1);
            if rem_mc < col.len() {
                sat.add_clause(&[-col[rem_mc]]);
            }
        }
    }

    // 100%-equisatisfiable One-Sided Monotone Encoding + Static Dead-Wire Skipping + Constant Output Folding:
    // - For ck == 1 (O_lo, target y_m = 0): 1-propagation ONLY (val <= v), v[d_rem][m] = False.
    // - For ck == 2 (O_hi, target y_m = 1): 0-propagation ONLY (val >= v), v[d_rem][m] = True.
    let add_vector = |sat: &mut Sat, x: u64, ck: u8| {
        let (ch_beg, ch_end) = state_window(n, x);
        if ch_beg >= ch_end {
            return;
        }
        let mut v = vec![vec![FLit::False; n]; d_rem + 1];
        for (k, vk) in v.iter_mut().enumerate() {
            for (i, cell) in vk.iter_mut().enumerate() {
                *cell = if i < ch_beg {
                    FLit::False
                } else if i >= ch_end {
                    FLit::True
                } else if k == 0 {
                    if ((x >> i) & 1) != 0 {
                        FLit::True
                    } else {
                        FLit::False
                    }
                } else if !static_live[k][i] {
                    FLit::False // unused dead wire
                } else if k == d_rem {
                    // Output wire(s) pinned directly to constant 0 (ck==1) or 1 (ck==2)!
                    if ck == 1 {
                        FLit::False
                    } else {
                        FLit::True
                    }
                } else {
                    FLit::Lit(sat.new_var())
                };
            }
        }
        if ck == 1 {
            // 1-propagation ONLY (cuts clauses in half, 100% equisatisfiable!)
            for k in 0..d_rem {
                for i in ch_beg..ch_end {
                    if !static_live[k + 1][i] {
                        continue;
                    }
                    let vi = v[k][i];
                    let vn = v[k + 1][i];
                    sat.add_fclause(&[vi.neg(), one_down[k][i][ch_end - 1], vn]);
                    for j in ch_beg..i {
                        let gji = g[k][j][i];
                        if gji != FLit::False {
                            sat.add_fclause(&[gji.neg(), v[k][j].neg(), vn]);
                            sat.add_fclause(&[gji.neg(), vi.neg(), vn]);
                        }
                    }
                    for j in (i + 1)..ch_end {
                        let gij = g[k][i][j];
                        if gij != FLit::False {
                            sat.add_fclause(&[gij.neg(), vi.neg(), v[k][j].neg(), vn]);
                        }
                    }
                }
            }
        } else {
            // 0-propagation ONLY (cuts clauses in half, 100% equisatisfiable!)
            for k in 0..d_rem {
                for i in ch_beg..ch_end {
                    if !static_live[k + 1][i] {
                        continue;
                    }
                    let vi = v[k][i];
                    let vn = v[k + 1][i];
                    sat.add_fclause(&[vi, one_up[k][ch_beg][i], vn.neg()]);
                    for j in ch_beg..i {
                        let gji = g[k][j][i];
                        if gji != FLit::False {
                            sat.add_fclause(&[gji.neg(), v[k][j], vi, vn.neg()]);
                        }
                    }
                    for j in (i + 1)..ch_end {
                        let gij = g[k][i][j];
                        if gij != FLit::False {
                            sat.add_fclause(&[gij.neg(), vi, vn.neg()]);
                            sat.add_fclause(&[gij.neg(), v[k][j], vn.neg()]);
                        }
                    }
                }
            }
        }
    };

    let cegis = use_cegis && states.len() > 64;
    if !cegis {
        for &(x, ck) in &states {
            add_vector(&mut sat, x, ck);
        }
    } else {
        let mut idxs: Vec<usize> = (0..states.len()).collect();
        idxs.sort_by_key(|&idx| {
            let (b, e) = state_window(n, states[idx].0);
            std::cmp::Reverse(e.saturating_sub(b))
        });
        for &idx in idxs.iter().take(48) {
            add_vector(&mut sat, states[idx].0, states[idx].1);
        }
    }

    loop {
        match sat.solve() {
            20 => {
                sat.close_drat_proof();
                return Some(None);
            }
            10 => {}
            _ => {
                sat.close_drat_proof();
                return None;
            }
        }
        let mut cand = Vec::new();
        for gk in &g {
            for (i, row) in gk.iter().enumerate() {
                for (j, &lit) in row.iter().enumerate().skip(i + 1) {
                    match lit {
                        FLit::True => cand.push(CE::new(i, j)),
                        FLit::Lit(v) if sat.val_true(v) => cand.push(CE::new(i, j)),
                        _ => {}
                    }
                }
            }
        }
        if !cegis {
            sat.close_drat_proof();
            return Some(Some(cand));
        }
        let mut bad = Vec::new();
        for &(x, ck) in &states {
            let y = eval_ces_u64(x, &cand);
            let ok = if ck == 1 {
                if (n & 1) == 1 {
                    ((y >> mid) & 1) == 0
                } else {
                    (((y >> (mid - 1)) | (y >> mid)) & 1) == 0
                }
            } else if (n & 1) == 1 {
                ((y >> mid) & 1) == 1
            } else {
                (((y >> (mid - 1)) & (y >> mid)) & 1) == 1
            };
            if !ok {
                bad.push((x, ck));
                if bad.len() >= 24 {
                    break;
                }
            }
        }
        if bad.is_empty() {
            sat.close_drat_proof();
            return Some(Some(cand));
        }
        for (bx, bck) in bad {
            add_vector(&mut sat, bx, bck);
        }
    }
}

pub struct ProveMedianConfig {
    pub n: usize,
    pub target_depth: usize,
    pub max_ce: Option<usize>,
    pub prefix_layers: usize, // 2 or 3
    pub per_prefix_timeout_sec: f64,
    pub threads: usize,
    pub out_dir: PathBuf,
    pub drat_dir: Option<PathBuf>,
    pub resume_file: Option<PathBuf>,
    pub shard_mod: Option<(usize, usize)>, // (rem, mod) for multi-host exact sharding
    pub tag: String,
    pub use_cegis: bool,
}

pub fn run_prove_median_depth(cfg: ProveMedianConfig) {
    let t0 = Instant::now();
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    if let Some(ref dd) = cfg.drat_dir {
        let _ = std::fs::create_dir_all(dd);
    }
    assert!(
        cfg.prefix_layers == 2 || cfg.prefix_layers == 3,
        "prefix_layers must be 2 or 3"
    );
    assert!(
        cfg.target_depth > cfg.prefix_layers,
        "target_depth must exceed prefix_layers"
    );
    let size_bounded = cfg.max_ce.is_some();

    println!(
        "=== prove-depth Median(N={}, D={}, max_ce={:?}) | prefix_layers={} | threads={} ===",
        cfg.n, cfg.target_depth, cfg.max_ce, cfg.prefix_layers, cfg.threads
    );
    let raw_l2 = generate_layer2_matchings(cfg.n, size_bounded);
    println!(
        "  [1] Generated {} candidate Layer-2 prefixes ({:.2}s)",
        raw_l2.len(),
        t0.elapsed().as_secs_f64()
    );

    let next_i = Arc::new(AtomicUsize::new(0));
    let recs_lock = Arc::new(Mutex::new(Vec::<PrefixRec>::with_capacity(raw_l2.len())));
    std::thread::scope(|s| {
        for _ in 0..cfg.threads {
            let raw_ref = &raw_l2;
            let next_i = Arc::clone(&next_i);
            let recs_lock = Arc::clone(&recs_lock);
            s.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let idx = next_i.fetch_add(1, Ordering::Relaxed);
                    if idx >= raw_ref.len() {
                        break;
                    }
                    let nw = raw_ref[idx].clone();
                    let (o_lo, o_hi) =
                        compute_prefix_outputs_u64(cfg.n, Mode::Median, false, &nw, 200_000)
                            .expect("L2 prefix state overflow");
                    local.push(PrefixRec::new(cfg.n, nw, o_lo, o_hi));
                }
                recs_lock.lock().unwrap().extend(local);
            });
        }
    });
    let all_l2 = Arc::try_unwrap(recs_lock).ok().unwrap().into_inner().unwrap();
    let l2_frontier = prune_frontier_parallel(cfg.n, all_l2, cfg.threads, size_bounded);
    println!(
        "  [2] Exact Layer-2 subsumption: {} -> {} surviving prefixes ({:.2}s)",
        raw_l2.len(),
        l2_frontier.len(),
        t0.elapsed().as_secs_f64()
    );

    let frontier = if cfg.prefix_layers == 2 {
        l2_frontier
    } else {
        // Expand every surviving Layer-2 prefix by ALL non-redundant Layer-3 matchings in parallel!
        let next_p = Arc::new(AtomicUsize::new(0));
        let l3_lock = Arc::new(Mutex::new(Vec::<PrefixRec>::new()));
        let raw_l3_count = Arc::new(AtomicUsize::new(0));
        std::thread::scope(|s| {
            for _ in 0..cfg.threads {
                let l2_ref = &l2_frontier;
                let next_p = Arc::clone(&next_p);
                let l3_lock = Arc::clone(&l3_lock);
                let raw_l3_count = Arc::clone(&raw_l3_count);
                s.spawn(move || loop {
                    let idx = next_p.fetch_add(1, Ordering::Relaxed);
                    if idx >= l2_ref.len() {
                        break;
                    }
                    let ch = expand_one_layer(cfg.n, &l2_ref[idx], size_bounded);
                    raw_l3_count.fetch_add(ch.len(), Ordering::Relaxed);
                    l3_lock.lock().unwrap().extend(ch);
                });
            }
        });
        let all_l3 = Arc::try_unwrap(l3_lock).ok().unwrap().into_inner().unwrap();
        let before_global = all_l3.len();
        let f3 = prune_frontier_parallel(cfg.n, all_l3, cfg.threads, size_bounded);
        println!(
            "  [3] Exact Layer-3 expansion + global subsumption: {} -> {} surviving prefixes ({:.2}s)",
            before_global,
            f3.len(),
            t0.elapsed().as_secs_f64()
        );
        f3
    };

    let min_st = frontier.iter().map(|r| r.total_states()).min().unwrap_or(0);
    let max_st = frontier.iter().map(|r| r.total_states()).max().unwrap_or(0);
    let d_rem = cfg.target_depth - cfg.prefix_layers;
    let total = frontier.len();
    let mut fhash: u64 = 14695981039346656037;
    for r in &frontier {
        for e in &r.nw {
            fhash ^= ((e.i as u64) << 8) | (e.j as u64);
            fhash = fhash.wrapping_mul(1099511628211);
        }
        fhash ^= 0xff;
        fhash = fhash.wrapping_mul(1099511628211);
    }
    println!(
        "  [SAT] Solving {} exact prefixes (frontier_hash={:016x}) with d_rem={} (states {min_st}..{max_st}) [multi-layer cone + adaptive cube-and-conquer]...",
        total, fhash, d_rem
    );

    #[derive(Clone)]
    struct WorkItem {
        prefix_idx: usize,
        cube_id: String,
        cube: CubeSpec,
        split_depth: usize,
    }

    struct QueueState {
        queue: VecDeque<WorkItem>,
        in_flight: usize,
    }

    let mut resumed_done: HashSet<usize> = HashSet::new();
    if let Some(ref rf) = cfg.resume_file {
        if let Ok(text) = std::fs::read_to_string(rf) {
            for line in text.lines() {
                if let Ok(idx) = line.trim().parse::<usize>() {
                    resumed_done.insert(idx);
                }
            }
        }
    }
    let mut init_q = VecDeque::with_capacity(total);
    let mut shard_total = 0usize;
    let prefix_rem: Vec<AtomicUsize> = (0..total)
        .map(|idx| {
            let in_shard = cfg
                .shard_mod
                .map(|(rem, m)| idx % m == rem)
                .unwrap_or(true);
            if !in_shard || resumed_done.contains(&idx) {
                AtomicUsize::new(0)
            } else {
                AtomicUsize::new(1)
            }
        })
        .collect();
    for idx in 0..total {
        let in_shard = cfg
            .shard_mod
            .map(|(rem, m)| idx % m == rem)
            .unwrap_or(true);
        if !in_shard {
            continue;
        }
        shard_total += 1;
        if !resumed_done.contains(&idx) {
            init_q.push_back(WorkItem {
                prefix_idx: idx,
                cube_id: String::new(),
                cube: CubeSpec::default(),
                split_depth: 0,
            });
        }
    }
    if let Some((rem, m)) = cfg.shard_mod {
        println!(
            "  [SHARD] Running shard {rem}/{m}: {shard_total}/{total} prefixes ({} remaining).",
            init_q.len()
        );
    }
    if !resumed_done.is_empty() {
        println!(
            "  [RESUME] Loaded {} already-proven prefixes; {} remaining.",
            resumed_done.len(),
            init_q.len()
        );
    }
    let init_len = init_q.len();

    let shared = Arc::new((
        Mutex::new(QueueState {
            queue: init_q,
            in_flight: 0,
        }),
        Condvar::new(),
    ));
    let done_unsat = Arc::new(AtomicUsize::new(0));
    let done_prefixes = Arc::new(AtomicUsize::new(resumed_done.len()));
    let total_cubes = Arc::new(AtomicUsize::new(init_len));
    let done_timeout = Arc::new(AtomicUsize::new(0));
    let found_sat = Arc::new(AtomicBool::new(false));
    let sat_witness: Arc<Mutex<Option<Vec<CE>>>> = Arc::new(Mutex::new(None));
    let resume_lock = Arc::new(Mutex::new(()));
    let timeout_ms = (cfg.per_prefix_timeout_sec * 1000.0) as u64;
    let mid = cfg.n >> 1;

    // Pick next exhaustive branching (layer_k, wire_w) for back-to-front Cube-and-Conquer
    let choose_branch = |item: &WorkItem, rec: &PrefixRec| -> Option<(usize, usize)> {
        if item.split_depth >= 4 || d_rem < 2 {
            return None;
        }
        let is_decided = |k: usize, w: usize| -> bool {
            item.cube.unmatched.iter().any(|&(lk, lw)| lk == k && lw == w)
                || item
                    .cube
                    .forced
                    .iter()
                    .any(|&(lk, u, v)| lk == k && (u == w || v == w))
        };
        let mut candidates: Vec<(usize, usize)> = Vec::new();
        if (cfg.n & 1) == 1 {
            candidates.push((d_rem - 1, mid));
            candidates.push((d_rem - 2, mid));
            // Also branch on the last-layer partner of `mid` in layer `d_rem - 2`!
            for &(lk, u, v) in &item.cube.forced {
                if lk == d_rem - 1 {
                    let partner = if u == mid { v } else { u };
                    candidates.push((d_rem - 2, partner));
                }
            }
        } else {
            candidates.push((d_rem - 1, mid - 1));
            candidates.push((d_rem - 1, mid));
            candidates.push((d_rem - 2, mid - 1));
            candidates.push((d_rem - 2, mid));
        }
        // Fallback: wire with highest active degree in Layer 0 of tail
        let mut best_w = 0usize;
        let mut best_deg = 0usize;
        for w in 0..cfg.n {
            if is_decided(0, w) {
                continue;
            }
            let mut deg = 0usize;
            for v in 0..cfg.n {
                if v != w {
                    let (a, b) = if w < v { (w, v) } else { (v, w) };
                    if ((rec.lo_pats[a][b] | rec.hi_pats[a][b]) & 4) != 0 {
                        deg += 1;
                    }
                }
            }
            if deg > best_deg {
                best_deg = deg;
                best_w = w;
            }
        }
        candidates.push((0, best_w));

        for (k, w) in candidates {
            if !is_decided(k, w) {
                return Some((k, w));
            }
        }
        None
    };

    std::thread::scope(|s| {
        for tid in 0..cfg.threads {
            let f_ref = &frontier;
            let drat_dir_ref = &cfg.drat_dir;
            let resume_ref = &cfg.resume_file;
            let prefix_rem_ref = &prefix_rem;
            let tag_ref = &cfg.tag;
            let shared = Arc::clone(&shared);
            let done_unsat = Arc::clone(&done_unsat);
            let done_prefixes = Arc::clone(&done_prefixes);
            let total_cubes = Arc::clone(&total_cubes);
            let done_timeout = Arc::clone(&done_timeout);
            let found_sat = Arc::clone(&found_sat);
            let sat_witness = Arc::clone(&sat_witness);
            let resume_lock = Arc::clone(&resume_lock);
            let choose_branch = &choose_branch;
            s.spawn(move || loop {
                let item = {
                    let (lock, cvar) = &*shared;
                    let mut st = lock.lock().unwrap();
                    loop {
                        if found_sat.load(Ordering::Relaxed) {
                            return;
                        }
                        if let Some(it) = st.queue.pop_front() {
                            st.in_flight += 1;
                            break it;
                        }
                        if st.in_flight == 0 {
                            return;
                        }
                        st = cvar.wait(st).unwrap();
                    }
                };

                let idx = item.prefix_idx;
                let rec = &f_ref[idx];
                let tp = Instant::now();
                let drat_path = drat_dir_ref.as_ref().map(|d| {
                    if item.cube_id.is_empty() {
                        d.join(format!("{tag_ref}_p{:05}.drat", idx + 1))
                    } else {
                        d.join(format!("{tag_ref}_p{:05}_{}.drat", idx + 1, item.cube_id))
                    }
                });

                let tail_max_ce = match cfg.max_ce {
                    Some(mc) if rec.nw.len() > mc => {
                        // Prefix already exceeds total CE budget => trivially UNSAT
                        Some(usize::MAX)
                    }
                    Some(mc) => Some(mc - rec.nw.len()),
                    None => None,
                };
                let cube_timeout_ms = match item.split_depth {
                    0 => timeout_ms,
                    1 => timeout_ms.saturating_mul(2),
                    2 => timeout_ms.saturating_mul(15),
                    _ => timeout_ms.saturating_mul(40),
                };
                let res = if tail_max_ce == Some(usize::MAX) {
                    Some(None)
                } else {
                    solve_median_prefix_exact(
                        cfg.n,
                        d_rem,
                        rec,
                        tail_max_ce,
                        &item.cube,
                        cube_timeout_ms,
                        cfg.use_cegis,
                        drat_path.as_deref(),
                    )
                };

                match res {
                    Some(Some(tail)) => {
                        let mut full = rec.nw.clone();
                        full.extend_from_slice(&tail);
                        let ok = verify_cadical_exact(cfg.n, Mode::Median, &full, 30_000);
                        println!(
                            "  [T{:02} P{:04}{}] *** SAT FOUND! *** N={} L={} D={} verified={:?} ({:.2}s)",
                            tid,
                            idx + 1,
                            if item.cube_id.is_empty() { String::new() } else { format!(":{}", item.cube_id) },
                            cfg.n,
                            full.len(),
                            compute_depth(&full),
                            ok,
                            tp.elapsed().as_secs_f64()
                        );
                        if ok == Some(true) {
                            *sat_witness.lock().unwrap() = Some(full);
                            found_sat.store(true, Ordering::Relaxed);
                        }
                        let (lock, cvar) = &*shared;
                        let mut st = lock.lock().unwrap();
                        st.in_flight -= 1;
                        cvar.notify_all();
                    }
                    Some(None) => {
                        let u = done_unsat.fetch_add(1, Ordering::Relaxed) + 1;
                        let tot = total_cubes.load(Ordering::Relaxed);
                        let rem = prefix_rem_ref[idx].fetch_sub(1, Ordering::AcqRel) - 1;
                        if rem == 0 {
                            let dp = done_prefixes.fetch_add(1, Ordering::Relaxed) + 1;
                            if let Some(ref rf) = resume_ref {
                                use std::io::Write;
                                let _g = resume_lock.lock().unwrap();
                                if let Ok(mut f) = std::fs::OpenOptions::new()
                                    .create(true)
                                    .append(true)
                                    .open(rf)
                                {
                                    let _ = writeln!(f, "{idx}");
                                }
                            }
                            if dp == total || dp % 10 == 0 || !item.cube_id.is_empty() || tp.elapsed().as_secs_f64() > 3.0 {
                                println!(
                                    "  [T{:02} P{:04}] *** PREFIX CLOSED UNSAT *** ({dp}/{total} prefixes done, {u}/{tot} cubes, {:.1}s elapsed)",
                                    tid,
                                    idx + 1,
                                    t0.elapsed().as_secs_f64()
                                );
                            }
                        } else if u == tot || u % 25 == 0 || tp.elapsed().as_secs_f64() > 5.0 {
                            println!(
                                "  [T{:02} P{:04}{}] UNSAT (|O|={}+{}, {:.2}s) | cubes: {}/{} UNSAT ({:.1}s elapsed)",
                                tid,
                                idx + 1,
                                if item.cube_id.is_empty() { String::new() } else { format!(":{}", item.cube_id) },
                                rec.o_lo.len(),
                                rec.o_hi.len(),
                                tp.elapsed().as_secs_f64(),
                                u,
                                tot,
                                t0.elapsed().as_secs_f64()
                            );
                        }
                        let (lock, cvar) = &*shared;
                        let mut st = lock.lock().unwrap();
                        st.in_flight -= 1;
                        if st.queue.is_empty() && st.in_flight == 0 {
                            cvar.notify_all();
                        }
                    }
                    None => {
                        if let Some(ref dp) = drat_path {
                            let _ = std::fs::remove_file(dp);
                            let mut cp = dp.clone();
                            cp.set_extension("cnf");
                            let _ = std::fs::remove_file(cp);
                        }
                        if let Some((bk, bw)) = choose_branch(&item, rec) {
                            let mut children = Vec::new();
                            // Child 0: wire bw unmatched in layer bk
                            let mut c0 = item.cube.clone();
                            c0.unmatched.push((bk, bw));
                            children.push(WorkItem {
                                prefix_idx: idx,
                                cube_id: if item.cube_id.is_empty() {
                                    format!("L{bk}w{bw}_none")
                                } else {
                                    format!("{}_L{bk}w{bw}_none", item.cube_id)
                                },
                                cube: c0,
                                split_depth: item.split_depth + 1,
                            });
                            // Children v: wire bw matched with v in layer bk
                            for v in 0..cfg.n {
                                if v == bw {
                                    continue;
                                }
                                // Skip if v already forced or unmatched in layer bk
                                let v_busy = item.cube.unmatched.iter().any(|&(lk, lw)| lk == bk && lw == v)
                                    || item.cube.forced.iter().any(|&(lk, a, b)| lk == bk && (a == v || b == v));
                                if v_busy {
                                    continue;
                                }
                                let (a, b) = if bw < v { (bw, v) } else { (v, bw) };
                                if bk == 0 && ((rec.lo_pats[a][b] | rec.hi_pats[a][b]) & 4) == 0 {
                                    continue;
                                }
                                if bk == d_rem - 1 && (cfg.n & 1) == 0 && a == mid - 1 && b == mid {
                                    continue;
                                }
                                let mut cv = item.cube.clone();
                                cv.forced.push((bk, a, b));
                                children.push(WorkItem {
                                    prefix_idx: idx,
                                    cube_id: if item.cube_id.is_empty() {
                                        format!("L{bk}e{a}_{b}")
                                    } else {
                                        format!("{}_L{bk}e{a}_{b}", item.cube_id)
                                    },
                                    cube: cv,
                                    split_depth: item.split_depth + 1,
                                });
                            }
                            let n_ch = children.len();
                            prefix_rem_ref[idx].fetch_add(n_ch - 1, Ordering::AcqRel);
                            total_cubes.fetch_add(n_ch - 1, Ordering::Relaxed);
                            println!(
                                "  [T{:02} P{:04}{}] SPLIT after {:.1}s on (tail L{}, w={}) -> {} exact cubes (depth={})",
                                tid,
                                idx + 1,
                                if item.cube_id.is_empty() { String::new() } else { format!(":{}", item.cube_id) },
                                tp.elapsed().as_secs_f64(),
                                bk,
                                bw,
                                n_ch,
                                item.split_depth + 1
                            );
                            let (lock, cvar) = &*shared;
                            let mut st = lock.lock().unwrap();
                            // Push children to FRONT so we finish one prefix cleanly
                            for ch in children.into_iter().rev() {
                                st.queue.push_front(ch);
                            }
                            st.in_flight -= 1;
                            cvar.notify_all();
                        } else {
                            let to = done_timeout.fetch_add(1, Ordering::Relaxed) + 1;
                            println!(
                                "  [T{:02} P{:04}{}] TIMEOUT ({:.1}s, max split depth reached, timeouts={})",
                                tid,
                                idx + 1,
                                if item.cube_id.is_empty() { String::new() } else { format!(":{}", item.cube_id) },
                                tp.elapsed().as_secs_f64(),
                                to
                            );
                            let (lock, cvar) = &*shared;
                            let mut st = lock.lock().unwrap();
                            st.in_flight -= 1;
                            if st.queue.is_empty() && st.in_flight == 0 {
                                cvar.notify_all();
                            }
                        }
                    }
                }
            });
        }
    });

    let elapsed = t0.elapsed().as_secs_f64();
    let found = sat_witness.lock().unwrap().take();
    if let Some(full) = found {
        let l = full.len();
        let d = compute_depth(&full);
        let fname = format!("{}_SAT_N{}_L{}_D{}.json", cfg.tag, cfg.n, l, d);
        let path = cfg.out_dir.join(&fname);
        save_json(&path, cfg.n, &full);
        println!(
            "=== RESULT ({:.2}s): SAT! NEW VERIFIED Median(N={}, L={}, D={}) -> {} ===",
            elapsed,
            cfg.n,
            l,
            d,
            path.display()
        );
    } else {
        let u = done_unsat.load(Ordering::Relaxed);
        let tot = total_cubes.load(Ordering::Relaxed);
        let to = done_timeout.load(Ordering::Relaxed);
        if u == tot && to == 0 {
            if let Some(mc) = cfg.max_ce {
                println!(
                    "=== RESULT ({:.2}s): *** PROVEN OPTIMAL LOWER BOUND *** NO Median(N={}, L<={}, D<={}) EXISTS (ALL {}/{} prefixes/cubes PROVEN UNSAT!) ===",
                    elapsed,
                    cfg.n,
                    mc,
                    cfg.target_depth,
                    done_prefixes.load(Ordering::Relaxed),
                    total
                );
            } else {
                println!(
                    "=== RESULT ({:.2}s): *** PROVEN OPTIMAL LOWER BOUND *** DM({}) >= {} (ALL {}/{} exact prefixes/cubes PROVEN UNSAT!) ===",
                    elapsed,
                    cfg.n,
                    cfg.target_depth + 1,
                    u,
                    tot
                );
            }
        } else {
            println!(
                "=== RESULT ({:.2}s): INCOMPLETE ({}/{} cubes UNSAT, {} timeouts) ===",
                elapsed, u, tot, to
            );
        }
    }
}

/// Exact SAT test of the Double-Deletion Conjecture:
/// Does ANY standard `Median(n)` network of exact size `len` exist with `max_{u!=v} del(u, v) <= max_del`?
pub fn run_test_double_del(n: usize, len: usize, max_del: usize, timeout_sec: f64) {
    let t0 = Instant::now();
    let mid = n >> 1;
    let mut sat = Sat::new((timeout_sec * 1000.0) as u64);

    // Step t chooses exactly one comparator (a, b) with 0 <= a < b < n
    let mut pairs = Vec::new();
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let m = pairs.len();
    let mut c = vec![vec![0i32; m]; len];
    for t in 0..len {
        for p in 0..m {
            c[t][p] = sat.new_var();
        }
        // At least one
        sat.add_clause(&c[t]);
        // At most one
        for p1 in 0..m {
            for p2 in (p1 + 1)..m {
                sat.add_clause(&[-c[t][p1], -c[t][p2]]);
            }
        }
    }

    // Track -inf path z[u][t][w] and +inf path o[u][t][w]
    let mut hit0 = vec![vec![0i32; len]; n];
    let mut hit1 = vec![vec![0i32; len]; n];
    for u in 0..n {
        let mut z = vec![vec![FLit::False; n]; len + 1];
        let mut o = vec![vec![FLit::False; n]; len + 1];
        z[0][u] = FLit::True;
        o[0][u] = FLit::True;
        for t in 0..len {
            let h0 = sat.new_var();
            let h1 = sat.new_var();
            hit0[u][t] = h0;
            hit1[u][t] = h1;
            for w in 0..n {
                z[t + 1][w] = FLit::Lit(sat.new_var());
                o[t + 1][w] = FLit::Lit(sat.new_var());
            }
            // Exact one-hot on z[t+1] and o[t+1]
            let z_lits: Vec<i32> = (0..n).map(|w| match z[t + 1][w] { FLit::Lit(v) => v, _ => unreachable!() }).collect();
            let o_lits: Vec<i32> = (0..n).map(|w| match o[t + 1][w] { FLit::Lit(v) => v, _ => unreachable!() }).collect();
            for w1 in 0..n {
                for w2 in (w1 + 1)..n {
                    sat.add_clause(&[-z_lits[w1], -z_lits[w2]]);
                    sat.add_clause(&[-o_lits[w1], -o_lits[w2]]);
                }
            }
            for (p, &(a, b)) in pairs.iter().enumerate() {
                let cp = FLit::Lit(c[t][p]);
                // -inf transitions
                if z[t][a] != FLit::False {
                    sat.add_fclause(&[cp.neg(), z[t][a].neg(), z[t + 1][a]]);
                    sat.add_fclause(&[cp.neg(), z[t][a].neg(), FLit::Lit(h0)]);
                }
                if z[t][b] != FLit::False {
                    sat.add_fclause(&[cp.neg(), z[t][b].neg(), z[t + 1][a]]);
                    sat.add_fclause(&[cp.neg(), z[t][b].neg(), FLit::Lit(h0)]);
                }
                for w in 0..n {
                    if w != a && w != b && z[t][w] != FLit::False {
                        sat.add_fclause(&[cp.neg(), z[t][w].neg(), z[t + 1][w]]);
                    }
                }
                // +inf transitions
                if o[t][a] != FLit::False {
                    sat.add_fclause(&[cp.neg(), o[t][a].neg(), o[t + 1][b]]);
                    sat.add_fclause(&[cp.neg(), o[t][a].neg(), FLit::Lit(h1)]);
                }
                if o[t][b] != FLit::False {
                    sat.add_fclause(&[cp.neg(), o[t][b].neg(), o[t + 1][b]]);
                    sat.add_fclause(&[cp.neg(), o[t][b].neg(), FLit::Lit(h1)]);
                }
                for w in 0..n {
                    if w != a && w != b && o[t][w] != FLit::False {
                        sat.add_fclause(&[cp.neg(), o[t][w].neg(), o[t + 1][w]]);
                    }
                }
            }
        }
    }

    // Enforce del(u, v) <= max_del for EVERY ordered pair u != v
    for u in 0..n {
        for v in 0..n {
            if u == v {
                continue;
            }
            let mut del_vars = Vec::with_capacity(len);
            for t in 0..len {
                let d = sat.new_var();
                sat.add_clause(&[-hit0[u][t], d]);
                sat.add_clause(&[-hit1[v][t], d]);
                del_vars.push(d);
            }
            if max_del < len {
                let col = sat.build_sinz_counter(&del_vars, max_del + 1);
                if max_del < col.len() {
                    sat.add_clause(&[-col[max_del]]);
                }
            }
        }
    }

    // Encode exact Median(n) correctness on ALL W_lo and W_hi inputs
    let (w_lo, w_hi) = if (n & 1) == 1 {
        (mid, mid + 1)
    } else {
        (mid - 1, mid + 1)
    };
    let mut vecs: Vec<(u64, u8)> = Vec::new();
    for x in 0u64..(1u64 << n) {
        let pc = x.count_ones() as usize;
        if pc == w_lo {
            vecs.push((x, 1));
        } else if pc == w_hi {
            vecs.push((x, 2));
        }
    }
    for &(x, ck) in &vecs {
        let mut v = vec![vec![FLit::False; n]; len + 1];
        for i in 0..n {
            v[0][i] = if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False };
        }
        for t in 1..=len {
            for i in 0..n {
                v[t][i] = FLit::Lit(sat.new_var());
            }
        }
        for t in 0..len {
            for (p, &(a, b)) in pairs.iter().enumerate() {
                let cp = FLit::Lit(c[t][p]);
                if ck == 1 {
                    // 1-propagation only
                    sat.add_fclause(&[cp.neg(), v[t][a].neg(), v[t][b].neg(), v[t + 1][a]]);
                    sat.add_fclause(&[cp.neg(), v[t][a].neg(), v[t + 1][b]]);
                    sat.add_fclause(&[cp.neg(), v[t][b].neg(), v[t + 1][b]]);
                    for w in 0..n {
                        if w != a && w != b {
                            sat.add_fclause(&[cp.neg(), v[t][w].neg(), v[t + 1][w]]);
                        }
                    }
                } else {
                    // 0-propagation only
                    sat.add_fclause(&[cp.neg(), v[t][a], v[t + 1][a].neg()]);
                    sat.add_fclause(&[cp.neg(), v[t][b], v[t + 1][a].neg()]);
                    sat.add_fclause(&[cp.neg(), v[t][a], v[t][b], v[t + 1][b].neg()]);
                    for w in 0..n {
                        if w != a && w != b {
                            sat.add_fclause(&[cp.neg(), v[t][w], v[t + 1][w].neg()]);
                        }
                    }
                }
            }
        }
        if ck == 1 {
            if (n & 1) == 1 {
                sat.add_fclause(&[v[len][mid].neg()]);
            } else {
                sat.add_fclause(&[v[len][mid - 1].neg()]);
                sat.add_fclause(&[v[len][mid].neg()]);
            }
        } else if (n & 1) == 1 {
            sat.add_fclause(&[v[len][mid]]);
        } else {
            sat.add_fclause(&[v[len][mid - 1]]);
            sat.add_fclause(&[v[len][mid]]);
        }
    }

    let res = sat.solve();
    let elapsed = t0.elapsed().as_secs_f64();
    match res {
        20 => println!(
            "=== test-del Median(N={n}, L={len}, max_del<={max_del}): UNSAT ({elapsed:.2}s) ==="
        ),
        10 => {
            let mut nw = Vec::with_capacity(len);
            for t in 0..len {
                for (p, &(a, b)) in pairs.iter().enumerate() {
                    if sat.val_true(c[t][p]) {
                        nw.push(CE::new(a, b));
                        break;
                    }
                }
            }
            let ok = verify_cadical_exact(n, Mode::Median, &nw, 10_000);
            println!(
                "=== test-del Median(N={n}, L={len}, max_del<={max_del}): SAT! verified={ok:?} ({elapsed:.2}s) ==="
            );
            println!("  NW: {:?}", nw.iter().map(|e| (e.i, e.j)).collect::<Vec<_>>());
        }
        _ => println!(
            "=== test-del Median(N={n}, L={len}, max_del<={max_del}): TIMEOUT ({elapsed:.2}s) ==="
        ),
    }
}
