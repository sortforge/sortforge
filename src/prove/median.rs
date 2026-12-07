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

use crate::network::{
    compute_depth, full_wire_mask_u64, pack_states_64, save_json, sorted_target_u64, Mode, CE,
};
use crate::sat::{verify_cadical_exact, FLit, Sat};
use crate::search::super_sat::{permute_suffix_standard, state_window};
use crate::verify::cluster::{apply_ce_sorted_bufs, compute_prefix_outputs_u64};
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
    /// Flat L1-hot bitsets for O(1) 1-cycle membership lookup (`n <= 18`); empty for `n > 18`
    /// where sorted `o_lo`/`o_hi` binary search is used.
    lo_bits: Vec<u64>,
    hi_bits: Vec<u64>,
    lo_col: [u32; 64],
    hi_col: [u32; 64],
    // Precomputed pairwise 2-bit pattern masks: bit ((bu<<1)|bv) set iff (bu, bv) occurs on (u, v)
    lo_pats: [[u8; 20]; 20],
    hi_pats: [[u8; 20]; 20],
    // Same for bit-complemented vectors (for 0<->1 dual subsumption): bit flip swaps 00<->11, 01<->10
    lo_comp_pats: [[u8; 20]; 20],
    hi_comp_pats: [[u8; 20]; 20],
    // Precomputed forward-checking superset bitmasks:
    // `lo_superset[j][p]` has bit `j2` set iff `j2 != j` and `(p & !lo_pats[j2][j]) == 0`.
    lo_superset: [[u32; 16]; 20],
    hi_superset: [[u32; 16]; 20],
    // Canonical multiset signature of (lo_col[i], hi_col[i]) for instant fast-path reject
    max_lo_col: u32,
}

#[inline(always)]
fn flip_pat4(m: u8) -> u8 {
    // 00 (bit 0) <-> 11 (bit 3), 01 (bit 1) <-> 10 (bit 2)
    ((m & 1) << 3) | ((m & 2) << 1) | ((m & 4) >> 1) | ((m & 8) >> 3)
}

#[inline]
fn compute_col_and_pats(n: usize, states: &[u64], col: &mut [u32; 64], pats: &mut [[u8; 20]; 20]) {
    let mut wires = [0u64; 64];
    for ch in states.chunks(64) {
        let valid = if ch.len() == 64 {
            !0u64
        } else {
            (1u64 << ch.len()) - 1
        };
        pack_states_64(n, ch, &mut wires);
        for u in 0..n {
            col[u] += wires[u].count_ones();
        }
        for u in 0..n {
            let a = wires[u];
            let na = (!a) & valid;
            let row = &mut pats[u];
            for (v, cell) in row.iter_mut().enumerate().take(n).skip(u + 1) {
                let mut p = *cell;
                if p == 0xF {
                    continue;
                }
                let b = wires[v];
                let nb = (!b) & valid;
                if (na & nb) != 0 {
                    p |= 1;
                }
                if (na & b) != 0 {
                    p |= 2;
                }
                if (a & nb) != 0 {
                    p |= 4;
                }
                if (a & b) != 0 {
                    p |= 8;
                }
                *cell = p;
            }
        }
    }
}

impl PrefixRec {
    fn new(n: usize, nw: Vec<CE>, o_lo: Vec<u64>, o_hi: Vec<u64>) -> Self {
        assert!(n <= 20, "prove-depth currently supports N <= 20");
        let mut lo_col = [0u32; 64];
        let mut hi_col = [0u32; 64];
        let mut lo_pats = [[0u8; 20]; 20];
        let mut hi_pats = [[0u8; 20]; 20];

        let (lo_bits, hi_bits) = if n <= 18 {
            let words = (1usize << n).div_ceil(64);
            let mut lb = vec![0u64; words];
            let mut hb = vec![0u64; words];
            for &x in &o_lo {
                lb[(x >> 6) as usize] |= 1u64 << (x & 63);
            }
            for &x in &o_hi {
                hb[(x >> 6) as usize] |= 1u64 << (x & 63);
            }
            (lb, hb)
        } else {
            (Vec::new(), Vec::new())
        };

        compute_col_and_pats(n, &o_lo, &mut lo_col, &mut lo_pats);
        compute_col_and_pats(n, &o_hi, &mut hi_col, &mut hi_pats);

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

        // Precompute O(1) forward-checking superset masks:
        // `lo_superset[j][p]` has bit `j2` set iff `j2 != j` and `(p & !lo_pats[j2][j]) == 0`.
        // Fast path: initialize to `all_except_j` and skip pairs where `pat == 0xF` (~85% of pairs!).
        let all_n = (1u32 << n) - 1;
        let mut lo_superset = [[0u32; 16]; 20];
        let mut hi_superset = [[0u32; 16]; 20];
        for j in 0..n {
            let init_m = all_n & !(1u32 << j);
            lo_superset[j] = [init_m; 16];
            hi_superset[j] = [init_m; 16];
            for j2 in 0..n {
                if j2 == j {
                    continue;
                }
                let bit = 1u32 << j2;
                let lp = lo_pats[j2][j];
                if lp != 0xF {
                    for p in 1u8..16 {
                        if (p & !lp) != 0 {
                            lo_superset[j][p as usize] &= !bit;
                        }
                    }
                }
                let hp = hi_pats[j2][j];
                if hp != 0xF {
                    for p in 1u8..16 {
                        if (p & !hp) != 0 {
                            hi_superset[j][p as usize] &= !bit;
                        }
                    }
                }
            }
        }

        let max_lo_col = lo_col[..n].iter().copied().max().unwrap_or(0);

        Self {
            nw,
            o_lo,
            o_hi,
            lo_bits,
            hi_bits,
            lo_col,
            hi_col,
            lo_pats,
            hi_pats,
            lo_comp_pats,
            hi_comp_pats,
            lo_superset,
            hi_superset,
            max_lo_col,
        }
    }

    #[inline(always)]
    fn contains_lo(&self, x: u64) -> bool {
        if !self.lo_bits.is_empty() {
            unsafe { ((*self.lo_bits.get_unchecked((x >> 6) as usize) >> (x & 63)) & 1) != 0 }
        } else {
            self.o_lo.binary_search(&x).is_ok()
        }
    }

    #[inline(always)]
    fn contains_hi(&self, x: u64) -> bool {
        if !self.hi_bits.is_empty() {
            unsafe { ((*self.hi_bits.get_unchecked((x >> 6) as usize) >> (x & 63)) & 1) != 0 }
        } else {
            self.o_hi.binary_search(&x).is_ok()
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
    let mut m = x & full_wire_mask_u64(n);
    while m != 0 {
        let i = m.trailing_zeros() as usize;
        y |= 1u64 << perm[i];
        m &= m - 1;
    }
    y
}

#[inline(always)]
fn build_nibble_lut(n: usize, perm: &[usize; 20]) -> [[u32; 16]; 5] {
    let mut lut = [[0u32; 16]; 5];
    let groups = n.div_ceil(4);
    for (g, row) in lut.iter_mut().enumerate().take(groups) {
        let base = g * 4;
        let b0 = if base < n { 1u32 << perm[base] } else { 0 };
        let b1 = if base + 1 < n {
            1u32 << perm[base + 1]
        } else {
            0
        };
        let b2 = if base + 2 < n {
            1u32 << perm[base + 2]
        } else {
            0
        };
        let b3 = if base + 3 < n {
            1u32 << perm[base + 3]
        } else {
            0
        };
        row[0] = 0;
        row[1] = b0;
        row[2] = b1;
        row[3] = b0 | b1;
        row[4] = b2;
        row[5] = b0 | b2;
        row[6] = b1 | b2;
        row[7] = b0 | b1 | b2;
        row[8] = b3;
        row[9] = b0 | b3;
        row[10] = b1 | b3;
        row[11] = b0 | b1 | b3;
        row[12] = b2 | b3;
        row[13] = b0 | b2 | b3;
        row[14] = b1 | b2 | b3;
        row[15] = b0 | b1 | b2 | b3;
    }
    lut
}

#[inline(always)]
fn apply_lut(x: u64, lut: &[[u32; 16]; 5]) -> u64 {
    (lut[0][(x & 0xF) as usize]
        | lut[1][((x >> 4) & 0xF) as usize]
        | lut[2][((x >> 8) & 0xF) as usize]
        | lut[3][((x >> 12) & 0xF) as usize]
        | lut[4][((x >> 16) & 0xF) as usize]) as u64
}

#[inline(always)]
fn comp_u64(n: usize, x: u64) -> u64 {
    (!x) & full_wire_mask_u64(n)
}

/// Exact backtracking check with O(1) bitmask forward-checking + MRV + nibble-LUT bitset leaf:
/// does there exist `pi in S_N` such that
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

    let mut cand = [0u32; 20];
    let mut union_all = 0u32;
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
        let mut m = 0u32;
        for j in 0..n {
            let b_lo_1 = b.lo_col[j];
            let b_lo_0 = b.o_lo.len() as u32 - b_lo_1;
            let b_hi_1 = b.hi_col[j];
            let b_hi_0 = b.o_hi.len() as u32 - b_hi_1;
            if a_lo_1 <= b_lo_1 && a_lo_0 <= b_lo_0 && a_hi_1 <= b_hi_1 && a_hi_0 <= b_hi_0 {
                m |= 1u32 << j;
            }
        }
        if m == 0 {
            return None;
        }
        cand[i] = m;
        union_all |= m;
    }
    // Hall necessary condition: union of all candidate domains must cover all `n` target wires!
    if union_all.count_ones() < n as u32 {
        return None;
    }

    let (a_lo_pats, a_hi_pats) = if !dual {
        (&a.lo_pats, &a.hi_pats)
    } else {
        (&a.hi_comp_pats, &a.lo_comp_pats)
    };

    let mut perm = [usize::MAX; 20];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        rem_mask: u32,
        n: usize,
        cand: &[u32; 20],
        perm: &mut [usize; 20],
        a_lo_pats: &[[u8; 20]; 20],
        a_hi_pats: &[[u8; 20]; 20],
        a: &PrefixRec,
        b: &PrefixRec,
        dual: bool,
    ) -> bool {
        if rem_mask == 0 {
            let lut = build_nibble_lut(n, perm);
            if !dual {
                for &x in &a.o_lo {
                    if !b.contains_lo(apply_lut(x, &lut)) {
                        return false;
                    }
                }
                for &x in &a.o_hi {
                    if !b.contains_hi(apply_lut(x, &lut)) {
                        return false;
                    }
                }
            } else {
                for &x in &a.o_hi {
                    if !b.contains_lo(apply_lut(comp_u64(n, x), &lut)) {
                        return false;
                    }
                }
                for &x in &a.o_lo {
                    if !b.contains_hi(apply_lut(comp_u64(n, x), &lut)) {
                        return false;
                    }
                }
            }
            return true;
        }

        // Dynamic MRV: pick unassigned wire `u` with minimum domain size `cand[u].count_ones()`.
        let mut best_u = 0usize;
        let mut best_cnt = u32::MAX;
        let mut rm = rem_mask;
        while rm != 0 {
            let v = rm.trailing_zeros() as usize;
            rm &= rm - 1;
            let c = cand[v].count_ones();
            if c < best_cnt {
                best_cnt = c;
                best_u = v;
                if c <= 1 {
                    break;
                }
            }
        }

        let next_rem = rem_mask & !(1u32 << best_u);
        let mut m = cand[best_u];
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            m &= m - 1;

            // Forward-check every remaining unassigned wire `v` in O(1) using precomputed superset masks!
            let mut next_cand = *cand;
            let mut ok = true;
            let mut r2 = next_rem;
            let b_lo_sup = &b.lo_superset[j];
            let b_hi_sup = &b.hi_superset[j];
            while r2 != 0 {
                let v = r2.trailing_zeros() as usize;
                r2 &= r2 - 1;
                let nc = next_cand[v]
                    & b_lo_sup[a_lo_pats[v][best_u] as usize]
                    & b_hi_sup[a_hi_pats[v][best_u] as usize];
                if nc == 0 {
                    ok = false;
                    break;
                }
                next_cand[v] = nc;
            }
            if !ok {
                continue;
            }

            perm[best_u] = j;
            if dfs(
                next_rem, n, &next_cand, perm, a_lo_pats, a_hi_pats, a, b, dual,
            ) {
                return true;
            }
        }
        false
    }

    let all_mask = (1u32 << n) - 1;
    if dfs(
        all_mask, n, &cand, &mut perm, a_lo_pats, a_hi_pats, a, b, dual,
    ) {
        Some(perm[..n].to_vec())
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
    struct L2Gen<'a> {
        n: usize,
        r: usize,
        w_limit: usize,
        l1: &'a [CE],
        cur: Vec<CE>,
        results: Vec<Vec<CE>>,
    }

    impl L2Gen<'_> {
        fn rec(&mut self, u: usize, used_wires: u64, touched_pairs: u64) {
            let mut w = u;
            while w < self.w_limit && ((used_wires >> w) & 1) != 0 {
                w += 1;
            }
            if w >= self.w_limit {
                let mut full = self.l1.to_vec();
                full.extend_from_slice(&self.cur);
                self.results.push(full);
                return;
            }

            let pw = w / 2;
            let w_is_pair = pw < self.r;

            self.rec(w + 1, used_wires, touched_pairs);

            let mut used_fresh_pair_lo = false;
            let mut used_fresh_pair_hi = false;
            let mut used_fresh_single = false;
            for v in (w + 1)..self.n {
                if ((used_wires >> v) & 1) != 0 {
                    continue;
                }
                let pv = v / 2;
                if w_is_pair && pv == pw {
                    continue;
                }
                let v_is_pair = pv < self.r;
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
                self.cur.push(CE::new(w, v));
                self.rec(w + 1, used_wires | (1u64 << w) | (1u64 << v), next_tp);
                self.cur.pop();
            }
        }
    }

    let l1: Vec<CE> = (0..r).map(|i| CE::new(2 * i, 2 * i + 1)).collect();
    let w_limit = if r == n / 2 { n } else { 2 * r };
    let mut gen = L2Gen {
        n,
        r,
        w_limit,
        l1: &l1,
        cur: Vec::new(),
        results: Vec::new(),
    };
    gen.rec(0, 0, 0);
    gen.results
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

/// Parallel striped pre-prune + exact global minimal non-subsumed frontier (100% lossless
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
    // Sort by dominating order FIRST, then stripe round-robin across workers so EVERY worker
    // immediately receives the strongest small-state dominators (eliminating ~98% of candidates
    // in parallel before the tiny final merge pass!).
    if size_bounded {
        recs.sort_by_key(|r| (r.nw.len(), r.total_states(), r.nw_key()));
    } else {
        recs.sort_by_key(|r| (r.total_states(), r.nw.len(), r.nw_key()));
    }
    let mut stripes: Vec<Vec<PrefixRec>> = (0..threads)
        .map(|_| Vec::with_capacity(recs.len().div_ceil(threads)))
        .collect();
    for (idx, rec) in recs.into_iter().enumerate() {
        stripes[idx % threads].push(rec);
    }
    let merged = Arc::new(Mutex::new(Vec::<PrefixRec>::new()));
    std::thread::scope(|s| {
        for chunk in stripes {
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
    /// Forbidden comparators `(layer_k, u, v)` (`u < v`) on tail layers `0..d_rem`
    forbidden: Vec<(usize, usize, usize)>,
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
    drat_path: Option<&std::path::Path>,
) -> Option<Option<Vec<CE>>> {
    let o_lo = &rec.o_lo;
    let o_hi = &rec.o_hi;

    // 100%-sound Active-Wire Lightcone Bound (Track D discovery):
    // Any wire `w` that uniquely flips some `x in o_lo` into `x | (1 << w) in o_hi` MUST lie in
    // the backward lightcone of the median output wire(s). A `d_rem`-layer binary comparator suffix
    // reaches at most `2^d_rem` wires per output wire (`2^(d_rem+1)` for even `n`), so exceeding
    // that cap proves UNSAT in microseconds without building CNF. (Skipped when DRAT proof is requested.)
    if drat_path.is_none() && d_rem < 6 {
        let hi_set: std::collections::HashSet<u64> = o_hi.iter().copied().collect();
        let mut essential_mask = 0u64;
        for &x in o_lo {
            let mut zeros = (!x) & crate::network::full_wire_mask_u64(n);
            while zeros != 0 {
                let bit = 1u64 << zeros.trailing_zeros();
                if hi_set.contains(&(x | bit)) {
                    essential_mask |= bit;
                }
                zeros ^= bit;
            }
        }
        let max_cone = if (n & 1) == 1 {
            1u32 << d_rem
        } else {
            2u32 << d_rem
        };
        if essential_mask.count_ones() > max_cone {
            return Some(None);
        }
    }

    let mut sat = Sat::new_unsat_oneshot(timeout_ms, drat_path.is_some());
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
    for &(k, u, v) in &cube.forbidden {
        g_allowed[k][u][v] = false;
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

    // Build `one_down`/`one_up` only for k >= 1 (k = 0 uses exact constant-folded direct clauses!).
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

    // 100%-lossless tail canonicalization (Bundala-Zavodny / Codish et al.) internal to tail layers 0..d_rem:
    // 1) No consecutive duplicate comparator (i, j) in layers k and k+1 (strictly redundant).
    // 2) ASAP left-shift: if (i, j) is in layer k+1, at least one of i or j must be used in layer k.
    // Preserves exact semantics, size, depth <= d_rem, and self-dual standardization without touching prefix A.
    if d_rem >= 2 {
        let mut used = vec![vec![FLit::False; n]; d_rem - 1];
        for k in 0..(d_rem - 1) {
            for i in 0..n {
                used[k][i] = or_flit(&mut sat, one_down[k][i][n - 1], one_up[k][0][i]);
            }
        }
        for k in 0..(d_rem - 1) {
            for i in 0..n {
                for j in (i + 1)..n {
                    let g_next = g[k + 1][i][j];
                    if g_next != FLit::False {
                        let g_cur = g[k][i][j];
                        if g_cur != FLit::False {
                            sat.add_fclause(&[g_cur.neg(), g_next.neg()]);
                        }
                        sat.add_fclause(&[g_next.neg(), used[k][i], used[k][j]]);
                    }
                }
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

    // Exact backward constant folding through forced/unblocked edges:
    // - For O_lo (ck == 1): if wire w must be 0 at layer k+1 and (a,w) is forced (a<w),
    //   both a and w must be 0 at layer k; if w has no allowed (w,j) (j>w), w must be 0 at k.
    // - For O_hi (ck == 2): symmetric for 1-values.
    let mut must_zero = vec![vec![false; n]; d_rem + 1];
    let mut must_one = vec![vec![false; n]; d_rem + 1];
    if (n & 1) == 1 {
        must_zero[d_rem][mid] = true;
        must_one[d_rem][mid] = true;
    } else {
        must_zero[d_rem][mid - 1] = true;
        must_zero[d_rem][mid] = true;
        must_one[d_rem][mid - 1] = true;
        must_one[d_rem][mid] = true;
    }
    for k in (0..d_rem).rev() {
        for w in 0..n {
            if must_zero[k + 1][w] {
                if let Some(a) = (0..w).find(|&a| g[k][a][w] == FLit::True) {
                    must_zero[k][a] = true;
                    must_zero[k][w] = true;
                } else if ((w + 1)..n).all(|j| g[k][w][j] == FLit::False) {
                    must_zero[k][w] = true;
                }
            }
            if must_one[k + 1][w] {
                if let Some(b) = ((w + 1)..n).find(|&b| g[k][w][b] == FLit::True) {
                    must_one[k][w] = true;
                    must_one[k][b] = true;
                } else if (0..w).all(|j| g[k][j][w] == FLit::False) {
                    must_one[k][w] = true;
                }
            }
        }
    }

    // 100%-equisatisfiable One-Sided Monotone Encoding + Static Dead-Wire Skipping + Constant Output Folding:
    // - For ck == 1 (O_lo, target y_m = 0): 1-propagation ONLY (val <= v), v[d_rem][m] = False.
    // - For ck == 2 (O_hi, target y_m = 1): 0-propagation ONLY (val >= v), v[d_rem][m] = True.
    let add_vector = |sat: &mut Sat, x: u64, ck: u8| -> bool {
        let (ch_beg, ch_end) = state_window(n, x);
        if ch_beg >= ch_end {
            return true;
        }
        if ck == 1 {
            for (i, &mz) in must_zero[0].iter().enumerate().take(n) {
                if mz && ((x >> i) & 1) != 0 {
                    return false;
                }
            }
            for row in &must_zero {
                if row[ch_end..n].iter().any(|&mz| mz) {
                    return false;
                }
            }
        } else {
            for (i, &mo) in must_one[0].iter().enumerate().take(n) {
                if mo && ((x >> i) & 1) == 0 {
                    return false;
                }
            }
            for row in &must_one {
                if row[0..ch_beg].iter().any(|&mo| mo) {
                    return false;
                }
            }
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
                } else if ck == 1 && must_zero[k][i] {
                    FLit::False
                } else if ck == 2 && must_one[k][i] {
                    FLit::True
                } else if !static_live[k][i] {
                    FLit::False // unused dead wire
                } else if k == d_rem {
                    // Output wire(s) pinned directly to constant 0 (ck==1) or 1 (ck==2)!
                    if ck == 1 {
                        FLit::False
                    } else {
                        FLit::True
                    }
                } else if k == 1 && ck == 1 && ((x >> i) & 1) != 0 {
                    // If x[i]=1 and no allowed (i, j) with j>i, x[j]=0 exists in L0, v[1][i] is constant True!
                    let can_drop =
                        ((i + 1)..ch_end).any(|j| ((x >> j) & 1) == 0 && g[0][i][j] != FLit::False);
                    if can_drop {
                        FLit::Lit(sat.new_var())
                    } else {
                        FLit::True
                    }
                } else if k == 1 && ck == 2 && ((x >> i) & 1) == 0 {
                    // If x[i]=0 and no allowed (j, i) with j<i, x[j]=1 exists in L0, v[1][i] is constant False!
                    let can_lift =
                        (ch_beg..i).any(|j| ((x >> j) & 1) != 0 && g[0][j][i] != FLit::False);
                    if can_lift {
                        FLit::Lit(sat.new_var())
                    } else {
                        FLit::False
                    }
                } else {
                    FLit::Lit(sat.new_var())
                };
            }
        }
        if ck == 1 {
            // Exact constant-folded Layer 0 (k = 0) direct clauses:
            for i in ch_beg..ch_end {
                if !static_live[1][i] {
                    continue;
                }
                let vn = v[1][i];
                if ((x >> i) & 1) != 0 {
                    // Wire i starts at 1: stays 1 unless an allowed (i, j) with x[j]=0 fires.
                    if vn != FLit::True {
                        let mut cl = Vec::with_capacity(n);
                        for (j, &gij) in g[0][i].iter().enumerate().take(ch_end).skip(i + 1) {
                            if ((x >> j) & 1) == 0 && gij != FLit::False {
                                cl.push(gij);
                            }
                        }
                        if vn != FLit::False {
                            cl.push(vn);
                        }
                        if cl.is_empty() {
                            return false;
                        }
                        sat.add_fclause(&cl);
                    }
                } else {
                    // Wire i starts at 0: becomes 1 if any allowed (j, i) with j<i, x[j]=1 fires.
                    for (j, row) in g[0].iter().enumerate().take(i).skip(ch_beg) {
                        if ((x >> j) & 1) != 0 && row[i] != FLit::False {
                            sat.add_fclause(&[row[i].neg(), vn]);
                        }
                    }
                }
            }
            // 1-propagation ONLY for k >= 1 (cuts clauses in half, 100% equisatisfiable!)
            for k in 1..d_rem {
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
            // Exact constant-folded Layer 0 (k = 0) direct clauses:
            for i in ch_beg..ch_end {
                if !static_live[1][i] {
                    continue;
                }
                let vn = v[1][i];
                if ((x >> i) & 1) == 0 {
                    // Wire i starts at 0: stays 0 unless an allowed (j, i) with x[j]=1 fires.
                    if vn != FLit::False {
                        let mut cl = Vec::with_capacity(n);
                        for (j, row) in g[0].iter().enumerate().take(i).skip(ch_beg) {
                            if ((x >> j) & 1) != 0 && row[i] != FLit::False {
                                cl.push(row[i]);
                            }
                        }
                        if vn != FLit::True {
                            cl.push(vn.neg());
                        }
                        if cl.is_empty() {
                            return false;
                        }
                        sat.add_fclause(&cl);
                    }
                } else {
                    // Wire i starts at 1: becomes 0 if any allowed (i, j) with j>i, x[j]=0 fires.
                    for (j, &gij) in g[0][i].iter().enumerate().take(ch_end).skip(i + 1) {
                        if ((x >> j) & 1) == 0 && gij != FLit::False {
                            sat.add_fclause(&[gij.neg(), vn.neg()]);
                        }
                    }
                }
            }
            // 0-propagation ONLY for k >= 1 (cuts clauses in half, 100% equisatisfiable!)
            for k in 1..d_rem {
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
        true
    };

    for &(x, ck) in &states {
        if !add_vector(&mut sat, x, ck) {
            sat.add_clause(&[]);
            let res = sat.solve();
            sat.close_drat_proof();
            return if res == 20 { Some(None) } else { None };
        }
    }

    match sat.solve() {
        20 => {
            sat.close_drat_proof();
            Some(None)
        }
        10 => {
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
            sat.close_drat_proof();
            Some(Some(cand))
        }
        _ => {
            sat.close_drat_proof();
            None
        }
    }
}

pub struct ProveMedianConfig {
    pub n: usize,
    pub target_depth: usize,
    pub max_ce: Option<usize>,
    pub per_prefix_timeout_sec: f64,
    pub threads: usize,
    pub out_dir: PathBuf,
    pub drat_dir: Option<PathBuf>,
    pub resume_file: Option<PathBuf>,
    pub shard_mod: Option<(usize, usize)>,
    pub tag: String,
}

/// Ehlers-Muller / Wang channel-permutation window optimizer for a prefix `rec`:
/// Finds a wire bijection `perm` that minimizes `sum (ch_end - ch_beg)^2` across `o_lo U o_hi`
/// (directly minimizing SAT clauses and variables across all `d_rem` layers) while strictly
/// preserving the two sorted boundary vectors `sorted_lo in perm(o_lo)` and `sorted_hi in perm(o_hi)`
/// so Left-to-Right Tail Standardization + median-wire pinning remain 100% exact.
fn optimize_prefix_window(n: usize, rec: &PrefixRec) -> (PrefixRec, Vec<usize>, usize, usize) {
    let mid = n >> 1;
    let sorted_lo = if (n & 1) == 1 {
        sorted_target_u64(n, mid)
    } else {
        sorted_target_u64(n, mid - 1)
    };
    let sorted_hi = sorted_target_u64(n, mid + 1);

    let score_sets = |lo: &[u64], hi: &[u64]| -> usize {
        lo.iter()
            .chain(hi.iter())
            .map(|&x| {
                let (b, e) = state_window(n, x);
                let w = e.saturating_sub(b);
                w * w
            })
            .sum()
    };
    let orig_score = score_sets(&rec.o_lo, &rec.o_hi);

    // Candidate 1: sort wires by column-ones ascending (places L2-mins left, L2-maxes right).
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&w| (rec.lo_col[w] + rec.hi_col[w], w));
    let mut col_perm = vec![0usize; n];
    for (slot, &old_w) in order.iter().enumerate() {
        col_perm[old_w] = slot;
    }

    // Candidate 2: Kahn topological sort of `rec.nw` keyed by column-ones ascending.
    // Every comparator (u, v) in `rec.nw` satisfies topo_perm[u] < topo_perm[v], so
    // `topo_perm(rec.nw)` is guaranteed standard and ALWAYS preserves sorted_lo/sorted_hi!
    let mut indeg = vec![0usize; n];
    let mut adj = vec![Vec::<usize>::new(); n];
    for &ce in &rec.nw {
        let (u, v) = (ce.i as usize, ce.j as usize);
        adj[u].push(v);
        indeg[v] += 1;
    }
    let mut topo_perm = vec![0usize; n];
    let mut picked = vec![false; n];
    for slot in 0..n {
        let w = (0..n)
            .filter(|&u| !picked[u] && indeg[u] == 0)
            .min_by_key(|&u| (rec.lo_col[u] + rec.hi_col[u], u))
            .expect("prefix DAG must be acyclic");
        picked[w] = true;
        topo_perm[w] = slot;
        for &v in &adj[w] {
            indeg[v] -= 1;
        }
    }

    let apply_sets = |p: &[usize]| -> (Vec<u64>, Vec<u64>) {
        let lo: Vec<u64> = rec.o_lo.iter().map(|&x| apply_perm_u64(n, x, p)).collect();
        let hi: Vec<u64> = rec.o_hi.iter().map(|&x| apply_perm_u64(n, x, p)).collect();
        (lo, hi)
    };

    let mut perm: Vec<usize> = (0..n).collect();
    let mut cur_lo = rec.o_lo.clone();
    let mut cur_hi = rec.o_hi.clone();
    let mut best_score = orig_score;
    for cand_p in [col_perm, topo_perm] {
        let (lo, hi) = apply_sets(&cand_p);
        if lo.contains(&sorted_lo) && hi.contains(&sorted_hi) {
            let sc = score_sets(&lo, &hi);
            if sc < best_score {
                best_score = sc;
                perm = cand_p;
                cur_lo = lo;
                cur_hi = hi;
            }
        }
    }

    // Greedy steepest-descent pairwise slot swaps preserving sorted_lo and sorted_hi
    let swap_bits = |x: u64, a: usize, b: usize| -> u64 {
        let ba = (x >> a) & 1;
        let bb = (x >> b) & 1;
        if ba != bb {
            x ^ (1u64 << a) ^ (1u64 << b)
        } else {
            x
        }
    };
    for _ in 0..16 {
        let mut best_swap: Option<(usize, usize, usize)> = None;
        for a in 0..n {
            for b in (a + 1)..n {
                let mut has_lo = false;
                let mut has_hi = false;
                let mut sc = 0usize;
                for &x in &cur_lo {
                    let y = swap_bits(x, a, b);
                    if y == sorted_lo {
                        has_lo = true;
                    }
                    let (wb, we) = state_window(n, y);
                    let w = we.saturating_sub(wb);
                    sc += w * w;
                }
                if !has_lo || sc >= best_score {
                    continue;
                }
                for &x in &cur_hi {
                    let y = swap_bits(x, a, b);
                    if y == sorted_hi {
                        has_hi = true;
                    }
                    let (wb, we) = state_window(n, y);
                    let w = we.saturating_sub(wb);
                    sc += w * w;
                }
                if has_hi && sc < best_score && best_swap.is_none_or(|bs| sc < bs.2) {
                    best_swap = Some((a, b, sc));
                }
            }
        }
        if let Some((a, b, sc)) = best_swap {
            best_score = sc;
            for x in &mut cur_lo {
                *x = swap_bits(*x, a, b);
            }
            for x in &mut cur_hi {
                *x = swap_bits(*x, a, b);
            }
            for p in &mut perm {
                if *p == a {
                    *p = b;
                } else if *p == b {
                    *p = a;
                }
            }
        } else {
            break;
        }
    }

    assert!(
        cur_lo.contains(&sorted_lo) && cur_hi.contains(&sorted_hi),
        "bug: window perm lost sorted pinning vector"
    );
    cur_lo.sort_unstable();
    cur_hi.sort_unstable();
    let opt = PrefixRec::new(n, rec.nw.clone(), cur_lo, cur_hi);
    (opt, perm, orig_score, best_score)
}

pub fn run_prove_median_depth(cfg: ProveMedianConfig) {
    let t0 = Instant::now();
    let _ = std::fs::create_dir_all(&cfg.out_dir);
    if let Some(ref dd) = cfg.drat_dir {
        let _ = std::fs::create_dir_all(dd);
    }
    assert!(cfg.target_depth > 2, "target_depth must exceed 2");
    let size_bounded = cfg.max_ce.is_some();

    println!(
        "=== prove-depth Median(N={}, D={}, max_ce={:?}) | threads={} ===",
        cfg.n, cfg.target_depth, cfg.max_ce, cfg.threads
    );
    let raw_l2 = generate_layer2_matchings(cfg.n, size_bounded);
    println!(
        "  [1] Generated {} candidate Layer-2 prefixes ({:.2}s)",
        raw_l2.len(),
        t0.elapsed().as_secs_f64()
    );

    // Precompute exact Layer-1 output states ONCE per Layer-1 pair count `r in 1..=n/2`,
    // then expand each Layer-2 candidate by applying only its <= n/2 Layer-2 CEs with reusable buffers!
    let k_max = cfg.n / 2;
    let mut l1_cache: Vec<Option<(Vec<u64>, Vec<u64>)>> = vec![None; k_max + 1];
    let r_start = if size_bounded { 1 } else { k_max };
    for (r, slot) in l1_cache
        .iter_mut()
        .enumerate()
        .take(k_max + 1)
        .skip(r_start)
    {
        let l1: Vec<CE> = (0..r).map(|i| CE::new(2 * i, 2 * i + 1)).collect();
        *slot = Some(
            compute_prefix_outputs_u64(cfg.n, Mode::Median, false, &l1, 200_000)
                .expect("L1 prefix state overflow"),
        );
    }
    let l1_cache = Arc::new(l1_cache);

    let next_i = Arc::new(AtomicUsize::new(0));
    let recs_lock = Arc::new(Mutex::new(Vec::<PrefixRec>::with_capacity(raw_l2.len())));
    std::thread::scope(|s| {
        for _ in 0..cfg.threads {
            let raw_ref = &raw_l2;
            let l1_ref = Arc::clone(&l1_cache);
            let next_i = Arc::clone(&next_i);
            let recs_lock = Arc::clone(&recs_lock);
            s.spawn(move || {
                let mut local = Vec::new();
                let mut sw = Vec::new();
                let mut kp = Vec::new();
                let mut rs = Vec::new();
                loop {
                    let idx = next_i.fetch_add(1, Ordering::Relaxed);
                    if idx >= raw_ref.len() {
                        break;
                    }
                    let nw = raw_ref[idx].clone();
                    // Count leading Layer-1 pairs `(0,1), (2,3), ..., (2r-2, 2r-1)`
                    let mut r = 0usize;
                    while r < nw.len() && nw[r].i as usize == 2 * r && nw[r].j as usize == 2 * r + 1
                    {
                        r += 1;
                    }
                    let (mut o_lo, mut o_hi) = if let Some(Some((b_lo, b_hi))) = l1_ref.get(r) {
                        (b_lo.clone(), b_hi.clone())
                    } else {
                        compute_prefix_outputs_u64(cfg.n, Mode::Median, false, &nw, 200_000)
                            .expect("L2 prefix state overflow")
                    };
                    if l1_ref.get(r).and_then(|o| o.as_ref()).is_some() {
                        for &ce in &nw[r..] {
                            apply_ce_sorted_bufs(&mut o_lo, ce, &mut sw, &mut kp, &mut rs);
                            apply_ce_sorted_bufs(&mut o_hi, ce, &mut sw, &mut kp, &mut rs);
                        }
                    }
                    local.push(PrefixRec::new(cfg.n, nw, o_lo, o_hi));
                }
                recs_lock.lock().unwrap().extend(local);
            });
        }
    });
    let all_l2 = Arc::try_unwrap(recs_lock)
        .ok()
        .unwrap()
        .into_inner()
        .unwrap();
    let raw_frontier = prune_frontier_parallel(cfg.n, all_l2, cfg.threads, size_bounded);
    println!(
        "  [2] Exact Layer-2 subsumption: {} -> {} surviving prefixes ({:.2}s)",
        raw_l2.len(),
        raw_frontier.len(),
        t0.elapsed().as_secs_f64()
    );

    // Apply 100%-exact channel-permutation window optimization to every surviving prefix!
    let mut frontier = Vec::with_capacity(raw_frontier.len());
    let mut prefix_perms: Vec<Vec<usize>> = Vec::with_capacity(raw_frontier.len());
    let mut sum_orig_w2 = 0usize;
    let mut sum_opt_w2 = 0usize;
    for rec in &raw_frontier {
        let (opt, perm, os, bs) = optimize_prefix_window(cfg.n, rec);
        sum_orig_w2 += os;
        sum_opt_w2 += bs;
        frontier.push(opt);
        prefix_perms.push(perm);
    }
    println!(
        "  [3] Exact window-perm optimization: sum(W^2) {} -> {} ({:.2}x clause reduction!)",
        sum_orig_w2,
        sum_opt_w2,
        sum_orig_w2 as f64 / sum_opt_w2.max(1) as f64
    );

    let min_st = frontier.iter().map(|r| r.total_states()).min().unwrap_or(0);
    let max_st = frontier.iter().map(|r| r.total_states()).max().unwrap_or(0);
    let d_rem = cfg.target_depth - 2;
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

    let mid = cfg.n >> 1;
    let is_self_dual: Vec<bool> = if (cfg.n & 1) == 1 {
        frontier
            .iter()
            .map(|r| find_subsumption_perm(cfg.n, r, r, true).is_some())
            .collect()
    } else {
        vec![false; total]
    };
    let n_self_dual = is_self_dual.iter().filter(|&&b| b).count();
    let presplit_odd_last = (cfg.n & 1) == 1 && d_rem >= 6;
    if (cfg.n & 1) == 1 {
        println!(
            "  [SYM] Odd-N self-dual prefixes: {n_self_dual}/{total} (2x last-layer symmetry cut){}",
            if presplit_odd_last {
                " | pre-splitting final layer"
            } else {
                ""
            }
        );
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
    let mut prefix_rem_counts = vec![0usize; total];
    for (idx, rem_cnt) in prefix_rem_counts.iter_mut().enumerate() {
        let in_shard = cfg.shard_mod.map(|(rem, m)| idx % m == rem).unwrap_or(true);
        if !in_shard {
            continue;
        }
        shard_total += 1;
        if resumed_done.contains(&idx) {
            continue;
        }
        if presplit_odd_last && mid >= 2 {
            // Zero-waste hot-edge pre-peel of final two layers (`bk = d_rem - 1`, `bk2 = d_rem - 2`):
            // - Outer edges + unmatched combined into ONE fast cube (`L5_outer`).
            // - `(mid-2, mid)` and `(mid, mid+2)` solved directly at depth=2 (skip upper half if self-dual).
            // - `(mid-1, mid)` and `(mid, mid+1)` pre-peeled in `L4` (2 hot edges + 1 rest cube each).
            // Partition is 100% disjoint and exhaustive (adjacent duplicate edges are already forbidden).
            let bk = d_rem - 1;
            let bk2 = d_rem - 2;
            let mut cnt = 0usize;
            let mut push_cube = |cube_id: String, cube: CubeSpec, split_depth: usize| {
                init_q.push_back(WorkItem {
                    prefix_idx: idx,
                    cube_id,
                    cube,
                    split_depth,
                });
                cnt += 1;
            };

            // 1. All outer edges + unmatched in one single cube
            let mut c_out = CubeSpec::default();
            c_out.forbidden.push((bk, mid - 2, mid));
            c_out.forbidden.push((bk, mid - 1, mid));
            if is_self_dual[idx] {
                for v in (mid + 1)..cfg.n {
                    c_out.forbidden.push((bk, mid, v));
                }
            } else {
                c_out.forbidden.push((bk, mid, mid + 1));
                c_out.forbidden.push((bk, mid, mid + 2));
            }
            push_cube(format!("L{bk}w{mid}_outer"), c_out, 1);

            // 2. (mid-2, mid)
            let mut c_m2 = CubeSpec::default();
            c_m2.forced.push((bk, mid - 2, mid));
            push_cube(format!("L{bk}e{}_{mid}", mid - 2), c_m2, 2);

            // 3. (mid-1, mid) pre-peeled in L4 on mid
            for &(a, b) in &[(mid - 2, mid), (mid, mid + 1)] {
                let mut c = CubeSpec::default();
                c.forced.push((bk, mid - 1, mid));
                c.forced.push((bk2, a, b));
                push_cube(format!("L{bk}e{}_{mid}_L{bk2}e{a}_{b}", mid - 1), c, 2);
            }
            let mut c_m1_r = CubeSpec::default();
            c_m1_r.forced.push((bk, mid - 1, mid));
            c_m1_r.forbidden.push((bk2, mid - 2, mid));
            c_m1_r.forbidden.push((bk2, mid, mid + 1));
            push_cube(format!("L{bk}e{}_{mid}_L{bk2}r", mid - 1), c_m1_r, 2);

            if !is_self_dual[idx] {
                // 4. (mid, mid+2)
                let mut c_p2 = CubeSpec::default();
                c_p2.forced.push((bk, mid, mid + 2));
                push_cube(format!("L{bk}e{mid}_{}", mid + 2), c_p2, 2);

                // 5. (mid, mid+1) pre-peeled in L4 on mid
                for &(a, b) in &[(mid - 1, mid), (mid - 2, mid)] {
                    let mut c = CubeSpec::default();
                    c.forced.push((bk, mid, mid + 1));
                    c.forced.push((bk2, a, b));
                    push_cube(format!("L{bk}e{mid}_{}_L{bk2}e{a}_{b}", mid + 1), c, 2);
                }
                let mut c_p1_r = CubeSpec::default();
                c_p1_r.forced.push((bk, mid, mid + 1));
                c_p1_r.forbidden.push((bk2, mid - 1, mid));
                c_p1_r.forbidden.push((bk2, mid - 2, mid));
                push_cube(format!("L{bk}e{mid}_{}_L{bk2}r", mid + 1), c_p1_r, 2);
            }
            *rem_cnt = cnt;
        } else {
            init_q.push_back(WorkItem {
                prefix_idx: idx,
                cube_id: String::new(),
                cube: CubeSpec::default(),
                split_depth: 0,
            });
            *rem_cnt = 1;
        }
    }
    let prefix_rem: Vec<AtomicUsize> = prefix_rem_counts
        .into_iter()
        .map(AtomicUsize::new)
        .collect();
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

    // Pick next exhaustive branching (layer_k, wire_w) for back-to-front Cube-and-Conquer
    let max_split_depth = if presplit_odd_last { 7 } else { 4 };
    let choose_branch = |item: &WorkItem, rec: &PrefixRec| -> Option<(usize, usize)> {
        if item.split_depth >= max_split_depth || d_rem < 2 {
            return None;
        }
        let has_allowed_edge = |k: usize, w: usize| -> bool {
            if item
                .cube
                .unmatched
                .iter()
                .any(|&(lk, lw)| lk == k && lw == w)
                || item
                    .cube
                    .forced
                    .iter()
                    .any(|&(lk, u, v)| lk == k && (u == w || v == w))
            {
                return false;
            }
            for v in 0..cfg.n {
                if v == w {
                    continue;
                }
                let v_busy = item
                    .cube
                    .unmatched
                    .iter()
                    .any(|&(lk, lw)| lk == k && lw == v)
                    || item
                        .cube
                        .forced
                        .iter()
                        .any(|&(lk, a, b)| lk == k && (a == v || b == v));
                if v_busy {
                    continue;
                }
                let (a, b) = if w < v { (w, v) } else { (v, w) };
                if item.cube.forbidden.contains(&(k, a, b)) {
                    continue;
                }
                if k == 0 && ((rec.lo_pats[a][b] | rec.hi_pats[a][b]) & 4) == 0 {
                    continue;
                }
                if k == d_rem - 1 && (cfg.n & 1) == 0 && a == mid - 1 && b == mid {
                    continue;
                }
                return true;
            }
            false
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
            if !has_allowed_edge(0, w) {
                continue;
            }
            let mut deg = 0usize;
            for v in 0..cfg.n {
                if v != w {
                    let (a, b) = if w < v { (w, v) } else { (v, w) };
                    if !item.cube.forbidden.contains(&(0, a, b))
                        && ((rec.lo_pats[a][b] | rec.hi_pats[a][b]) & 4) != 0
                    {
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
            if has_allowed_edge(k, w) {
                return Some((k, w));
            }
        }
        None
    };

    std::thread::scope(|s| {
        for tid in 0..cfg.threads {
            let f_ref = &frontier;
            let perms_ref = &prefix_perms;
            let self_dual_ref = &is_self_dual;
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
                let cube_timeout_ms = if presplit_odd_last {
                    match item.split_depth {
                        0 | 1 => timeout_ms,
                        2 => timeout_ms.saturating_mul(2),
                        3 | 4 => timeout_ms.saturating_mul(3),
                        _ => timeout_ms.saturating_mul(15),
                    }
                } else {
                    match item.split_depth {
                        0 => timeout_ms,
                        1 => timeout_ms.saturating_mul(2),
                        2 => timeout_ms.saturating_mul(15),
                        _ => timeout_ms.saturating_mul(40),
                    }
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
                        drat_path.as_deref(),
                    )
                };

                match res {
                    Some(Some(tail)) => {
                        let full =
                            permute_suffix_standard(cfg.n, &rec.nw, &perms_ref[idx], &tail);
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
                            let half_dual_last = bk == d_rem - 1
                                && bw == mid
                                && self_dual_ref[idx]
                                && item.cube.forced.is_empty()
                                && item.cube.unmatched.is_empty()
                                && item.cube.forbidden.is_empty();
                            let v_hi = if half_dual_last { mid } else { cfg.n };
                            let mut cands: Vec<(usize, usize)> = Vec::new();
                            for v in 0..v_hi {
                                if v == bw {
                                    continue;
                                }
                                let v_busy = item
                                    .cube
                                    .unmatched
                                    .iter()
                                    .any(|&(lk, lw)| lk == bk && lw == v)
                                    || item
                                        .cube
                                        .forced
                                        .iter()
                                        .any(|&(lk, a, b)| lk == bk && (a == v || b == v));
                                if v_busy {
                                    continue;
                                }
                                let (a, b) = if bw < v { (bw, v) } else { (v, bw) };
                                if item.cube.forbidden.contains(&(bk, a, b)) {
                                    continue;
                                }
                                if bk == 0 && ((rec.lo_pats[a][b] | rec.hi_pats[a][b]) & 4) == 0 {
                                    continue;
                                }
                                if bk == d_rem - 1 && (cfg.n & 1) == 0 && a == mid - 1 && b == mid {
                                    continue;
                                }
                                // Skip consecutive duplicate of an already-forced edge in adjacent layer
                                let adj_dup = item.cube.forced.iter().any(|&(lk, fa, fb)| {
                                    fa == a && fb == b && lk.abs_diff(bk) == 1
                                });
                                if adj_dup {
                                    continue;
                                }
                                cands.push((a, b));
                            }
                            let mut children = Vec::new();
                            if presplit_odd_last && cands.len() > 3 {
                                // Hot-edge peeling: peel only the 2 centermost edges + 1 "rest" cube
                                // so all 8-10 easy outer edges solve together in one fast SAT call!
                                cands.sort_by_key(|&(a, b)| {
                                    let da = a.abs_diff(mid);
                                    let db = b.abs_diff(mid);
                                    (da + db, da.max(db), a, b)
                                });
                                let peel = &cands[..2];
                                for &(a, b) in peel {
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
                                let mut c_rest = item.cube.clone();
                                for &(a, b) in peel {
                                    c_rest.forbidden.push((bk, a, b));
                                }
                                children.push(WorkItem {
                                    prefix_idx: idx,
                                    cube_id: if item.cube_id.is_empty() {
                                        format!("L{bk}w{bw}_r{}", item.split_depth + 1)
                                    } else {
                                        format!("{}_L{bk}w{bw}_r{}", item.cube_id, item.split_depth + 1)
                                    },
                                    cube: c_rest,
                                    split_depth: item.split_depth + 1,
                                });
                            } else {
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
                                for &(a, b) in &cands {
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
