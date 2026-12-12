//! Wang (2025) / Codish et al. (2019) layer-parallel Super-SAT suffix synthesizer (`N <= 64`):
//! - Recursive `O(n^2)` `one_up` / `one_down` monotonic layer-parallel encoding
//! - Greedy `OptimizeWindowSize` channel permutation + forward Knuth standardization
//! - Codish last-two-layers (Sort) & Median last-layer structural lemmas + Active-Pair pruning
//! - Incremental Sinz `AtMostK` size minimization with full learned-clause reuse & optional CEGIS.

use crate::network::{
    compute_depth, full_wire_mask_u64, rev_comp_u64, sorted_target_u64, Mode, Rng, CE,
};

/// Unsorted window `[begin, end)` for bitvector `x` on `n` wires (leading 0s / trailing 1s stripped).
#[inline(always)]
pub fn state_window(n: usize, x: u64) -> (usize, usize) {
    let lead0 = if x == 0 {
        n
    } else {
        x.trailing_zeros() as usize
    }
    .min(n);
    let inv = (!x) & full_wire_mask_u64(n);
    let trail1 = if inv == 0 {
        n
    } else {
        n.saturating_sub(64 - inv.leading_zeros() as usize)
    };
    let end = n.saturating_sub(trail1);
    if lead0 >= end {
        (n, n)
    } else {
        (lead0, end)
    }
}

fn permute_u64(x: u64, perm: &[usize]) -> u64 {
    let mut y = 0u64;
    for (i, &pi) in perm.iter().enumerate() {
        if ((x >> i) & 1) != 0 {
            y |= 1u64 << pi;
        }
    }
    y
}

fn swap_slots(mut x: u64, si: usize, sj: usize, mirror: Option<(usize, usize)>) -> u64 {
    if ((x >> si) & 1) != ((x >> sj) & 1) {
        x ^= (1u64 << si) | (1u64 << sj);
    }
    if let Some((msi, msj)) = mirror {
        if ((x >> msi) & 1) != ((x >> msj) & 1) {
            x ^= (1u64 << msi) | (1u64 << msj);
        }
    }
    x
}

fn total_window_sum(n: usize, outputs: &[u64]) -> usize {
    outputs
        .iter()
        .map(|&x| {
            let (b, e) = state_window(n, x);
            e.saturating_sub(b)
        })
        .sum()
}

/// Wang (2025) `OptimizeWindowSize`: greedily permutes channels (preserving reflection symmetry
/// when `sym=true`) to minimize sum of unsorted window widths across `outputs`.
fn optimize_window_size(n: usize, outputs: &[u64], sym: bool, seed: u64) -> Vec<usize> {
    if outputs.is_empty() {
        return (0..n).collect();
    }
    const MAX_SAMPLE: usize = 16_384;
    let sample_slice: Vec<u64>;
    let work: &[u64] = if outputs.len() > MAX_SAMPLE {
        let step = outputs.len() / MAX_SAMPLE;
        sample_slice = outputs.iter().step_by(step).take(MAX_SAMPLE).copied().collect();
        &sample_slice
    } else {
        outputs
    };
    let mut rng = Rng(seed ^ 0x9e3779b97f4a7c15);
    let mut col_sums = vec![0usize; n];
    for &x in work {
        let mut m = x;
        while m != 0 {
            col_sums[m.trailing_zeros() as usize] += 1;
            m &= m - 1;
        }
    }

    let mut perm = vec![0usize; n];
    if sym && n.is_multiple_of(2) {
        let mut pairs: Vec<(usize, usize, usize)> = (0..n / 2)
            .map(|i| {
                let j = n - 1 - i;
                if col_sums[i] <= col_sums[j] {
                    (col_sums[i], i, j)
                } else {
                    (col_sums[j], j, i)
                }
            })
            .collect();
        pairs.sort_by_key(|&(s, _, _)| s);
        for (slot, &(_, lo, hi)) in pairs.iter().enumerate() {
            perm[lo] = slot;
            perm[hi] = n - 1 - slot;
        }
    } else {
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| col_sums[i]);
        for (slot, &old_w) in order.iter().enumerate() {
            perm[old_w] = slot;
        }
    }

    let mut cur: Vec<u64> = work.iter().map(|&x| permute_u64(x, &perm)).collect();
    let mut best_sum = total_window_sum(n, &cur);
    let mut slots: Vec<usize> = (0..n).collect();

    for _ in 0..8 {
        let mut improved = false;
        for a in (1..n).rev() {
            let b = rng.usize(a + 1);
            slots.swap(a, b);
        }
        'outer: for &si in &slots {
            for &sj in &slots {
                if si >= sj {
                    continue;
                }
                let mirror =
                    (sym && n.is_multiple_of(2) && si + sj != n - 1).then_some((n - 1 - si, n - 1 - sj));
                let mut new_sum = 0usize;
                for &x in &cur {
                    let (b, e) = state_window(n, swap_slots(x, si, sj, mirror));
                    new_sum += e.saturating_sub(b);
                    if new_sum >= best_sum {
                        break;
                    }
                }
                if new_sum < best_sum {
                    best_sum = new_sum;
                    for x in &mut cur {
                        *x = swap_slots(*x, si, sj, mirror);
                    }
                    for p in &mut perm {
                        if *p == si {
                            *p = sj;
                        } else if *p == sj {
                            *p = si;
                        } else if let Some((msi, msj)) = mirror {
                            if *p == msi {
                                *p = msj;
                            } else if *p == msj {
                                *p = msi;
                            }
                        }
                    }
                    improved = true;
                    break 'outer;
                }
            }
        }
        if !improved {
            break;
        }
    }
    perm
}

/// Forward Knuth standardization: pushes `inv_perm` through `suffix` so `prefix ++ new_suffix`
/// is 100% standard with identical size and depth. Note that for partial-order tasks (e.g. Median)
/// non-output wires may legitimately end with a non-identity final permutation in `inv`.
pub fn permute_suffix_standard(n: usize, prefix: &[CE], perm: &[usize], suffix: &[CE]) -> Vec<CE> {
    let mut inv = vec![0usize; n];
    for (i, &pi) in perm.iter().enumerate() {
        inv[pi] = i;
    }
    let mut out = Vec::with_capacity(prefix.len() + suffix.len());
    out.extend_from_slice(prefix);
    for &ce in suffix {
        let (i, j) = (ce.i as usize, ce.j as usize);
        let (mut ni, mut nj) = (inv[i], inv[j]);
        if ni > nj {
            std::mem::swap(&mut ni, &mut nj);
            inv.swap(i, j);
        }
        out.push(CE {
            i: ni as u8,
            j: nj as u8,
        });
    }
    out
}

#[derive(Clone, Debug)]
pub struct SuperSatConfig {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub d_layers: usize,
    pub max_ce: Option<usize>,
    pub minimize_size: bool,
    pub use_cegis: bool,
    pub timeout_ms: u64,
    pub per_min_step_ms: u64,
    pub seed: u64,
    pub wire_ready: Option<Vec<usize>>,
    pub wire_deadline: Option<Vec<usize>>,
    pub no_win_opt: bool,
    pub kissat_cfg: Option<String>,
    pub fixed_tail: Vec<CE>,
    pub max_spans: Option<Vec<usize>>,
}

struct SolveOutcome {
    solved: bool,
    proven_unsat: bool,
    suffix: Vec<CE>,
    rounds: usize,
    elapsed_ms: u64,
}

#[cfg(feature = "sat")]
mod inner {
    use super::*;
    use crate::network::eval_ces_u64;
    use crate::sat::{FLit, Sat};
    use std::time::Instant;

    fn strip_redundant_ces(nw: &[CE], inputs: &[u64]) -> Vec<CE> {
        if inputs.is_empty() {
            return nw.to_vec();
        }
        let mut cur = inputs.to_vec();
        let mut kept = Vec::with_capacity(nw.len());
        for &ce in nw {
            let (mi, mj) = (1u64 << ce.i, 1u64 << ce.j);
            let mask = mi | mj;
            let mut swapped = false;
            for x in &mut cur {
                if (*x & mask) == mi {
                    *x ^= mask;
                    swapped = true;
                }
            }
            if swapped {
                kept.push(ce);
            }
        }
        kept
    }

    pub(super) fn solve_tail(cfg: &SuperSatConfig, states: &[(u64, u8)]) -> SolveOutcome {
        let t0 = Instant::now();
        let (n, d, sym) = (cfg.n, cfg.d_layers, cfg.sym && cfg.n.is_multiple_of(2));
        // Never use one-shot Kissat when incremental solving (`--min-size` or `--cegis`) is active.
        let incremental = cfg.minimize_size || (cfg.use_cegis && states.len() > 64);
        let mut sat = if incremental {
            assert!(
                cfg.kissat_cfg.is_none(),
                "--kissat is one-shot and cannot be combined with incremental --min-size or --cegis"
            );
            Sat::new(cfg.timeout_ms)
        } else if let Some(kc) = cfg.kissat_cfg.as_deref() {
            Sat::new_kissat(cfg.timeout_ms, kc)
        } else {
            Sat::new_unsat_oneshot(cfg.timeout_ms, false)
        };
        sat.set_seed(cfg.seed);

        // Exact Active-Pair matrix: a comparator (i, j) outside every state's unsorted window is a no-op.
        // Exact Layer-0 Active-Inversion matrix: at k == 0, (i, j) is useful iff some state has x[i]=1, x[j]=0.
        let mut pair_active = vec![vec![false; n]; n];
        let mut inv0 = vec![vec![false; n]; n];
        for &(x, _) in states {
            let (b, e) = state_window(n, x);
            for (i, row) in pair_active[..e].iter_mut().enumerate().skip(b) {
                for cell in &mut row[(i + 1)..e] {
                    *cell = true;
                }
            }
            let mut ones = x;
            let zeros = (!x) & full_wire_mask_u64(n);
            while ones != 0 {
                let i = ones.trailing_zeros() as usize;
                ones &= ones - 1;
                if i + 1 >= n {
                    break;
                }
                let mut z = zeros >> (i + 1);
                while z != 0 {
                    let off = z.trailing_zeros() as usize;
                    z &= z - 1;
                    inv0[i][i + 1 + off] = true;
                }
            }
        }
        if sym {
            for i in 0..n {
                for j in (i + 1)..n {
                    if pair_active[i][j] {
                        pair_active[n - 1 - j][n - 1 - i] = true;
                    }
                    if inv0[i][j] {
                        inv0[n - 1 - j][n - 1 - i] = true;
                    }
                }
            }
        }

        // 1. Comparator variables g[k][i][j] with symmetry & last-layer structural lemmas
        let mut g = vec![vec![vec![FLit::False; n]; n]; d];
        let mut g_weighted_vars = Vec::new();
        let mid = n >> 1;
        for (k, gk) in g.iter_mut().enumerate() {
            for i in 0..n {
                for j in (i + 1)..n {
                    if !pair_active[i][j] {
                        continue;
                    }
                    if k == 0 && !inv0[i][j] {
                        continue;
                    }
                    if let Some(ref spans) = cfg.max_spans {
                        if k < spans.len() && j - i > spans[k] {
                            continue;
                        }
                    }
                    if let Some(ref r) = cfg.wire_ready {
                        if k < r[i] || k < r[j] {
                            continue;
                        }
                    }
                    if let Some(ref dl) = cfg.wire_deadline {
                        if k >= dl[i] || k >= dl[j] {
                            continue;
                        }
                    }
                    if cfg.fixed_tail.is_empty() {
                        if cfg.mode == Mode::Sort {
                            if k == d - 1 && j >= i + 2 {
                                continue;
                            }
                            if d >= 2 && k == d - 2 && j >= i + 4 {
                                continue;
                            }
                        } else if k == d - 1 {
                            let touches_mid = if (n & 1) == 1 {
                                i == mid || j == mid
                            } else {
                                i == mid - 1 || i == mid || j == mid - 1 || j == mid
                            };
                            if !touches_mid {
                                continue;
                            }
                        }
                    }
                    if sym {
                        let (isym, jsym) = (n - 1 - j, n - 1 - i);
                        if isym < i || (isym == i && jsym < j) {
                            gk[i][j] = gk[isym][jsym];
                            continue;
                        }
                    }
                    let v = sat.new_var();
                    gk[i][j] = FLit::Lit(v);
                    g_weighted_vars.push(v);
                    if sym && i + j != n - 1 {
                        g_weighted_vars.push(v);
                    }
                }
            }
        }

        // 2. At-most-one comparator per wire per layer (Sinz O(m) sequential counter)
        for gk in &g {
            for i in 0..n {
                let inc: Vec<i32> = (0..n)
                    .filter(|&j| j != i)
                    .filter_map(|j| match if i < j { gk[i][j] } else { gk[j][i] } {
                        FLit::Lit(v) => Some(v),
                        _ => None,
                    })
                    .collect();
                sat.encode_at_most_one(&inc);
            }
        }

        // 3. Recursive O(n^2) one_down[k][i][j] and one_up[k][i][j]
        let mut one_down = vec![vec![vec![FLit::False; n]; n]; d];
        let mut one_up = vec![vec![vec![FLit::False; n]; n]; d];
        for k in 0..d {
            for i in 0..n {
                for j in (i + 1)..n {
                    one_down[k][i][j] = sat.mk_or(one_down[k][i][j - 1], g[k][i][j]);
                }
            }
            for j in 0..n {
                for i in (0..j).rev() {
                    one_up[k][i][j] = if sym {
                        one_down[k][n - 1 - j][n - 1 - i]
                    } else {
                        sat.mk_or(one_up[k][i + 1][j], g[k][i][j])
                    };
                }
            }
        }

        // 3b. Exact Left-Justification symmetry breaking:
        // If (i, j) is placed in layer k >= 1 and is legally allowed in layer k - 1 (or had no
        // k=0 inversion), at least one of wire i or wire j MUST have been used in layer k - 1;
        // otherwise (i, j) could slide left to layer k - 1 (eliminates 2^{\Omega(S)} layer-slide symmetry).
        let mut used = vec![vec![FLit::False; n]; d];
        for k in 0..d {
            for i in 0..n {
                if sym && i >= n / 2 {
                    used[k][i] = used[k][n - 1 - i];
                } else {
                    used[k][i] = sat.mk_or(one_up[k][0][i], one_down[k][i][n - 1]);
                }
            }
        }
        if cfg.wire_ready.is_none() && cfg.wire_deadline.is_none() {
            for k in 1..d {
                for i in 0..n {
                    for j in (i + 1)..n {
                        let gkij = g[k][i][j];
                        if gkij == FLit::False {
                            continue;
                        }
                        if sym {
                            let (isym, jsym) = (n - 1 - j, n - 1 - i);
                            if isym < i || (isym == i && jsym < j) {
                                continue;
                            }
                        }
                        let prev = g[k - 1][i][j];
                        if prev != FLit::False {
                            sat.add_fclause(&[prev.neg(), gkij.neg()]);
                            sat.add_fclause(&[gkij.neg(), used[k - 1][i], used[k - 1][j]]);
                        } else if k == 1 && !inv0[i][j] {
                            let span_ok = cfg
                                .max_spans
                                .as_ref()
                                .is_none_or(|sp| sp.is_empty() || j - i <= sp[0]);
                            if span_ok {
                                sat.add_fclause(&[gkij.neg(), used[0][i], used[0][j]]);
                            }
                        }
                    }
                }
            }
        }

        // 4. Codish et al. (2019) last-two-layers structural implication lemmas (Sort).
        // Do NOT force maximal packing of L[d-1] with Left-Justification: wires already sorted
        // before L[d-2] are idle in L[d-2], so Left-Justification forbids redundant gates on them.
        if cfg.fixed_tail.is_empty() && cfg.mode == Mode::Sort && d >= 2 {
            for i in 0..n.saturating_sub(3) {
                let g2 = g[d - 2][i][i + 3];
                if g2 != FLit::False {
                    sat.add_fclause(&[g2.neg(), g[d - 1][i][i + 1]]);
                    sat.add_fclause(&[g2.neg(), g[d - 1][i + 2][i + 3]]);
                }
            }
            for i in 0..n.saturating_sub(2) {
                let g2 = g[d - 2][i][i + 2];
                if g2 != FLit::False {
                    sat.add_fclause(&[g2.neg(), g[d - 1][i][i + 1], g[d - 1][i + 1][i + 2]]);
                }
            }
        }

        // 5. Optional cardinality counter
        let mut sinz_col = None;
        if let Some(mc) = cfg.max_ce {
            if mc == 0 {
                for &v in &g_weighted_vars {
                    sat.add_clause(&[-v]);
                }
            } else if mc < g_weighted_vars.len() {
                let col = sat.build_sinz_counter(&g_weighted_vars, mc + 1);
                if mc < col.len() {
                    sat.add_clause(&[-col[mc]]);
                }
                sinz_col = Some(col);
            }
        }

        let add_vector = |sat: &mut Sat, x: u64, ck: u8| {
            let (ch_beg, ch_end) = state_window(n, x);
            if ch_beg >= ch_end {
                return;
            }
            let mut v = vec![vec![FLit::False; n]; d + 1];
            for (k, vk) in v.iter_mut().enumerate() {
                for (i, cell) in vk.iter_mut().enumerate() {
                    if i < ch_beg {
                        *cell = FLit::False;
                    } else if i >= ch_end {
                        *cell = FLit::True;
                    } else if k == 0 {
                        *cell = if ((x >> i) & 1) != 0 {
                            FLit::True
                        } else {
                            FLit::False
                        };
                    }
                }
            }
            for k in 0..d {
                for i in ch_beg..ch_end {
                    let up = one_up[k][ch_beg][i];
                    let dn = one_down[k][i][ch_end - 1];
                    if up == FLit::False && dn == FLit::False {
                        v[k + 1][i] = v[k][i];
                        continue;
                    }
                    v[k + 1][i] = FLit::Lit(sat.new_var());
                    sat.add_fclause(&[v[k][i], up, v[k + 1][i].neg()]);
                    for j in ch_beg..i {
                        if g[k][j][i] != FLit::False {
                            sat.encode_imp_or(g[k][j][i], v[k + 1][i], v[k][j], v[k][i]);
                        }
                    }
                    sat.add_fclause(&[v[k][i].neg(), dn, v[k + 1][i]]);
                    for j in (i + 1)..ch_end {
                        if g[k][i][j] != FLit::False {
                            sat.encode_imp_and(g[k][i][j], v[k + 1][i], v[k][i], v[k][j]);
                        }
                    }
                }
            }
            let mut out = v[d].clone();
            if !cfg.fixed_tail.is_empty() {
                for &ce in &cfg.fixed_tail {
                    let (ia, ib) = (ce.i as usize, ce.j as usize);
                    let (a, b) = (out[ia], out[ib]);
                    out[ia] = sat.mk_and(a, b);
                    out[ib] = sat.mk_or(a, b);
                }
            }
            match ck {
                0 => {
                    let n0 = n - x.count_ones() as usize;
                    for (i, &oi) in out[..ch_end].iter().enumerate().skip(ch_beg) {
                        sat.add_fclause(&[if i < n0 { oi.neg() } else { oi }]);
                    }
                }
                1 => {
                    if (n & 1) == 1 {
                        sat.add_fclause(&[out[mid].neg()]);
                    } else {
                        sat.add_fclause(&[out[mid - 1].neg()]);
                        sat.add_fclause(&[out[mid].neg()]);
                    }
                }
                _ => {
                    if (n & 1) == 1 {
                        sat.add_fclause(&[out[mid]]);
                    } else {
                        sat.add_fclause(&[out[mid - 1]]);
                        sat.add_fclause(&[out[mid]]);
                    }
                }
            }
        };

        let extract_nw = |sat: &Sat| -> Vec<CE> {
            let mut nw = Vec::new();
            for gk in &g {
                for (i, row) in gk.iter().enumerate() {
                    for (j, &lit) in row.iter().enumerate().skip(i + 1) {
                        if let FLit::Lit(v) = lit {
                            if sat.val_true(v) {
                                nw.push(CE::new(i, j));
                            }
                        }
                    }
                }
            }
            nw
        };

        let find_cegs = |cand: &[CE], max_cegs: usize| -> Vec<(u64, u8)> {
            let mut bad = Vec::new();
            for &(x, ck) in states {
                let mut y = eval_ces_u64(x, cand);
                if !cfg.fixed_tail.is_empty() {
                    y = eval_ces_u64(y, &cfg.fixed_tail);
                }
                let ok = match ck {
                    0 => y == sorted_target_u64(n, y.count_ones() as usize),
                    1 => {
                        if (n & 1) == 1 {
                            ((y >> mid) & 1) == 0
                        } else {
                            (((y >> (mid - 1)) | (y >> mid)) & 1) == 0
                        }
                    }
                    _ => {
                        if (n & 1) == 1 {
                            ((y >> mid) & 1) == 1
                        } else {
                            (((y >> (mid - 1)) & (y >> mid)) & 1) == 1
                        }
                    }
                };
                if !ok {
                    bad.push((x, ck));
                    if bad.len() >= max_cegs {
                        break;
                    }
                }
            }
            bad
        };

        let cegis = cfg.use_cegis && states.len() > 64;
        if !cegis {
            for &(x, ck) in states {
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

        let (mut best_suffix, mut rounds, mut proven_unsat) = (None::<Vec<CE>>, 0usize, false);
        loop {
            rounds += 1;
            match sat.solve() {
                20 => {
                    if best_suffix.is_none() {
                        proven_unsat = true;
                    }
                    break;
                }
                10 => {}
                _ => break,
            }
            let cand = extract_nw(&sat);
            if cegis {
                let bad = find_cegs(&cand, 24);
                if !bad.is_empty() {
                    for (bx, bck) in bad {
                        add_vector(&mut sat, bx, bck);
                    }
                    continue;
                }
            }
            let mut raw_inputs =
                Vec::with_capacity(if sym { states.len() * 2 } else { states.len() });
            for &(x, _) in states {
                raw_inputs.push(x);
                if sym {
                    raw_inputs.push(rev_comp_u64(n, x));
                }
            }
            let stripped = if cfg.fixed_tail.is_empty() {
                strip_redundant_ces(&cand, &raw_inputs)
            } else {
                cand
            };
            let cur_len = stripped.len();
            if best_suffix.as_ref().is_none_or(|b| cur_len < b.len()) {
                best_suffix = Some(stripped);
            }
            if !cfg.minimize_size || cur_len == 0 {
                break;
            }

            let next_max = cur_len - 1;
            let col =
                sinz_col.get_or_insert_with(|| sat.build_sinz_counter(&g_weighted_vars, cur_len));
            if next_max >= col.len() {
                break;
            }
            sat.add_clause(&[-col[next_max]]);
            sat.set_timeout_ms(cfg.per_min_step_ms);
            println!(
                "    [SUPER-SAT] Hit valid suffix L={} (rounds={}, {}ms) -> tightening <= {}...",
                cur_len,
                rounds,
                t0.elapsed().as_millis(),
                next_max
            );
        }

        let elapsed_ms = t0.elapsed().as_millis() as u64;
        match best_suffix {
            Some(suffix) => SolveOutcome {
                solved: true,
                proven_unsat: false,
                suffix,
                rounds,
                elapsed_ms,
            },
            None => SolveOutcome {
                solved: false,
                proven_unsat,
                suffix: Vec::new(),
                rounds,
                elapsed_ms,
            },
        }
    }
}

#[cfg(not(feature = "sat"))]
mod inner {
    use super::*;
    pub(super) fn solve_tail(cfg: &SuperSatConfig, _states: &[(u64, u8)]) -> SolveOutcome {
        let _ = (
            cfg.max_ce,
            cfg.minimize_size,
            cfg.use_cegis,
            cfg.timeout_ms,
            cfg.per_min_step_ms,
            &cfg.wire_ready,
            &cfg.wire_deadline,
            &cfg.kissat_cfg,
            &cfg.max_spans,
        );
        SolveOutcome {
            solved: false,
            proven_unsat: false,
            suffix: Vec::new(),
            rounds: 0,
            elapsed_ms: 0,
        }
    }
}

/// Optimize channel window permutation on `prefix`, run Wang/Codish Super-SAT (with optional
/// incremental `AtMostK` size minimization), and standardize back via Knuth permutation pushing.
pub fn synthesize_from_prefix(
    cfg: &SuperSatConfig,
    prefix: &[CE],
    raw_primary: &[u64],
    raw_secondary: &[u64],
) -> Option<Vec<CE>> {
    let sym = cfg.sym && cfg.n.is_multiple_of(2);
    let (p1, p2, perm, w_before, w_after) = if cfg.mode == Mode::Sort {
        // Re-include sorted vectors `0^k 1^{n-k}` (and mirrors when `sym`) BEFORE channel permutation:
        // a vector that was sorted before `perm` may become unsorted after `perm` and MUST be sorted!
        let mut full_raw = Vec::with_capacity(raw_primary.len() * if sym { 2 } else { 1 } + cfg.n);
        for &x in raw_primary {
            full_raw.push(x);
            if sym {
                full_raw.push(rev_comp_u64(cfg.n, x));
            }
        }
        for wt in 1..cfg.n {
            full_raw.push(sorted_target_u64(cfg.n, wt));
        }
        full_raw.sort_unstable();
        full_raw.dedup();

        let wb = total_window_sum(cfg.n, &full_raw);
        let perm = if cfg.no_win_opt || !cfg.fixed_tail.is_empty() {
            (0..cfg.n).collect()
        } else {
            optimize_window_size(cfg.n, &full_raw, sym, cfg.seed)
        };
        let mut p1: Vec<u64> = full_raw
            .iter()
            .map(|&x| permute_u64(x, &perm))
            .filter(|&y| {
                let wt = y.count_ones() as usize;
                y != sorted_target_u64(cfg.n, wt) && (!sym || y <= rev_comp_u64(cfg.n, y))
            })
            .collect();
        p1.sort_unstable();
        p1.dedup();
        let wa = total_window_sum(cfg.n, &p1) * if sym { 2 } else { 1 };
        (p1, Vec::new(), perm, wb, wa)
    } else {
        let w = total_window_sum(cfg.n, raw_primary) + total_window_sum(cfg.n, raw_secondary);
        (
            raw_primary.to_vec(),
            raw_secondary.to_vec(),
            (0..cfg.n).collect(),
            w,
            w,
        )
    };

    println!(
        "  [SUPER-SAT] N={} {:?} sym={} d_rem={} |O|={}+{} win_sum: {} -> {} ({:.1}%)",
        cfg.n,
        cfg.mode,
        sym,
        cfg.d_layers,
        p1.len(),
        p2.len(),
        w_before,
        w_after,
        if w_before > 0 {
            100.0 * w_after as f64 / w_before as f64
        } else {
            100.0
        }
    );

    let k0 = match cfg.mode {
        Mode::Sort => 0u8,
        Mode::Median => 1u8,
        Mode::TopK(_) | Mode::Trimmed(_) => panic!("super-sat supports sort and median modes"),
    };
    let mut states = Vec::with_capacity(p1.len() + p2.len());
    for &x in &p1 {
        states.push((x, k0));
    }
    for &x in &p2 {
        states.push((x, 2));
    }

    let mut eff_cfg = cfg.clone();
    if let Some(ref r) = cfg.wire_ready {
        let mut nr = vec![0usize; cfg.n];
        for i in 0..cfg.n {
            nr[perm[i]] = r[i];
        }
        eff_cfg.wire_ready = Some(nr);
    }
    if let Some(ref dl) = cfg.wire_deadline {
        let mut ndl = vec![0usize; cfg.n];
        for i in 0..cfg.n {
            ndl[perm[i]] = dl[i];
        }
        eff_cfg.wire_deadline = Some(ndl);
    }

    let res = inner::solve_tail(&eff_cfg, &states);
    if !res.solved {
        println!(
            "  [SUPER-SAT] {} (rounds={}, {}ms)",
            if res.proven_unsat {
                "PROVEN UNSAT"
            } else {
                "TIMEOUT"
            },
            res.rounds,
            res.elapsed_ms
        );
        return None;
    }
    let mut full_suffix = res.suffix;
    full_suffix.extend_from_slice(&cfg.fixed_tail);
    let full = permute_suffix_standard(cfg.n, prefix, &perm, &full_suffix);
    println!(
        "  [super-sat] synthesized N={} L={} D={} (rounds={}, {}ms)",
        cfg.n,
        full.len(),
        compute_depth(&full),
        res.rounds,
        res.elapsed_ms
    );
    Some(full)
}
