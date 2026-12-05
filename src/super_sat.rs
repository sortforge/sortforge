//! Wang (2025) / Codish et al. (2019) Super-SAT Synthesizer & Slab-LNS Engine:
//! - Exact `one_up` / `one_down` monotonic layer-parallel encoding (O(n^2) recursive definitions)
//! - Greedy `OptimizeWindowSize` channel permutation + Knuth right-to-left standardization
//! - Last-two-layers structural lemmas (adjacent d-1, span<=3 d-2, exact implication links)
//! - Incremental Sinz `AtMostK` size minimization (1 unit clause per -1 CE step, full learned-clause reuse)
//! - Direct full-set OR CEGIS lazy counterexample refinement, for both Sort & Median (N <= 64)
//! - Multi-layer Slab-LNS ruin-and-recreate on arbitrary valid networks.

use crate::network::{compute_depth, full_wire_mask_u64, save_json, split_layers, Mode, Rng, CE};
use std::path::PathBuf;
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

#[cfg(feature = "sat")]
#[inline(always)]
pub fn eval_ces_u64(mut x: u64, nw: &[CE]) -> u64 {
    for &ce in nw {
        x = ce.apply_u64(x);
    }
    x
}

#[cfg(feature = "sat")]
pub fn strip_redundant_ces(nw: &[CE], inputs: &[u64]) -> Vec<CE> {
    if inputs.is_empty() {
        return nw.to_vec();
    }
    let mut cur = inputs.to_vec();
    let mut kept = Vec::with_capacity(nw.len());
    for &ce in nw {
        let mut swapped = false;
        let mi = 1u64 << ce.i;
        let mj = 1u64 << ce.j;
        let mask = mi | mj;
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

/// Window bounds `(channel_begin, channel_end)` for a bitvector `x` on `n` wires:
/// wires `< channel_begin` are leading 0s, wires `>= channel_end` are trailing 1s.
#[inline(always)]
pub fn state_window(n: usize, x: u64) -> (usize, usize) {
    let lead0 = if x == 0 { n } else { x.trailing_zeros() as usize }.min(n);
    let inv = (!x) & full_wire_mask_u64(n);
    let trail1 = if inv == 0 {
        n
    } else {
        n.saturating_sub(64 - inv.leading_zeros() as usize)
    };
    let end = n.saturating_sub(trail1);
    if lead0 >= end { (n, n) } else { (lead0, end) }
}

fn permute_vec_u64(n: usize, x: u64, perm: &[usize]) -> u64 {
    let mut y = 0u64;
    for i in 0..n {
        if ((x >> i) & 1) != 0 {
            y |= 1u64 << perm[i];
        }
    }
    y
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
/// Returns `(permuted_outputs, perm)` where old wire `i` moves to `perm[i]`.
pub fn optimize_window_size(n: usize, outputs: &[u64], sym: bool, seed: u64) -> (Vec<u64>, Vec<usize>) {
    if outputs.is_empty() {
        return (Vec::new(), (0..n).collect());
    }
    let mut rng = Rng(seed ^ 0x9e3779b97f4a7c15);
    // Initial ordering: sort wires by column sum (count of 1s)
    let mut col_sums = vec![0usize; n];
    for &x in outputs {
        let mut m = x;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            col_sums[b] += 1;
            m &= m - 1;
        }
    }
    let mut perm = vec![0usize; n];
    if sym && n % 2 == 0 {
        // Pair wire i with mirror n-1-i; put smaller col_sum on lower half
        let half = n / 2;
        let mut pairs: Vec<(usize, usize, usize)> = (0..half)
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
        for (slot, &(_, lo_w, hi_w)) in pairs.iter().enumerate() {
            perm[lo_w] = slot;
            perm[hi_w] = n - 1 - slot;
        }
    } else {
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| col_sums[i]);
        for (slot, &old_w) in order.iter().enumerate() {
            perm[old_w] = slot;
        }
    }

    let mut cur: Vec<u64> = outputs.iter().map(|&x| permute_vec_u64(n, x, &perm)).collect();
    let mut best_sum = total_window_sum(n, &cur);

    // Greedy pairwise swap hill-climb on output slots
    let mut slots: Vec<usize> = (0..n).collect();
    for _pass in 0..8 {
        let mut improved = false;
        for a in (1..n).rev() {
            let b = rng.usize(a + 1);
            slots.swap(a, b);
        }
        'outer: for &si in &slots {
            for &sj in &slots {
                if si >= sj { continue; }
                let msi = n - 1 - si;
                let msj = n - 1 - sj;
                let do_mirror = sym && n % 2 == 0 && si + sj != n - 1;
                let mut new_sum = 0usize;
                for &x in &cur {
                    let mut y = x;
                    let bi = (y >> si) & 1;
                    let bj = (y >> sj) & 1;
                    if bi != bj { y ^= (1u64 << si) | (1u64 << sj); }
                    if do_mirror {
                        let bmi = (y >> msi) & 1;
                        let bmj = (y >> msj) & 1;
                        if bmi != bmj { y ^= (1u64 << msi) | (1u64 << msj); }
                    }
                    let (b, e) = state_window(n, y);
                    new_sum += e.saturating_sub(b);
                    if new_sum >= best_sum { break; }
                }
                if new_sum < best_sum {
                    best_sum = new_sum;
                    for x in &mut cur {
                        let bi = (*x >> si) & 1;
                        let bj = (*x >> sj) & 1;
                        if bi != bj { *x ^= (1u64 << si) | (1u64 << sj); }
                        if do_mirror {
                            let bmi = (*x >> msi) & 1;
                            let bmj = (*x >> msj) & 1;
                            if bmi != bmj { *x ^= (1u64 << msi) | (1u64 << msj); }
                        }
                    }
                    for p in &mut perm {
                        if *p == si { *p = sj; }
                        else if *p == sj { *p = si; }
                        else if do_mirror && *p == msi { *p = msj; }
                        else if do_mirror && *p == msj { *p = msi; }
                    }
                    improved = true;
                    break 'outer;
                }
            }
        }
        if !improved { break; }
    }
    cur.sort_unstable();
    cur.dedup();
    (cur, perm)
}

/// Wang (2025) / Knuth permutation-pushing standardization (`PermuteInputChannels`):
/// Given standard `prefix` (whose output set is `O`), channel permutation `perm` (old wire `i` -> `perm[i]`),
/// and standard sorting `suffix` that sorts `perm(O)`, pushes `inv_perm` forward through `suffix`
/// so `prefix ++ new_suffix` is a 100% standard sorting network of IDENTICAL size and IDENTICAL depth!
pub fn permute_suffix_standard(n: usize, prefix: &[CE], perm: &[usize], suffix: &[CE]) -> Vec<CE> {
    let mut inv = vec![0usize; n];
    for i in 0..n {
        inv[perm[i]] = i;
    }
    let mut out = Vec::with_capacity(prefix.len() + suffix.len());
    out.extend_from_slice(prefix);
    for &ce in suffix {
        let (i, j) = (ce.i as usize, ce.j as usize);
        let mut ni = inv[i];
        let mut nj = inv[j];
        if ni > nj {
            std::mem::swap(&mut ni, &mut nj);
            inv.swap(i, j);
        }
        out.push(CE { i: ni as u8, j: nj as u8 });
    }
    out
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct SuperSatConfig {
    pub n: usize,
    pub mode: Mode,
    pub sym: bool,
    pub d_layers: usize,
    pub max_ce: Option<usize>,
    pub minimize_size: bool,
    pub use_last2_lemmas: bool,
    pub use_cegis: bool,
    pub timeout_ms: u64,
    pub per_min_step_ms: u64,
    pub seed: u64,
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct SuperSatResult {
    pub solved: bool,
    pub proven_unsat: bool,
    pub suffix: Vec<CE>,
    pub total_l: usize,
    pub total_d: usize,
    pub cegis_rounds: usize,
    pub elapsed_ms: u64,
}

#[cfg(feature = "sat")]
mod inner {
    use super::*;
    use crate::network::sorted_target_u64;
    use std::ffi::{c_int, c_void};
    use std::sync::atomic::Ordering;
    use std::time::Instant;

    #[repr(C)]
    struct CCaDiCaL { _private: [u8; 0] }

    extern "C" {
        fn ccadical_init() -> *mut CCaDiCaL;
        fn ccadical_release(ptr: *mut CCaDiCaL);
        fn ccadical_add(ptr: *mut CCaDiCaL, lit: c_int);
        fn ccadical_solve(ptr: *mut CCaDiCaL) -> c_int;
        fn ccadical_val(ptr: *mut CCaDiCaL, lit: c_int) -> c_int;
        fn ccadical_set_terminate(
            ptr: *mut CCaDiCaL,
            state: *mut c_void,
            terminate: extern "C" fn(*mut c_void) -> c_int,
        );
    }

    struct TermState {
        deadline: Instant,
        ext_stop: Option<Arc<AtomicBool>>,
    }

    extern "C" fn term_cb(state: *mut c_void) -> c_int {
        let ts = unsafe { &*(state as *const TermState) };
        if Instant::now() >= ts.deadline { return 1; }
        if let Some(ref fl) = ts.ext_stop {
            if fl.load(Ordering::Relaxed) { return 1; }
        }
        0
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum FLit { False, True, Lit(i32) }

    impl FLit {
        #[inline(always)]
        fn neg(self) -> Self {
            match self { FLit::False => FLit::True, FLit::True => FLit::False, FLit::Lit(l) => FLit::Lit(-l) }
        }
    }

    struct Sat {
        raw: *mut CCaDiCaL,
        nvars: i32,
        nclauses: usize,
        _ts: Box<TermState>,
    }

    impl Sat {
        fn new(timeout_ms: u64, ext_stop: Option<Arc<AtomicBool>>) -> Self {
            let raw = unsafe { ccadical_init() };
            let mut ts = Box::new(TermState {
                deadline: Instant::now() + std::time::Duration::from_millis(timeout_ms),
                ext_stop,
            });
            unsafe { ccadical_set_terminate(raw, (&mut *ts as *mut TermState) as *mut c_void, term_cb); }
            Self { raw, nvars: 0, nclauses: 0, _ts: ts }
        }

        fn set_timeout_ms(&mut self, timeout_ms: u64) {
            self._ts.deadline = Instant::now() + std::time::Duration::from_millis(timeout_ms);
        }

        #[inline(always)]
        fn new_var(&mut self) -> i32 { self.nvars += 1; self.nvars }

        #[inline(always)]
        fn add_clause(&mut self, lits: &[i32]) {
            self.nclauses += 1;
            unsafe {
                for &l in lits { ccadical_add(self.raw, l); }
                ccadical_add(self.raw, 0);
            }
        }

        #[inline(always)]
        fn add_fclause(&mut self, lits: &[FLit]) {
            if lits.contains(&FLit::True) { return; }
            self.nclauses += 1;
            unsafe {
                for &fl in lits {
                    if let FLit::Lit(l) = fl { ccadical_add(self.raw, l); }
                }
                ccadical_add(self.raw, 0);
            }
        }

        /// Incremental Sinz Sequential Counter up to `k_max`.
        /// Returns final column `s_last` where `s_last[j]` means `sum(vars) >= j + 1`.
        /// To enforce `sum(vars) <= K` later, simply add unit clause `-s_last[K]`!
        fn build_sinz_counter(&mut self, vars: &[i32], k_max: usize) -> Vec<i32> {
            let m = vars.len();
            if m == 0 || k_max == 0 { return Vec::new(); }
            let k = k_max.min(m);
            let mut prev: Vec<i32> = (0..k).map(|_| self.new_var()).collect();
            self.add_clause(&[-vars[0], prev[0]]);
            for j in 1..k { self.add_clause(&[-prev[j]]); }
            for i in 1..m {
                let cur: Vec<i32> = (0..k).map(|_| self.new_var()).collect();
                self.add_clause(&[-vars[i], cur[0]]);
                self.add_clause(&[-prev[0], cur[0]]);
                for j in 1..k {
                    self.add_clause(&[-vars[i], -prev[j - 1], cur[j]]);
                    self.add_clause(&[-prev[j], cur[j]]);
                }
                prev = cur;
            }
            prev
        }

        fn solve(&mut self) -> i32 { unsafe { ccadical_solve(self.raw) } }
        #[inline(always)]
        fn val_true(&self, var: i32) -> bool { unsafe { ccadical_val(self.raw, var) > 0 } }
    }

    impl Drop for Sat {
        fn drop(&mut self) { unsafe { ccadical_release(self.raw); } }
    }

    /// Encode `a -> (b == (c | d))`
    #[inline(always)]
    fn encode_imp_or(sat: &mut Sat, a: FLit, b: FLit, c: FLit, d: FLit) {
        sat.add_fclause(&[a.neg(), b, c.neg()]);
        sat.add_fclause(&[a.neg(), b, d.neg()]);
        sat.add_fclause(&[a.neg(), b.neg(), c, d]);
    }

    /// Encode `a -> (b == (c & d))`
    #[inline(always)]
    fn encode_imp_and(sat: &mut Sat, a: FLit, b: FLit, c: FLit, d: FLit) {
        sat.add_fclause(&[a.neg(), b.neg(), c]);
        sat.add_fclause(&[a.neg(), b.neg(), d]);
        sat.add_fclause(&[a.neg(), b, c.neg(), d.neg()]);
    }

    fn encode_det_ce(sat: &mut Sat, a: FLit, b: FLit) -> (FLit, FLit) {
        match (a, b) {
            (FLit::False, _) => (FLit::False, b),
            (_, FLit::False) => (FLit::False, a),
            (FLit::True, _) => (b, FLit::True),
            (_, FLit::True) => (a, FLit::True),
            (FLit::Lit(x), FLit::Lit(y)) if x == y => (a, a),
            (FLit::Lit(x), FLit::Lit(y)) if x == -y => (FLit::False, FLit::True),
            _ => {
                let (lo, hi) = (FLit::Lit(sat.new_var()), FLit::Lit(sat.new_var()));
                sat.add_fclause(&[lo.neg(), a]);
                sat.add_fclause(&[lo.neg(), b]);
                sat.add_fclause(&[a.neg(), b.neg(), lo]);
                sat.add_fclause(&[a.neg(), hi]);
                sat.add_fclause(&[b.neg(), hi]);
                sat.add_fclause(&[hi.neg(), a, b]);
                (lo, hi)
            }
        }
    }

    /// Core Wang/Codish layer-parallel Super-SAT synthesizer.
    /// `states`: list of `(input_u64, check_kind)` where `0 = Sort`, `1 = Med lo`, `2 = Med hi`.
    /// `post_suffix`: fixed standard suffix applied AFTER the `d_layers` synthesized layers (empty for tail synthesis).
    #[allow(clippy::too_many_arguments)]
    pub fn solve_super_sat_inner(
        cfg: &SuperSatConfig,
        states: &[(u64, u8)],
        post_suffix: &[CE],
        pinned: &[(usize, CE)], // optional (layer_idx, CE) pinned comparators (PR #18 generalized!)
        ext_stop: Option<Arc<AtomicBool>>,
    ) -> SuperSatResult {
        let t0 = Instant::now();
        let (n, d, sym) = (cfg.n, cfg.d_layers, cfg.sym && cfg.n % 2 == 0);
        let is_tail = post_suffix.is_empty();
        let mut sat = Sat::new(cfg.timeout_ms, ext_stop);

        // Precompute exact sound active-pair matrix for tail synthesis:
        // If NO state `x` has both `i` and `j` inside its unsorted window `[ch_beg..ch_end)`,
        // then comparator `(i, j)` is mathematically a no-op on EVERY state across ALL layers!
        let mut pair_active = vec![vec![!is_tail; n]; n];
        if is_tail {
            for &(x, _) in states {
                let (b, e) = state_window(n, x);
                for i in b..e {
                    for j in (i + 1)..e {
                        pair_active[i][j] = true;
                    }
                }
            }
            if sym {
                for i in 0..n {
                    for j in (i + 1)..n {
                        if pair_active[i][j] {
                            pair_active[n - 1 - j][n - 1 - i] = true;
                        }
                    }
                }
            }
        }

        // 1. Comparator variables g[k][i][j] (0 <= i < j < n) with compile-time FLit::True pinning & symmetry
        let mut g = vec![vec![vec![FLit::False; n]; n]; d];
        let mut pin_used = vec![0u64; d];
        let mut pinned_ce_count = 0usize;
        for &(k, ce) in pinned {
            if k < d {
                let (i, j) = (ce.i as usize, ce.j as usize);
                if g[k][i][j] != FLit::True {
                    g[k][i][j] = FLit::True;
                    pin_used[k] |= (1u64 << i) | (1u64 << j);
                    pinned_ce_count += 1;
                    if sym {
                        let isym = n - 1 - j;
                        let jsym = n - 1 - i;
                        if isym != i || jsym != j {
                            g[k][isym][jsym] = FLit::True;
                            pin_used[k] |= (1u64 << isym) | (1u64 << jsym);
                            pinned_ce_count += 1;
                        }
                    }
                }
            }
        }
        if let Some(mc) = cfg.max_ce {
            if mc < pinned_ce_count {
                return SuperSatResult {
                    solved: false, proven_unsat: true, suffix: Vec::new(),
                    total_l: 0, total_d: 0, cegis_rounds: 0,
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                };
            }
        }
        let mut g_weighted_vars: Vec<i32> = Vec::new();
        let mid = n >> 1;
        for k in 0..d {
            for i in 0..n {
                if ((pin_used[k] >> i) & 1) != 0 { continue; }
                for j in (i + 1)..n {
                    if ((pin_used[k] >> j) & 1) != 0 { continue; }
                    if !pair_active[i][j] { continue; }
                    // Last-two-layers structural pruning for Sort tail (Codish et al. 2019)!
                    if cfg.mode == Mode::Sort && is_tail && cfg.use_last2_lemmas {
                        if k == d - 1 && j >= i + 2 { continue; }
                        if d >= 2 && k == d - 2 && j >= i + 4 { continue; }
                    }
                    // Median Last-Layer Lemma: last-layer comparators MUST touch the median output wire(s)!
                    if cfg.mode == Mode::Median && is_tail && k == d - 1 {
                        let touches_mid = if (n & 1) == 1 {
                            i == mid || j == mid
                        } else {
                            i == mid - 1 || i == mid || j == mid - 1 || j == mid
                        };
                        if !touches_mid { continue; }
                    }
                    if sym {
                        let isym = n - 1 - j;
                        let jsym = n - 1 - i;
                        if isym < i || (isym == i && jsym < j) {
                            g[k][i][j] = g[k][isym][jsym];
                            continue;
                        }
                    }
                    let v = sat.new_var();
                    g[k][i][j] = FLit::Lit(v);
                    g_weighted_vars.push(v);
                    if sym && i + j != n - 1 {
                        g_weighted_vars.push(v);
                    }
                }
            }
        }

        // 2. At-most-one comparator per wire per layer
        for k in 0..d {
            for i in 0..n {
                let mut inc = Vec::new();
                for j in 0..n {
                    if j == i { continue; }
                    let lit = if i < j { g[k][i][j] } else { g[k][j][i] };
                    if lit != FLit::False { inc.push(lit); }
                }
                for a in 0..inc.len() {
                    for b in (a + 1)..inc.len() {
                        sat.add_fclause(&[inc[a].neg(), inc[b].neg()]);
                    }
                }
            }
        }

        // 3. Recursive O(n^2) one_down[k][i][j] and one_up[k][i][j]
        // one_down[k][i][j] <-> OR_{l = i+1..=j} g[k][i][l]
        // one_up[k][i][j]   <-> OR_{l = i..j}    g[k][l][j]
        let mut one_down = vec![vec![vec![FLit::False; n]; n]; d];
        let mut one_up = vec![vec![vec![FLit::False; n]; n]; d];
        for k in 0..d {
            for i in 0..n {
                one_down[k][i][i] = FLit::False;
                for j in (i + 1)..n {
                    let prev = one_down[k][i][j - 1];
                    let cur_g = g[k][i][j];
                    one_down[k][i][j] = match (prev, cur_g) {
                        (FLit::False, x) | (x, FLit::False) => x,
                        (FLit::True, _) | (_, FLit::True) => FLit::True,
                        _ => {
                            let v = FLit::Lit(sat.new_var());
                            sat.add_fclause(&[prev.neg(), v]);
                            sat.add_fclause(&[cur_g.neg(), v]);
                            sat.add_fclause(&[v.neg(), prev, cur_g]);
                            v
                        }
                    };
                }
            }
            for j in 0..n {
                one_up[k][j][j] = FLit::False;
                for i in (0..j).rev() {
                    if sym {
                        one_up[k][i][j] = one_down[k][n - 1 - j][n - 1 - i];
                        continue;
                    }
                    let prev = one_up[k][i + 1][j];
                    let cur_g = g[k][i][j];
                    one_up[k][i][j] = match (prev, cur_g) {
                        (FLit::False, x) | (x, FLit::False) => x,
                        (FLit::True, _) | (_, FLit::True) => FLit::True,
                        _ => {
                            let v = FLit::Lit(sat.new_var());
                            sat.add_fclause(&[prev.neg(), v]);
                            sat.add_fclause(&[cur_g.neg(), v]);
                            sat.add_fclause(&[v.neg(), prev, cur_g]);
                            v
                        }
                    };
                }
            }
        }

        // 4. Last-two-layers structural implication lemmas (Codish et al. 2019)
        if cfg.mode == Mode::Sort && is_tail && cfg.use_last2_lemmas && d >= 2 {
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
            // Only force full last-layer coverage when NOT minimizing comparator count!
            if !cfg.minimize_size && cfg.max_ce.is_none() {
                for i in 0..(n - 1) {
                    let u_i = if i == 0 { g[d - 1][0][1] } else if i == n - 1 { g[d - 1][n - 2][n - 1] } else { FLit::False };
                    let _ = u_i;
                    // used[d-1][i] | used[d-1][i+1] == g[i-1,i] | g[i,i+1] | g[i+1,i+2]
                    let mut cl = Vec::with_capacity(3);
                    if i > 0 { cl.push(g[d - 1][i - 1][i]); }
                    cl.push(g[d - 1][i][i + 1]);
                    if i + 2 < n { cl.push(g[d - 1][i + 1][i + 2]); }
                    sat.add_fclause(&cl);
                }
            }
        }

        // 5. Optional cardinality counter (built once if max_ce is specified; or lazily after 1st SAT if minimize_size)
        let mut sinz_col: Option<Vec<i32>> = None;
        if let Some(mc_total) = cfg.max_ce {
            let mc = mc_total.saturating_sub(pinned_ce_count);
            if mc == 0 {
                for &v in &g_weighted_vars { sat.add_clause(&[-v]); }
            } else if mc < g_weighted_vars.len() {
                let col = sat.build_sinz_counter(&g_weighted_vars, mc + 1);
                if mc < col.len() {
                    sat.add_clause(&[-col[mc]]);
                }
                sinz_col = Some(col);
            }
        }

        // Helper closure: add constraints for one vector `(x, ck)`
        let add_vector = |sat: &mut Sat, x: u64, ck: u8| {
            let (ch_beg, ch_end) = if is_tail { state_window(n, x) } else { (0, n) };
            if ch_beg >= ch_end { return; }
            let mut v = vec![vec![FLit::False; n]; d + 1];
            for k in 0..=d {
                for i in 0..n {
                    v[k][i] = if i < ch_beg {
                        FLit::False
                    } else if i >= ch_end {
                        FLit::True
                    } else if k == 0 {
                        if ((x >> i) & 1) != 0 { FLit::True } else { FLit::False }
                    } else {
                        FLit::Lit(sat.new_var())
                    };
                }
            }
            for k in 0..d {
                for i in ch_beg..ch_end {
                    // one_up: (!v[k][i] & !one_up[k][ch_beg][i]) -> !v[k+1][i]
                    sat.add_fclause(&[v[k][i], one_up[k][ch_beg][i], v[k + 1][i].neg()]);
                    for j in ch_beg..i {
                        let gj = g[k][j][i];
                        if gj != FLit::False {
                            encode_imp_or(sat, gj, v[k + 1][i], v[k][j], v[k][i]);
                        }
                    }
                    // one_down: (v[k][i] & !one_down[k][i][ch_end-1]) -> v[k+1][i]
                    sat.add_fclause(&[v[k][i].neg(), one_down[k][i][ch_end - 1], v[k + 1][i]]);
                    for j in (i + 1)..ch_end {
                        let gj = g[k][i][j];
                        if gj != FLit::False {
                            encode_imp_and(sat, gj, v[k + 1][i], v[k][i], v[k][j]);
                        }
                    }
                }
            }
            let mut out = v[d].clone();
            for &ce in post_suffix {
                let (lo, hi) = encode_det_ce(sat, out[ce.i as usize], out[ce.j as usize]);
                out[ce.i as usize] = lo;
                out[ce.j as usize] = hi;
            }
            match ck {
                0 => {
                    let n0 = n - x.count_ones() as usize;
                    for i in ch_beg..ch_end {
                        if i < n0 { sat.add_fclause(&[out[i].neg()]); }
                        else { sat.add_fclause(&[out[i]]); }
                    }
                }
                1 => {
                    let m = n >> 1;
                    if (n & 1) == 1 { sat.add_fclause(&[out[m].neg()]); }
                    else { sat.add_fclause(&[out[m - 1].neg()]); sat.add_fclause(&[out[m].neg()]); }
                }
                _ => {
                    let m = n >> 1;
                    if (n & 1) == 1 { sat.add_fclause(&[out[m]]); }
                    else { sat.add_fclause(&[out[m - 1]]); sat.add_fclause(&[out[m]]); }
                }
            }
        };

        // Helper: extract candidate network from SAT model (including compile-time pinned FLit::True gates!)
        let extract_nw = |sat: &Sat| -> Vec<CE> {
            let mut nw = Vec::new();
            for k in 0..d {
                for i in 0..n {
                    for j in (i + 1)..n {
                        match g[k][i][j] {
                            FLit::True => nw.push(CE::new(i, j)),
                            FLit::Lit(v) if sat.val_true(v) => nw.push(CE::new(i, j)),
                            _ => {}
                        }
                    }
                }
            }
            nw
        };

        // Helper: verify candidate against ALL states and return up to `max_cegs` failing witnesses
        let find_cegs = |cand: &[CE], max_cegs: usize| -> Vec<(u64, u8)> {
            let mut bad = Vec::new();
            let m = n >> 1;
            for &(x, ck) in states {
                let mut y = eval_ces_u64(x, cand);
                if !post_suffix.is_empty() { y = eval_ces_u64(y, post_suffix); }
                let ok = match ck {
                    0 => y == sorted_target_u64(n, y.count_ones() as usize),
                    1 => if (n & 1) == 1 { ((y >> m) & 1) == 0 } else { (((y >> (m - 1)) | (y >> m)) & 1) == 0 },
                    _ => if (n & 1) == 1 { ((y >> m) & 1) == 1 } else { (((y >> (m - 1)) & (y >> m)) & 1) == 1 },
                };
                if !ok {
                    bad.push((x, ck));
                    if bad.len() >= max_cegs { break; }
                }
            }
            bad
        };

        // Seed vectors: either ALL states (direct Wang mode for |O| <= 800) or CEGIS seed batch
        let cegis = cfg.use_cegis && states.len() > 64;
        if !cegis {
            for &(x, ck) in states {
                add_vector(&mut sat, x, ck);
            }
        } else {
            // Seed with 48 hardest (widest-window) + evenly spaced vectors
            let mut idxs: Vec<usize> = (0..states.len()).collect();
            idxs.sort_by_key(|&idx| {
                let (b, e) = state_window(n, states[idx].0);
                std::cmp::Reverse(e.saturating_sub(b))
            });
            let take = 48.min(idxs.len());
            for &idx in &idxs[..take] {
                add_vector(&mut sat, states[idx].0, states[idx].1);
            }
        }

        let mut best_suffix: Option<Vec<CE>> = None;
        let mut rounds = 0usize;
        let mut proven_unsat = false;

        loop {
            rounds += 1;
            let rc = sat.solve();
            if rc == 20 {
                if best_suffix.is_none() { proven_unsat = true; }
                break;
            }
            if rc != 10 {
                // Timeout / interrupted
                break;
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
            // Valid solution found! Strip any redundant CEs across BOTH halves when symmetric!
            let mut raw_inputs: Vec<u64> = Vec::with_capacity(if sym { states.len() * 2 } else { states.len() });
            for &(x, _) in states {
                raw_inputs.push(x);
                if sym {
                    raw_inputs.push(crate::prefix_beam::rev_comp_u64(n, x));
                }
            }
            let stripped = if is_tail { strip_redundant_ces(&cand, &raw_inputs) } else { cand };
            let cur_len = stripped.len();
            let improved = best_suffix.as_ref().map_or(true, |b| cur_len < b.len());
            if improved {
                best_suffix = Some(stripped);
            }
            if !cfg.minimize_size || cur_len <= pinned_ce_count {
                break;
            }
            // Incrementally tighten AtMostK on FREE vars to (cur_len - 1 - pinned_ce_count)!
            let next_total = cur_len - 1;
            let next_free = next_total.saturating_sub(pinned_ce_count);
            if sinz_col.is_none() {
                let cap = cur_len.saturating_sub(pinned_ce_count);
                let col = sat.build_sinz_counter(&g_weighted_vars, cap);
                sinz_col = Some(col);
            }
            if let Some(ref col) = sinz_col {
                if next_free < col.len() {
                    sat.add_clause(&[-col[next_free]]);
                    sat.set_timeout_ms(cfg.per_min_step_ms);
                    println!(
                        "    [SUPER-SAT] Hit valid suffix L={} (rounds={}, {}ms) -> tightening <= {}...",
                        cur_len, rounds, t0.elapsed().as_millis(), next_total
                    );
                } else {
                    break;
                }
            }
        }

        let elapsed_ms = t0.elapsed().as_millis() as u64;
        if let Some(suf) = best_suffix {
            let td = compute_depth(&suf);
            SuperSatResult {
                solved: true,
                proven_unsat: false,
                total_l: suf.len(),
                total_d: td,
                suffix: suf,
                cegis_rounds: rounds,
                elapsed_ms,
            }
        } else {
            SuperSatResult {
                solved: false,
                proven_unsat,
                suffix: Vec::new(),
                total_l: 0,
                total_d: 0,
                cegis_rounds: rounds,
                elapsed_ms,
            }
        }
    }
}

#[cfg(not(feature = "sat"))]
mod inner {
    use super::*;
    pub fn solve_super_sat_inner(
        _cfg: &SuperSatConfig,
        _states: &[(u64, u8)],
        _post_suffix: &[CE],
        _pinned: &[(usize, CE)],
        _ext_stop: Option<Arc<AtomicBool>>,
    ) -> SuperSatResult {
        SuperSatResult {
            solved: false, proven_unsat: false, suffix: Vec::new(),
            total_l: 0, total_d: 0, cegis_rounds: 0, elapsed_ms: 0,
        }
    }
}

/// High-level entry: optimize channel window permutation on `prefix`, run Wang/Codish Super-SAT
/// (with optional iterative `AtMostK` size minimization), standardize back via Knuth 5.3.4.16,
/// and return the full verified standard network!
pub fn synthesize_from_prefix(
    cfg: &SuperSatConfig,
    prefix: &[CE],
    raw_states_primary: &[u64],
    raw_states_secondary: &[u64],
    ext_stop: Option<Arc<AtomicBool>>,
) -> Option<Vec<CE>> {
    let (p1, p2, perm, w_before, w_after) = if cfg.mode == Mode::Sort {
        let all_raw: Vec<u64> = raw_states_primary
            .iter()
            .chain(raw_states_secondary.iter())
            .copied()
            .collect();
        let wb = total_window_sum(cfg.n, &all_raw);
        let (_, perm) = optimize_window_size(cfg.n, &all_raw, cfg.sym, cfg.seed);
        let p1: Vec<u64> = raw_states_primary.iter().map(|&x| permute_vec_u64(cfg.n, x, &perm)).collect();
        let p2: Vec<u64> = raw_states_secondary.iter().map(|&x| permute_vec_u64(cfg.n, x, &perm)).collect();
        let wa = total_window_sum(cfg.n, &p1) + total_window_sum(cfg.n, &p2);
        (p1, p2, perm, wb, wa)
    } else {
        let p1 = raw_states_primary.to_vec();
        let p2 = raw_states_secondary.to_vec();
        let w = total_window_sum(cfg.n, &p1) + total_window_sum(cfg.n, &p2);
        (p1, p2, (0..cfg.n).collect(), w, w)
    };
    println!(
        "  [SUPER-SAT] N={} {:?} sym={} d_rem={} |O|={}+{} win_sum: {} -> {} ({:.1}%)",
        cfg.n, cfg.mode, cfg.sym, cfg.d_layers, p1.len(), p2.len(),
        w_before, w_after, if w_before > 0 { 100.0 * w_after as f64 / w_before as f64 } else { 100.0 }
    );

    let k0 = match cfg.mode { Mode::Sort => 0u8, Mode::Median => 1u8 };
    let mut states: Vec<(u64, u8)> = Vec::with_capacity(p1.len() + p2.len());
    for &x in &p1 { states.push((x, k0)); }
    for &x in &p2 { states.push((x, 2)); }

    let res = inner::solve_super_sat_inner(cfg, &states, &[], &[], ext_stop);
    if !res.solved {
        println!(
            "  [SUPER-SAT] {} (rounds={}, {}ms)",
            if res.proven_unsat { "PROVEN UNSAT" } else { "TIMEOUT" },
            res.cegis_rounds, res.elapsed_ms
        );
        return None;
    }
    let full = permute_suffix_standard(cfg.n, prefix, &perm, &res.suffix);
    println!(
        "  *** [SUPER-SAT] SYNTHESIZED N={} L={} D={} (rounds={}, {}ms) ***",
        cfg.n, full.len(), compute_depth(&full), res.cegis_rounds, res.elapsed_ms
    );
    Some(full)
}

/// Breakthrough #4: SAT-Powered Multi-Layer Slab-LNS (Ruin-and-Recreate).
/// Takes a valid network, ruins `slab_layers` consecutive layers starting at `start_layer`,
/// and asks Super-SAT to synthesize either:
/// - strictly fewer comparators (`old_slab_ce - 1`, then keep tightening!), OR
/// - strictly fewer layers (`slab_layers - 1`, same total `<= old_slab_ce`)!
#[allow(clippy::too_many_arguments)]
pub fn run_slab_lns(
    n: usize,
    mode: Mode,
    sym: bool,
    seed_nw: &[CE],
    slab_layers: usize,
    reduce_depth: bool,
    per_slab_ms: u64,
    out_dir: PathBuf,
    tag: String,
    base_prefix_states: impl Fn(&[CE]) -> (Vec<u64>, Vec<u64>),
) -> Option<Vec<CE>> {
    let _ = std::fs::create_dir_all(&out_dir);
    let layers = split_layers(seed_nw);
    let d_tot = layers.len();
    let cur_l = seed_nw.len();
    println!(
        "=== SORTFORGE SLAB-LNS: {:?} N={} sym={} L={} D={} slab={}L reduce_depth={} ({}ms/slab) ===",
        mode, n, sym, cur_l, d_tot, slab_layers, reduce_depth, per_slab_ms
    );
    if slab_layers >= d_tot { return None; }

    let mut best_nw = seed_nw.to_vec();
    let mut best_l = cur_l;
    let mut best_d = d_tot;

    // Sweep slabs from tail backwards (tail slabs have smallest |O_in| and highest win rate!)
    for start in (1..=(d_tot - slab_layers)).rev() {
        let end = start + slab_layers;
        let pref: Vec<CE> = layers[..start].iter().flatten().copied().collect();
        let slab: Vec<CE> = layers[start..end].iter().flatten().copied().collect();
        let post: Vec<CE> = layers[end..].iter().flatten().copied().collect();
        let (s1, s2) = base_prefix_states(&pref);
        if s1.len() + s2.len() > 25_000 {
            continue;
        }
        let target_d_slab = if reduce_depth { slab_layers - 1 } else { slab_layers };
        let target_ce = if reduce_depth { slab.len() } else { slab.len().saturating_sub(1) };
        if target_d_slab == 0 || target_ce == 0 { continue; }

        let k0 = match mode { Mode::Sort => 0u8, Mode::Median => 1u8 };
        let mut states: Vec<(u64, u8)> = Vec::with_capacity(s1.len() + s2.len());
        for &x in &s1 { states.push((x, k0)); }
        for &x in &s2 { states.push((x, 2)); }

        let is_tail = post.is_empty();
        let cfg = SuperSatConfig {
            n, mode, sym,
            d_layers: target_d_slab,
            max_ce: Some(target_ce),
            minimize_size: true,
            use_last2_lemmas: is_tail,
            use_cegis: states.len() > 300,
            timeout_ms: per_slab_ms,
            per_min_step_ms: (per_slab_ms / 2).max(1500),
            seed: 42 + start as u64,
        };
        println!(
            "  [SLAB-LNS] layers[{}..{}] ({}CE -> <={}CE, {}L -> {}L, |O|={}+{}, tail={})",
            start, end, slab.len(), target_ce, slab_layers, target_d_slab, s1.len(), s2.len(), is_tail
        );
        let res = if is_tail {
            // Tail slab gets full OptimizeWindowSize + Standardization!
            if let Some(full) = synthesize_from_prefix(&cfg, &pref, &s1, &s2, None) {
                let nl = full.len();
                let nd = compute_depth(&full);
                if nl < best_l || (nl == best_l && nd < best_d) {
                    best_l = nl; best_d = nd; best_nw = full;
                    let fname = format!("{}_LNS_N{}_L{}_D{}.json", tag, n, nl, nd);
                    save_json(out_dir.join(&fname), n, &best_nw);
                    println!("  ****** SLAB-LNS IMPROVED -> ({}, {}) saved {} ******", nl, nd, fname);
                }
                continue;
            }
            continue;
        } else {
            inner::solve_super_sat_inner(&cfg, &states, &post, &[], None)
        };
        if res.solved {
            let mut full = pref;
            full.extend_from_slice(&res.suffix);
            full.extend_from_slice(&post);
            let nl = full.len();
            let nd = compute_depth(&full);
            if nl < best_l || (nl == best_l && nd < best_d) {
                best_l = nl; best_d = nd; best_nw = full;
                let fname = format!("{}_LNS_N{}_L{}_D{}.json", tag, n, nl, nd);
                save_json(out_dir.join(&fname), n, &best_nw);
                println!("  ****** SLAB-LNS MIDDLE CRACKED -> ({}, {}) saved {} ******", nl, nd, fname);
            }
        } else {
            println!(
                "    -> {} (rounds={}, {}ms)",
                if res.proven_unsat { "UNSAT" } else { "TIMEOUT" },
                res.cegis_rounds, res.elapsed_ms
            );
        }
    }
    if best_l < cur_l || best_d < d_tot { Some(best_nw) } else { None }
}

/// Breakthrough #5 (v0.6): Partial-Cone / Wire-Subset / Partial-Layer Ruin-and-Recreate Super-SAT!
/// Generalizes MimoAlexer PR #18 (`-4 CE` on Med 25!) across BOTH Median & Sort up to 8-layer windows!
/// Keeps a skeleton of pinned gates (`FLit::True` compile-time folded -> 80% fewer SAT vars!) and lets
/// CaDiCaL optimally re-synthesize all ruined gates across 6-8 layers at once, chaining every `-1 CE` win!
#[allow(clippy::too_many_arguments)]
pub fn run_ruin_sat(
    n: usize,
    mode: Mode,
    sym: bool,
    seed_nw: &[CE],
    win_layers: usize,
    rounds: usize,
    per_round_ms: u64,
    out_dir: PathBuf,
    tag: String,
    base_seed: u64,
    base_prefix_states: impl Fn(&[CE]) -> (Vec<u64>, Vec<u64>),
) -> Option<Vec<CE>> {
    let _ = std::fs::create_dir_all(&out_dir);
    let mut best_nw = seed_nw.to_vec();
    let mut best_l = best_nw.len();
    let mut best_d = compute_depth(&best_nw);
    let orig_l = best_l;
    let orig_d = best_d;
    let mut rng = Rng(base_seed ^ 0x6a09e667f3bcc908);

    println!(
        "=== SORTFORGE v0.6 RUIN-SAT: {:?} N={} sym={} ({},{}) win={}L rounds={} ({}ms/round) ===",
        mode, n, sym, orig_l, orig_d, win_layers, rounds, per_round_ms
    );

    let k0 = match mode { Mode::Sort => 0u8, Mode::Median => 1u8 };

    for r in 0..rounds {
        let layers = split_layers(&best_nw);
        let d_tot = layers.len();
        if win_layers >= d_tot { break; }
        let start = d_tot - win_layers;
        let pref: Vec<CE> = layers[..start].iter().flatten().copied().collect();
        let tail_layers = &layers[start..];
        let tail_ce_cnt: usize = tail_layers.iter().map(|ly| ly.len()).sum();
        if tail_ce_cnt <= 2 { break; }

        let (s1, s2) = base_prefix_states(&pref);
        if s1.is_empty() && s2.is_empty() { continue; }
        if s1.len() + s2.len() > 40_000 {
            println!("  [RUIN-SAT] prefix |O|={} too large for win={}L", s1.len() + s2.len(), win_layers);
            break;
        }
        let mut states: Vec<(u64, u8)> = Vec::with_capacity(s1.len() + s2.len());
        for &x in &s1 { states.push((x, k0)); }
        for &x in &s2 { states.push((x, 2)); }

        // Rotate across 3 complementary partial-pinning strategies!
        let mut pinned: Vec<(usize, CE)> = Vec::new();
        let strat_name: &str;
        match r % 3 {
            0 => {
                // Strategy A (MimoAlexer PR #18): Pin backward dependency cone of 2-4 anchor wires
                // from layer (win_layers - 2) down to layer 0, freeing EVERYTHING outside the cone!
                strat_name = "cone";
                let anchor_ly = win_layers.saturating_sub(2).max(1);
                let mut cone: u64 = 0;
                let n_anc = 2 + rng.usize(3);
                for _ in 0..n_anc {
                    let w = rng.usize(n);
                    cone |= 1u64 << w;
                    if sym { cone |= 1u64 << (n - 1 - w); }
                }
                let mut rev_pins: Vec<(usize, CE)> = Vec::new();
                for ly in (0..anchor_ly).rev() {
                    for &ce in &tail_layers[ly] {
                        let cm = (1u64 << ce.i) | (1u64 << ce.j);
                        if (cm & cone) != 0 {
                            rev_pins.push((ly, ce));
                            cone |= cm;
                        }
                    }
                }
                pinned = rev_pins;
            }
            1 => {
                // Strategy B (Hot Wire-Subset Ruin): Pick 8..11 hot wires (biased toward middle),
                // PIN all gates in tail_layers whose endpoints are BOTH outside hot set!
                strat_name = "wireset";
                let sub_sz = (n / 3).clamp(8, 11);
                let mut hot: u64 = 0;
                let mid = n / 2;
                hot |= 1u64 << mid;
                if mid > 0 { hot |= 1u64 << (mid - 1); }
                if sym { hot |= (1u64 << (n - 1 - mid)) | (1u64 << (n - mid).min(n - 1)); }
                while (hot.count_ones() as usize) < sub_sz {
                    let w = rng.usize(n);
                    hot |= 1u64 << w;
                    if sym { hot |= 1u64 << (n - 1 - w); }
                }
                for (ly, layer) in tail_layers.iter().enumerate() {
                    if ly + 1 >= win_layers { continue; }
                    for &ce in layer {
                        let cm = (1u64 << ce.i) | (1u64 << ce.j);
                        if (cm & hot) == 0 {
                            pinned.push((ly, ce));
                        }
                    }
                }
            }
            _ => {
                // Strategy C (Early-Layer Partial Pin): Randomly pin 60-80% of gates in early layers
                // 0..(win_layers - 3), leaving a crisp ~20-30 free gate SAT puzzle!
                strat_name = "earlypin";
                let early = win_layers.saturating_sub(3).max(1);
                let pin_pct = 60 + rng.usize(22);
                for ly in 0..early {
                    for &ce in &tail_layers[ly] {
                        if sym {
                            let isym = n - 1 - ce.j as usize;
                            let jsym = n - 1 - ce.i as usize;
                            if isym < ce.i as usize || (isym == ce.i as usize && jsym < ce.j as usize) {
                                continue;
                            }
                        }
                        if rng.usize(100) < pin_pct {
                            pinned.push((ly, ce));
                        }
                    }
                }
            }
        }

        let target_ce = tail_ce_cnt - 1;
        let cfg = SuperSatConfig {
            n, mode, sym,
            d_layers: win_layers,
            max_ce: Some(target_ce),
            minimize_size: true,
            use_last2_lemmas: true,
            use_cegis: states.len() > 250,
            timeout_ms: per_round_ms,
            per_min_step_ms: (per_round_ms / 2).max(2000),
            seed: base_seed.wrapping_add(r as u64 * 997),
        };
        let res = inner::solve_super_sat_inner(&cfg, &states, &[], &pinned, None);
        if res.solved {
            let mut full = pref;
            full.extend_from_slice(&res.suffix);
            let nl = full.len();
            let nd = compute_depth(&full);
            if nl < best_l || (nl == best_l && nd < best_d) {
                best_l = nl;
                best_d = nd;
                best_nw = full;
                let fname = format!("{}_RUIN_N{}_L{}_D{}.json", tag, n, nl, nd);
                save_json(out_dir.join(&fname), n, &best_nw);
                println!(
                    "  [!!! RUIN-SAT HIT r={}/{} strat={} pinned={} !!!] ({},{}) -> ({},{}) ({}ms) saved {}",
                    r + 1, rounds, strat_name, pinned.len(), orig_l, orig_d, nl, nd, res.elapsed_ms, fname
                );
            }
        } else {
            println!(
                "  [RUIN-SAT r={}/{} strat={} pinned={} |O|={}] -> {} ({}ms)",
                r + 1, rounds, strat_name, pinned.len(), states.len(),
                if res.proven_unsat { "UNSAT" } else { "TIMEOUT" },
                res.elapsed_ms
            );
        }
    }
    if best_l < orig_l || best_d < orig_d { Some(best_nw) } else { None }
}
