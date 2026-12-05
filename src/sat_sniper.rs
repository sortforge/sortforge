//! Native CaDiCaL 3.1.0 FFI + Windowed & Layer-Parallel CEGIS SAT Endgame Sniper.
//!
//! Two exact CEGIS synthesis engines directly in-process via `libcadical.a`:
//!   1. `snipe_window`: active-wire-pruned windowed synthesizer (repairs `fails <= 8` endgames
//!      or shrinks valid windows by 1+ CEs, with deterministic fixed-suffix Tseitin encoding,
//!      compact 2-clause frame axioms, exact unit-clause outputs, and commutation breaking).
//!   2. `snipe_depth_tail`: layer-parallel tail synthesizer (replaces the last `k` parallel
//!      layers with `k - 1` parallel layers under exact Sinz CE cardinality bounds).

use crate::avx2_eval::AvxCore;
use crate::network::{
    compute_depth, count_ops_ce, flatten_ops, full_wire_mask, save_json, sorted_target,
    split_layers, verify_independent, Mode, Op, CE,
};
use crate::prefix::compute_prefix_states;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

#[derive(Clone, Debug)]
pub struct SnipeResult {
    pub solved: bool,
    pub proven_unsat: bool,
    pub new_ops: Vec<Op>,
    pub cegis_rounds: usize,
    pub elapsed_ms: u64,
}

#[inline(always)]
fn eval_ops_u32(mut x: u32, ops: &[Op]) -> u32 {
    for &op in ops { x = op.apply_u32(x); }
    x
}

pub fn compute_active_tail_wires(n: usize, mode: Mode, states: &[u32], ops_pref: &[Op]) -> (u32, usize) {
    let (mut mask, mut uns) = (0u32, 0usize);
    let m = n >> 1;
    for &x in states {
        let y = eval_ops_u32(x, ops_pref);
        match mode {
            Mode::Sort => {
                let diff = y ^ sorted_target(n, y.count_ones() as usize);
                if diff != 0 {
                    uns += 1;
                    let (lo, hi) = (diff.trailing_zeros() as usize, 31 - diff.leading_zeros() as usize);
                    mask |= (((1u64 << (hi - lo + 1)) - 1) as u32) << lo;
                }
            }
            Mode::Median => {
                let bad = if (n & 1) == 1 { ((y >> m) & 1) != 0 } else { (((y >> (m - 1)) | (y >> m)) & 1) != 0 };
                if bad { uns += 1; mask |= full_wire_mask(n); }
            }
        }
    }
    (mask, uns)
}

#[inline]
fn close_sym_mask(n: usize, sym: bool, mut m: u32) -> u32 {
    if sym {
        let orig = m;
        for w in 0..n {
            if ((orig >> w) & 1) != 0 { m |= 1u32 << (n - 1 - w); }
        }
    }
    m
}

pub fn window_wire_neighborhood(n: usize, sym: bool, ops: &[Op], ws: usize, we: usize, fail_wires: u32, pad: usize) -> u32 {
    let mut wm = ops[ws..we].iter().fold(fail_wires, |acc, &op| acc | op.wire_mask());
    for _ in 0..pad { wm |= (wm << 1) | (wm >> 1); }
    close_sym_mask(n, sym, wm & full_wire_mask(n))
}

#[cfg(feature = "sat")]
mod ffi {
    use super::*;
    use crate::prefix::all_ops;
    use std::ffi::{c_void, CString};
    use std::time::{Duration, Instant};

    #[repr(C)]
    struct CCaDiCaL { _private: [u8; 0] }

    extern "C" {
        fn ccadical_init() -> *mut CCaDiCaL;
        fn ccadical_release(s: *mut CCaDiCaL);
        fn ccadical_add(s: *mut CCaDiCaL, lit: i32);
        fn ccadical_solve(s: *mut CCaDiCaL) -> i32;
        fn ccadical_val(s: *mut CCaDiCaL, lit: i32) -> i32;
        fn ccadical_set_option(s: *mut CCaDiCaL, name: *const i8, val: i32);
        fn ccadical_set_terminate(s: *mut CCaDiCaL, state: *mut c_void, term: extern "C" fn(*mut c_void) -> i32);
    }

    struct TermState {
        deadline: Instant,
        stop: Option<Arc<AtomicBool>>,
        ticks: u32,
    }

    extern "C" fn term_cb(state: *mut c_void) -> i32 {
        unsafe {
            let st = &mut *(state as *mut TermState);
            st.ticks = st.ticks.wrapping_add(1);
            if (st.ticks & 31) == 0 {
                if Instant::now() >= st.deadline { return 1; }
                if st.stop.as_ref().is_some_and(|f| f.load(Ordering::Relaxed)) { return 1; }
            }
            0
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum FLit { False, True, Lit(i32) }

    impl FLit {
        #[inline(always)]
        fn neg(self) -> Self {
            match self { Self::False => Self::True, Self::True => Self::False, Self::Lit(l) => Self::Lit(-l) }
        }
        #[inline(always)]
        fn from_bool(b: bool) -> Self { if b { Self::True } else { Self::False } }
    }

    struct SatSolver {
        raw: *mut CCaDiCaL,
        next_var: i32,
        _term: Box<TermState>,
    }

    impl SatSolver {
        fn new(timeout_ms: u64, stop: Option<Arc<AtomicBool>>) -> Self {
            unsafe {
                let raw = ccadical_init();
                let q = CString::new("quiet").unwrap();
                ccadical_set_option(raw, q.as_ptr(), 1);
                let mut term = Box::new(TermState {
                    deadline: Instant::now() + Duration::from_millis(timeout_ms.max(1)),
                    stop,
                    ticks: 0,
                });
                ccadical_set_terminate(raw, (&mut *term as *mut TermState) as *mut c_void, term_cb);
                Self { raw, next_var: 1, _term: term }
            }
        }

        #[inline(always)]
        fn new_var(&mut self) -> i32 { let v = self.next_var; self.next_var += 1; v }

        #[inline(always)]
        fn add_clause(&mut self, lits: &[i32]) {
            unsafe {
                for &l in lits { ccadical_add(self.raw, l); }
                ccadical_add(self.raw, 0);
            }
        }

        #[inline]
        fn add_fclause(&mut self, lits: &[FLit]) {
            if lits.contains(&FLit::True) { return; }
            unsafe {
                for &fl in lits { if let FLit::Lit(l) = fl { ccadical_add(self.raw, l); } }
                ccadical_add(self.raw, 0);
            }
        }

        /// Sinz sequential counter At-Most-K over `vars`.
        fn add_at_most_k(&mut self, vars: &[i32], k: usize) {
            let m = vars.len();
            if m <= k { return; }
            if k == 0 { for &v in vars { self.add_clause(&[-v]); } return; }
            if k == 1 && m <= 5 {
                for i in 0..m { for j in (i + 1)..m { self.add_clause(&[-vars[i], -vars[j]]); } }
                return;
            }
            let s: Vec<Vec<i32>> = (0..m - 1).map(|_| (0..k).map(|_| self.new_var()).collect()).collect();
            self.add_clause(&[-vars[0], s[0][0]]);
            for j in 1..k { self.add_clause(&[-s[0][j]]); }
            for i in 1..(m - 1) {
                self.add_clause(&[-vars[i], s[i][0]]);
                self.add_clause(&[-s[i - 1][0], s[i][0]]);
                for j in 1..k {
                    self.add_clause(&[-vars[i], -s[i - 1][j - 1], s[i][j]]);
                    self.add_clause(&[-s[i - 1][j], s[i][j]]);
                }
                self.add_clause(&[-vars[i], -s[i - 1][k - 1]]);
            }
            self.add_clause(&[-vars[m - 1], -s[m - 2][k - 1]]);
        }

        fn add_at_least_k(&mut self, vars: &[i32], k: usize) {
            if k == 0 { return; }
            if k > vars.len() { self.add_clause(&[]); return; }
            if k == 1 { self.add_clause(vars); return; }
            let negs: Vec<i32> = vars.iter().map(|&v| -v).collect();
            self.add_at_most_k(&negs, vars.len() - k);
        }

        fn solve(&mut self) -> i32 { unsafe { ccadical_solve(self.raw) } }
        #[inline(always)]
        fn val_true(&self, var: i32) -> bool { unsafe { ccadical_val(self.raw, var) > 0 } }
    }

    impl Drop for SatSolver {
        fn drop(&mut self) { unsafe { ccadical_release(self.raw); } }
    }

    fn encode_gated_ce(sat: &mut SatSolver, gate: i32, a: FLit, b: FLit, out_lo: FLit, out_hi: FLit) {
        let ng = FLit::Lit(-gate);
        sat.add_fclause(&[ng, out_lo.neg(), a]);
        sat.add_fclause(&[ng, out_lo.neg(), b]);
        sat.add_fclause(&[ng, a.neg(), b.neg(), out_lo]);
        sat.add_fclause(&[ng, a.neg(), out_hi]);
        sat.add_fclause(&[ng, b.neg(), out_hi]);
        sat.add_fclause(&[ng, out_hi.neg(), a, b]);
    }

    fn encode_det_ce(sat: &mut SatSolver, a: FLit, b: FLit) -> (FLit, FLit) {
        match (a, b) {
            (FLit::False, _) | (_, FLit::False) => (FLit::False, if a == FLit::False { b } else { a }),
            (FLit::True, _) | (_, FLit::True) => (if a == FLit::True { b } else { a }, FLit::True),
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

    /// Shared symbolic step encoder: compact 2-clause frame axioms + gated MIN/MAX for all ops in `pool`.
    fn encode_step_layer(
        sat: &mut SatSolver,
        n: usize,
        pool: &[Op],
        pool_mask: u32,
        touchers: &[Vec<usize>],
        gates: &[i32],
        cur: &[FLit],
    ) -> Vec<FLit> {
        let mut nxt = cur.to_vec();
        for w in 0..n {
            if ((pool_mask >> w) & 1) != 0 {
                nxt[w] = FLit::Lit(sat.new_var());
                let mut c1 = Vec::with_capacity(touchers[w].len() + 2);
                let mut c2 = Vec::with_capacity(touchers[w].len() + 2);
                c1.extend_from_slice(&[cur[w], nxt[w].neg()]);
                c2.extend_from_slice(&[cur[w].neg(), nxt[w]]);
                for &p in &touchers[w] {
                    let gl = FLit::Lit(gates[p]);
                    c1.push(gl);
                    c2.push(gl);
                }
                sat.add_fclause(&c1);
                sat.add_fclause(&c2);
            }
        }
        for (p, &op) in pool.iter().enumerate() {
            let (i0, j0) = (op.a.i as usize, op.a.j as usize);
            encode_gated_ce(sat, gates[p], cur[i0], cur[j0], nxt[i0], nxt[j0]);
            if op.a != op.b {
                let (i1, j1) = (op.b.i as usize, op.b.j as usize);
                encode_gated_ce(sat, gates[p], cur[i1], cur[j1], nxt[i1], nxt[j1]);
            }
        }
        nxt
    }

    fn add_output_units(sat: &mut SatSolver, n: usize, x_init: u32, check_kind: u8, out: &[FLit]) {
        match check_kind {
            0 => {
                let z = n - x_init.count_ones() as usize;
                for w in 0..z { sat.add_fclause(&[out[w].neg()]); }
                for w in z..n { sat.add_fclause(&[out[w]]); }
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
    }

    fn build_pool_meta(n: usize, pool: &[Op]) -> (u32, Vec<Vec<usize>>) {
        let (mut mask, mut touchers) = (0u32, vec![Vec::new(); n]);
        for (pi, &op) in pool.iter().enumerate() {
            let mut m = op.wire_mask();
            mask |= m;
            while m != 0 {
                let w = m.trailing_zeros() as usize;
                m &= m - 1;
                touchers[w].push(pi);
            }
        }
        (mask, touchers)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn snipe_window<const W: usize>(
        n: usize, sym: bool, eval: &AvxCore<W>, ops: &[Op],
        win_start: usize, win_end: usize, target_slots: usize, target_ce: usize,
        allowed_mask: u32, seeds: &[(u32, u8)], timeout_ms: u64, stop: Option<Arc<AtomicBool>>,
    ) -> SnipeResult {
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_millis(timeout_ms.max(1));
        let min_singles = (2 * target_slots).saturating_sub(target_ce);
        let only_singles = target_ce <= target_slots;

        let pool: Vec<Op> = all_ops(n, sym)
            .into_iter()
            .filter(|op| (op.wire_mask() & allowed_mask) == op.wire_mask() && !(sym && only_singles && op.nce() != 1))
            .collect();
        if pool.is_empty() || target_slots == 0 {
            return SnipeResult { solved: false, proven_unsat: true, new_ops: Vec::new(), cegis_rounds: 0, elapsed_ms: 0 };
        }
        let (pool_mask, touchers) = build_pool_meta(n, &pool);
        let p_len = pool.len();

        let mut sat = SatSolver::new(timeout_ms, stop);
        let sel: Vec<Vec<i32>> = (0..target_slots).map(|_| {
            let row: Vec<i32> = (0..p_len).map(|_| sat.new_var()).collect();
            sat.add_clause(&row);
            sat.add_at_most_k(&row, 1);
            row
        }).collect();

        if sym && min_singles > 0 && !only_singles {
            let singles: Vec<usize> = (0..p_len).filter(|&p| pool[p].nce() == 1).collect();
            if singles.is_empty() {
                return SnipeResult { solved: false, proven_unsat: true, new_ops: Vec::new(), cegis_rounds: 0, elapsed_ms: 0 };
            }
            let is_s: Vec<i32> = (0..target_slots).map(|t| {
                let sv = sat.new_var();
                let mut cl = vec![-sv];
                for &p in &singles { cl.push(sel[t][p]); sat.add_clause(&[-sel[t][p], sv]); }
                sat.add_clause(&cl);
                sv
            }).collect();
            sat.add_at_least_k(&is_s, min_singles);
        }

        // Symmetry breaking: no consecutive duplicates + disjoint commutation ordering
        for t in 0..(target_slots - 1) {
            for p in 0..p_len { sat.add_clause(&[-sel[t][p], -sel[t + 1][p]]); }
            if p_len <= 72 {
                for p in 0..p_len {
                    let mp = pool[p].wire_mask();
                    for q in 0..p {
                        if (mp & pool[q].wire_mask()) == 0 { sat.add_clause(&[-sel[t][p], -sel[t + 1][q]]); }
                    }
                }
            }
        }

        let (pref, suff) = (&ops[..win_start], &ops[win_end..]);
        let add_wit = |sat: &mut SatSolver, x: u32, ck: u8| {
            let v0 = eval_ops_u32(x, pref);
            let mut cur: Vec<FLit> = (0..n).map(|w| FLit::from_bool(((v0 >> w) & 1) != 0)).collect();
            for row in &sel {
                cur = encode_step_layer(sat, n, &pool, pool_mask, &touchers, row, &cur);
            }
            for &op in suff {
                let (i0, j0) = (op.a.i as usize, op.a.j as usize);
                let (lo, hi) = encode_det_ce(sat, cur[i0], cur[j0]);
                cur[i0] = lo; cur[j0] = hi;
                if op.a != op.b {
                    let (i1, j1) = (op.b.i as usize, op.b.j as usize);
                    let (lo2, hi2) = encode_det_ce(sat, cur[i1], cur[j1]);
                    cur[i1] = lo2; cur[j1] = hi2;
                }
            }
            add_output_units(sat, n, x, ck, &cur);
        };
        for &(x, ck) in seeds { add_wit(&mut sat, x, ck); }

        let (mut cand, mut rounds) = (Vec::with_capacity(ops.len() + target_slots), 0usize);
        while Instant::now() < deadline {
            rounds += 1;
            match sat.solve() {
                20 => return SnipeResult { solved: false, proven_unsat: true, new_ops: Vec::new(), cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 },
                10 => {
                    cand.clear();
                    cand.extend_from_slice(pref);
                    for row in &sel {
                        if let Some(p) = (0..p_len).find(|&p| sat.val_true(row[p])) { cand.push(pool[p]); }
                    }
                    cand.extend_from_slice(suff);
                    match eval.first_counterexample(&cand) {
                        None => return SnipeResult { solved: true, proven_unsat: false, new_ops: cand, cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 },
                        Some((xb, cb)) => add_wit(&mut sat, xb, cb),
                    }
                }
                _ => break,
            }
        }
        SnipeResult { solved: false, proven_unsat: false, new_ops: Vec::new(), cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn snipe_depth_tail<const W: usize>(
        n: usize, sym: bool, eval: &AvxCore<W>, num_layers: usize, max_ces: usize,
        allowed_mask: u32, seeds: &[(u32, u8)], timeout_ms: u64, stop: Option<Arc<AtomicBool>>,
    ) -> SnipeResult {
        let t0 = Instant::now();
        let deadline = t0 + Duration::from_millis(timeout_ms.max(1));
        let pool: Vec<Op> = all_ops(n, sym)
            .into_iter()
            .filter(|op| (op.wire_mask() & allowed_mask) == op.wire_mask())
            .collect();
        if pool.is_empty() || num_layers == 0 {
            return SnipeResult { solved: false, proven_unsat: true, new_ops: Vec::new(), cegis_rounds: 0, elapsed_ms: 0 };
        }
        let (pool_mask, touchers) = build_pool_meta(n, &pool);
        let p_len = pool.len();

        let mut sat = SatSolver::new(timeout_ms, stop);
        let use_op: Vec<Vec<i32>> = (0..num_layers).map(|_| (0..p_len).map(|_| sat.new_var()).collect()).collect();
        for ly in 0..num_layers {
            for t in &touchers {
                if t.len() > 1 {
                    let vars: Vec<i32> = t.iter().map(|&p| use_op[ly][p]).collect();
                    sat.add_at_most_k(&vars, 1);
                }
            }
            if ly > 0 {
                for p in 0..p_len { sat.add_clause(&[-use_op[ly - 1][p], -use_op[ly][p]]); }
            }
        }
        let mut weighted = Vec::with_capacity(num_layers * p_len * 2);
        for row in &use_op {
            for (p, &v) in row.iter().enumerate() {
                weighted.push(v);
                if pool[p].nce() == 2 { weighted.push(v); }
            }
        }
        sat.add_at_most_k(&weighted, max_ces);

        let add_wit = |sat: &mut SatSolver, x: u32, ck: u8| {
            let mut cur: Vec<FLit> = (0..n).map(|w| FLit::from_bool(((x >> w) & 1) != 0)).collect();
            for row in &use_op {
                cur = encode_step_layer(sat, n, &pool, pool_mask, &touchers, row, &cur);
            }
            add_output_units(sat, n, x, ck, &cur);
        };
        for &(x, ck) in seeds { add_wit(&mut sat, x, ck); }

        let (mut cand, mut rounds) = (Vec::new(), 0usize);
        while Instant::now() < deadline {
            rounds += 1;
            match sat.solve() {
                20 => return SnipeResult { solved: false, proven_unsat: true, new_ops: Vec::new(), cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 },
                10 => {
                    cand.clear();
                    for row in &use_op {
                        for p in 0..p_len { if sat.val_true(row[p]) { cand.push(pool[p]); } }
                    }
                    match eval.first_counterexample(&cand) {
                        None => return SnipeResult { solved: true, proven_unsat: false, new_ops: cand, cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 },
                        Some((xb, cb)) => add_wit(&mut sat, xb, cb),
                    }
                }
                _ => break,
            }
        }
        SnipeResult { solved: false, proven_unsat: false, new_ops: Vec::new(), cegis_rounds: rounds, elapsed_ms: t0.elapsed().as_millis() as u64 }
    }
}

#[cfg(feature = "sat")]
pub use ffi::{snipe_depth_tail, snipe_window};

#[cfg(not(feature = "sat"))]
#[allow(clippy::too_many_arguments)]
pub fn snipe_window<const W: usize>(
    _: usize, _: bool, _: &AvxCore<W>, _: &[Op], _: usize, _: usize, _: usize, _: usize, _: u32, _: &[(u32, u8)], _: u64, _: Option<Arc<AtomicBool>>,
) -> SnipeResult {
    SnipeResult { solved: false, proven_unsat: false, new_ops: Vec::new(), cegis_rounds: 0, elapsed_ms: 0 }
}

#[cfg(not(feature = "sat"))]
#[allow(clippy::too_many_arguments)]
pub fn snipe_depth_tail<const W: usize>(
    _: usize, _: bool, _: &AvxCore<W>, _: usize, _: usize, _: u32, _: &[(u32, u8)], _: u64, _: Option<Arc<AtomicBool>>,
) -> SnipeResult {
    SnipeResult { solved: false, proven_unsat: false, new_ops: Vec::new(), cegis_rounds: 0, elapsed_ms: 0 }
}

#[allow(clippy::too_many_arguments)]
pub fn run_snipe_sweep(
    n: usize, mode: Mode, sym: bool, prefix: &[CE], seed_ops: &[Op],
    s1: &[u32], s2: &[u32], threads: usize, per_job_ms: u64,
    out_dir: PathBuf, tag: String, depth_mode: bool, target_l_opt: Option<usize>,
) -> bool {
    if n <= 16 {
        run_snipe_w::<16>(n, mode, sym, prefix, seed_ops, s1, s2, threads, per_job_ms, out_dir, tag, depth_mode, target_l_opt)
    } else if n <= 24 {
        run_snipe_w::<24>(n, mode, sym, prefix, seed_ops, s1, s2, threads, per_job_ms, out_dir, tag, depth_mode, target_l_opt)
    } else {
        run_snipe_w::<32>(n, mode, sym, prefix, seed_ops, s1, s2, threads, per_job_ms, out_dir, tag, depth_mode, target_l_opt)
    }
}

#[allow(clippy::too_many_arguments)]
fn run_snipe_w<const W: usize>(
    n: usize, mode: Mode, sym: bool, prefix: &[CE], seed_ops: &[Op],
    s1: &[u32], s2: &[u32], threads: usize, per_job_ms: u64,
    out_dir: PathBuf, tag: String, depth_mode: bool, target_l_opt: Option<usize>,
) -> bool {
    let _ = std::fs::create_dir_all(&out_dir);
    let eval0 = AvxCore::<W>::new(n, mode, s1, s2);
    let failing = eval0.extract_failing_states(seed_ops, 32);
    let cur_l = count_ops_ce(prefix.len(), seed_ops);
    let full_nw = flatten_ops(prefix, seed_ops);
    let cur_d = compute_depth(&full_nw);
    let target_l = target_l_opt.unwrap_or_else(|| if failing.is_empty() { cur_l - 1 } else { cur_l });
    println!(
        "=== SORTFORGE SAT SNIPER: mode={:?} N={} sym={} L={} D={} fails={} -> TARGET_L={} depth={} {}ms threads={} ===",
        mode, n, sym, cur_l, cur_d, failing.len(), target_l, depth_mode, per_job_ms, threads
    );

    let (stop, solved) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicBool::new(false)));

    if depth_mode {
        let layers = Arc::new(split_layers(&full_nw));
        let d_tot = layers.len();
        let mut jobs = Vec::new();
        for k_old in 2..=6.min(d_tot - 1) {
            if sym { jobs.push((k_old, true)); }
            jobs.push((k_old, false));
        }
        let (jobs, next_j) = (Arc::new(jobs), Arc::new(AtomicUsize::new(0)));
        let handles: Vec<_> = (0..threads.min(jobs.len())).map(|tid| {
            let (jobs, next_j, layers, stop, solved, out_dir, tag) =
                (Arc::clone(&jobs), Arc::clone(&next_j), Arc::clone(&layers), Arc::clone(&stop), Arc::clone(&solved), out_dir.clone(), tag.clone());
            thread::spawn(move || while !stop.load(Ordering::Relaxed) {
                let ji = next_j.fetch_add(1, Ordering::Relaxed);
                if ji >= jobs.len() { break; }
                let (k_old, use_sym) = jobs[ji];
                let pref_nw: Vec<CE> = layers[..(d_tot - k_old)].iter().flatten().copied().collect();
                let max_ce = target_l.saturating_sub(pref_nw.len());
                let (ps1, ps2) = compute_prefix_states(n, mode, use_sym, &pref_nw);
                let ev = AvxCore::<W>::new(n, mode, &ps1, &ps2);
                let (act, _) = compute_active_tail_wires(n, mode, &ps1, &[]);
                let wm = if act == 0 || mode == Mode::Median { full_wire_mask(n) } else { close_sym_mask(n, use_sym, act) };
                let k0 = match mode { Mode::Sort => 0, Mode::Median => 1 };
                let mut seeds: Vec<(u32, u8)> = (0..ps1.len().min(12)).map(|k| (ps1[k * ps1.len() / 12.min(ps1.len())], k0)).collect();
                seeds.extend((0..ps2.len().min(4)).map(|k| (ps2[k * ps2.len() / 4.min(ps2.len())], 2)));

                let res = snipe_depth_tail(n, use_sym, &ev, k_old - 1, max_ce, wm, &seeds, per_job_ms, Some(Arc::clone(&stop)));
                println!("  [T{} DEPTH k={}->{} sym={} |O|={} maxCE={}] solved={} unsat={} rounds={} ({}ms)",
                    tid, k_old, k_old - 1, use_sym, ps1.len(), max_ce, res.solved, res.proven_unsat, res.cegis_rounds, res.elapsed_ms);
                if res.solved {
                    let nw = flatten_ops(&pref_nw, &res.new_ops);
                    if matches!(verify_independent(n, mode, &nw), Ok(false)) { eprintln!("BUG: depth SAT failed verify!"); continue; }
                    let fname = format!("{}_SNIPE_DEPTH_N{}_L{}_D{}.json", tag, n, nw.len(), compute_depth(&nw));
                    save_json(out_dir.join(&fname), n, &nw);
                    println!("  ****** [T{}] DEPTH-SAT CRACKED ({}, {}) -> {} ******", tid, nw.len(), compute_depth(&nw), fname);
                    solved.store(true, Ordering::Relaxed);
                    stop.store(true, Ordering::Relaxed);
                }
            })
        }).collect();
        for h in handles { h.join().unwrap(); }
        return solved.load(Ordering::Relaxed);
    }

    /// Exact topological forward-cone extraction from `start_idx` seeded by `seed_mask`.
    /// Non-intersecting ops commute before the cone with 100% identical semantics.
    fn extract_forward_cone(ops: &[Op], start_idx: usize, seed_mask: u32) -> (Vec<Op>, usize, u32) {
        let mut cone_mask = seed_mask;
        let mut fixed = Vec::with_capacity(ops.len());
        let mut cone = Vec::new();
        fixed.extend_from_slice(&ops[..start_idx]);
        for &op in &ops[start_idx..] {
            let m = op.wire_mask();
            if (m & cone_mask) != 0 {
                cone_mask |= m;
                cone.push(op);
            } else {
                fixed.push(op);
            }
        }
        let ws = fixed.len();
        fixed.extend_from_slice(&cone);
        (fixed, ws, cone_mask)
    }

    struct WinJob {
        ws: usize,
        we: usize,
        slots: usize,
        ce: usize,
        wm: u32,
        ops_override: Option<Vec<Op>>,
        desc: String,
    }
    let mut jobs = Vec::new();
    let m = seed_ops.len();
    if !failing.is_empty() {
        let mut fwm = 0u32;
        for &(x, _) in &failing {
            let y = eval_ops_u32(x, seed_ops);
            fwm |= if mode == Mode::Sort { y ^ sorted_target(n, y.count_ones() as usize) } else { (1 << (n >> 1)) | (1 << ((n >> 1).saturating_sub(1))) };
        }
        // 1. Multi-layer witness-cone jobs FIRST (highest leverage on F=1..5 near-records!)
        let mut seen_cones = std::collections::HashSet::<(usize, u32)>::new();
        let mut seed_masks = vec![close_sym_mask(n, sym, fwm)];
        // Also widen fwm by +-1 adjacent wire
        let wide = fwm | ((fwm << 1) & full_wire_mask(n)) | (fwm >> 1);
        seed_masks.push(close_sym_mask(n, sym, wide));
        for &sm in &seed_masks {
            if sm == 0 { continue; }
            for step_back in (4..=m.min(60)).step_by(3) {
                let start = m - step_back;
                let (reord, ws, cm) = extract_forward_cone(seed_ops, start, sm);
                let clen = m - ws;
                if clen < 3 || clen > 11 || cm.count_ones() > 16 { continue; }
                let wm = close_sym_mask(n, sym, cm);
                if wm.count_ones() > 16 || !seen_cones.insert((clen, wm)) { continue; }
                let old_ce = count_ops_ce(0, &reord[ws..m]);
                jobs.push(WinJob {
                    ws, we: m, slots: clen, ce: old_ce, wm, ops_override: Some(reord),
                    desc: format!("cone[@{} {}ops/{}CE ({}w)]", start, clen, old_ce, wm.count_ones()),
                });
            }
        }
        // 2. Contiguous tail windows
        for wlen in 3..=8.min(m) {
            let ws = m - wlen;
            let old_ce = count_ops_ce(0, &seed_ops[ws..m]);
            let (act, _) = compute_active_tail_wires(n, mode, s1, &seed_ops[..ws]);
            let wm = if mode == Mode::Sort && act != 0 { close_sym_mask(n, sym, act) } else { window_wire_neighborhood(n, sym, seed_ops, ws, m, fwm, 1) };
            jobs.push(WinJob { ws, we: m, slots: wlen, ce: old_ce, wm, ops_override: None, desc: format!("tail[{}..{}] {}ops/{}CE ({}w)", ws, m, wlen, old_ce, wm.count_ones()) });
            if sym && old_ce >= wlen + 1 {
                jobs.push(WinJob { ws, we: m, slots: wlen + 1, ce: old_ce, wm, ops_override: None, desc: format!("tail[{}..{}] {}ops/{}CE+1s ({}w)", ws, m, wlen + 1, old_ce, wm.count_ones()) });
            }
        }
        for wlen in [4usize, 5, 6] {
            if wlen >= m { continue; }
            let mut ws = m.saturating_sub(wlen + 1);
            loop {
                let we = (ws + wlen).min(m);
                let wm = window_wire_neighborhood(n, sym, seed_ops, ws, we, fwm, 0);
                if wm.count_ones() <= 18 {
                    let old_ce = count_ops_ce(0, &seed_ops[ws..we]);
                    jobs.push(WinJob { ws, we, slots: we - ws, ce: old_ce, wm, ops_override: None, desc: format!("mid[{}..{}] {}ops/{}CE ({}w)", ws, we, we - ws, old_ce, wm.count_ones()) });
                }
                if ws == 0 { break; }
                ws = ws.saturating_sub((wlen / 2).max(1));
            }
        }
    } else {
        let drop_ce = cur_l.saturating_sub(target_l).max(1);
        // 1. Multi-layer forward-cone shrink jobs across the last 50% of tail
        let mut seen_cones = std::collections::HashSet::<(usize, u32)>::new();
        for step_back in (6..=m.min(48)).step_by(4) {
            let start = m - step_back;
            for w in 0..(n - 1) {
                if sym && w >= n / 2 { continue; }
                let sm = close_sym_mask(n, sym, (1u32 << w) | (1u32 << (w + 1)));
                let (reord, ws, cm) = extract_forward_cone(seed_ops, start, sm);
                let clen = m - ws;
                let old_ce = count_ops_ce(0, &reord[ws..m]);
                if clen < 4 || clen > 10 || old_ce <= drop_ce + 2 || old_ce > 12 { continue; }
                let wm = close_sym_mask(n, sym, cm);
                if wm.count_ones() > 14 || !seen_cones.insert((old_ce, wm)) { continue; }
                let tgt = old_ce - drop_ce;
                let sl = if sym { (tgt + 1) / 2 } else { tgt };
                jobs.push(WinJob {
                    ws, we: m, slots: sl, ce: tgt, wm, ops_override: Some(reord),
                    desc: format!("cone[@{} {}->{}CE {}s ({}w)]", start, old_ce, tgt, sl, wm.count_ones()),
                });
                if jobs.len() >= 48 { break; }
            }
            if jobs.len() >= 48 { break; }
        }
        // 2. Contiguous tail shrink windows
        for wlen in 3..=10.min(m) {
            let ws = m - wlen;
            let old_ce = count_ops_ce(0, &seed_ops[ws..m]);
            if old_ce <= drop_ce { continue; }
            let tgt = old_ce - drop_ce;
            let (act, uns) = compute_active_tail_wires(n, mode, s1, &seed_ops[..ws]);
            let wm = if mode == Mode::Sort && act != 0 { close_sym_mask(n, sym, act) } else { window_wire_neighborhood(n, sym, seed_ops, ws, m, 0, 1) };
            let min_s = if sym { (tgt + 1) / 2 } else { tgt };
            let max_s = if sym { (min_s + 2).min(tgt) } else { tgt };
            for sl in min_s..=max_s {
                jobs.push(WinJob { ws, we: m, slots: sl, ce: tgt, wm, ops_override: None, desc: format!("tail[{}..{}] {}->{}CE {}s ({}w, {}u)", ws, m, old_ce, tgt, sl, wm.count_ones(), uns) });
            }
        }
        for wlen in [4usize, 5, 6] {
            if wlen >= m { continue; }
            let mut ws = m.saturating_sub(wlen + 1);
            loop {
                let we = (ws + wlen).min(m);
                let old_ce = count_ops_ce(0, &seed_ops[ws..we]);
                let wm = window_wire_neighborhood(n, sym, seed_ops, ws, we, 0, 0);
                if old_ce > drop_ce && wm.count_ones() <= 16 {
                    let tgt = old_ce - drop_ce;
                    let sl = if sym { (tgt + 1) / 2 } else { tgt };
                    jobs.push(WinJob { ws, we, slots: sl, ce: tgt, wm, ops_override: None, desc: format!("mid[{}..{}] {}->{}CE {}s ({}w)", ws, we, old_ce, tgt, sl, wm.count_ones()) });
                }
                if ws == 0 { break; }
                ws = ws.saturating_sub(2);
            }
        }
    }

    println!("  [WINDOW-SAT] Scheduled {} surgical CaDiCaL window jobs", jobs.len());
    let (jobs, next_j) = (Arc::new(jobs), Arc::new(AtomicUsize::new(0)));
    let (seed_a, pref_a, s1_a, s2_a, wits_a) =
        (Arc::new(seed_ops.to_vec()), Arc::new(prefix.to_vec()), Arc::new(s1.to_vec()), Arc::new(s2.to_vec()), Arc::new(failing));

    let handles: Vec<_> = (0..threads.min(jobs.len().max(1))).map(|tid| {
        let (jobs, next_j, seed_a, pref_a, s1_a, s2_a, wits_a, stop, solved, out_dir, tag) = (
            Arc::clone(&jobs), Arc::clone(&next_j), Arc::clone(&seed_a), Arc::clone(&pref_a),
            Arc::clone(&s1_a), Arc::clone(&s2_a), Arc::clone(&wits_a), Arc::clone(&stop),
            Arc::clone(&solved), out_dir.clone(), tag.clone(),
        );
        thread::spawn(move || {
            let eval = AvxCore::<W>::new(n, mode, &s1_a, &s2_a);
            let k0 = match mode { Mode::Sort => 0, Mode::Median => 1 };
            while !stop.load(Ordering::Relaxed) {
                let ji = next_j.fetch_add(1, Ordering::Relaxed);
                if ji >= jobs.len() { break; }
                let job = &jobs[ji];
                let base_ops: &[Op] = job.ops_override.as_deref().unwrap_or(&seed_a);
                let mut wits = (*wits_a).clone();
                if wits.len() < 16 && !s1_a.is_empty() {
                    let step = (s1_a.len() / 16).max(1);
                    for idx in (0..s1_a.len()).step_by(step) {
                        let x = s1_a[idx];
                        if wits.iter().any(|&(w, _)| w == x) { continue; }
                        let y = eval_ops_u32(x, &base_ops[..job.ws]);
                        if mode == Mode::Median || y != sorted_target(n, y.count_ones() as usize) {
                            wits.push((x, k0));
                            if wits.len() >= 16 { break; }
                        }
                    }
                }
                let res = snipe_window(n, sym, &eval, base_ops, job.ws, job.we, job.slots, job.ce, job.wm, &wits, per_job_ms, Some(Arc::clone(&stop)));
                let st = if res.solved { "SOLVED!!" } else if res.proven_unsat { "UNSAT" } else { "TIMEOUT" };
                println!("  [T{} #{:02} {}] {} (rounds={}, {}ms)", tid, ji, job.desc, st, res.cegis_rounds, res.elapsed_ms);
                if res.solved {
                    let nw = flatten_ops(&pref_a, &res.new_ops);
                    if matches!(verify_independent(n, mode, &nw), Ok(false)) { eprintln!("BUG: window SAT failed verify!"); continue; }
                    let fname = format!("{}_SNIPED_N{}_L{}_D{}.json", tag, n, nw.len(), compute_depth(&nw));
                    save_json(out_dir.join(&fname), n, &nw);
                    println!("  ****** [T{}] SAT SNIPER CRACKED ({}, {}) -> {} ******", tid, nw.len(), compute_depth(&nw), fname);
                    solved.store(true, Ordering::Relaxed);
                    stop.store(true, Ordering::Relaxed);
                }
            }
        })
    }).collect();
    for h in handles { h.join().unwrap(); }
    solved.load(Ordering::Relaxed)
}
