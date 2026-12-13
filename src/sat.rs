//! Single source of truth for in-process CaDiCaL 3.1.0 C FFI, constant-folding literals (`FLit`),
//! incremental Sinz cardinality counters, and exact Sort/Median Tseitin verification (`N <= 64`).

use crate::network::{Mode, CE};

#[cfg(feature = "sat")]
mod imp {
    use super::*;
    use std::ffi::{c_int, c_void};
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    #[repr(C)]
    struct CCaDiCaL {
        _private: [u8; 0],
    }

    extern "C" {
        fn ccadical_init() -> *mut CCaDiCaL;
        fn ccadical_release(ptr: *mut CCaDiCaL);
        fn ccadical_add(ptr: *mut CCaDiCaL, lit: c_int);
        fn ccadical_solve(ptr: *mut CCaDiCaL) -> c_int;
        fn ccadical_val(ptr: *mut CCaDiCaL, lit: c_int) -> c_int;
        fn ccadical_set_terminate(
            ptr: *mut CCaDiCaL,
            state: *mut c_void,
            cb: extern "C" fn(*mut c_void) -> c_int,
        );
        fn ccadical_set_option(ptr: *mut CCaDiCaL, name: *const std::ffi::c_char, val: c_int);
        fn ccadical_trace_proof(
            ptr: *mut CCaDiCaL,
            file: *mut c_void,
            name: *const std::ffi::c_char,
        ) -> c_int;
        fn ccadical_close_proof(ptr: *mut CCaDiCaL);
        fn fopen(path: *const std::ffi::c_char, mode: *const std::ffi::c_char) -> *mut c_void;
        fn fclose(file: *mut c_void) -> c_int;
    }

    struct TermState {
        deadline: Instant,
        stop: Option<Arc<AtomicBool>>,
    }

    extern "C" fn term_cb(state: *mut c_void) -> c_int {
        let ts = unsafe { &*(state as *const TermState) };
        if ts
            .stop
            .as_ref()
            .is_some_and(|s| s.load(Ordering::Relaxed))
            || Instant::now() >= ts.deadline
        {
            1
        } else {
            0
        }
    }

    /// Constant-folding SAT literal.
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum FLit {
        False,
        True,
        Lit(i32),
    }

    impl FLit {
        #[inline(always)]
        pub fn neg(self) -> Self {
            match self {
                FLit::False => FLit::True,
                FLit::True => FLit::False,
                FLit::Lit(l) => FLit::Lit(-l),
            }
        }
    }

    #[cfg(feature = "kissat")]
    #[repr(C)]
    struct CKissat {
        _private: [u8; 0],
    }

    #[cfg(feature = "kissat")]
    extern "C" {
        fn kissat_init() -> *mut CKissat;
        fn kissat_release(ptr: *mut CKissat);
        fn kissat_add(ptr: *mut CKissat, lit: c_int);
        fn kissat_solve(ptr: *mut CKissat) -> c_int;
        fn kissat_terminate(ptr: *mut CKissat);
        fn kissat_value(ptr: *mut CKissat, lit: c_int) -> c_int;
        fn kissat_set_terminate(
            ptr: *mut CKissat,
            state: *mut c_void,
            cb: extern "C" fn(*mut c_void) -> c_int,
        );
        fn kissat_set_configuration(ptr: *mut CKissat, name: *const std::ffi::c_char) -> c_int;
        fn kissat_set_option(ptr: *mut CKissat, name: *const std::ffi::c_char, val: c_int)
            -> c_int;
    }

    enum RawSolver {
        CaDiCaL(*mut CCaDiCaL),
        #[cfg(feature = "kissat")]
        Kissat(*mut CKissat),
    }

    pub struct Sat {
        raw: RawSolver,
        nvars: i32,
        term: Box<TermState>,
        solved_once: bool,
        proof_file: *mut c_void,
        cnf_path: Option<std::path::PathBuf>,
        cnf_clauses: Vec<Vec<i32>>,
    }

    impl Sat {
        pub fn new(timeout_ms: u64) -> Self {
            let raw = unsafe { ccadical_init() };
            let mut term = Box::new(TermState {
                deadline: Instant::now() + Duration::from_millis(timeout_ms),
                stop: None,
            });
            unsafe {
                ccadical_set_terminate(
                    raw,
                    (&mut *term as *mut TermState) as *mut c_void,
                    term_cb,
                );
            }
            Self {
                raw: RawSolver::CaDiCaL(raw),
                nvars: 0,
                term,
                solved_once: false,
                proof_file: std::ptr::null_mut(),
                cnf_path: None,
                cnf_clauses: Vec::new(),
            }
        }

        /// One-shot UNSAT-tuned solver: uses Kissat `--plain` when the `kissat` feature is enabled
        /// and no DRAT trace is requested, otherwise CaDiCaL `--unsat`.
        pub fn new_unsat_oneshot(timeout_ms: u64, want_drat: bool) -> Self {
            #[cfg(feature = "kissat")]
            if !want_drat {
                return Self::new_kissat(timeout_ms, "plain");
            }
            let _ = want_drat;
            let mut s = Self::new(timeout_ms);
            s.set_unsat_mode();
            s
        }

        /// Kissat solver with named configuration (`"sat"`, `"default"`, `"unsat"`, `"plain"`).
        /// Falls back to CaDiCaL if the `kissat` feature is not compiled in.
        pub fn new_kissat(timeout_ms: u64, config: &str) -> Self {
            #[cfg(feature = "kissat")]
            {
                let raw = unsafe { kissat_init() };
                let mut term = Box::new(TermState {
                    deadline: Instant::now() + Duration::from_millis(timeout_ms),
                    stop: None,
                });
                let c_cfg = std::ffi::CString::new(config).unwrap_or_else(|_| {
                    std::ffi::CString::new("default").expect("valid cstr")
                });
                unsafe {
                    kissat_set_configuration(raw, c_cfg.as_ptr());
                    kissat_set_option(raw, c"quiet".as_ptr(), 1);
                    kissat_set_terminate(
                        raw,
                        (&mut *term as *mut TermState) as *mut c_void,
                        term_cb,
                    );
                }
                Self {
                    raw: RawSolver::Kissat(raw),
                    nvars: 0,
                    term,
                    solved_once: false,
                    proof_file: std::ptr::null_mut(),
                    cnf_path: None,
                    cnf_clauses: Vec::new(),
                }
            }
            #[cfg(not(feature = "kissat"))]
            {
                let _ = config;
                Self::new(timeout_ms)
            }
        }

        pub fn set_stop_flag(&mut self, stop: Arc<AtomicBool>) {
            self.term.stop = Some(stop);
        }

        pub fn set_unsat_mode(&mut self) {
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe {
                    ccadical_set_option(raw, c"stabilize".as_ptr(), 0);
                    ccadical_set_option(raw, c"walk".as_ptr(), 0);
                },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(_) => {}
            }
        }

        pub fn enable_drat_proof(&mut self, path: &std::path::Path) -> bool {
            #[allow(clippy::infallible_destructuring_match)]
            let raw = match self.raw {
                RawSolver::CaDiCaL(r) => r,
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(_) => return false,
            };
            let Ok(cpath) = std::ffi::CString::new(path.to_string_lossy().as_bytes()) else {
                return false;
            };
            let cmode = c"wb";
            let fp = unsafe { fopen(cpath.as_ptr(), cmode.as_ptr()) };
            if fp.is_null() {
                return false;
            }
            let ok = unsafe {
                ccadical_set_option(raw, c"binary".as_ptr(), 0);
                ccadical_trace_proof(raw, fp, cpath.as_ptr()) != 0
            };
            if !ok {
                unsafe {
                    fclose(fp);
                }
                return false;
            }
            self.proof_file = fp;
            let mut cnf_p = path.to_path_buf();
            cnf_p.set_extension("cnf");
            self.cnf_path = Some(cnf_p);
            true
        }

        pub fn close_drat_proof(&mut self) {
            if !self.proof_file.is_null() {
                match self.raw {
                    RawSolver::CaDiCaL(raw) => unsafe {
                        ccadical_close_proof(raw);
                    },
                    #[cfg(feature = "kissat")]
                    RawSolver::Kissat(_) => {}
                }
                unsafe {
                    fclose(self.proof_file);
                }
                self.proof_file = std::ptr::null_mut();
            }
            if let Some(ref cnf_p) = self.cnf_path.take() {
                use std::io::Write;
                if let Ok(f) = std::fs::File::create(cnf_p) {
                    let mut w = std::io::BufWriter::new(f);
                    let _ = writeln!(w, "p cnf {} {}", self.nvars, self.cnf_clauses.len());
                    for cl in &self.cnf_clauses {
                        for &l in cl {
                            let _ = write!(w, "{l} ");
                        }
                        let _ = writeln!(w, "0");
                    }
                }
                self.cnf_clauses.clear();
            }
        }

        pub fn set_timeout_ms(&mut self, timeout_ms: u64) {
            self.term.deadline = Instant::now() + Duration::from_millis(timeout_ms);
        }

        pub fn set_seed(&mut self, seed: u64) {
            let s = (seed & 0x7fff_ffff) as c_int;
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe {
                    ccadical_set_option(raw, c"seed".as_ptr(), s);
                },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => unsafe {
                    kissat_set_option(raw, c"seed".as_ptr(), s);
                },
            }
        }

        #[inline(always)]
        pub fn new_var(&mut self) -> i32 {
            self.nvars += 1;
            self.nvars
        }

        #[inline(always)]
        pub fn add_clause(&mut self, lits: &[i32]) {
            if self.cnf_path.is_some() {
                self.cnf_clauses.push(lits.to_vec());
            }
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe {
                    for &l in lits {
                        ccadical_add(raw, l);
                    }
                    ccadical_add(raw, 0);
                },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => {
                    assert!(
                        !self.solved_once,
                        "Kissat is strictly one-shot and does not support incremental add_clause"
                    );
                    unsafe {
                        for &l in lits {
                            kissat_add(raw, l);
                        }
                        kissat_add(raw, 0);
                    }
                }
            }
        }

        #[inline(always)]
        pub fn add_fclause(&mut self, lits: &[FLit]) {
            if lits.contains(&FLit::True) {
                return;
            }
            if self.cnf_path.is_some() {
                let mut cl = Vec::with_capacity(lits.len());
                for &fl in lits {
                    if let FLit::Lit(l) = fl {
                        cl.push(l);
                    }
                }
                self.cnf_clauses.push(cl);
            }
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe {
                    for &fl in lits {
                        if let FLit::Lit(l) = fl {
                            ccadical_add(raw, l);
                        }
                    }
                    ccadical_add(raw, 0);
                },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => {
                    assert!(
                        !self.solved_once,
                        "Kissat is strictly one-shot and does not support incremental add_fclause"
                    );
                    unsafe {
                        for &fl in lits {
                            if let FLit::Lit(l) = fl {
                                kissat_add(raw, l);
                            }
                        }
                        kissat_add(raw, 0);
                    }
                }
            }
        }

        #[inline(always)]
        pub fn solve(&mut self) -> i32 {
            match self.raw {
                RawSolver::CaDiCaL(raw) => {
                    self.solved_once = true;
                    unsafe { ccadical_solve(raw) }
                }
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => {
                    assert!(
                        !self.solved_once,
                        "Kissat is strictly one-shot and does not support incremental solve"
                    );
                    self.solved_once = true;
                    let dl = self.term.deadline;
                    let stop_flag = self.term.stop.clone();
                    if Instant::now() >= dl
                        || stop_flag
                            .as_ref()
                            .is_some_and(|s| s.load(Ordering::Relaxed))
                    {
                        return 0;
                    }
                    let raw_addr = raw as usize;
                    let done = Arc::new((std::sync::Mutex::new(false), std::sync::Condvar::new()));
                    let done_w = done.clone();
                    let handle = std::thread::spawn(move || {
                        let (lock, cv) = &*done_w;
                        let mut finished = lock.lock().unwrap();
                        while !*finished {
                            let now = Instant::now();
                            let stopped = stop_flag
                                .as_ref()
                                .is_some_and(|s| s.load(Ordering::Relaxed));
                            if now >= dl || stopped {
                                unsafe {
                                    kissat_terminate(raw_addr as *mut CKissat);
                                }
                                break;
                            }
                            let wait_dur = if stop_flag.is_some() {
                                (dl - now).min(Duration::from_millis(50))
                            } else {
                                dl - now
                            };
                            let (g, _) = cv.wait_timeout(finished, wait_dur).unwrap();
                            finished = g;
                        }
                    });
                    let res = unsafe { kissat_solve(raw) };
                    {
                        let (lock, cv) = &*done;
                        *lock.lock().unwrap() = true;
                        cv.notify_one();
                    }
                    let _ = handle.join();
                    res
                }
            }
        }

        #[inline(always)]
        pub fn val_true(&self, var: i32) -> bool {
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe { ccadical_val(raw, var) > 0 },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => unsafe { kissat_value(raw, var) > 0 },
            }
        }

        /// Encode `sum(vars) <= 1` using pairwise clauses for small `m` and a Sinz sequential
        /// counter (`O(m)` clauses) for larger `m`.
        pub fn encode_at_most_one(&mut self, vars: &[i32]) {
            let m = vars.len();
            if m <= 1 {
                return;
            }
            if m <= 8 {
                for a in 0..m {
                    for b in (a + 1)..m {
                        self.add_clause(&[-vars[a], -vars[b]]);
                    }
                }
            } else {
                let mut sp = self.new_var();
                self.add_clause(&[-vars[0], sp]);
                for &vk in &vars[1..(m - 1)] {
                    let sc = self.new_var();
                    self.add_clause(&[-vk, sc]);
                    self.add_clause(&[-sp, sc]);
                    self.add_clause(&[-vk, -sp]);
                    sp = sc;
                }
                self.add_clause(&[-vars[m - 1], -sp]);
            }
        }

        /// Encode `sum(vars) == 1`.
        pub fn encode_exactly_one(&mut self, vars: &[i32]) {
            self.add_clause(vars);
            self.encode_at_most_one(vars);
        }

        /// Incremental triangular Sinz Sequential Counter up to `k_max`.
        /// Returns final column `col` where `col[j]` means `sum(vars) >= j + 1`.
        pub fn build_sinz_counter(&mut self, vars: &[i32], k_max: usize) -> Vec<i32> {
            let m = vars.len();
            if m == 0 || k_max == 0 {
                return Vec::new();
            }
            let k = k_max.min(m);
            let mut prev = vec![self.new_var()];
            self.add_clause(&[-vars[0], prev[0]]);
            for (idx, &v) in vars.iter().enumerate().skip(1) {
                let cur_len = (idx + 1).min(k);
                let cur: Vec<i32> = (0..cur_len).map(|_| self.new_var()).collect();
                self.add_clause(&[-v, cur[0]]);
                self.add_clause(&[-prev[0], cur[0]]);
                for j in 1..cur_len {
                    self.add_clause(&[-v, -prev[j - 1], cur[j]]);
                    if j < prev.len() {
                        self.add_clause(&[-prev[j], cur[j]]);
                    }
                }
                prev = cur;
            }
            prev
        }

        /// Encode `cond -> (o0, o1, o2) == sort3(a, b, c)` (14 CNF clauses, constant-folding).
        #[allow(clippy::too_many_arguments)]
        pub fn encode_imp_sort3(
            &mut self,
            cond: FLit,
            a: FLit,
            b: FLit,
            c: FLit,
            o0: FLit,
            o1: FLit,
            o2: FLit,
        ) {
            let cn = cond.neg();
            // o0 == a & b & c
            self.add_fclause(&[cn, o0.neg(), a]);
            self.add_fclause(&[cn, o0.neg(), b]);
            self.add_fclause(&[cn, o0.neg(), c]);
            self.add_fclause(&[cn, o0, a.neg(), b.neg(), c.neg()]);
            // o2 == a | b | c
            self.add_fclause(&[cn, o2, a.neg()]);
            self.add_fclause(&[cn, o2, b.neg()]);
            self.add_fclause(&[cn, o2, c.neg()]);
            self.add_fclause(&[cn, o2.neg(), a, b, c]);
            // o1 == maj3(a, b, c)
            self.add_fclause(&[cn, o1, a.neg(), b.neg()]);
            self.add_fclause(&[cn, o1, a.neg(), c.neg()]);
            self.add_fclause(&[cn, o1, b.neg(), c.neg()]);
            self.add_fclause(&[cn, o1.neg(), a, b]);
            self.add_fclause(&[cn, o1.neg(), a, c]);
            self.add_fclause(&[cn, o1.neg(), b, c]);
        }

        /// Encode `a -> (b == (c | d))`.
        #[inline(always)]
        pub fn encode_imp_or(&mut self, a: FLit, b: FLit, c: FLit, d: FLit) {
            self.add_fclause(&[a.neg(), b, c.neg()]);
            self.add_fclause(&[a.neg(), b, d.neg()]);
            self.add_fclause(&[a.neg(), b.neg(), c, d]);
        }

        /// Encode `a -> (b == (c & d))`.
        #[inline(always)]
        pub fn encode_imp_and(&mut self, a: FLit, b: FLit, c: FLit, d: FLit) {
            self.add_fclause(&[a.neg(), b.neg(), c]);
            self.add_fclause(&[a.neg(), b.neg(), d]);
            self.add_fclause(&[a.neg(), b, c.neg(), d.neg()]);
        }

        /// Encode `cond -> (a == b)`.
        #[inline(always)]
        pub fn encode_imp_eq(&mut self, cond: FLit, a: FLit, b: FLit) {
            self.add_fclause(&[cond.neg(), a.neg(), b]);
            self.add_fclause(&[cond.neg(), a, b.neg()]);
        }

        /// Constant-folding Tseitin conjunction `a & b`.
        #[inline(always)]
        pub fn mk_and(&mut self, a: FLit, b: FLit) -> FLit {
            match (a, b) {
                (FLit::False, _) | (_, FLit::False) => FLit::False,
                (FLit::True, y) | (y, FLit::True) => y,
                (x, y) if x == y => x,
                _ => {
                    let v = FLit::Lit(self.new_var());
                    self.add_fclause(&[v.neg(), a]);
                    self.add_fclause(&[v.neg(), b]);
                    self.add_fclause(&[v, a.neg(), b.neg()]);
                    v
                }
            }
        }

        /// Constant-folding Tseitin disjunction `a | b`.
        #[inline(always)]
        pub fn mk_or(&mut self, a: FLit, b: FLit) -> FLit {
            match (a, b) {
                (FLit::True, _) | (_, FLit::True) => FLit::True,
                (FLit::False, y) | (y, FLit::False) => y,
                (x, y) if x == y => x,
                _ => {
                    let v = FLit::Lit(self.new_var());
                    self.add_fclause(&[v, a.neg()]);
                    self.add_fclause(&[v, b.neg()]);
                    self.add_fclause(&[v.neg(), a, b]);
                    v
                }
            }
        }

        /// Enforce `sum(vars) <= k` via the incremental Sinz sequential counter.
        pub fn encode_at_most_k(&mut self, vars: &[i32], k: usize) {
            if k >= vars.len() {
                return;
            }
            if k == 0 {
                for &v in vars {
                    self.add_clause(&[-v]);
                }
                return;
            }
            let col = self.build_sinz_counter(vars, k + 1);
            if col.len() > k {
                self.add_clause(&[-col[k]]);
            }
        }

        fn encode_network(&mut self, n: usize, nw: &[CE]) -> (Vec<i32>, Vec<i32>) {
            let inputs: Vec<i32> = (0..n).map(|_| self.new_var()).collect();
            let mut wires = inputs.clone();
            for &ce in nw {
                let (a, b) = (wires[ce.i as usize], wires[ce.j as usize]);
                if a == b {
                    continue;
                }
                let (lo, hi) = (self.new_var(), self.new_var());
                self.add_clause(&[-lo, a]);
                self.add_clause(&[-lo, b]);
                self.add_clause(&[-a, -b, lo]);
                self.add_clause(&[-a, hi]);
                self.add_clause(&[-b, hi]);
                self.add_clause(&[-hi, a, b]);
                wires[ce.i as usize] = lo;
                wires[ce.j as usize] = hi;
            }
            (inputs, wires)
        }

        pub(crate) fn encode_exact_weight(&mut self, bits: &[i32], target: usize) {
            let n = bits.len();
            if target > n / 2 {
                let neg_bits: Vec<i32> = bits.iter().map(|&v| -v).collect();
                self.encode_exact_weight(&neg_bits, n - target);
                return;
            }
            let mut prev: Vec<Option<i32>> = vec![None; target + 1];
            for (idx, &x) in bits.iter().enumerate() {
                let i = idx + 1;
                let mut cur = vec![None; target + 1];
                for s in target.saturating_sub(n - i)..=i.min(target) {
                    let v = self.new_var();
                    cur[s] = Some(v);
                    if i == 1 {
                        if s == 0 {
                            self.add_clause(&[-v, -x]);
                            self.add_clause(&[v, x]);
                        } else {
                            self.add_clause(&[-v, x]);
                            self.add_clause(&[v, -x]);
                        }
                    } else {
                        match (prev[s], s.checked_sub(1).and_then(|p| prev[p])) {
                            (Some(a), Some(b)) => {
                                self.add_clause(&[x, -a, v]);
                                self.add_clause(&[x, a, -v]);
                                self.add_clause(&[-x, -b, v]);
                                self.add_clause(&[-x, b, -v]);
                            }
                            (Some(a), None) => {
                                self.add_clause(&[-v, -x]);
                                self.add_clause(&[-v, a]);
                                self.add_clause(&[x, -a, v]);
                            }
                            (None, Some(b)) => {
                                self.add_clause(&[-v, x]);
                                self.add_clause(&[-v, b]);
                                self.add_clause(&[-x, -b, v]);
                            }
                            (None, None) => self.add_clause(&[-v]),
                        }
                    }
                }
                prev = cur;
            }
            self.add_clause(&[prev[target].unwrap()]);
        }
    }

    impl Drop for Sat {
        fn drop(&mut self) {
            self.close_drat_proof();
            match self.raw {
                RawSolver::CaDiCaL(raw) => unsafe { ccadical_release(raw) },
                #[cfg(feature = "kissat")]
                RawSolver::Kissat(raw) => unsafe { kissat_release(raw) },
            }
        }
    }

    #[inline]
    fn extract_cex(sat: &Sat, inputs: &[i32]) -> u64 {
        let mut cex = 0u64;
        for (w, &v) in inputs.iter().enumerate() {
            if sat.val_true(v) {
                cex |= 1u64 << w;
            }
        }
        cex
    }

    fn build_median_slice_sat(
        n: usize,
        nw: &[CE],
        is_hi: bool,
        timeout_ms: u64,
    ) -> (Sat, Vec<i32>) {
        let m = n / 2;
        let wt = if is_hi {
            m + 1
        } else if n % 2 == 1 {
            m
        } else {
            m - 1
        };
        let mut sat = Sat::new(timeout_ms);
        let (inputs, wires) = sat.encode_network(n, nw);
        sat.encode_exact_weight(&inputs, wt);
        if n % 2 == 1 {
            sat.add_clause(&[if is_hi { -wires[m] } else { wires[m] }]);
        } else if is_hi {
            sat.add_clause(&[-wires[m - 1], -wires[m]]);
        } else {
            sat.add_clause(&[wires[m - 1], wires[m]]);
        }
        (sat, inputs)
    }

    fn unsorted_outputs(sat: &mut Sat, n: usize, nw: &[CE]) -> (Vec<i32>, Vec<i32>) {
        let (inputs, wires) = sat.encode_network(n, nw);
        let mut bad = Vec::with_capacity(n - 1);
        for pair in wires.windows(2) {
            let b = sat.new_var();
            sat.add_clause(&[-b, pair[0]]);
            sat.add_clause(&[-b, -pair[1]]);
            bad.push(b);
        }
        sat.add_clause(&bad);
        (inputs, wires)
    }

    /// Enumerate distinct unsorted prefix outputs even when intermediate clusters
    /// overflow. A timeout or size limit must never yield a partial GPU image.
    pub fn sort_image_sat(n: usize, nw: &[CE], limit: usize, timeout_ms: u64) -> Option<Vec<u64>> {
        assert!((2..=64).contains(&n));
        let mut sat = Sat::new(timeout_ms);
        let (_, outputs) = unsorted_outputs(&mut sat, n, nw);
        let mut image = Vec::new();
        let mut block = Vec::with_capacity(n);
        loop {
            match sat.solve() {
                20 => {
                    image.sort_unstable();
                    return Some(image);
                }
                10 if image.len() < limit => {
                    let word = extract_cex(&sat, &outputs);
                    image.push(word);
                    block.clear();
                    for (i, &v) in outputs.iter().enumerate() {
                        block.push(if word >> i & 1 == 1 { -v } else { v });
                    }
                    sat.add_clause(&block);
                }
                _ => return None,
            }
        }
    }

    #[test]
    fn projected_outputs_match_exhaustive_simulation() {
        use crate::network::{eval_ces_u64, sorted_target_u64};
        let gates = [
            CE::new(0, 1),
            CE::new(2, 3),
            CE::new(0, 2),
            CE::new(1, 3),
            CE::new(1, 2),
        ];
        for p in 0..=gates.len() {
            let prefix = &gates[..p];
            let mut expected: Vec<_> = (0..16)
                .map(|x| eval_ces_u64(x, prefix))
                .filter(|&x| x != sorted_target_u64(4, x.count_ones() as usize))
                .collect();
            expected.sort_unstable();
            expected.dedup();
            let len = expected.len();
            assert_eq!(sort_image_sat(4, prefix, len, 5000), Some(expected));
            if len > 0 {
                assert_eq!(sort_image_sat(4, prefix, len - 1, 5000), None);
            }
        }
    }

    /// Exact Tseitin SAT verification for `Mode::Sort` with counterexample extraction (`N <= 64`).
    /// Returns `Some(Ok(()))` on UNSAT (100% valid), `Some(Err(cex_in))` on SAT with the failing
    /// input bitvector, or `None` on timeout.
    pub fn verify_cadical_sort_cex(
        n: usize,
        nw: &[CE],
        timeout_ms: u64,
    ) -> Option<Result<(), u64>> {
        if n <= 1 {
            return Some(Ok(()));
        }
        assert!(n <= 64, "verify_cadical_sort_cex requires N <= 64, got {n}");
        let mut sat = Sat::new(timeout_ms);
        let (inputs, _) = unsorted_outputs(&mut sat, n, nw);
        match sat.solve() {
            20 => Some(Ok(())),
            10 => Some(Err(extract_cex(&sat, &inputs))),
            _ => None,
        }
    }

    /// Exact Tseitin SAT verification for `Mode::Median` with counterexample extraction (`N <= 64`).
    /// Uses a two-stage incremental probe: first probes BOTH slices briefly (`<= 30ms` each) so a
    /// counterexample on either slice returns immediately, then resumes unfinished slices up to
    /// `timeout_ms`. Returns `Some(Ok(()))` ONLY when BOTH slices are proven UNSAT,
    /// `Some(Err((cex_in, is_hi)))` on SAT, or `None` on timeout.
    pub fn verify_cadical_median_cex_ordered(
        n: usize,
        nw: &[CE],
        timeout_ms: u64,
        hi_first: bool,
    ) -> Option<Result<(), (u64, bool)>> {
        if n <= 1 {
            return Some(Ok(()));
        }
        assert!(
            n <= 64,
            "verify_cadical_median_cex_ordered requires N <= 64, got {n}"
        );
        let order = if hi_first {
            [true, false]
        } else {
            [false, true]
        };
        let probe_ms = timeout_ms.min(30);
        let mut pending: [Option<(Sat, Vec<i32>, bool)>; 2] = [None, None];
        for (slot, &is_hi) in order.iter().enumerate() {
            let (mut sat, inputs) = build_median_slice_sat(n, nw, is_hi, probe_ms);
            match sat.solve() {
                20 => {}
                10 => return Some(Err((extract_cex(&sat, &inputs), is_hi))),
                _ => {
                    if timeout_ms <= probe_ms {
                        return None;
                    }
                    pending[slot] = Some((sat, inputs, is_hi));
                }
            }
        }
        for (mut sat, inputs, is_hi) in pending.into_iter().flatten() {
            sat.set_timeout_ms(timeout_ms);
            match sat.solve() {
                20 => {}
                10 => return Some(Err((extract_cex(&sat, &inputs), is_hi))),
                _ => return None,
            }
        }
        Some(Ok(()))
    }

    /// Exact Tseitin SAT check on a SINGLE Median Hamming-weight slice (`is_hi == false`: `m`/`m-1`,
    /// `is_hi == true`: `m+1`) with counterexample extraction.
    pub fn verify_cadical_median_slice_cex(
        n: usize,
        nw: &[CE],
        is_hi: bool,
        timeout_ms: u64,
    ) -> Option<Result<(), u64>> {
        if n <= 1 {
            return Some(Ok(()));
        }
        assert!(
            n <= 64,
            "verify_cadical_median_slice_cex requires N <= 64, got {n}"
        );
        let (mut sat, inputs) = build_median_slice_sat(n, nw, is_hi, timeout_ms);
        match sat.solve() {
            20 => Some(Ok(())),
            10 => Some(Err(extract_cex(&sat, &inputs))),
            _ => None,
        }
    }

    /// Exact Tseitin SAT verification for `Mode::Median` with counterexample extraction (`N <= 64`).
    pub fn verify_cadical_median_cex(
        n: usize,
        nw: &[CE],
        timeout_ms: u64,
    ) -> Option<Result<(), (u64, bool)>> {
        verify_cadical_median_cex_ordered(n, nw, timeout_ms, false)
    }

    /// Exact Tseitin SAT verification (`N <= 256` for `Sort`, `N <= 64` for selection modes).
    /// Returns `Some(true)` on UNSAT, `Some(false)` on counterexample, or `None` on timeout.
    pub fn verify_cadical_exact(n: usize, mode: Mode, nw: &[CE], timeout_ms: u64) -> Option<bool> {
        if n <= 1 {
            return Some(true);
        }
        match mode {
            Mode::Sort => {
                if n <= 64 {
                    return verify_cadical_sort_cex(n, nw, timeout_ms).map(|r| r.is_ok());
                }
                let mut sat = Sat::new(timeout_ms);
                let (_, wires) = sat.encode_network(n, nw);
                let mut bad = Vec::with_capacity(n - 1);
                for k in 0..(n - 1) {
                    let b = sat.new_var();
                    sat.add_clause(&[-b, wires[k]]);
                    sat.add_clause(&[-b, -wires[k + 1]]);
                    bad.push(b);
                }
                sat.add_clause(&bad);
                match sat.solve() {
                    20 => Some(true),
                    10 => Some(false),
                    _ => None,
                }
            }
            Mode::Median => {
                for is_hi in [false, true] {
                    let (mut sat, _) = build_median_slice_sat(n, nw, is_hi, timeout_ms);
                    match sat.solve() {
                        20 => {}
                        10 => return Some(false),
                        _ => return None,
                    }
                }
                Some(true)
            }
            Mode::TopK(k) => {
                assert!(k <= n, "TopK({k}) exceeds N={n}");
                if k == 0 || k == n {
                    return Some(true);
                }
                let mut sat = Sat::new(timeout_ms);
                let (inputs, wires) = sat.encode_network(n, nw);
                sat.encode_exact_weight(&inputs, k);
                let bad: Vec<i32> = ((n - k)..n).map(|w| -wires[w]).collect();
                sat.add_clause(&bad);
                match sat.solve() {
                    20 => Some(true),
                    10 => Some(false),
                    _ => None,
                }
            }
            Mode::Trimmed(t) => {
                assert!(2 * t <= n, "Trimmed({t}) requires 2*t <= N={n}");
                if t == 0 {
                    return Some(true);
                }
                for (wt, check_top) in [(t, true), (n - t, false)] {
                    let mut sat = Sat::new(timeout_ms);
                    let (inputs, wires) = sat.encode_network(n, nw);
                    sat.encode_exact_weight(&inputs, wt);
                    let bad: Vec<i32> = if check_top {
                        ((n - t)..n).map(|w| -wires[w]).collect()
                    } else {
                        (0..t).map(|w| wires[w]).collect()
                    };
                    sat.add_clause(&bad);
                    match sat.solve() {
                        20 => {}
                        10 => return Some(false),
                        _ => return None,
                    }
                }
                Some(true)
            }
        }
    }
}

#[cfg(feature = "sat")]
pub use imp::{
    sort_image_sat, verify_cadical_exact, verify_cadical_median_cex, verify_cadical_median_cex_ordered,
    verify_cadical_median_slice_cex, verify_cadical_sort_cex, FLit, Sat,
};

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_exact(_n: usize, _mode: Mode, _nw: &[CE], _timeout_ms: u64) -> Option<bool> {
    None
}

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_sort_cex(_n: usize, _nw: &[CE], _timeout_ms: u64) -> Option<Result<(), u64>> {
    None
}

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_median_cex(
    _n: usize,
    _nw: &[CE],
    _timeout_ms: u64,
) -> Option<Result<(), (u64, bool)>> {
    None
}

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_median_cex_ordered(
    _n: usize,
    _nw: &[CE],
    _timeout_ms: u64,
    _hi_first: bool,
) -> Option<Result<(), (u64, bool)>> {
    None
}

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_median_slice_cex(
    _n: usize,
    _nw: &[CE],
    _is_hi: bool,
    _timeout_ms: u64,
) -> Option<Result<(), u64>> {
    None
}
