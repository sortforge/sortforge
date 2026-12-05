//! Automated Cross-Pollination Engine (N <= 64):
//! 1. Exact wire-fixing reduction (N -> N-1) with constant propagation + dead-gate elimination
//! 2. Sorter -> Median backward-cone projection + greedy/exhaustive CaDiCaL-verified gate deletion (PR #19)
//! 3. In-process CaDiCaL exact Sort & Median verifier for arbitrary N <= 64 (zero-trust UNSAT proof!)

use crate::network::{compute_depth, Mode, CE};

/// Exact constant-propagation wire fixing (`wire_idx = const_val` where `const_val` is `false=0` or `true=1`)
/// with Knuth forward permutation-pushing standardization: 100% sound for ALL `2*N` wire choices!
pub fn fix_wire_reduce(n: usize, nw: &[CE], wire_idx: usize, const_val: bool, append_mid_ce: bool) -> Vec<CE> {
    let mut val_id: Vec<usize> = Vec::with_capacity(n);
    let mut next_id = 0usize;
    for w in 0..n {
        if w == wire_idx {
            val_id.push(usize::MAX);
        } else {
            val_id.push(next_id);
            next_id += 1;
        }
    }

    let mut out: Vec<CE> = Vec::with_capacity(nw.len());
    let mut emit_pair = |a_phys: usize, b_phys: usize, val_id: &mut [usize]| {
        let mut a = val_id[a_phys];
        let mut b = val_id[b_phys];
        if a > b {
            std::mem::swap(&mut a, &mut b);
            val_id.swap(a_phys, b_phys);
        }
        out.push(CE { i: a as u8, j: b as u8 });
    };

    for &ce in nw {
        let (i, j) = (ce.i as usize, ce.j as usize);
        if val_id[i] == usize::MAX {
            if const_val { val_id.swap(i, j); }
        } else if val_id[j] == usize::MAX {
            if !const_val { val_id.swap(i, j); }
        } else {
            emit_pair(i, j, &mut val_id);
        }
    }

    if append_mid_ce && n % 2 == 0 {
        let m = n / 2;
        if val_id[m - 1] != usize::MAX && val_id[m] != usize::MAX {
            emit_pair(m - 1, m, &mut val_id);
        }
    }
    out
}

/// Backward dependency cone of the middle median wire(s) `{n/2}` (odd) or `{n/2 - 1, n/2}` (even).
pub fn median_backward_cone(n: usize, nw: &[CE]) -> Vec<CE> {
    let m = n / 2;
    let mut needed: u64 = if n % 2 == 1 {
        1u64 << m
    } else {
        (1u64 << (m - 1)) | (1u64 << m)
    };
    let mut keep = vec![false; nw.len()];
    for idx in (0..nw.len()).rev() {
        let ce = nw[idx];
        let cm = (1u64 << ce.i) | (1u64 << ce.j);
        if (cm & needed) != 0 {
            keep[idx] = true;
            needed |= cm;
        }
    }
    nw.iter().enumerate().filter(|&(i, _)| keep[i]).map(|(_, &c)| c).collect()
}

/// In-process CaDiCaL exact verifier for ANY N <= 64 (Sort or Median)!
/// Returns `Some(Ok(()))` if UNSAT (mathematically proven valid across all 2^N inputs),
/// `Some(Err(cex_u64))` if SAT with an exact failing binary input `cex_u64`,
/// or `None` if SAT feature is disabled / timed out.
#[cfg(feature = "sat")]
pub fn verify_cadical_cex(n: usize, mode: Mode, nw: &[CE], timeout_ms: u64) -> Option<Result<(), u64>> {
    use std::ffi::{c_int, c_void};
    use std::time::{Duration, Instant};

    #[repr(C)]
    struct CCaDiCaL { _private: [u8; 0] }
    extern "C" {
        fn ccadical_init() -> *mut CCaDiCaL;
        fn ccadical_release(ptr: *mut CCaDiCaL);
        fn ccadical_add(ptr: *mut CCaDiCaL, lit: c_int);
        fn ccadical_solve(ptr: *mut CCaDiCaL) -> c_int;
        fn ccadical_val(ptr: *mut CCaDiCaL, lit: c_int) -> c_int;
        fn ccadical_set_terminate(ptr: *mut CCaDiCaL, state: *mut c_void, cb: extern "C" fn(*mut c_void) -> c_int);
    }
    extern "C" fn tcb(st: *mut c_void) -> c_int {
        let dl = unsafe { *(st as *const Instant) };
        if Instant::now() >= dl { 1 } else { 0 }
    }

    let read_cex = |raw: *mut CCaDiCaL| -> u64 {
        let mut x = 0u64;
        for b in 0..n {
            if unsafe { ccadical_val(raw, (b + 1) as c_int) } > 0 {
                x |= 1u64 << b;
            }
        }
        x
    };

    let add_cl = |raw: *mut CCaDiCaL, lits: &[i32]| unsafe {
        for &l in lits { ccadical_add(raw, l); }
        ccadical_add(raw, 0);
    };

    let encode_nw = |raw: *mut CCaDiCaL, nv: &mut i32| -> (Vec<i32>, Vec<i32>) {
        let inputs: Vec<i32> = (1..=(n as i32)).collect();
        *nv = n as i32;
        let mut wires = inputs.clone();
        for &ce in nw {
            let (a, b) = (wires[ce.i as usize], wires[ce.j as usize]);
            *nv += 1; let lo = *nv;
            *nv += 1; let hi = *nv;
            add_cl(raw, &[-lo, a]);
            add_cl(raw, &[-lo, b]);
            add_cl(raw, &[-a, -b, lo]);
            add_cl(raw, &[-a, hi]);
            add_cl(raw, &[-b, hi]);
            add_cl(raw, &[-hi, a, b]);
            wires[ce.i as usize] = lo;
            wires[ce.j as usize] = hi;
        }
        (inputs, wires)
    };

    let encode_exact_wt = |raw: *mut CCaDiCaL, nv: &mut i32, bits: &[i32], target: usize| {
        let mut prev: Vec<Option<i32>> = vec![None; target + 1];
        for (idx, &x) in bits.iter().enumerate() {
            let i = idx + 1;
            let lo = target.saturating_sub(n - i);
            let hi = i.min(target);
            let mut cur: Vec<Option<i32>> = vec![None; target + 1];
            for s in lo..=hi {
                *nv += 1;
                let v = *nv;
                cur[s] = Some(v);
                if i == 1 {
                    if s == 0 { add_cl(raw, &[-v, -x]); add_cl(raw, &[v, x]); }
                    else { add_cl(raw, &[-v, x]); add_cl(raw, &[v, -x]); }
                } else {
                    let p0 = prev[s];
                    let p1 = if s > 0 { prev[s - 1] } else { None };
                    match (p0, p1) {
                        (Some(a), Some(b)) => {
                            add_cl(raw, &[x, -a, v]);
                            add_cl(raw, &[x, a, -v]);
                            add_cl(raw, &[-x, -b, v]);
                            add_cl(raw, &[-x, b, -v]);
                        }
                        (Some(a), None) => {
                            add_cl(raw, &[-v, -x]);
                            add_cl(raw, &[-v, a]);
                            add_cl(raw, &[x, -a, v]);
                        }
                        (None, Some(b)) => {
                            add_cl(raw, &[-v, x]);
                            add_cl(raw, &[-v, b]);
                            add_cl(raw, &[-x, -b, v]);
                        }
                        (None, None) => add_cl(raw, &[-v]),
                    }
                }
            }
            prev = cur;
        }
        add_cl(raw, &[prev[target].unwrap()]);
    };

    match mode {
        Mode::Sort => {
            let raw = unsafe { ccadical_init() };
            let mut dl = Box::new(Instant::now() + Duration::from_millis(timeout_ms));
            unsafe { ccadical_set_terminate(raw, (&mut *dl as *mut Instant) as *mut c_void, tcb); }
            let mut nv = 0i32;
            let (_, wires) = encode_nw(raw, &mut nv);
            let mut bad = Vec::with_capacity(n - 1);
            for k in 0..(n - 1) {
                nv += 1; let b = nv;
                add_cl(raw, &[-b, wires[k]]);
                add_cl(raw, &[-b, -wires[k + 1]]);
                bad.push(b);
            }
            add_cl(raw, &bad);
            let rc = unsafe { ccadical_solve(raw) };
            let res = match rc {
                20 => Some(Ok(())),
                10 => Some(Err(read_cex(raw))),
                _ => None,
            };
            unsafe { ccadical_release(raw); }
            res
        }
        Mode::Median => {
            let m = n / 2;
            let checks: Vec<(usize, u8)> = if n % 2 == 1 {
                vec![(m, 0), (m + 1, 1)]
            } else {
                vec![(m - 1, 2), (m, 3), (m + 1, 4)]
            };
            for (wt, kind) in checks {
                let raw = unsafe { ccadical_init() };
                let mut dl = Box::new(Instant::now() + Duration::from_millis(timeout_ms));
                unsafe { ccadical_set_terminate(raw, (&mut *dl as *mut Instant) as *mut c_void, tcb); }
                let mut nv = 0i32;
                let (inputs, wires) = encode_nw(raw, &mut nv);
                encode_exact_wt(raw, &mut nv, &inputs, wt);
                match kind {
                    0 => add_cl(raw, &[wires[m]]),
                    1 => add_cl(raw, &[-wires[m]]),
                    2 => add_cl(raw, &[wires[m - 1], wires[m]]),
                    4 => add_cl(raw, &[-wires[m - 1], -wires[m]]),
                    _ => {
                        nv += 1; let b0 = nv;
                        nv += 1; let b1 = nv;
                        add_cl(raw, &[-b0, -wires[m - 1]]);
                        add_cl(raw, &[-b0, -wires[m]]);
                        add_cl(raw, &[-b1, wires[m - 1]]);
                        add_cl(raw, &[-b1, wires[m]]);
                        add_cl(raw, &[b0, b1]);
                    }
                }
                let rc = unsafe { ccadical_solve(raw) };
                let out = match rc {
                    20 => None,
                    10 => Some(Some(Err(read_cex(raw)))),
                    _ => Some(None),
                };
                unsafe { ccadical_release(raw); }
                if let Some(r) = out { return r; }
            }
            Some(Ok(()))
        }
    }
}

#[cfg(not(feature = "sat"))]
pub fn verify_cadical_cex(_n: usize, _mode: Mode, _nw: &[CE], _timeout_ms: u64) -> Option<Result<(), u64>> {
    None
}

pub fn verify_cadical_exact(n: usize, mode: Mode, nw: &[CE], timeout_ms: u64) -> Option<bool> {
    verify_cadical_cex(n, mode, nw, timeout_ms).map(|r| r.is_ok())
}

/// Exhaustively strip every redundant comparator from `nw` using exact CaDiCaL UNSAT verification!
/// Works for both Sort & Median up to N <= 64.
pub fn sat_prune_redundant(n: usize, mode: Mode, nw: &[CE], per_check_ms: u64) -> Vec<CE> {
    let mut cur = if mode == Mode::Median { median_backward_cone(n, nw) } else { nw.to_vec() };
    let mut idx = cur.len();
    while idx > 0 {
        idx -= 1;
        let saved = cur.remove(idx);
        if verify_cadical_exact(n, mode, &cur, per_check_ms) != Some(true) {
            cur.insert(idx, saved);
        }
    }
    cur
}

/// Find the best `(N-1)` reduction across all `2*N` wire-fixing choices (`wire = 0` or `1`).
pub fn best_wire_fix_reduction(n: usize, mode: Mode, nw: &[CE], prune_sat: bool) -> (usize, usize, Vec<CE>) {
    let mut best: Option<(usize, usize, Vec<CE>)> = None;
    let append_mid = mode == Mode::Median && n % 2 == 0;
    for w in 0..n {
        for v in [false, true] {
            let mut cand = fix_wire_reduce(n, nw, w, v, append_mid);
            if mode == Mode::Median {
                cand = median_backward_cone(n - 1, &cand);
            }
            let l = cand.len();
            let d = compute_depth(&cand);
            if best.as_ref().map_or(true, |&(bl, bd, _)| (l, d) < (bl, bd)) {
                best = Some((l, d, cand));
            }
        }
    }
    let (_, _, mut chosen) = best.unwrap();
    if prune_sat {
        chosen = sat_prune_redundant(n - 1, mode, &chosen, 2000);
    }
    let l = chosen.len();
    let d = compute_depth(&chosen);
    (l, d, chosen)
}
