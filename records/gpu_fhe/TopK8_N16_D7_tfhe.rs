// Auto-generated Zama TFHE-rs parallel circuit — 100% formally verified on all 2^16 inputs
// Task: TopK8 (N=16, PBS depth=7, full CEs=48, half CEs=8, CMUX cost=104)
use rayon::prelude::*;
use tfhe::prelude::*;
use tfhe::FheUint8;

pub fn tfhe_topk8_n16_d7(mut v: Vec<FheUint8>) -> Vec<FheUint8> {
    // Layer 1 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 1, true, true),
            (3, 2, true, true),
            (4, 5, true, true),
            (7, 6, true, true),
            (8, 9, true, true),
            (11, 10, true, true),
            (12, 13, true, true),
            (15, 14, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 2 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 2, true, true),
            (1, 3, true, true),
            (6, 4, true, true),
            (7, 5, true, true),
            (8, 10, true, true),
            (9, 11, true, true),
            (14, 12, true, true),
            (15, 13, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 3 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 1, true, true),
            (2, 3, true, true),
            (5, 4, true, true),
            (7, 6, true, true),
            (8, 9, true, true),
            (10, 11, true, true),
            (13, 12, true, true),
            (15, 14, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 4 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 4, true, true),
            (1, 5, true, true),
            (2, 6, true, true),
            (3, 7, true, true),
            (12, 8, true, true),
            (13, 9, true, true),
            (14, 10, true, true),
            (15, 11, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 5 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 2, true, true),
            (1, 3, true, true),
            (4, 6, true, true),
            (5, 7, true, true),
            (10, 8, true, true),
            (11, 9, true, true),
            (14, 12, true, true),
            (15, 13, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 6 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 1, true, true),
            (2, 3, true, true),
            (4, 5, true, true),
            (6, 7, true, true),
            (9, 8, true, true),
            (11, 10, true, true),
            (13, 12, true, true),
            (15, 14, true, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    // Layer 7 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 8, false, true),
            (1, 9, false, true),
            (2, 10, false, true),
            (3, 11, false, true),
            (4, 12, false, true),
            (5, 13, false, true),
            (6, 14, false, true),
            (7, 15, false, true),
        ];
        let out: Vec<(usize, usize, Option<FheUint8>, Option<FheUint8>)> = ops.par_iter().map(|&(mn, mx, kmin, kmax)| {
            match (kmin, kmax) {
                (true, true) => { let (lo, hi) = v[mn].min_max(&v[mx]); (mn, mx, Some(lo), Some(hi)) }
                (true, false) => (mn, mx, Some(v[mn].min(&v[mx])), None),
                (false, true) => (mn, mx, None, Some(v[mn].max(&v[mx]))),
                _ => unreachable!(),
            }
        }).collect();
        for (mn, mx, lo, hi) in out {
            if let Some(x) = lo { v[mn] = x; }
            if let Some(x) = hi { v[mx] = x; }
        }
    }
    v
}
