// Auto-generated Zama TFHE-rs parallel circuit — 100% formally verified on all 2^32 inputs
// Task: TopK2 (N=32, PBS depth=8, full CEs=30, half CEs=30, CMUX cost=90)
use rayon::prelude::*;
use tfhe::prelude::*;
use tfhe::FheUint8;

pub fn tfhe_topk2_n32_d8(mut v: Vec<FheUint8>) -> Vec<FheUint8> {
    // Layer 1 (16 parallel encrypted gates)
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
            (16, 17, true, true),
            (19, 18, true, true),
            (20, 21, true, true),
            (23, 22, true, true),
            (24, 25, true, true),
            (27, 26, true, true),
            (28, 29, true, true),
            (31, 30, true, true),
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
    // Layer 2 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 2, false, true),
            (1, 3, false, true),
            (4, 6, false, true),
            (5, 7, false, true),
            (8, 10, false, true),
            (9, 11, false, true),
            (12, 14, false, true),
            (13, 15, false, true),
            (16, 18, false, true),
            (17, 19, false, true),
            (20, 22, false, true),
            (21, 23, false, true),
            (24, 26, false, true),
            (25, 27, false, true),
            (28, 30, false, true),
            (29, 31, false, true),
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
            (2, 3, true, true),
            (7, 6, true, true),
            (10, 11, true, true),
            (15, 14, true, true),
            (18, 19, true, true),
            (23, 22, true, true),
            (26, 27, true, true),
            (31, 30, true, true),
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
            (2, 6, false, true),
            (3, 7, false, true),
            (10, 14, false, true),
            (11, 15, false, true),
            (18, 22, false, true),
            (19, 23, false, true),
            (26, 30, false, true),
            (27, 31, false, true),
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
    // Layer 5 (4 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (6, 7, true, true),
            (15, 14, true, true),
            (22, 23, true, true),
            (31, 30, true, true),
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
    // Layer 6 (4 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (6, 14, false, true),
            (7, 15, false, true),
            (22, 30, false, true),
            (23, 31, false, true),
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
    // Layer 7 (2 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (14, 15, true, true),
            (31, 30, true, true),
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
    // Layer 8 (2 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (14, 30, false, true),
            (15, 31, false, true),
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
