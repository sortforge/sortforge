// Auto-generated Zama TFHE-rs parallel circuit — 100% formally verified on all 2^32 inputs
// Task: TopK16 (N=32, PBS depth=11, full CEs=160, half CEs=16, CMUX cost=336)
use rayon::prelude::*;
use tfhe::prelude::*;
use tfhe::FheUint8;

pub fn tfhe_topk16_n32_d11(mut v: Vec<FheUint8>) -> Vec<FheUint8> {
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
            (0, 2, true, true),
            (1, 3, true, true),
            (6, 4, true, true),
            (7, 5, true, true),
            (8, 10, true, true),
            (9, 11, true, true),
            (14, 12, true, true),
            (15, 13, true, true),
            (16, 18, true, true),
            (17, 19, true, true),
            (22, 20, true, true),
            (23, 21, true, true),
            (24, 26, true, true),
            (25, 27, true, true),
            (30, 28, true, true),
            (31, 29, true, true),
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
    // Layer 3 (16 parallel encrypted gates)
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
            (16, 17, true, true),
            (18, 19, true, true),
            (21, 20, true, true),
            (23, 22, true, true),
            (24, 25, true, true),
            (26, 27, true, true),
            (29, 28, true, true),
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
    // Layer 4 (16 parallel encrypted gates)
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
            (16, 20, true, true),
            (17, 21, true, true),
            (18, 22, true, true),
            (19, 23, true, true),
            (28, 24, true, true),
            (29, 25, true, true),
            (30, 26, true, true),
            (31, 27, true, true),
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
    // Layer 5 (16 parallel encrypted gates)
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
            (16, 18, true, true),
            (17, 19, true, true),
            (20, 22, true, true),
            (21, 23, true, true),
            (26, 24, true, true),
            (27, 25, true, true),
            (30, 28, true, true),
            (31, 29, true, true),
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
    // Layer 6 (16 parallel encrypted gates)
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
            (16, 17, true, true),
            (18, 19, true, true),
            (20, 21, true, true),
            (22, 23, true, true),
            (25, 24, true, true),
            (27, 26, true, true),
            (29, 28, true, true),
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
    // Layer 7 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 8, true, true),
            (1, 9, true, true),
            (2, 10, true, true),
            (3, 11, true, true),
            (4, 12, true, true),
            (5, 13, true, true),
            (6, 14, true, true),
            (7, 15, true, true),
            (24, 16, true, true),
            (25, 17, true, true),
            (26, 18, true, true),
            (27, 19, true, true),
            (28, 20, true, true),
            (29, 21, true, true),
            (30, 22, true, true),
            (31, 23, true, true),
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
    // Layer 8 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 4, true, true),
            (1, 5, true, true),
            (2, 6, true, true),
            (3, 7, true, true),
            (8, 12, true, true),
            (9, 13, true, true),
            (10, 14, true, true),
            (11, 15, true, true),
            (20, 16, true, true),
            (21, 17, true, true),
            (22, 18, true, true),
            (23, 19, true, true),
            (28, 24, true, true),
            (29, 25, true, true),
            (30, 26, true, true),
            (31, 27, true, true),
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
    // Layer 9 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 2, true, true),
            (1, 3, true, true),
            (4, 6, true, true),
            (5, 7, true, true),
            (8, 10, true, true),
            (9, 11, true, true),
            (12, 14, true, true),
            (13, 15, true, true),
            (18, 16, true, true),
            (19, 17, true, true),
            (22, 20, true, true),
            (23, 21, true, true),
            (26, 24, true, true),
            (27, 25, true, true),
            (30, 28, true, true),
            (31, 29, true, true),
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
    // Layer 10 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 1, true, true),
            (2, 3, true, true),
            (4, 5, true, true),
            (6, 7, true, true),
            (8, 9, true, true),
            (10, 11, true, true),
            (12, 13, true, true),
            (14, 15, true, true),
            (17, 16, true, true),
            (19, 18, true, true),
            (21, 20, true, true),
            (23, 22, true, true),
            (25, 24, true, true),
            (27, 26, true, true),
            (29, 28, true, true),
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
    // Layer 11 (16 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 16, false, true),
            (1, 17, false, true),
            (2, 18, false, true),
            (3, 19, false, true),
            (4, 20, false, true),
            (5, 21, false, true),
            (6, 22, false, true),
            (7, 23, false, true),
            (8, 24, false, true),
            (9, 25, false, true),
            (10, 26, false, true),
            (11, 27, false, true),
            (12, 28, false, true),
            (13, 29, false, true),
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
