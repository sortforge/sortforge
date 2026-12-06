// Auto-generated Zama TFHE-rs parallel circuit — 100% formally verified on all 2^64 inputs
// Task: TopK4 (N=64, PBS depth=13, full CEs=152, half CEs=60, CMUX cost=364)
use rayon::prelude::*;
use tfhe::prelude::*;
use tfhe::FheUint8;

pub fn tfhe_topk4_n64_d13(mut v: Vec<FheUint8>) -> Vec<FheUint8> {
    // Layer 1 (32 parallel encrypted gates)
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
            (32, 33, true, true),
            (35, 34, true, true),
            (36, 37, true, true),
            (39, 38, true, true),
            (40, 41, true, true),
            (43, 42, true, true),
            (44, 45, true, true),
            (47, 46, true, true),
            (48, 49, true, true),
            (51, 50, true, true),
            (52, 53, true, true),
            (55, 54, true, true),
            (56, 57, true, true),
            (59, 58, true, true),
            (60, 61, true, true),
            (63, 62, true, true),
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
    // Layer 2 (32 parallel encrypted gates)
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
            (32, 34, true, true),
            (33, 35, true, true),
            (38, 36, true, true),
            (39, 37, true, true),
            (40, 42, true, true),
            (41, 43, true, true),
            (46, 44, true, true),
            (47, 45, true, true),
            (48, 50, true, true),
            (49, 51, true, true),
            (54, 52, true, true),
            (55, 53, true, true),
            (56, 58, true, true),
            (57, 59, true, true),
            (62, 60, true, true),
            (63, 61, true, true),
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
    // Layer 3 (32 parallel encrypted gates)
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
            (32, 33, true, true),
            (34, 35, true, true),
            (37, 36, true, true),
            (39, 38, true, true),
            (40, 41, true, true),
            (42, 43, true, true),
            (45, 44, true, true),
            (47, 46, true, true),
            (48, 49, true, true),
            (50, 51, true, true),
            (53, 52, true, true),
            (55, 54, true, true),
            (56, 57, true, true),
            (58, 59, true, true),
            (61, 60, true, true),
            (63, 62, true, true),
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
    // Layer 4 (32 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (0, 4, false, true),
            (1, 5, false, true),
            (2, 6, false, true),
            (3, 7, false, true),
            (8, 12, false, true),
            (9, 13, false, true),
            (10, 14, false, true),
            (11, 15, false, true),
            (16, 20, false, true),
            (17, 21, false, true),
            (18, 22, false, true),
            (19, 23, false, true),
            (24, 28, false, true),
            (25, 29, false, true),
            (26, 30, false, true),
            (27, 31, false, true),
            (32, 36, false, true),
            (33, 37, false, true),
            (34, 38, false, true),
            (35, 39, false, true),
            (40, 44, false, true),
            (41, 45, false, true),
            (42, 46, false, true),
            (43, 47, false, true),
            (48, 52, false, true),
            (49, 53, false, true),
            (50, 54, false, true),
            (51, 55, false, true),
            (56, 60, false, true),
            (57, 61, false, true),
            (58, 62, false, true),
            (59, 63, false, true),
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
            (4, 6, true, true),
            (5, 7, true, true),
            (14, 12, true, true),
            (15, 13, true, true),
            (20, 22, true, true),
            (21, 23, true, true),
            (30, 28, true, true),
            (31, 29, true, true),
            (36, 38, true, true),
            (37, 39, true, true),
            (46, 44, true, true),
            (47, 45, true, true),
            (52, 54, true, true),
            (53, 55, true, true),
            (62, 60, true, true),
            (63, 61, true, true),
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
            (4, 5, true, true),
            (6, 7, true, true),
            (13, 12, true, true),
            (15, 14, true, true),
            (20, 21, true, true),
            (22, 23, true, true),
            (29, 28, true, true),
            (31, 30, true, true),
            (36, 37, true, true),
            (38, 39, true, true),
            (45, 44, true, true),
            (47, 46, true, true),
            (52, 53, true, true),
            (54, 55, true, true),
            (61, 60, true, true),
            (63, 62, true, true),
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
            (4, 12, false, true),
            (5, 13, false, true),
            (6, 14, false, true),
            (7, 15, false, true),
            (20, 28, false, true),
            (21, 29, false, true),
            (22, 30, false, true),
            (23, 31, false, true),
            (36, 44, false, true),
            (37, 45, false, true),
            (38, 46, false, true),
            (39, 47, false, true),
            (52, 60, false, true),
            (53, 61, false, true),
            (54, 62, false, true),
            (55, 63, false, true),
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
    // Layer 8 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (12, 14, true, true),
            (13, 15, true, true),
            (30, 28, true, true),
            (31, 29, true, true),
            (44, 46, true, true),
            (45, 47, true, true),
            (62, 60, true, true),
            (63, 61, true, true),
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
    // Layer 9 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (12, 13, true, true),
            (14, 15, true, true),
            (29, 28, true, true),
            (31, 30, true, true),
            (44, 45, true, true),
            (46, 47, true, true),
            (61, 60, true, true),
            (63, 62, true, true),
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
    // Layer 10 (8 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (12, 28, false, true),
            (13, 29, false, true),
            (14, 30, false, true),
            (15, 31, false, true),
            (44, 60, false, true),
            (45, 61, false, true),
            (46, 62, false, true),
            (47, 63, false, true),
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
    // Layer 11 (4 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (28, 30, true, true),
            (29, 31, true, true),
            (62, 60, true, true),
            (63, 61, true, true),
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
    // Layer 12 (4 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (28, 29, true, true),
            (30, 31, true, true),
            (61, 60, true, true),
            (63, 62, true, true),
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
    // Layer 13 (4 parallel encrypted gates)
    {
        let ops: &[(usize, usize, bool, bool)] = &[
            (28, 60, false, true),
            (29, 61, false, true),
            (30, 62, false, true),
            (31, 63, false, true),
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
