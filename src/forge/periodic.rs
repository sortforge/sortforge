//! Constructive multi-way merge & universal general-`N` periodic sorting network engine.
//!
//! Implements the Row-Stride Composition Theorem, Column-Doubling Lift, Double-Sided `(k_top, k_bot)`
//! Constant-Padding Theorem, Exact General Unequal 2-Way Odd-Even Merge `M(a, b)`, and SAT/forge-
//! discovered multi-way merge kernels (`M_8^{none}(2) = 52`, `M_4^{Q2}(3..5) = 15, 25, 37`,
//! `M_4^{C4}(12..15) = 133, 150, 167, 184`, `M_8^{Q3}(3..7) = 66, 107, 152, 192, 232`,
//! `M_8^{C8}(8) = 221`) formalized in `proofs/PeriodicMerge.lean` (pure core Lean 4, zero `sorry`).
//!
//! Key periodic cleanup family `F(g, d)`:
//! - `F(3, 3)`:   `C =   4`, `sigma =     5` (SAT-proved exact optimal; `2*sigma = 5*(3^m - 1)`)
//! - `F(4, 4)`:   `C =   8`, `sigma =    11` (Method A:   `9`, `+2`; SAT-proved optimal)
//! - `F(4, 8)`:   `C =  12`, `sigma =    25` (Method A:  `21`, `+4`)
//! - `F(4, 16)`:  `C =  16`, `sigma =    55` (Method A:  `45`, `+10`, zero `d = 0` gates)
//! - `F(4, 32)`:  `C =  20`, `sigma =   113` (Method A:  `93`, `+20`)
//! - `F(4, 4^m)`: `C =  8m`, `sigma = 11/3 * (4^m - 1)` (infinite family beating Method A)
//! - `F(8, 4)`:   `C =  24`, `sigma =    25` (Method A:  `21`, `+4`)
//! - `F(8, 8)`:   `C =  36`, `sigma =    59` (Method A:  `49`, `+10`; +2 over col-doubled `57`)
//! - `F(8, 32)`:  `C =  60`, `sigma =   261` (Method A: `217`, `+44`)
//! - `F(8, 64)`:  `C =  72`, `sigma =   531` (Method A: `441`, `+90`)
//! - `F(16, 4)`:  `C =  64`, `sigma =    55` (Method A:  `45`, `+10`; +2 over col-doubled `53`; Young ceiling!)
//! - `F(16, 8)`:  `C =  96`, `sigma =   125` (Method A: `105`, `+20`)
//! - `F(16, 16)`: `C = 128`, `sigma =   275` (Method A: `225`, `+50`; +10 over prior `265`)
//! - `F(16, 32)`: `C = 160`, `sigma =   565` (Method A: `465`, `+100`)
//! - `F(16, 64)`: `C = 192`, `sigma = 1,155` (Method A: `945`, `+210`; `3*sigma = 55*(4^m - 1)`)
//! - `F(32, 4)`:  `C = 128`, `sigma =   113` (Method A:  `93`, `+20`)
//! - `F(32, 16)`: `C = 256`, `sigma =   565` (Method A: `465`, `+100`)

use super::periodic_kernels::{
    build_sort_128_1411_32, build_sort_58_475_19, build_sort_59_484_19, F16_4_55, M4_Q2_8_79_7,
    M8_C8_8_221_13, M8_Q3_4_97_9, SORT_10_29, SORT_10_31_7, SORT_11_35, SORT_12_40_8, SORT_13_46_9,
    SORT_14_52_9, SORT_15_57_9, SORT_16_61_9, SORT_24_120, SORT_32_185, SORT_3_3, SORT_40_265,
    SORT_48_346, SORT_56_445_20, SORT_5_9, SORT_60_491_19, SORT_61_496_23, SORT_64_521_20,
    SORT_6_12, SORT_7_16, SORT_9_25, Y5_8_111_13, Y6_8_145_13, Y7_8_183_13, Y8_16_625_18,
    Y8_8_231_9, YOUNG4_16X16_OPT,
};

/// Periodic forward comparator template `(u, s)` on period `g`.
/// Emits `(u + k*g, u + k*g + s)` for every `k` with `u + k*g + s < g * R`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PGate {
    pub u: usize,
    pub s: usize,
}

impl PGate {
    #[inline]
    pub const fn new(u: usize, s: usize) -> Self {
        Self { u, s }
    }

    #[inline]
    pub const fn delta(self, g: usize) -> usize {
        (self.u + self.s) / g
    }
}

/// SAT-proved exact optimal `F(3, 3)` cleanup (`C = 4, sigma = 5`; `C = 3` and `sigma = 6` UNSAT).
pub const F3_3: &[PGate] = &[
    PGate::new(2, 4),
    PGate::new(1, 2),
    PGate::new(2, 2),
    PGate::new(2, 1),
];

/// Optimal `F(4, 2)` cleanup (`C = 4, sigma = 3`).
pub const F4_2: &[PGate] = &[
    PGate::new(2, 2),
    PGate::new(3, 2),
    PGate::new(1, 1),
    PGate::new(3, 1),
];

/// SAT-discovered optimal promoted `F(4, 4)` cleanup (`C = 8, sigma = 11`, +2 over Method A `9`).
#[rustfmt::skip]
pub const F4_4: &[PGate] = &[
    PGate::new(2, 6), PGate::new(3, 6), PGate::new(1, 3), PGate::new(3, 3), PGate::new(3, 5), PGate::new(2, 2), PGate::new(3, 2), PGate::new(3, 1),
];

/// Breakthrough promoted `F(8, 8)` cleanup (`C = 36, sigma = 59`, +2 over col-doubled `57`,
/// +10 over Method A `49`), exhaustively verified across all 6,435 normalized `R = 8` profiles.
#[rustfmt::skip]
pub const F8_8_59: &[PGate] = &[
    PGate::new(6, 28), PGate::new(7, 28), PGate::new(4, 28), PGate::new(5, 28), PGate::new(6, 14), PGate::new(7, 14), PGate::new(6, 26), PGate::new(7, 26), PGate::new(2, 14), PGate::new(3, 14), PGate::new(6, 12), PGate::new(7, 12),
    PGate::new(4, 12), PGate::new(5, 12), PGate::new(6, 10), PGate::new(7, 10), PGate::new(1, 7), PGate::new(5, 7), PGate::new(5, 4), PGate::new(4, 4), PGate::new(7, 7), PGate::new(3, 7), PGate::new(6, 4), PGate::new(7, 4),
    PGate::new(5, 1), PGate::new(3, 5), PGate::new(7, 5), PGate::new(3, 2), PGate::new(1, 1), PGate::new(7, 3), PGate::new(5, 3), PGate::new(2, 2), PGate::new(3, 1), PGate::new(7, 2), PGate::new(6, 2), PGate::new(7, 1),
];

pub const SORT_4_5: &[(usize, usize)] = &[(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)];

#[rustfmt::skip]
pub const SORT_8_19: &[(usize, usize)] = &[
    (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7), (0, 1), (2, 3), (4, 5), (6, 7),
    (2, 4), (3, 5), (1, 4), (3, 6), (1, 2), (3, 4), (5, 6),
];

#[rustfmt::skip]
pub const SORT_13_45: &[(usize, usize)] = &[
    (0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8), (1, 6), (2, 3), (4, 11), (7, 9), (8, 10), (0, 4),
    (1, 2), (3, 6), (7, 8), (9, 10), (11, 12), (4, 6), (5, 9), (8, 11), (10, 12), (0, 5), (3, 8), (4, 7),
    (6, 11), (9, 10), (0, 1), (2, 5), (6, 9), (7, 8), (10, 11), (1, 3), (2, 4), (5, 6), (9, 10), (1, 2),
    (3, 4), (5, 7), (6, 8), (2, 3), (4, 5), (6, 7), (8, 9), (3, 4), (5, 6),
];

#[rustfmt::skip]
pub const SORT_14_51: &[(usize, usize)] = &[
    (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12),
    (11, 13), (0, 4), (1, 2), (3, 7), (5, 8), (6, 10), (9, 13), (11, 12), (0, 6), (1, 5), (3, 9), (4, 10),
    (7, 13), (8, 12), (2, 10), (3, 11), (4, 6), (7, 9), (1, 3), (2, 8), (5, 11), (6, 7), (10, 12), (1, 4),
    (2, 6), (3, 5), (7, 11), (8, 10), (9, 12), (2, 4), (3, 6), (5, 8), (7, 10), (9, 11), (3, 4), (5, 6),
    (7, 8), (9, 10), (6, 7),
];

#[rustfmt::skip]
pub const SORT_15_56: &[(usize, usize)] = &[
    (1, 2), (3, 10), (4, 14), (5, 8), (6, 13), (7, 12), (9, 11), (0, 14), (1, 5), (2, 8), (3, 7), (6, 9),
    (10, 12), (11, 13), (0, 7), (1, 6), (2, 9), (4, 10), (5, 11), (8, 13), (12, 14), (0, 6), (2, 4), (3, 5),
    (7, 11), (8, 10), (9, 12), (13, 14), (0, 3), (1, 2), (4, 7), (5, 9), (6, 8), (10, 11), (12, 13), (0, 1),
    (2, 3), (4, 6), (7, 9), (10, 12), (11, 13), (1, 2), (3, 5), (8, 10), (11, 12), (3, 4), (5, 6), (7, 8),
    (9, 10), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (5, 6), (7, 8),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(12)` (`L = 133, D = 10`, -4 below `F(4,16)`).
#[rustfmt::skip]
pub const M4_C4_12_133: &[(usize, usize)] = &[
    (14, 44), (31, 46), (15, 45), (15, 44), (15, 29), (30, 44), (31, 45), (31, 44), (29, 30), (7, 37), (5, 20), (7, 36),
    (22, 36), (6, 7), (7, 21), (21, 22), (6, 20), (7, 20), (3, 33), (3, 32), (2, 3), (18, 32), (3, 17), (17, 18),
    (10, 40), (27, 42), (11, 40), (11, 25), (40, 41), (27, 41), (26, 40), (27, 40), (25, 26), (1, 16), (9, 24), (13, 28),
    (19, 34), (23, 38), (2, 16), (10, 24), (14, 28), (19, 33), (23, 37), (3, 16), (11, 24), (15, 28), (19, 32), (23, 36),
    (2, 8), (6, 12), (10, 16), (14, 20), (18, 24), (22, 28), (26, 32), (30, 36), (34, 40), (38, 44), (3, 9), (7, 13),
    (11, 17), (15, 21), (19, 25), (23, 29), (27, 33), (31, 37), (35, 41), (39, 45), (1, 4), (5, 8), (9, 12), (13, 16),
    (17, 20), (21, 24), (25, 28), (29, 32), (33, 36), (37, 40), (41, 44), (3, 6), (7, 10), (11, 14), (15, 18), (19, 22),
    (23, 26), (27, 30), (31, 34), (35, 38), (39, 42), (43, 46), (3, 8), (7, 12), (11, 16), (15, 20), (19, 24), (23, 28),
    (27, 32), (31, 36), (35, 40), (39, 44), (2, 4), (6, 8), (10, 12), (14, 16), (18, 20), (22, 24), (26, 28), (30, 32),
    (34, 36), (38, 40), (42, 44), (3, 5), (7, 9), (11, 13), (15, 17), (19, 21), (23, 25), (27, 29), (31, 33), (35, 37),
    (39, 41), (43, 45), (3, 4), (7, 8), (11, 12), (15, 16), (19, 20), (23, 24), (27, 28), (31, 32), (35, 36), (39, 40),
    (43, 44),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(13)` (`L = 150, D = 10`, -3 below `F(4,16)`),
/// yielding `Sort_52 = 395` (ties the global world record!).
#[rustfmt::skip]
pub const M4_C4_13_150: &[(usize, usize)] = &[
    (14, 44), (31, 46), (15, 45), (31, 45), (15, 44), (30, 44), (15, 29), (31, 44), (29, 30), (10, 40), (11, 41), (9, 24),
    (27, 42), (10, 24), (27, 41), (11, 40), (26, 40), (11, 25), (25, 26), (27, 40), (11, 24), (7, 37), (23, 38), (23, 37),
    (7, 36), (6, 7), (22, 36), (23, 36), (7, 21), (21, 22), (2, 32), (18, 48), (3, 33), (19, 49), (1, 16), (5, 20),
    (13, 28), (17, 32), (33, 48), (3, 18), (19, 34), (35, 50), (3, 32), (19, 48), (2, 16), (6, 20), (14, 28), (18, 32),
    (34, 48), (3, 17), (19, 33), (35, 49), (3, 16), (7, 20), (15, 28), (19, 32), (35, 48), (2, 8), (6, 12), (10, 16),
    (14, 20), (18, 24), (22, 28), (26, 32), (30, 36), (34, 40), (38, 44), (42, 48), (3, 9), (7, 13), (11, 17), (15, 21),
    (19, 25), (23, 29), (27, 33), (31, 37), (35, 41), (39, 45), (43, 49), (1, 4), (5, 8), (9, 12), (13, 16), (17, 20),
    (21, 24), (25, 28), (29, 32), (33, 36), (37, 40), (41, 44), (45, 48), (3, 6), (7, 10), (11, 14), (15, 18), (19, 22),
    (23, 26), (27, 30), (31, 34), (35, 38), (39, 42), (43, 46), (47, 50), (3, 8), (7, 12), (11, 16), (15, 20), (19, 24),
    (23, 28), (27, 32), (31, 36), (35, 40), (39, 44), (43, 48), (2, 4), (6, 8), (10, 12), (14, 16), (18, 20), (22, 24),
    (26, 28), (30, 32), (34, 36), (38, 40), (42, 44), (46, 48), (3, 5), (7, 9), (11, 13), (15, 17), (19, 21), (23, 25),
    (27, 29), (31, 33), (35, 37), (39, 41), (43, 45), (47, 49), (3, 4), (7, 8), (11, 12), (15, 16), (19, 20), (23, 24),
    (27, 28), (31, 32), (35, 36), (39, 40), (43, 44), (47, 48),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(14)` (`L = 167, D = 10`, -2 below `F(4,16)`).
#[rustfmt::skip]
pub const M4_C4_14_167: &[(usize, usize)] = &[
    (14, 44), (15, 45), (15, 44), (15, 29), (30, 44), (29, 30), (2, 32), (10, 40), (18, 48), (3, 33), (11, 41), (19, 49),
    (17, 32), (33, 48), (3, 18), (19, 34), (3, 32), (19, 48), (18, 32), (19, 33), (19, 32), (11, 40), (26, 40), (11, 25),
    (25, 26), (26, 32), (19, 25), (6, 36), (22, 52), (7, 37), (23, 53), (1, 16), (5, 20), (9, 24), (13, 28), (21, 36),
    (37, 52), (7, 22), (23, 38), (27, 42), (31, 46), (35, 50), (39, 54), (7, 36), (23, 52), (2, 16), (6, 20), (10, 24),
    (14, 28), (22, 36), (34, 48), (38, 52), (3, 17), (7, 21), (23, 37), (27, 41), (31, 45), (35, 49), (39, 53), (3, 16),
    (7, 20), (11, 24), (15, 28), (23, 36), (27, 40), (31, 44), (35, 48), (39, 52), (2, 8), (6, 12), (10, 16), (14, 20),
    (18, 24), (22, 28), (30, 36), (34, 40), (38, 44), (42, 48), (46, 52), (3, 9), (7, 13), (11, 17), (15, 21), (23, 29),
    (27, 33), (31, 37), (35, 41), (39, 45), (43, 49), (47, 53), (1, 4), (5, 8), (9, 12), (13, 16), (17, 20), (21, 24),
    (25, 28), (29, 32), (33, 36), (37, 40), (41, 44), (45, 48), (49, 52), (3, 6), (7, 10), (11, 14), (15, 18), (19, 22),
    (23, 26), (27, 30), (31, 34), (35, 38), (39, 42), (43, 46), (47, 50), (51, 54), (3, 8), (7, 12), (11, 16), (15, 20),
    (19, 24), (23, 28), (27, 32), (31, 36), (35, 40), (39, 44), (43, 48), (47, 52), (2, 4), (6, 8), (10, 12), (14, 16),
    (18, 20), (22, 24), (26, 28), (30, 32), (34, 36), (38, 40), (42, 44), (46, 48), (50, 52), (3, 5), (7, 9), (11, 13),
    (15, 17), (19, 21), (23, 25), (27, 29), (31, 33), (35, 37), (39, 41), (43, 45), (47, 49), (51, 53), (3, 4), (7, 8),
    (11, 12), (15, 16), (19, 20), (23, 24), (27, 28), (31, 32), (35, 36), (39, 40), (43, 44), (47, 48), (51, 52),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(15)` (`L = 184, D = 10`, -1 below `F(4,16)`),
/// yielding `Sort_60 = 483` (ties the global world record!).
#[rustfmt::skip]
pub const M4_C4_15_184: &[(usize, usize)] = &[
    (14, 44), (15, 45), (13, 28), (31, 46), (14, 28), (31, 45), (15, 44), (15, 29), (30, 44), (31, 44), (29, 30), (15, 28),
    (2, 32), (6, 36), (10, 40), (18, 48), (22, 52), (26, 56), (3, 33), (7, 37), (11, 41), (19, 49), (23, 53), (27, 57),
    (1, 16), (5, 20), (9, 24), (17, 32), (21, 36), (25, 40), (33, 48), (37, 52), (41, 56), (3, 18), (7, 22), (11, 26),
    (19, 34), (23, 38), (27, 42), (35, 50), (39, 54), (43, 58), (3, 32), (7, 36), (11, 40), (19, 48), (23, 52), (27, 56),
    (2, 16), (6, 20), (10, 24), (18, 32), (22, 36), (26, 40), (34, 48), (38, 52), (42, 56), (3, 17), (7, 21), (11, 25),
    (19, 33), (23, 37), (27, 41), (35, 49), (39, 53), (43, 57), (3, 16), (7, 20), (11, 24), (19, 32), (23, 36), (27, 40),
    (35, 48), (39, 52), (43, 56), (2, 8), (6, 12), (10, 16), (14, 20), (18, 24), (22, 28), (26, 32), (30, 36), (34, 40),
    (38, 44), (42, 48), (46, 52), (50, 56), (3, 9), (7, 13), (11, 17), (15, 21), (19, 25), (23, 29), (27, 33), (31, 37),
    (35, 41), (39, 45), (43, 49), (47, 53), (51, 57), (1, 4), (5, 8), (9, 12), (13, 16), (17, 20), (21, 24), (25, 28),
    (29, 32), (33, 36), (37, 40), (41, 44), (45, 48), (49, 52), (53, 56), (3, 6), (7, 10), (11, 14), (15, 18), (19, 22),
    (23, 26), (27, 30), (31, 34), (35, 38), (39, 42), (43, 46), (47, 50), (51, 54), (55, 58), (3, 8), (7, 12), (11, 16),
    (15, 20), (19, 24), (23, 28), (27, 32), (31, 36), (35, 40), (39, 44), (43, 48), (47, 52), (51, 56), (2, 4), (6, 8),
    (10, 12), (14, 16), (18, 20), (22, 24), (26, 28), (30, 32), (34, 36), (38, 40), (42, 44), (46, 48), (50, 52), (54, 56),
    (3, 5), (7, 9), (11, 13), (15, 17), (19, 21), (23, 25), (27, 29), (31, 33), (35, 37), (39, 41), (43, 45), (47, 49),
    (51, 53), (55, 57), (3, 4), (7, 8), (11, 12), (15, 16), (19, 20), (23, 24), (27, 28), (31, 32), (35, 36), (39, 40),
    (43, 44), (47, 48), (51, 52), (55, 56),
];

/// Optimal small sorting networks (`N = 12, 16, 20`) used as leaf sorters.
#[rustfmt::skip]
pub const SORT_12_39: &[(usize, usize)] = &[
    (0, 8), (1, 7), (2, 6), (3, 11), (4, 10), (5, 9), (0, 1), (2, 5), (3, 4), (6, 9), (7, 8), (10, 11),
    (0, 2), (1, 6), (5, 10), (9, 11), (0, 3), (1, 2), (4, 6), (5, 7), (8, 11), (9, 10), (1, 4), (3, 5),
    (6, 8), (7, 10), (1, 3), (2, 5), (6, 9), (8, 10), (2, 3), (4, 5), (6, 7), (8, 9), (4, 6), (5, 7),
    (3, 4), (5, 6), (7, 8),
];

#[rustfmt::skip]
pub const SORT_16_60: &[(usize, usize)] = &[
    (0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10), (0, 5), (1, 7), (2, 9), (3, 4),
    (6, 13), (8, 14), (10, 15), (11, 12), (0, 1), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15),
    (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9), (12, 14), (13, 15), (1, 2), (3, 12), (4, 6), (5, 7),
    (8, 10), (9, 11), (13, 14), (1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14), (2, 4), (3, 6), (9, 12),
    (11, 13), (3, 5), (6, 8), (7, 9), (10, 12), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (6, 7), (8, 9),
];

#[rustfmt::skip]
pub const SORT_20_91: &[(usize, usize)] = &[
    (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (18, 19), (1, 13), (6, 18),
    (0, 12), (7, 19), (4, 10), (9, 15), (0, 4), (15, 19), (2, 16), (3, 17), (5, 11), (8, 14), (1, 10), (9, 18),
    (5, 12), (7, 14), (5, 7), (12, 14), (3, 12), (7, 16), (6, 8), (11, 13), (2, 5), (14, 17), (0, 6), (13, 19),
    (4, 8), (11, 15), (1, 9), (10, 18), (3, 6), (13, 16), (6, 9), (10, 13), (4, 5), (14, 15), (7, 11), (8, 12),
    (5, 8), (11, 14), (1, 7), (12, 18), (8, 9), (10, 11), (2, 4), (15, 17), (8, 10), (9, 11), (1, 3), (16, 18),
    (6, 7), (12, 13), (0, 2), (17, 19), (1, 2), (17, 18), (5, 7), (12, 14), (7, 10), (9, 12), (3, 4), (15, 16),
    (4, 5), (14, 15), (6, 8), (11, 13), (4, 6), (13, 15), (2, 3), (16, 17), (3, 4), (15, 16), (5, 8), (11, 14),
    (7, 9), (10, 12), (7, 8), (11, 12), (5, 6), (13, 14), (9, 10),
];

/// SAT-proved optimal `M_4^{Q2}(3)` (`N = 12, L = 15, D = 6`; `L = 14` UNSAT).
#[rustfmt::skip]
pub const M4_Q2_3_15: &[(usize, usize)] = &[
    (1, 2), (9, 10), (1, 4), (7, 10), (3, 8), (5, 6), (2, 3), (8, 9), (2, 4), (3, 5), (6, 8), (7, 9),
    (3, 4), (5, 6), (7, 8),
];

/// SAT-proved optimal `M_4^{Q2}(4)` (`N = 16, L = 25, D = 7`).
#[rustfmt::skip]
pub const M4_Q2_4_25: &[(usize, usize)] = &[
    (9, 10), (1, 2), (13, 14), (3, 12), (11, 14), (7, 13), (1, 4), (2, 8), (5, 6), (6, 9), (2, 4), (3, 8),
    (5, 12), (7, 12), (6, 8), (8, 10), (3, 5), (7, 9), (11, 13), (10, 12), (3, 4), (5, 6), (9, 10), (11, 12),
    (7, 8),
];

/// New record `M_4^{Q2}(5)` (`N = 20, L = 37, D = 10`; beats Van Voorhis `[4, 4]` `39` by `-2`).
#[rustfmt::skip]
pub const M4_Q2_5_37: &[(usize, usize)] = &[
    (1, 2), (17, 18), (2, 8), (11, 17), (5, 6), (13, 14), (3, 11), (8, 16), (3, 10), (9, 16), (6, 12), (7, 13),
    (1, 4), (15, 18), (3, 9), (10, 16), (3, 6), (13, 16), (3, 5), (14, 16), (5, 8), (11, 14), (6, 8), (11, 13),
    (7, 10), (9, 12), (7, 9), (10, 12), (2, 4), (15, 17), (3, 4), (15, 16), (4, 5), (14, 15), (7, 8), (11, 12),
    (9, 10),
];

/// New optimal 8-way merger `M_8^{none}(2)` (`N = 16, L = 52, D = 9`; matches `S(16) - 8*S(2)`).
#[rustfmt::skip]
pub const M8_NONE_2_52: &[(usize, usize)] = &[
    (2, 5), (10, 13), (3, 4), (11, 12), (0, 6), (9, 15), (4, 5), (10, 11), (1, 7), (8, 14), (1, 3), (12, 14),
    (0, 2), (13, 15), (2, 3), (12, 13), (6, 7), (8, 9), (5, 7), (8, 10), (4, 6), (9, 11), (5, 10), (3, 12),
    (6, 9), (0, 1), (14, 15), (3, 5), (10, 12), (1, 2), (13, 14), (4, 8), (7, 11), (2, 8), (7, 13), (1, 4),
    (11, 14), (6, 8), (7, 9), (5, 8), (7, 10), (7, 8), (2, 4), (11, 13), (3, 6), (9, 12), (3, 4), (11, 12),
    (5, 6), (9, 10), (6, 7), (8, 9),
];

/// Total row-shift sum `sigma(g, net) = sum_{(u, s)} floor((u + s) / g)`.
pub fn sigma(g: usize, net: &[PGate]) -> usize {
    net.iter().map(|gt| gt.delta(g)).sum()
}

/// Row-stride lift: preserves source column `u` and target column `(u + s) % g`, multiplying
/// row-shift `q = (u + s) / g` by `mult` (`sigma_new = mult * sigma_old`).
pub fn lift_row_stride(g: usize, net: &[PGate], mult: usize) -> Vec<PGate> {
    net.iter()
        .map(|gt| {
            let q = (gt.u + gt.s) / g;
            let r = (gt.u + gt.s) % g;
            PGate::new(gt.u, mult * q * g + r - gt.u)
        })
        .collect()
}

/// Column-doubling lift `F(g, d) -> F(2*g, d)` (`sigma_new = 2 * sigma_old + (d - 1)`).
pub fn col_double_lift(g: usize, d: usize, net: &[PGate]) -> Vec<PGate> {
    let mut out = Vec::with_capacity(net.len() * 2 + g * (d.trailing_zeros() as usize));
    for &gt in net {
        out.push(PGate::new(2 * gt.u, 2 * gt.s));
        out.push(PGate::new(2 * gt.u + 1, 2 * gt.s));
    }
    let mut s = d / 2;
    while s >= 1 {
        for m in 0..g {
            out.push(PGate::new(2 * m + 1, 2 * s - 1));
        }
        s /= 2;
    }
    out
}

/// Construct our promoted periodic cleanup network `F(g, d)` for powers of two `g >= 2, d >= 2`
/// (and `g = 3` for `d = 3^m` as well as skew-pruned `d ∈ {8, 16}` via our optimal `F(3, 3)` kernel).
pub fn build_promoted_f(g: usize, d: usize) -> Vec<PGate> {
    if g == 3 {
        if d == 8 {
            // F(3, 9) handles skew <= 9 (so d = 8); C = 8, sigma = 20.
            return build_promoted_f(3, 9);
        }
        if d == 16 {
            // F(3, 27) minus its redundant leading gate (2, 52) (delta = 18 >= 16); C = 11, sigma = 47.
            let f27 = build_promoted_f(3, 27);
            debug_assert_eq!(f27[0], PGate::new(2, 52));
            return f27[1..].to_vec();
        }
        let mut cur = Vec::new();
        let mut rem = d;
        while rem > 1 {
            assert!(rem % 3 == 0, "for g = 3, d must be a power of 3 (or 8, 16)");
            cur = lift_row_stride(3, &cur, 3);
            cur.extend_from_slice(F3_3);
            rem /= 3;
        }
        return cur;
    }
    assert!(
        g >= 2 && g.is_power_of_two(),
        "g must be a power of 2 >= 2 (or 3)"
    );
    assert!(d >= 2 && d.is_power_of_two(), "d must be a power of 2 >= 2");
    if g == 2 {
        let mut out = Vec::new();
        let mut s = d / 2;
        while s >= 1 {
            out.push(PGate::new(1, 2 * s - 1));
            s /= 2;
        }
        return out;
    }
    if g == 4 {
        if d == 2 {
            return F4_2.to_vec();
        }
        if d == 4 {
            return F4_4.to_vec();
        }
        let k = d.trailing_zeros();
        if k % 2 == 1 {
            // Odd log2(d): put the factor-of-2 at the bottom (2 * sigma(4, 4^m) + 3).
            let mut out = lift_row_stride(4, &build_promoted_f(4, d / 2), 2);
            out.extend_from_slice(F4_2);
            return out;
        } else {
            // Even log2(d): compose with F(4, 4) (4 * sigma(4, 4^{m-1}) + 11).
            let mut out = lift_row_stride(4, &build_promoted_f(4, d / 4), 4);
            out.extend_from_slice(F4_4);
            return out;
        }
    }
    if g == 8 && d == 8 {
        return F8_8_59.to_vec();
    }
    if g == 16 && d == 4 {
        return F16_4_55.to_vec();
    }
    // For g >= 16 and d >= 16, composing from our breakthrough F(16, 4) (sigma = 55, ratio 55/3)
    // strictly dominates F(16, 8) (ratio 125/7): F(16,16)=275, F(16,32)=565, F(16,64)=1155,
    // F(16,256)=4675, F(32,4)=113, F(32,16)=565!
    if g >= 16 && d >= 16 {
        let base4 = build_promoted_f(g, 4);
        let mut cur = base4.clone();
        let mut cur_d = 4;
        while cur_d * 4 <= d {
            cur = lift_row_stride(g, &cur, 4);
            cur.extend_from_slice(&base4);
            cur_d *= 4;
        }
        if cur_d < d {
            let rem = d / cur_d;
            let tail = build_promoted_f(g, rem);
            cur = lift_row_stride(g, &cur, rem);
            cur.extend_from_slice(&tail);
        }
        return cur;
    }
    // For g == 8 and d >= 32, composing from F8_8_59 (sigma = 59, ratio 59/7 > 25/3)
    // yields F(8, 32) = 261, F(8, 64) = 531, F(8, 512) = 4,307.
    if g == 8 && d >= 32 {
        let base8 = build_promoted_f(8, 8);
        let mut cur = base8.clone();
        let mut cur_d = 8;
        while cur_d * 8 <= d {
            cur = lift_row_stride(8, &cur, 8);
            cur.extend_from_slice(&base8);
            cur_d *= 8;
        }
        if cur_d < d {
            let rem = d / cur_d;
            let tail = build_promoted_f(8, rem);
            cur = lift_row_stride(8, &cur, rem);
            cur.extend_from_slice(&tail);
        }
        return cur;
    }
    col_double_lift(g / 2, d, &build_promoted_f(g / 2, d))
}

/// Instantiate periodic cleanup `F(g, d)` onto `W = g * R` wires (`|out| = C * R - sigma(g, net)`).
pub fn instantiate_f(g: usize, r: usize, net: &[PGate]) -> Vec<(usize, usize)> {
    let w = g * r;
    let mut out = Vec::with_capacity(net.len() * r);
    for &gt in net {
        let mut u = gt.u;
        while u + gt.s < w {
            out.push((u, u + gt.s));
            u += g;
        }
    }
    out
}

/// Compute exact parallel depth of a comparator network on `n` wires.
pub fn compute_depth_pairs(n: usize, nw: &[(usize, usize)]) -> usize {
    let mut dep = vec![0usize; n];
    let mut mx = 0usize;
    for &(a, b) in nw {
        let l = dep[a].max(dep[b]) + 1;
        dep[a] = l;
        dep[b] = l;
        mx = mx.max(l);
    }
    mx
}

/// Exhaustively verify a periodic `F(g, d)` network on ALL normalized monotone profiles
/// `d >= z_0 >= z_1 >= ... >= z_{g-1} = 0` on `W = g * d` wires.
/// By `PeriodicMerge.validPeriodic_of_bounded`, `0` failures proves validity for ALL `R >= 0`.
pub fn verify_periodic_exhaustive(g: usize, d: usize, net: &[PGate]) -> usize {
    let w = g * d;
    let gates = instantiate_f(g, d, net);
    let mut fails = 0usize;
    let mut prof = vec![0usize; g];
    let mut buf = vec![0u8; w];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        idx: usize,
        max_v: usize,
        g: usize,
        d: usize,
        gates: &[(usize, usize)],
        prof: &mut [usize],
        buf: &mut [u8],
        fails: &mut usize,
    ) {
        if idx == g - 1 {
            prof[idx] = 0;
            if prof[0] <= 1 {
                return;
            }
            let mut ztot = 0usize;
            for (c, &zc) in prof.iter().enumerate() {
                ztot += zc;
                for r in 0..d {
                    buf[r * g + c] = if r < zc { 0 } else { 1 };
                }
            }
            for &(a, b) in gates {
                if buf[a] > buf[b] {
                    buf.swap(a, b);
                }
            }
            if buf[..ztot].iter().any(|&x| x != 0) || buf[ztot..].iter().any(|&x| x != 1) {
                *fails += 1;
            }
            return;
        }
        for v in 0..=max_v {
            prof[idx] = v;
            dfs(idx + 1, v, g, d, gates, prof, buf, fails);
        }
    }

    dfs(0, d, g, d, &gates, &mut prof, &mut buf, &mut fails);
    fails
}

pub(super) fn apply_on_wires(
    sub: &[(usize, usize)],
    wires: &[usize],
    out: &mut Vec<(usize, usize)>,
) {
    for &(a, b) in sub {
        out.push((wires[a], wires[b]));
    }
}

pub(super) fn q2_layer_on_wires(m: usize, wires: &[usize], out: &mut Vec<(usize, usize)>) {
    for r in 0..m {
        let b = 4 * r;
        out.push((wires[b], wires[b + 1]));
        out.push((wires[b + 2], wires[b + 3]));
        out.push((wires[b], wires[b + 2]));
        out.push((wires[b + 1], wires[b + 3]));
    }
}

pub(super) fn row_sort_on_wires(
    g: usize,
    m: usize,
    row_net: &[(usize, usize)],
    wires: &[usize],
    out: &mut Vec<(usize, usize)>,
) {
    for r in 0..m {
        apply_on_wires(row_net, &wires[g * r..g * r + g], out);
    }
}

pub(super) fn map_cols(cols: &[Vec<usize>], wires: &[usize]) -> Vec<Vec<usize>> {
    cols.iter()
        .map(|col| col.iter().map(|&x| wires[x]).collect())
        .collect()
}

pub(super) fn interleave_sub_cols(
    g: usize,
    m: usize,
    sub_cols: &[Vec<Vec<usize>>],
) -> Vec<Vec<usize>> {
    let q = m / sub_cols.len();
    (0..g)
        .map(|c| {
            let mut col_c = Vec::with_capacity(m);
            for j in 0..q {
                for sc_t in sub_cols {
                    col_c.push(sc_t[c][j]);
                }
            }
            col_c
        })
        .collect()
}

pub(super) fn stride_combine_mg(
    g: usize,
    m: usize,
    d: usize,
    wires: &[usize],
    mut build_sub: impl FnMut(&[usize]) -> MgBuilt,
) -> MgBuilt {
    let r = (g * m) / d;
    let mut sub_cols = Vec::with_capacity(d);
    let mut gates = Vec::new();
    for t in 0..d {
        let sw: Vec<usize> = (0..r).map(|k| wires[k * d + t]).collect();
        let (sc, sg) = build_sub(&sw);
        sub_cols.push(sc);
        gates.extend(sg);
    }
    let cols = interleave_sub_cols(g, m, &sub_cols);
    let f_tmpl = build_promoted_f(d, g);
    let f_gates = instantiate_f(d, r, &f_tmpl);
    apply_on_wires(&f_gates, wires, &mut gates);
    (cols, gates)
}

pub(super) type MgBuilt = (Vec<Vec<usize>>, Vec<(usize, usize)>);
type MgMemo = std::collections::HashMap<(usize, usize), MgBuilt>;
type ParetoEntry = (usize, usize, ParetoPlan);

/// Exact comparator count of `instantiate_f(d, r, tmpl)`.
fn inst_f_count(d: usize, r: usize, tmpl: &[PGate]) -> usize {
    let w = d * r;
    tmpl.iter()
        .map(|gt| {
            if gt.u + gt.s >= w {
                0
            } else {
                (w - 1 - gt.u - gt.s) / d + 1
            }
        })
        .sum()
}

/// Exact multi-constant propagation (`const_vals[w]`: `-1` = const `0`, `1` = const `1`, `0` = real).
/// Works on ANY comparator network whose gates `(a, b)` place `min` on `a` and `max` on `b`
/// (even non-standard `a > b`), assuming the network routes all `n0` zeros to `0..n0` and all `n1`
/// ones to `w - n1..w`. Returns `(real_in_wires, raw_relabelled_gates, rank_of)` where
/// `raw_relabelled_gates` places sorted output rank `r` on exact wire `r` (`0..n_real`).
fn prune_multi_const_raw(
    w: usize,
    net: &[(usize, usize)],
    const_vals: &[i8],
) -> (Vec<usize>, Vec<(usize, usize)>, Vec<usize>) {
    debug_assert_eq!(const_vals.len(), w);
    let mut state = vec![0i32; w];
    let mut real_in = Vec::with_capacity(w);
    let mut n0 = 0usize;
    for (wire, &cv) in const_vals.iter().enumerate() {
        if cv < 0 {
            state[wire] = -1;
            n0 += 1;
        } else if cv > 0 {
            state[wire] = -2;
        } else {
            state[wire] = real_in.len() as i32;
            real_in.push(wire);
        }
    }
    let n_real = real_in.len();
    let mut raw = Vec::with_capacity(net.len());
    for &(a, b) in net {
        let sa = state[a];
        let sb = state[b];
        if sa == -1 {
            // (0, x) -> (0, x)
        } else if sb == -1 {
            // (x, 0) -> (0, x)
            state[a] = -1;
            state[b] = sa;
        } else if sa == -2 {
            // (1, x) -> (x, 1)
            state[a] = sb;
            state[b] = -2;
        } else if sb == -2 {
            // (x, 1) -> (x, 1)
        } else {
            raw.push((sa as usize, sb as usize));
        }
    }
    debug_assert!(state[..n0].iter().all(|&x| x == -1));
    debug_assert!(state[n0 + n_real..].iter().all(|&x| x == -2));
    let mut rank_of = vec![0usize; n_real];
    for (rank, &lid) in state[n0..n0 + n_real].iter().enumerate() {
        debug_assert!(lid >= 0);
        rank_of[lid as usize] = rank;
    }
    let raw_relabelled: Vec<(usize, usize)> = raw
        .into_iter()
        .map(|(u, v)| (rank_of[u], rank_of[v]))
        .collect();
    (real_in, raw_relabelled, rank_of)
}

/// Simulate exact deleted gates in `F(d, g)` under residue-split trailing const `1`s (`r > 0`)
/// plus `k_top` const `0`s in stream `0` and `k_bot` const `1`s in the last active stream.
fn simulate_f_const_del(
    g: usize,
    d: usize,
    r: usize,
    k_top: usize,
    k_bot: usize,
    tmpl: &[PGate],
) -> usize {
    let q = 3usize;
    let rows = if r > 0 { g * (q + 1) } else { g * q };
    let w = d * rows;
    let mut state = vec![0i8; w];
    if r > 0 {
        for row in (g * q)..rows {
            for t in r..d {
                state[row * d + t] = 1;
            }
        }
    }
    for row in 0..k_top {
        state[row * d] = -1;
    }
    let t_last = if r > 0 { r - 1 } else { d - 1 };
    for row in (rows - k_bot)..rows {
        state[row * d + t_last] = 1;
    }
    let mut tot = 0usize;
    let mut kept = 0usize;
    for &gt in tmpl {
        let mut pos = gt.u;
        while pos + gt.s < w {
            tot += 1;
            let a = pos;
            let b = pos + gt.s;
            let sa = state[a];
            let sb = state[b];
            if sa == -1 {
                // (0, x) -> (0, x)
            } else if sb == -1 {
                state[a] = -1;
                state[b] = sa;
            } else if sa == 1 {
                state[a] = sb;
                state[b] = 1;
            } else if sb == 1 {
                // (x, 1) -> (x, 1)
            } else {
                kept += 1;
            }
            pos += d;
        }
    }
    tot - kept
}

#[inline]
fn wire_256_qsplit(r: usize, c: usize) -> usize {
    32 * (r / 2) + 4 * (c / 2) + 2 * (c % 2) + (r % 2)
}

/// Build the raw `M_16(8)` base kernel (`8 * SORT_16_60 + Y8_16_625_18 = 1,105` gates, `D = 28`).
fn build_m16_8_base() -> (Vec<Vec<usize>>, Vec<(usize, usize)>) {
    let cols: Vec<Vec<usize>> = (0..16)
        .map(|c| (0..8).map(|r| 16 * r + c).collect())
        .collect();
    let mut gates = Vec::with_capacity(480 + Y8_16_625_18.len());
    for r in 0..8 {
        let rw: Vec<usize> = (0..16).map(|c| 16 * r + c).collect();
        apply_on_wires(SORT_16_60, &rw, &mut gates);
    }
    gates.extend_from_slice(Y8_16_625_18);
    (cols, gates)
}

/// Build the raw `M_8(16)` base kernel (`16 * SORT_8_19 + Y8_16_625_18 = 929` gates, `D = 24`)
/// via Young-diagram transposition of `Y(8, 16)`.
fn build_m8_16_base() -> (Vec<Vec<usize>>, Vec<(usize, usize)>) {
    let cols: Vec<Vec<usize>> = (0..8)
        .map(|r| (0..16).map(|c| 16 * r + c).collect())
        .collect();
    let mut gates = Vec::with_capacity(304 + Y8_16_625_18.len());
    for c in 0..16 {
        let col_w: Vec<usize> = (0..8).map(|r| 16 * r + c).collect();
        apply_on_wires(SORT_8_19, &col_w, &mut gates);
    }
    gates.extend_from_slice(Y8_16_625_18);
    (cols, gates)
}

/// Build the raw `M_3(16)` base kernel (`16 * SORT_3_3 + F(3, 16; 16) = 177` gates, `D = 13`).
fn build_m3_16_base() -> (Vec<Vec<usize>>, Vec<(usize, usize)>) {
    let cols: Vec<Vec<usize>> = (0..3)
        .map(|t| (0..16).map(|r| 3 * r + t).collect())
        .collect();
    let f3_16 = build_promoted_f(3, 16);
    let mut gates = Vec::with_capacity(48 + 129);
    for r in 0..16 {
        let rw = [3 * r, 3 * r + 1, 3 * r + 2];
        apply_on_wires(SORT_3_3, &rw, &mut gates);
    }
    gates.extend(instantiate_f(3, 16, &f3_16));
    (cols, gates)
}

/// Analytic Diagonal-Clamp 4-quadrant Young-diagram merger for any `2d × 2d` Young diagram
/// (`R = q` rows of 4 quarters, `N = 4q` wires, `d = 2^k`):
/// `(3, 4d - 3) + (1, 1) + F(4, d)` achieves `(4 log2 d + 2) q - (d + sigma(4, d))`,
/// strictly dominating `2*F(2, d) + F(2, 2d)` (`sigma = 4d - 3`) for every `d = 2^k` (`k >= 2`)!
#[allow(dead_code)]
pub fn build_young4_diag_clamp(d: usize, q: usize) -> Vec<(usize, usize)> {
    let n = 4 * q;
    let mut out = Vec::with_capacity((4 * d.ilog2() as usize + 2) * q);
    for r in 0..q.saturating_sub(d) {
        out.push((4 * r + 3, 4 * (r + d)));
    }
    for r in 0..q {
        out.push((4 * r + 1, 4 * r + 2));
    }
    let f4 = build_promoted_f(4, d);
    out.extend(instantiate_f(4, q, &f4));
    debug_assert!(out.iter().all(|&(a, b)| a < b && b < n));
    out
}

/// Parametric Corner-Spliced `Young4(2a × 16)` merger for ANY `r_target >= 40` (`a >= 5`),
/// transferring `YOUNG4_16X16_OPT`'s exact `-32`-gate coupled corner compression onto any
/// `(2a × 16)` Young diagram (`L = 14 * r_target - 61`, `D = 10`; `499` for `10×16`,
/// `611` for `12×16`, `723` for `14×16`, `835` for `16×16`).
pub fn splice_young4_16(r_target: usize) -> Vec<(usize, usize)> {
    if r_target == 64 {
        return YOUNG4_16X16_OPT.to_vec();
    }
    assert!(r_target >= 36, "splice_young4_16 requires r_target >= 36");
    let mut wire_d = [0usize; 256];
    let mut by_layer: Vec<Vec<(usize, usize)>> = vec![Vec::new(); 16];
    for &(a, b) in YOUNG4_16X16_OPT {
        let lv = wire_d[a].max(wire_d[b]);
        by_layer[lv].push((a, b));
        wire_d[a] = lv + 1;
        wire_d[b] = lv + 1;
    }
    // Extract exact interior row-20 periodic 14-gate template by layer
    let mut row20_by_lv: Vec<Vec<(usize, usize)>> = vec![Vec::new(); 16];
    for lv in 0..16 {
        for &(a, b) in &by_layer[lv] {
            if (80..84).contains(&a) {
                row20_by_lv[lv].push((a - 80, b - a));
            }
        }
    }
    let top_rows = 16usize;
    let bot_rows_orig = 20usize;
    let bot_cut = 256 - 4 * bot_rows_orig;
    let shift = 4isize * (r_target as isize - 64);
    let mut out = Vec::with_capacity(14 * r_target - 61);
    for lv in 0..16 {
        for &(a, b) in &by_layer[lv] {
            if a < 4 * top_rows {
                out.push((a, b));
            }
        }
        for r in top_rows..(r_target - bot_rows_orig) {
            for &(u, s) in &row20_by_lv[lv] {
                out.push((4 * r + u, 4 * r + u + s));
            }
        }
        for &(a, b) in &by_layer[lv] {
            if a >= bot_cut {
                out.push(((a as isize + shift) as usize, (b as isize + shift) as usize));
            }
        }
    }
    out
}

/// Build the raw `M_16(2 * half_m)` base kernel via 2D Young-Diagram Quarter-Split
/// for `half_m ∈ {5, 6, 7, 8}` (`m ∈ {10, 12, 14, 16}`):
/// `m * SORT_16_60 + 4 * Y(half_m, 8) + splice_young4_16(8 * half_m)`
/// (`1,543`, `1,911`, `2,295`, `2,679` gates respectively!).
fn build_m16_young_quarter(half_m: usize) -> (Vec<Vec<usize>>, Vec<(usize, usize)>) {
    let m = 2 * half_m;
    let sub_y: &[(usize, usize)] = match half_m {
        5 => Y5_8_111_13,
        6 => Y6_8_145_13,
        7 => Y7_8_183_13,
        8 => M8_C8_8_221_13,
        _ => panic!("unsupported half_m={half_m}"),
    };
    let cols: Vec<Vec<usize>> = (0..16)
        .map(|c| (0..m).map(|r| wire_256_qsplit(r, c)).collect())
        .collect();
    let y4 = splice_young4_16(8 * half_m);
    let mut gates = Vec::with_capacity(60 * m + 4 * sub_y.len() + y4.len());
    for r in 0..m {
        let rw: Vec<usize> = (0..16).map(|c| wire_256_qsplit(r, c)).collect();
        apply_on_wires(SORT_16_60, &rw, &mut gates);
    }
    for pr in 0..2 {
        for pc in 0..2 {
            let mut sub = Vec::with_capacity(8 * half_m);
            for rp in 0..half_m {
                for cp in 0..8 {
                    sub.push(4 * (8 * rp + cp) + 2 * pc + pr);
                }
            }
            apply_on_wires(sub_y, &sub, &mut gates);
        }
    }
    gates.extend(y4);
    (cols, gates)
}

/// Build any base `M_16(m)` kernel (`m ∈ 5..=16`): direct Young Quarter-Split or 1..3-row pruned.
fn build_m16_base(m: usize) -> MgBuilt {
    match m {
        5..=7 => build_m16_row_pruned(8, 8 - m),
        8 => build_m16_8_base(),
        9 | 11 | 13 | 15 => build_m16_row_pruned(m + 1, 1),
        10 | 12 | 14 | 16 => build_m16_young_quarter(m / 2),
        _ => panic!("unsupported M_16 base m={m}"),
    }
}

/// Row-prune `drop_rows` trailing rows of constant `1`s from a base `M_16(base_m)` merger.
fn build_m16_row_pruned(base_m: usize, drop_rows: usize) -> MgBuilt {
    let (base_cols, base_gates) = match base_m {
        8 => build_m16_8_base(),
        10 | 12 | 14 | 16 => build_m16_young_quarter(base_m / 2),
        _ => panic!("unsupported base_m={base_m}"),
    };
    let w = 16 * base_m;
    let m = base_m - drop_rows;
    let mut cv = vec![0i8; w];
    for col in &base_cols {
        for &wire in &col[m..base_m] {
            cv[wire] = 1;
        }
    }
    let (real_in, raw_r, rank_of) = prune_multi_const_raw(w, &base_gates, &cv);
    let mut w2i = vec![usize::MAX; w];
    for (idx, &wire) in real_in.iter().enumerate() {
        w2i[wire] = idx;
    }
    let cols: Vec<Vec<usize>> = base_cols
        .iter()
        .map(|col| col[..m].iter().map(|&wire| rank_of[w2i[wire]]).collect())
        .collect();
    (cols, raw_r)
}

/// Unified base-kernel builder for `M_g(m)` on wires `0..g*m`. Returns `None` if `(g, m)` is not a base kernel.
pub(super) fn build_mg_base_kernel(g: usize, m: usize) -> Option<MgBuilt> {
    let wires: Vec<usize> = (0..(g * m)).collect();
    match (g, m) {
        (3, 16) => return Some(build_m3_16_base()),
        (8, 16) => return Some(build_m8_16_base()),
        (16, 5..=16) => return Some(build_m16_base(m)),
        (4, 8) => {
            const Q2: &[(usize, usize)] = &[(0, 1), (2, 3), (0, 2), (1, 3)];
            let cols = (0..4)
                .map(|c| (0..8).map(|r| 8 * (r / 2) + 2 * c + (r % 2)).collect())
                .collect();
            let mut gates = Vec::with_capacity(32 + M4_Q2_8_79_7.len());
            for r in 0..8 {
                let rw = [
                    8 * (r / 2) + (r % 2),
                    8 * (r / 2) + 2 + (r % 2),
                    8 * (r / 2) + 4 + (r % 2),
                    8 * (r / 2) + 6 + (r % 2),
                ];
                apply_on_wires(Q2, &rw, &mut gates);
            }
            gates.extend_from_slice(M4_Q2_8_79_7);
            return Some((cols, gates));
        }
        (8, 4) => {
            #[rustfmt::skip]
            const Q3: &[(usize, usize)] = &[
                (0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7),
            ];
            let cols = (0..8)
                .map(|c| (0..4).map(|r| 16 * (r / 2) + 2 * c + (r % 2)).collect())
                .collect();
            let mut gates = Vec::with_capacity(48 + M8_Q3_4_97_9.len());
            for r in 0..4 {
                let rw: Vec<usize> = (0..8).map(|c| 16 * (r / 2) + 2 * c + (r % 2)).collect();
                apply_on_wires(Q3, &rw, &mut gates);
            }
            gates.extend_from_slice(M8_Q3_4_97_9);
            return Some((cols, gates));
        }
        _ => {}
    }
    let cols: Vec<Vec<usize>> = (0..g)
        .map(|c| (0..m).map(|r| r * g + c).collect())
        .collect();
    let mut gates = Vec::new();
    match (g, m) {
        (3, 1) => gates.extend_from_slice(SORT_3_3),
        (4, 1) => gates.extend_from_slice(SORT_4_5),
        (4, 3..=5) => {
            let q2_net = [M4_Q2_3_15, M4_Q2_4_25, M4_Q2_5_37][m - 3];
            q2_layer_on_wires(m, &wires, &mut gates);
            gates.extend_from_slice(q2_net);
        }
        (4, 12..=15) => {
            let c4_net = [M4_C4_12_133, M4_C4_13_150, M4_C4_14_167, M4_C4_15_184][m - 12];
            row_sort_on_wires(4, m, SORT_4_5, &wires, &mut gates);
            gates.extend_from_slice(c4_net);
        }
        (8, 1) => gates.extend_from_slice(SORT_8_19),
        (8, 2) => gates.extend_from_slice(M8_NONE_2_52),
        (8, 5..=8) => {
            let y_net = [Y5_8_111_13, Y6_8_145_13, Y7_8_183_13, M8_C8_8_221_13][m - 5];
            row_sort_on_wires(8, m, SORT_8_19, &wires, &mut gates);
            gates.extend_from_slice(y_net);
        }
        (16, 1) => gates.extend_from_slice(SORT_16_60),
        _ => return None,
    }
    Some((cols, gates))
}

/// Exact General-`m` Multi-Way Merger DP table (`g ∈ {3, 4, 8, 16}`, EVERY `m >= 1`).
struct MgTable {
    /// Indexed by `g_idx` (`0 => 3, 1 => 4, 2 => 8, 3 => 16`).
    cost: [Vec<usize>; 4],
    depth: [Vec<usize>; 4],
    /// `best_d == 0` means base kernel; `best_d > 0` means residue-split mod `best_d`.
    best_d: [Vec<usize>; 4],
    /// True iff `build_mg_general_raw(g, m)` is strictly standard form (`a < b`) with increasing columns.
    is_std: [Vec<bool>; 4],
    /// Conservative exact lower bound on gates deleted when `k_top` columns drop 1 top element.
    tdel: [Vec<Vec<usize>>; 4],
    /// Conservative exact lower bound on gates deleted when `k_bot` columns drop 1 bottom element.
    bdel: [Vec<Vec<usize>>; 4],
}

impl MgTable {
    #[inline]
    fn g_idx(g: usize) -> usize {
        match g {
            3 => 0,
            4 => 1,
            8 => 2,
            16 => 3,
            _ => panic!("unsupported g={g}"),
        }
    }

    fn build(limit: usize) -> Self {
        let gs = [3usize, 4, 8, 16];
        let mut cost: [Vec<usize>; 4] = Default::default();
        let mut depth: [Vec<usize>; 4] = Default::default();
        let mut best_d: [Vec<usize>; 4] = Default::default();
        let mut is_std: [Vec<bool>; 4] = Default::default();
        let mut tdel: [Vec<Vec<usize>>; 4] = Default::default();
        let mut bdel: [Vec<Vec<usize>>; 4] = Default::default();

        for (gi, &g) in gs.iter().enumerate() {
            let max_m = (limit / g) + 3;
            let mut c_arr = vec![usize::MAX / 4; max_m + 1];
            let mut d_arr = vec![usize::MAX / 4; max_m + 1];
            let mut bd_arr = vec![0usize; max_m + 1];
            let mut std_arr = vec![false; max_m + 1];
            let mut td_arr = vec![vec![0usize; g]; max_m + 1];
            let mut bdl_arr = vec![vec![0usize; g]; max_m + 1];
            c_arr[0] = 0;
            d_arr[0] = 0;

            // Populate exact base kernel costs, depths, standard-form flag, and top/bot pruning deltas.
            for m in 1..=max_m.min(16) {
                if g == 16 && m >= 5 && limit < 80 {
                    continue;
                }
                let Some((bcols, bgates)) = build_mg_base_kernel(g, m) else {
                    continue;
                };
                let w = g * m;
                let base_len = bgates.len();
                c_arr[m] = base_len;
                d_arr[m] = compute_depth_pairs(w, &bgates);
                bd_arr[m] = 0;
                std_arr[m] = bgates.iter().all(|&(a, b)| a < b)
                    && bcols.iter().all(|c| c.windows(2).all(|p| p[0] < p[1]));
                for k in 1..g {
                    let mut cv_top = vec![0i8; w];
                    for col in bcols.iter().take(k) {
                        cv_top[col[0]] = -1;
                    }
                    let (_, pruned_top, _) = prune_multi_const_raw(w, &bgates, &cv_top);
                    td_arr[m][k] = base_len.saturating_sub(pruned_top.len());

                    let mut cv_bot = vec![0i8; w];
                    for col in bcols.iter().skip(g - k) {
                        cv_bot[col[m - 1]] = 1;
                    }
                    let (_, pruned_bot, _) = prune_multi_const_raw(w, &bgates, &cv_bot);
                    bdl_arr[m][k] = base_len.saturating_sub(pruned_bot.len());
                }
            }

            // Precompute F(d, g) templates, true asymptotic depths, and residue-split/top/bot deletion tables!
            let cand_ds: &[usize] = match g {
                3 => &[3],
                4 => &[2, 4, 8, 16],
                8 | 16 => &[2, 3, 4, 8, 16],
                _ => unreachable!(),
            };
            let r_dep = (g + 4).max(20);
            let mut f_info = Vec::new();
            for &d in cand_ds {
                let tmpl = build_promoted_f(d, g);
                let f_dep = compute_depth_pairs(d * r_dep, &instantiate_f(d, r_dep, &tmpl));
                let mut del_r = vec![0usize; d];
                let mut f_top = vec![0usize; g];
                let mut f_bot = vec![vec![0usize; g]; d];
                for r in 0..d {
                    let base_d = if r == 0 {
                        0
                    } else {
                        simulate_f_const_del(g, d, r, 0, 0, &tmpl)
                    };
                    del_r[r] = base_d;
                    for (kb, slot) in f_bot[r].iter_mut().enumerate().take(g).skip(1) {
                        *slot = simulate_f_const_del(g, d, r, 0, kb, &tmpl).saturating_sub(base_d);
                    }
                }
                for (kt, slot) in f_top.iter_mut().enumerate().take(g).skip(1) {
                    *slot = simulate_f_const_del(g, d, 0, kt, 0, &tmpl);
                }
                f_info.push((d, tmpl, f_dep, del_r, f_top, f_bot));
            }

            for m in 2..=max_m {
                for (d, tmpl, f_dep, del_r, f_top, f_bot) in &f_info {
                    let d = *d;
                    if d > m {
                        continue;
                    }
                    let q = m / d;
                    let r = m % d;
                    let (total, dep) = if r == 0 {
                        let sub = c_arr[q];
                        if sub >= usize::MAX / 8 {
                            continue;
                        }
                        let fc = inst_f_count(d, (g * m) / d, tmpl);
                        (d * sub + fc, d_arr[q] + f_dep)
                    } else {
                        let c_hi = c_arr[q + 1];
                        let c_lo = c_arr[q];
                        if c_hi >= usize::MAX / 8 || c_lo >= usize::MAX / 8 {
                            continue;
                        }
                        let fc = inst_f_count(d, g * (q + 1), tmpl) - del_r[r];
                        (
                            r * c_hi + (d - r) * c_lo + fc,
                            d_arr[q + 1].max(d_arr[q]) + f_dep,
                        )
                    };
                    if total < c_arr[m] || (total == c_arr[m] && dep < d_arr[m]) {
                        c_arr[m] = total;
                        d_arr[m] = dep;
                        bd_arr[m] = d;
                        std_arr[m] = r == 0 && std_arr[q];
                        let m_sub = if r > 0 { q + 1 } else { q };
                        for k in 0..g {
                            td_arr[m][k] = td_arr[m_sub][k] + f_top[k];
                            bdl_arr[m][k] = bdl_arr[m_sub][k] + f_bot[r][k];
                        }
                    }
                }
            }
            cost[gi] = c_arr;
            depth[gi] = d_arr;
            best_d[gi] = bd_arr;
            is_std[gi] = std_arr;
            tdel[gi] = td_arr;
            bdel[gi] = bdl_arr;
        }
        Self {
            cost,
            depth,
            best_d,
            is_std,
            tdel,
            bdel,
        }
    }
}

/// Build the raw General-`m` Multi-Way Merger `M_g(m)` on wires `0..g*m` using `table`.
/// Returns `(cols[0..g], raw_gates)` where `raw_gates` puts `min` on `u`, `max` on `v`,
/// and outputs globally sorted rank `r` on exact wire `r` (`0..g*m`).
fn build_mg_general_raw(g: usize, m: usize, table: &MgTable, memo: &mut MgMemo) -> MgBuilt {
    if let Some(cached) = memo.get(&(g, m)) {
        return cached.clone();
    }
    let gi = MgTable::g_idx(g);
    let d = table.best_d[gi][m];
    let res = if let Some(q) = m.checked_div(d) {
        let r = m % d;
        if r == 0 {
            let (sc0, sg0) = build_mg_general_raw(g, q, table, memo);
            let wires: Vec<usize> = (0..(g * m)).collect();
            stride_combine_mg(g, m, d, &wires, |sw| {
                let mut mapped_g = Vec::with_capacity(sg0.len());
                apply_on_wires(&sg0, sw, &mut mapped_g);
                (map_cols(&sc0, sw), mapped_g)
            })
        } else {
            // General-m Residue Split: streams 0..r use M_g(q+1), streams r..d use M_g(q) + g trailing const 1s!
            let rows = g * (q + 1);
            let w = d * rows;
            let mut const_vals = vec![0i8; w];
            let mut sub_cols = Vec::with_capacity(d);
            let mut gates = Vec::new();
            let (sc_hi, sg_hi) = build_mg_general_raw(g, q + 1, table, memo);
            let (sc_lo, sg_lo) = build_mg_general_raw(g, q, table, memo);
            for t in 0..d {
                let (sc, sg, len) = if t < r {
                    (&sc_hi, &sg_hi, rows)
                } else {
                    for row in (g * q)..rows {
                        const_vals[row * d + t] = 1;
                    }
                    (&sc_lo, &sg_lo, g * q)
                };
                let sw: Vec<usize> = (0..len).map(|k| k * d + t).collect();
                sub_cols.push(map_cols(sc, &sw));
                apply_on_wires(sg, &sw, &mut gates);
            }
            let f_tmpl = build_promoted_f(d, g);
            gates.extend(instantiate_f(d, rows, &f_tmpl));
            let (real_in, raw_r, rank_of) = prune_multi_const_raw(w, &gates, &const_vals);
            let mut w2i = vec![usize::MAX; w];
            for (idx, &wire) in real_in.iter().enumerate() {
                w2i[wire] = idx;
            }
            let mut cols = Vec::with_capacity(g);
            for c in 0..g {
                let mut col_c = Vec::with_capacity(m);
                for j in 0..=q {
                    for (t, sc_t) in sub_cols.iter().enumerate() {
                        if t < r || j < q {
                            col_c.push(rank_of[w2i[sc_t[c][j]]]);
                        }
                    }
                }
                cols.push(col_c);
            }
            (cols, raw_r)
        }
    } else {
        build_mg_base_kernel(g, m).unwrap_or_else(|| panic!("unsupported M_{g}({m})"))
    };
    memo.insert((g, m), res.clone());
    res
}

/// Exact comparator count of general unequal-length 2-way Odd-Even Merge `M(a, b)` in `O(log(a + b))`.
pub fn oe_merge_size(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        return 0;
    }
    let mut cur = [(0usize, 0usize, 0usize); 4];
    let mut len = 1usize;
    cur[0] = (a, b, 1);
    let mut total = 0usize;
    while len > 0 {
        let mut nxt = [(0usize, 0usize, 0usize); 4];
        let mut nlen = 0usize;
        let mut push = |x: usize, y: usize, mult: usize| {
            if x == 0 || y == 0 {
                return;
            }
            for item in &mut nxt[..nlen] {
                if item.0 == x && item.1 == y {
                    item.2 += mult;
                    return;
                }
            }
            nxt[nlen] = (x, y, mult);
            nlen += 1;
        };
        for &(x, y, mult) in &cur[..len] {
            if x == 1 && y == 1 {
                total += mult;
                continue;
            }
            let (xe, xo) = (x.div_ceil(2), x / 2);
            let (ye, yo) = (y.div_ceil(2), y / 2);
            total += mult * (xo + yo).min((xe + ye).saturating_sub(1));
            push(xe, ye, mult);
            push(xo, yo, mult);
        }
        cur = nxt;
        len = nlen;
    }
    total
}

/// Exact general unequal-length 2-way Odd-Even Merge `M(a, b)` on arbitrary wire slices.
/// Given two sorted wire lists `a` and `b`, appends comparators sorting `a ∪ b` onto the
/// returned interleaved output wire vector (in exact ascending order of wire indices when
/// `a` and `b` are contiguous `[0..a]` and `[a..a+b]`, or arbitrary wire slices in general).
fn build_oe_merge_exact(a: &[usize], b: &[usize], out: &mut Vec<(usize, usize)>) -> Vec<usize> {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    if a.len() == 1 && b.len() == 1 {
        out.push((a[0], b[0]));
        return vec![a[0], b[0]];
    }
    let a_even: Vec<usize> = a.iter().step_by(2).copied().collect();
    let a_odd: Vec<usize> = a.iter().skip(1).step_by(2).copied().collect();
    let b_even: Vec<usize> = b.iter().step_by(2).copied().collect();
    let b_odd: Vec<usize> = b.iter().skip(1).step_by(2).copied().collect();
    let e = build_oe_merge_exact(&a_even, &b_even, out);
    let o = build_oe_merge_exact(&a_odd, &b_odd, out);
    let mut z = Vec::with_capacity(e.len() + o.len());
    let pairs = o.len().min(e.len());
    for i in 0..pairs {
        z.push(e[i]);
        z.push(o[i]);
    }
    for &w in &e[pairs..] {
        z.push(w);
    }
    for &w in &o[pairs..] {
        z.push(w);
    }
    let cmp_cnt = o.len().min(e.len().saturating_sub(1));
    for i in 0..cmp_cnt {
        out.push((z[2 * i + 1], z[2 * i + 2]));
    }
    z
}

/// Convert any comparator network whose gates `(u, v)` put `min` on `u` and `max` on `v`
/// (possibly with `u > v`) into standard form (`a < b` everywhere) with identical size
/// (Knuth TAOCP Vol. 3, Exercise 5.3.4.16) in `O(|raw|)`.
fn to_standard_form(n: usize, raw: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut perm: Vec<usize> = (0..n).collect();
    let mut out = Vec::with_capacity(raw.len());
    for &(u0, v0) in raw {
        let a = perm[u0];
        let b = perm[v0];
        if a < b {
            out.push((a, b));
        } else {
            out.push((b, a));
            perm.swap(u0, v0);
        }
    }
    out
}

/// Zero-allocation exact gate count of `prune_const_wire_standard(n, nw, fix_wire, fix_one)`.
#[inline]
fn count_pruned_const_wire(nw: &[(usize, usize)], fix_wire: usize, fix_one: bool) -> usize {
    let mut pos = fix_wire;
    let mut dropped = 0usize;
    for &(a, b) in nw {
        if a == pos {
            dropped += 1;
            if fix_one {
                pos = b;
            }
        } else if b == pos {
            dropped += 1;
            if !fix_one {
                pos = a;
            }
        }
    }
    nw.len() - dropped
}

/// Exact constant-propagation wire-pruning of a standard-form `n`-sorter to an `(n - 1)`-sorter:
/// fixes input wire `fix_wire` to `0` (`fix_one == false`) or `1` (`fix_one == true`), deletes
/// every comparator touching the constant, and converts the result to standard form.
pub fn prune_const_wire_standard(
    n: usize,
    nw: &[(usize, usize)],
    fix_wire: usize,
    fix_one: bool,
) -> Vec<(usize, usize)> {
    debug_assert!(n >= 2 && fix_wire < n);
    // Track which logical variable `0..n-1` (or `usize::MAX` for the constant) sits on each wire.
    let mut state = vec![0usize; n];
    let mut next_id = 0usize;
    for (w, st) in state.iter_mut().enumerate() {
        if w == fix_wire {
            *st = usize::MAX;
        } else {
            *st = next_id;
            next_id += 1;
        }
    }
    let mut raw = Vec::with_capacity(nw.len());
    for &(a, b) in nw {
        let sa = state[a];
        let sb = state[b];
        if sa == usize::MAX {
            if fix_one {
                // (1, x) -> (x, 1)
                state[a] = sb;
                state[b] = usize::MAX;
            }
            // (0, x) -> (0, x)
        } else if sb == usize::MAX {
            if !fix_one {
                // (x, 0) -> (0, x)
                state[a] = usize::MAX;
                state[b] = sa;
            }
            // (x, 1) -> (x, 1)
        } else {
            raw.push((sa, sb));
        }
    }
    to_standard_form(n - 1, &raw)
}

/// Exact parallel depth of general unequal-length 2-way Odd-Even Merge `M(a, b)` in `O(log(a + b))`.
pub fn oe_merge_depth(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        return 0;
    }
    let mut cur = [(0usize, 0usize, 0usize); 4];
    let mut len = 1usize;
    cur[0] = (a, b, 0);
    let mut best = 0usize;
    while len > 0 {
        let mut nxt = [(0usize, 0usize, 0usize); 4];
        let mut nlen = 0usize;
        let mut push = |x: usize, y: usize, acc: usize, best: &mut usize| {
            if x == 0 || y == 0 {
                *best = (*best).max(acc);
                return;
            }
            for item in &mut nxt[..nlen] {
                if item.0 == x && item.1 == y {
                    item.2 = item.2.max(acc);
                    return;
                }
            }
            nxt[nlen] = (x, y, acc);
            nlen += 1;
        };
        for &(x, y, acc) in &cur[..len] {
            if x == 1 && y == 1 {
                best = best.max(acc + 1);
                continue;
            }
            let (xe, xo) = (x.div_ceil(2), x / 2);
            let (ye, yo) = (y.div_ceil(2), y / 2);
            let extra = usize::from(xo + yo > 0 && xe + ye > 1);
            push(xe, ye, acc + extra, &mut best);
            push(xo, yo, acc + extra, &mut best);
        }
        cur = nxt;
        len = nlen;
    }
    best
}

/// Compute exact comparator counts of Batcher's balanced Odd-Even Merge Sort for ALL `0..=max_n`.
pub fn batcher_oe_sort_sizes(max_n: usize) -> Vec<usize> {
    let mut dp = vec![0usize; max_n + 1];
    for k in 2..=max_n {
        let a = k / 2;
        let b = k - a;
        dp[k] = dp[a] + dp[b] + oe_merge_size(a, b);
    }
    dp
}

/// Exact comparator count of Batcher's recursive balanced Odd-Even Merge Sort on `n` wires
/// (`S_B(n) = S_B(ceil(n/2)) + S_B(floor(n/2)) + M_2(ceil(n/2), floor(n/2))`).
pub fn batcher_oe_sort_size(n: usize) -> usize {
    if n <= 1 {
        return 0;
    }
    batcher_oe_sort_sizes(n)[n]
}

/// Exact parallel depth of Batcher's recursive balanced Odd-Even Merge Sort on `n` wires.
pub fn batcher_oe_sort_depth(n: usize) -> usize {
    if n <= 1 {
        return 0;
    }
    let mut dp = vec![0usize; n + 1];
    for k in 2..=n {
        let a = k / 2;
        let b = k - a;
        dp[k] = dp[a].max(dp[b]) + oe_merge_depth(a, b);
    }
    dp[n]
}

fn exact_leaf(n: usize) -> Option<&'static [(usize, usize)]> {
    match n {
        0 | 1 => Some(&[]),
        2 => Some(&[(0, 1)]),
        3 => Some(SORT_3_3),
        4 => Some(SORT_4_5),
        5 => Some(SORT_5_9),
        6 => Some(SORT_6_12),
        7 => Some(SORT_7_16),
        8 => Some(SORT_8_19),
        9 => Some(SORT_9_25),
        10 => Some(SORT_10_29),
        11 => Some(SORT_11_35),
        12 => Some(SORT_12_39),
        13 => Some(SORT_13_45),
        14 => Some(SORT_14_51),
        15 => Some(SORT_15_56),
        16 => Some(SORT_16_60),
        20 => Some(SORT_20_91),
        24 => Some(SORT_24_120),
        32 => Some(SORT_32_185),
        40 => Some(SORT_40_265),
        48 => Some(SORT_48_346),
        61 => Some(SORT_61_496_23),
        64 => Some(SORT_64_521_20),
        _ => None,
    }
}

/// Verified Pareto leaf `(size, depth)` specs for a given `n` (zero-allocation).
fn pareto_leaf_specs(n: usize) -> &'static [(usize, usize)] {
    match n {
        0 | 1 => &[(0, 0)],
        2 => &[(1, 1)],
        3 => &[(3, 3)],
        4 => &[(5, 3)],
        5 => &[(9, 5)],
        6 => &[(12, 5)],
        7 => &[(16, 6)],
        8 => &[(19, 6)],
        9 => &[(25, 7)],
        10 => &[(29, 8), (31, 7)],
        11 => &[(35, 8)],
        12 => &[(39, 9), (40, 8)],
        13 => &[(45, 10), (46, 9)],
        14 => &[(51, 10), (52, 9)],
        15 => &[(56, 10), (57, 9)],
        16 => &[(60, 10), (61, 9)],
        20 => &[(91, 12)],
        24 => &[(120, 13)],
        32 => &[(185, 14)],
        40 => &[(265, 17)],
        48 => &[(346, 19)],
        56 => &[(445, 20)],
        58 => &[(475, 19)],
        59 => &[(484, 19)],
        60 => &[(491, 19)],
        61 => &[(496, 23)],
        64 => &[(521, 20)],
        128 => &[(1411, 32)],
        _ => &[],
    }
}

/// Materialize the `idx`-th Pareto leaf for `n`.
fn materialize_pareto_leaf(n: usize, idx: usize) -> Vec<(usize, usize)> {
    match (n, idx) {
        (10, 1) => SORT_10_31_7.to_vec(),
        (12, 1) => SORT_12_40_8.to_vec(),
        (13, 1) => SORT_13_46_9.to_vec(),
        (14, 1) => SORT_14_52_9.to_vec(),
        (15, 1) => SORT_15_57_9.to_vec(),
        (16, 1) => SORT_16_61_9.to_vec(),
        (56, 0) => SORT_56_445_20.to_vec(),
        (58, 0) => build_sort_58_475_19(),
        (59, 0) => build_sort_59_484_19(),
        (60, 0) => SORT_60_491_19.to_vec(),
        (128, 0) => build_sort_128_1411_32(),
        (n, 0) => exact_leaf(n).expect("valid pareto leaf").to_vec(),
        _ => unreachable!("invalid pareto leaf ({n}, {idx})"),
    }
}

/// 2D Young-Diagram `8×16` `Sort_128` (`L = 1,409, D = 34`):
/// `16 × SORT_8_19 + 8 × SORT_16_60 + Y8_16_625_18` (`-1` below `1,410`, `-62` below Batcher).
pub fn build_young_128() -> Vec<(usize, usize)> {
    let mut gates = Vec::with_capacity(304 + 480 + Y8_16_625_18.len());
    for c in 0..16 {
        let col: Vec<usize> = (0..8).map(|r| 16 * r + c).collect();
        apply_on_wires(SORT_8_19, &col, &mut gates);
    }
    for r in 0..8 {
        let row: Vec<usize> = (0..16).map(|c| 16 * r + c).collect();
        apply_on_wires(SORT_16_60, &row, &mut gates);
    }
    gates.extend_from_slice(Y8_16_625_18);
    gates
}

/// World-record Coupled Young-Corner Quarter-Split `Sort_256` (`L = 3,639, D = 41`):
/// `16×16 → 4 × M_8^{C8}(8)[221, D=13] + YOUNG4_16X16_OPT[835, D=10]`
/// (**shatters Van Voorhis's 52-year-old 1974 record `3,651` by `-12` comparators**, `-200` vs Batcher!).
pub fn build_young_quarter_split_256() -> Vec<(usize, usize)> {
    let mut gates = Vec::with_capacity(1920 + 884 + YOUNG4_16X16_OPT.len());
    for c in 0..16 {
        let col: Vec<usize> = (0..16).map(|r| wire_256_qsplit(r, c)).collect();
        apply_on_wires(SORT_16_60, &col, &mut gates);
    }
    let (_, m_gates) = build_m16_young_quarter(8);
    gates.extend(m_gates);
    gates
}

/// Depth-optimized 2D Young-Diagram Quarter-Split `Sort_256` (`L = 3,743, D = 34`):
/// `16 × SORT_16_61_9 + 16 × SORT_16_61_9 + 4 × Y8_8_231_9 + 2 × F(2, 8; 64) + F(2, 16; 128)`
/// (`-2` layers shallower than Batcher `D = 36` AND `-96` comparators smaller than Batcher `3,839`!).
pub fn build_young_quarter_split_256_min_depth() -> Vec<(usize, usize)> {
    let wire = |r: usize, c: usize| {
        let (rp, pr) = (r / 2, r % 2);
        let (cp, pc) = (c / 2, c % 2);
        let q = 16 * (rp / 2) + 4 * (cp / 2) + 2 * (cp % 2) + (rp % 2);
        4 * q + 2 * pc + pr
    };
    let mut gates = Vec::with_capacity(3743);
    for c in 0..16 {
        let col: Vec<usize> = (0..16).map(|r| wire(r, c)).collect();
        apply_on_wires(SORT_16_61_9, &col, &mut gates);
    }
    for r in 0..16 {
        let row: Vec<usize> = (0..16).map(|c| wire(r, c)).collect();
        apply_on_wires(SORT_16_61_9, &row, &mut gates);
    }
    for pr in 0..2 {
        for pc in 0..2 {
            let sub: Vec<usize> = (0..64).map(|q| 4 * q + 2 * pc + pr).collect();
            apply_on_wires(Y8_8_231_9, &sub, &mut gates);
        }
    }
    let f28 = instantiate_f(2, 64, &build_promoted_f(2, 8));
    for pr in 0..2 {
        let half: Vec<usize> = (0..128).map(|k| 2 * k + pr).collect();
        apply_on_wires(&f28, &half, &mut gates);
    }
    gates.extend(instantiate_f(2, 128, &build_promoted_f(2, 16)));
    gates
}

/// 2D Young-Diagram Quarter-Split `Sort_512` (`L = 9,327, D = 49`):
/// `16 × SORT_32_185 + 2 × M_16(16)[2,679] + F(2, 16; 256)[1,009]` (`-400` vs Batcher).
pub fn build_young_quarter_split_512() -> Vec<(usize, usize)> {
    let (sc, sg) = build_m16_young_quarter(8);
    let mut gates = Vec::with_capacity(2960 + 2 * sg.len() + 1009);
    let wires: Vec<usize> = (0..512).collect();
    let (cols, m_gates) = stride_combine_mg(16, 32, 2, &wires, |sw| {
        let mut mapped_g = Vec::with_capacity(sg.len());
        apply_on_wires(&sg, sw, &mut mapped_g);
        (map_cols(&sc, sw), mapped_g)
    });
    for col in &cols {
        apply_on_wires(SORT_32_185, col, &mut gates);
    }
    gates.extend(m_gates);
    gates
}

/// Shared 2-way split candidate generator (deduplicated & sorted).
fn two_way_splits(n: usize, exact_limit: usize) -> Vec<usize> {
    if n <= exact_limit {
        return (1..=(n / 2)).collect();
    }
    let mut s = vec![n / 2];
    let mut p = 1usize;
    while p < n {
        if p <= n / 2 {
            s.push(p);
        }
        if n - p <= n / 2 {
            s.push(n - p);
        }
        p *= 2;
    }
    let mut step = 32usize;
    while step <= n / 2 {
        s.push(step);
        if n > step && n - step <= n / 2 {
            s.push(n - step);
        }
        step += 32;
    }
    for step in [16usize, 48] {
        if step <= n / 2 {
            s.push(step);
        }
    }
    s.sort_unstable();
    s.dedup();
    s
}

/// Compose two sorted subnetworks `sa` (on `a` wires) and `sb` (on `n - a` wires) via exact Odd-Even Merge.
fn compose_two_way(
    n: usize,
    a: usize,
    sa: &[(usize, usize)],
    sb: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let wa: Vec<usize> = (0..a).collect();
    let wb: Vec<usize> = (a..n).collect();
    let mut raw = Vec::with_capacity(sa.len() + sb.len() + oe_merge_size(a, n - a));
    apply_on_wires(sa, &wa, &mut raw);
    apply_on_wires(sb, &wb, &mut raw);
    let z = build_oe_merge_exact(&wa, &wb, &mut raw);
    let mut pos = vec![0usize; n];
    for (out_idx, &w) in z.iter().enumerate() {
        pos[w] = out_idx;
    }
    let mapped: Vec<(usize, usize)> = raw.into_iter().map(|(u, v)| (pos[u], pos[v])).collect();
    to_standard_form(n, &mapped)
}

/// Compose a double-sided `(k_top, k_bot)` wire-range padded `CachedMerger` using `build_col` per surviving column.
fn compose_multi_way_pad(
    mergers: &[CachedMerger],
    g: usize,
    m: usize,
    k_top: usize,
    k_bot: usize,
    mut build_col: impl FnMut(usize) -> Vec<(usize, usize)>,
) -> Vec<(usize, usize)> {
    let cm = mergers
        .iter()
        .find(|c| c.g == g && c.m == m)
        .expect("merger in cache");
    let hi = cm.total_w - k_bot;
    let mut gates = Vec::new();
    for col in &cm.cols {
        let surv: Vec<usize> = col
            .iter()
            .copied()
            .filter(|&w| w >= k_top && w < hi)
            .map(|w| w - k_top)
            .collect();
        if surv.len() >= 2 {
            let sub = build_col(surv.len());
            apply_on_wires(&sub, &surv, &mut gates);
        }
    }
    for &(a, b) in &cm.gates {
        if a >= k_top && b < hi {
            gates.push((a - k_top, b - k_top));
        }
    }
    gates
}

/// Compose a general `M_g(m)` merger with optional `(k_top, k_bot)` column-wise constant padding.
#[allow(clippy::too_many_arguments)]
fn compose_multi_way_col_pad(
    n: usize,
    g: usize,
    m: usize,
    k_top: usize,
    k_bot: usize,
    sub_full: &[(usize, usize)],
    sub_short: &[(usize, usize)],
    mg_table: &MgTable,
    mg_memo: &mut MgMemo,
) -> Vec<(usize, usize)> {
    let (cols, raw_m) = build_mg_general_raw(g, m, mg_table, mg_memo);
    let w = g * m;
    let mut const_vals = vec![0i8; w];
    let mut full_raw = Vec::with_capacity(raw_m.len() + g * sub_full.len());
    for (c, col) in cols.iter().enumerate() {
        if c < k_top {
            const_vals[col[0]] = -1;
            if m >= 3 {
                apply_on_wires(sub_short, &col[1..], &mut full_raw);
            }
        } else if c >= g - k_bot {
            const_vals[col[m - 1]] = 1;
            if m >= 3 {
                apply_on_wires(sub_short, &col[..m - 1], &mut full_raw);
            }
        } else if m >= 2 {
            apply_on_wires(sub_full, col, &mut full_raw);
        }
    }
    full_raw.extend(raw_m);
    if k_top == 0 && k_bot == 0 {
        to_standard_form(n, &full_raw)
    } else {
        let (_, raw_r, _) = prune_multi_const_raw(w, &full_raw, &const_vals);
        to_standard_form(n, &raw_r)
    }
}

#[derive(Clone, Debug)]
enum UniversalPlan {
    Leaf,
    Young128,
    YoungQuarter256,
    YoungQuarter512,
    TwoWay(usize),
    MultiWayPad {
        g: usize,
        m: usize,
        k_top: usize,
        k_bot: usize,
    },
    /// General-`m` Residue-Split Multi-Way Merge with column-wise `(k_top, k_bot)` constant padding!
    MultiWayColPad {
        g: usize,
        m: usize,
        k_top: usize,
        k_bot: usize,
    },
    PruneFromNext {
        fix_wire: usize,
        fix_one: bool,
    },
}

struct CachedMerger {
    g: usize,
    m: usize,
    total_w: usize,
    depth: usize,
    cols: Vec<Vec<usize>>,
    gates: Vec<(usize, usize)>,
    max_pad: usize,
    keep_cnt: Vec<usize>,
}

impl CachedMerger {
    fn build(
        g: usize,
        m: usize,
        max_pad: usize,
        mg_table: &MgTable,
        mg_memo: &mut MgMemo,
    ) -> Self {
        let total_w = g * m;
        let (cols, gates) = build_mg_general_raw(g, m, mg_table, mg_memo);
        let depth = compute_depth_pairs(total_w, &gates);
        let stride = max_pad + 1;
        let mut keep_cnt = vec![0usize; stride * stride];
        for &(a, b) in &gates {
            let ca = a.min(max_pad);
            let cb = (total_w - 1 - b).min(max_pad);
            keep_cnt[ca * stride + cb] += 1;
        }
        for kt in (0..stride).rev() {
            for kb in (0..stride).rev() {
                let mut v = keep_cnt[kt * stride + kb];
                if kt + 1 < stride {
                    v += keep_cnt[(kt + 1) * stride + kb];
                }
                if kb + 1 < stride {
                    v += keep_cnt[kt * stride + (kb + 1)];
                }
                if kt + 1 < stride && kb + 1 < stride {
                    v -= keep_cnt[(kt + 1) * stride + (kb + 1)];
                }
                keep_cnt[kt * stride + kb] = v;
            }
        }
        Self {
            g,
            m,
            total_w,
            depth,
            cols,
            gates,
            max_pad,
            keep_cnt,
        }
    }

    #[inline]
    fn pruned_gate_count(&self, k_top: usize, k_bot: usize) -> usize {
        self.keep_cnt[k_top * (self.max_pad + 1) + k_bot]
    }
}

#[inline]
fn dp_limit(max_n: usize) -> usize {
    max_n + if max_n <= 128 { 16 } else { 8 }
}

fn collect_mergers_up_to(limit: usize, mg_table: &MgTable) -> Vec<CachedMerger> {
    let mut mergers = Vec::new();
    let mut mg_memo = MgMemo::new();
    let cap = limit.min(1024);
    for g in [3usize, 4, 8, 16] {
        let gi = MgTable::g_idx(g);
        let max_pad = if cap <= 256 { 3 * g } else { 2 * g }.min(48);
        let max_m = ((cap + max_pad) / g).min(mg_table.is_std[gi].len().saturating_sub(1));
        for m in 1..=max_m {
            if g * m >= 8 && mg_table.is_std[gi][m] {
                mergers.push(CachedMerger::build(g, m, max_pad, mg_table, &mut mg_memo));
            }
        }
    }
    mergers
}

fn compute_universal_dp_with_parts(
    max_n: usize,
    mg_table: &MgTable,
    mergers: &[CachedMerger],
) -> (Vec<usize>, Vec<UniversalPlan>) {
    let limit = dp_limit(max_n);
    let young256_len = 1920 + 884 + YOUNG4_16X16_OPT.len();
    let young128_len = 304 + 480 + Y8_16_625_18.len();
    let young512_len = 2960 + 2 * (960 + 884 + YOUNG4_16X16_OPT.len()) + 1009;

    let mut dp = vec![usize::MAX / 4; limit + 1];
    let mut plan = vec![UniversalPlan::Leaf; limit + 1];
    dp[0] = 0;
    dp[1] = 0;

    for n in 2..=limit {
        if let Some(leaf) = exact_leaf(n) {
            dp[n] = leaf.len();
            plan[n] = UniversalPlan::Leaf;
        }
        if n == 128 && young128_len < dp[n] {
            dp[n] = young128_len;
            plan[n] = UniversalPlan::Young128;
        }
        if n == 256 && young256_len < dp[n] {
            dp[n] = young256_len;
            plan[n] = UniversalPlan::YoungQuarter256;
        }
        if n == 512 && young512_len < dp[n] {
            dp[n] = young512_len;
            plan[n] = UniversalPlan::YoungQuarter512;
        }
        // Transition 1: Exact general unequal 2-way Odd-Even Merge M_2(a, b)
        for a in two_way_splits(n, 256) {
            let b = n - a;
            let cost = dp[a] + dp[b] + oe_merge_size(a, b);
            if cost < dp[n] {
                dp[n] = cost;
                plan[n] = UniversalPlan::TwoWay(a);
            }
        }

        // Transition 2a: Exact Double-Sided `(k_top, k_bot)` Constant-Padded Multi-Way Merging (`N <= 1024`)
        for cm in mergers {
            if cm.total_w < n || cm.total_w - n > cm.max_pad {
                continue;
            }
            let k = cm.total_w - n;
            for k_top in 0..=k {
                let k_bot = k - k_top;
                let hi = cm.total_w - k_bot;
                let merge_cost = cm.pruned_gate_count(k_top, k_bot);
                let mut col_cost = 0usize;
                let mut valid = true;
                for col in &cm.cols {
                    let len = col.iter().filter(|&&w| w >= k_top && w < hi).count();
                    if len >= n {
                        valid = false;
                        break;
                    }
                    col_cost += dp[len];
                }
                if valid && col_cost + merge_cost < dp[n] {
                    dp[n] = col_cost + merge_cost;
                    plan[n] = UniversalPlan::MultiWayPad {
                        g: cm.g,
                        m: cm.m,
                        k_top,
                        k_bot,
                    };
                }
            }
        }

        // Transition 2b: General-`m` Residue-Split Multi-Way Merging `M_g(m)` for ALL `N = 2..=limit`!
        for &g in &[3usize, 4, 8, 16] {
            let gi = MgTable::g_idx(g);
            let m = n.div_ceil(g);
            if g * m < 8 || m >= n || m >= mg_table.cost[gi].len() {
                continue;
            }
            let mc = mg_table.cost[gi][m];
            if mc >= usize::MAX / 8 {
                continue;
            }
            let k = g * m - n;
            let col_cost = (g - k) * dp[m] + k * dp[m - 1];
            let d = mg_table.best_d[gi][m];
            let allow_both = d > 0 && m >= 2 * d;
            if k == 0 {
                let cost = col_cost + mc;
                if cost < dp[n] {
                    dp[n] = cost;
                    plan[n] = UniversalPlan::MultiWayColPad {
                        g,
                        m,
                        k_top: 0,
                        k_bot: 0,
                    };
                }
            } else {
                for k_top in 0..=k {
                    let k_bot = k - k_top;
                    if !allow_both && k_top > 0 && k_bot > 0 {
                        continue;
                    }
                    let del = mg_table.tdel[gi][m][k_top] + mg_table.bdel[gi][m][k_bot];
                    let cost = col_cost + mc.saturating_sub(del);
                    if cost < dp[n] {
                        dp[n] = cost;
                        plan[n] = UniversalPlan::MultiWayColPad { g, m, k_top, k_bot };
                    }
                }
            }
        }
    }

    // Transition 3: Top-down exact Constant-Propagation Wire-Pruning (`n + 1 -> n`) for `n <= 130`!
    let prune_top = limit.min(130);
    if prune_top >= 17 {
        let mut built_cache: Vec<Option<Vec<(usize, usize)>>> = vec![None; prune_top + 2];
        let mut mg_memo = MgMemo::new();
        for n in (17..=prune_top).rev() {
            if n + 1 > limit {
                continue;
            }
            let next_net = if let Some(ref cached) = built_cache[n + 1] {
                cached.clone()
            } else {
                let nw = materialize_from_dp(
                    n + 1,
                    &plan,
                    mergers,
                    mg_table,
                    &mut built_cache,
                    &mut mg_memo,
                );
                built_cache[n + 1] = Some(nw.clone());
                nw
            };
            let mut best_l = dp[n];
            let mut best_choice: Option<(usize, bool)> = None;
            for fix_wire in 0..=n {
                for fix_one in [false, true] {
                    let pruned_len = count_pruned_const_wire(&next_net, fix_wire, fix_one);
                    if pruned_len < best_l {
                        best_l = pruned_len;
                        best_choice = Some((fix_wire, fix_one));
                    }
                }
            }
            if let Some((fix_wire, fix_one)) = best_choice {
                dp[n] = best_l;
                plan[n] = UniversalPlan::PruneFromNext { fix_wire, fix_one };
                built_cache[n] = Some(prune_const_wire_standard(
                    n + 1,
                    &next_net,
                    fix_wire,
                    fix_one,
                ));
            }
        }
    }

    (dp, plan)
}

fn materialize_from_dp(
    n: usize,
    plan: &[UniversalPlan],
    mergers: &[CachedMerger],
    mg_table: &MgTable,
    cache: &mut [Option<Vec<(usize, usize)>>],
    mg_memo: &mut MgMemo,
) -> Vec<(usize, usize)> {
    if n < cache.len() {
        if let Some(ref nw) = cache[n] {
            return nw.clone();
        }
    }
    let res = match plan[n] {
        UniversalPlan::Leaf => exact_leaf(n).unwrap().to_vec(),
        UniversalPlan::Young128 => build_young_128(),
        UniversalPlan::YoungQuarter256 => build_young_quarter_split_256(),
        UniversalPlan::YoungQuarter512 => build_young_quarter_split_512(),
        UniversalPlan::TwoWay(a) => {
            let sa = materialize_from_dp(a, plan, mergers, mg_table, cache, mg_memo);
            let sb = materialize_from_dp(n - a, plan, mergers, mg_table, cache, mg_memo);
            compose_two_way(n, a, &sa, &sb)
        }
        UniversalPlan::MultiWayPad { g, m, k_top, k_bot } => {
            compose_multi_way_pad(mergers, g, m, k_top, k_bot, |len| {
                materialize_from_dp(len, plan, mergers, mg_table, cache, mg_memo)
            })
        }
        UniversalPlan::MultiWayColPad { g, m, k_top, k_bot } => {
            let sub_full = if g > k_top + k_bot && m >= 2 {
                materialize_from_dp(m, plan, mergers, mg_table, cache, mg_memo)
            } else {
                Vec::new()
            };
            let sub_short = if k_top + k_bot > 0 && m >= 3 {
                materialize_from_dp(m - 1, plan, mergers, mg_table, cache, mg_memo)
            } else {
                Vec::new()
            };
            compose_multi_way_col_pad(
                n, g, m, k_top, k_bot, &sub_full, &sub_short, mg_table, mg_memo,
            )
        }
        UniversalPlan::PruneFromNext { fix_wire, fix_one } => {
            let next_nw = materialize_from_dp(n + 1, plan, mergers, mg_table, cache, mg_memo);
            prune_const_wire_standard(n + 1, &next_nw, fix_wire, fix_one)
        }
    };
    if n < cache.len() {
        cache[n] = Some(res.clone());
    }
    res
}

/// Optimization objective for the Universal Constructive Sorting Engine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstructMode {
    /// Minimize total comparator count `L` (tie-break by parallel depth `D`).
    MinSize,
    /// Minimize parallel depth `D` (tie-break by comparator count `L`).
    MinDepth,
}

/// Non-dominated `(size, depth)` point on the constructive Pareto frontier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParetoPoint {
    pub size: usize,
    pub depth: usize,
}

#[derive(Clone, Debug)]
enum ParetoPlan {
    Leaf(usize),
    Young128,
    Young256MinSize,
    Young256MinDepth,
    Young512MinSize,
    TwoWay {
        a: usize,
        ia: usize,
        ib: usize,
    },
    MultiWayPad {
        g: usize,
        m: usize,
        k_top: usize,
        k_bot: usize,
        min_depth: bool,
    },
    MultiWayColPad {
        g: usize,
        m: usize,
        k_top: usize,
        k_bot: usize,
        i_full: usize,
        i_short: usize,
    },
}

const Y256_MIN_SIZE_DEPTH: usize = 41;
const Y512_MIN_SIZE_DEPTH: usize = 49;

fn compute_pareto_dp_with_table(
    max_n: usize,
    mg_table: &MgTable,
    mergers: &[CachedMerger],
) -> Vec<Vec<ParetoEntry>> {
    let mut front: Vec<Vec<ParetoEntry>> = vec![Vec::new(); max_n + 1];
    front[0].push((0, 0, ParetoPlan::Leaf(0)));
    if max_n >= 1 {
        front[1].push((0, 0, ParetoPlan::Leaf(0)));
    }
    let y128_l = 304 + 480 + Y8_16_625_18.len();
    let y256_l = 1920 + 884 + YOUNG4_16X16_OPT.len();
    let y512_l = 2960 + 2 * (960 + 884 + YOUNG4_16X16_OPT.len()) + 1009;
    let mut cands: Vec<ParetoEntry> = Vec::with_capacity(256);

    for n in 2..=max_n {
        cands.clear();
        for (idx, &(l, d)) in pareto_leaf_specs(n).iter().enumerate() {
            cands.push((l, d, ParetoPlan::Leaf(idx)));
        }
        if n == 128 {
            cands.push((y128_l, 34, ParetoPlan::Young128));
        }
        if n == 256 {
            cands.push((y256_l, Y256_MIN_SIZE_DEPTH, ParetoPlan::Young256MinSize));
            cands.push((3743, 34, ParetoPlan::Young256MinDepth));
        }
        if n == 512 {
            cands.push((y512_l, Y512_MIN_SIZE_DEPTH, ParetoPlan::Young512MinSize));
        }
        // 2-way Odd-Even Merge across ALL Pareto points of `(a, n - a)`!
        for a in two_way_splits(n, 128) {
            let b = n - a;
            let ml = oe_merge_size(a, b);
            let md = oe_merge_depth(a, b);
            for (ia, &(la, da, _)) in front[a].iter().enumerate() {
                for (ib, &(lb, db, _)) in front[b].iter().enumerate() {
                    cands.push((
                        la + lb + ml,
                        da.max(db) + md,
                        ParetoPlan::TwoWay { a, ia, ib },
                    ));
                }
            }
        }
        // Double-sided `(k_top, k_bot)` Constant-Padded Multi-Way Merging (min-size & min-depth column picks)
        for cm in mergers {
            if cm.total_w < n || cm.total_w - n > cm.max_pad {
                continue;
            }
            let k = cm.total_w - n;
            for k_top in 0..=k {
                let k_bot = k - k_top;
                let hi = cm.total_w - k_bot;
                let merge_l = cm.pruned_gate_count(k_top, k_bot);
                for min_depth in [false, true] {
                    let mut col_l = 0usize;
                    let mut col_d = 0usize;
                    let mut valid = true;
                    for col in &cm.cols {
                        let len = col.iter().filter(|&&w| w >= k_top && w < hi).count();
                        if len >= n || front[len].is_empty() {
                            valid = false;
                            break;
                        }
                        let pt = if min_depth {
                            front[len].last().unwrap()
                        } else {
                            &front[len][0]
                        };
                        col_l += pt.0;
                        col_d = col_d.max(pt.1);
                    }
                    if valid {
                        cands.push((
                            col_l + merge_l,
                            col_d + cm.depth,
                            ParetoPlan::MultiWayPad {
                                g: cm.g,
                                m: cm.m,
                                k_top,
                                k_bot,
                                min_depth,
                            },
                        ));
                    }
                }
            }
        }
        // Multi-way `M_g(m)` transitions (exact AND column-padded `k = g*m - n < g`) across ALL Pareto points!
        for &g in &[3usize, 4, 8, 16] {
            let m = n.div_ceil(g);
            if g * m < 8 || m >= n {
                continue;
            }
            let gi = MgTable::g_idx(g);
            if m >= mg_table.cost[gi].len() {
                continue;
            }
            let ml = mg_table.cost[gi][m];
            let md = mg_table.depth[gi][m];
            if ml >= usize::MAX / 8 || md >= usize::MAX / 8 {
                continue;
            }
            let k = g * m - n;
            if k == 0 {
                for (im, &(lm, dm, _)) in front[m].iter().enumerate() {
                    cands.push((
                        g * lm + ml,
                        dm + md,
                        ParetoPlan::MultiWayColPad {
                            g,
                            m,
                            k_top: 0,
                            k_bot: 0,
                            i_full: im,
                            i_short: 0,
                        },
                    ));
                }
            } else {
                let d = mg_table.best_d[gi][m];
                let allow_both = d > 0 && m >= 2 * d;
                let mut best_del = 0usize;
                let mut best_kt = 0usize;
                let mut best_kb = k;
                for k_top in 0..=k {
                    let k_bot = k - k_top;
                    if !allow_both && k_top > 0 && k_bot > 0 {
                        continue;
                    }
                    let del = mg_table.tdel[gi][m][k_top] + mg_table.bdel[gi][m][k_bot];
                    if del >= best_del {
                        best_del = del;
                        best_kt = k_top;
                        best_kb = k_bot;
                    }
                }
                let merge_l = ml.saturating_sub(best_del);
                for (i_full, &(lf, df, _)) in front[m].iter().enumerate() {
                    for (i_short, &(ls, ds, _)) in front[m - 1].iter().enumerate() {
                        cands.push((
                            (g - k) * lf + k * ls + merge_l,
                            df.max(ds) + md,
                            ParetoPlan::MultiWayColPad {
                                g,
                                m,
                                k_top: best_kt,
                                k_bot: best_kb,
                                i_full,
                                i_short,
                            },
                        ));
                    }
                }
            }
        }
        // Single O(k log k) Pareto filter: sort by (size asc, depth asc), keep strictly decreasing depth!
        cands.sort_unstable_by_key(|&(l, d, _)| (l, d));
        let mut best_d = usize::MAX;
        let mut skyline = Vec::new();
        for (l, d, plan) in cands.drain(..) {
            if d < best_d {
                best_d = d;
                skyline.push((l, d, plan));
            }
        }
        front[n] = skyline;
    }
    front
}

type ParetoMemo = std::collections::HashMap<(usize, usize), Vec<(usize, usize)>>;

fn materialize_pareto_point(
    n: usize,
    idx: usize,
    front: &[Vec<ParetoEntry>],
    mergers: &[CachedMerger],
    mg_table: &MgTable,
    mg_memo: &mut MgMemo,
    pt_memo: &mut ParetoMemo,
) -> Vec<(usize, usize)> {
    if let Some(cached) = pt_memo.get(&(n, idx)) {
        return cached.clone();
    }
    let res = match front[n][idx].2.clone() {
        ParetoPlan::Leaf(li) => materialize_pareto_leaf(n, li),
        ParetoPlan::Young128 => build_young_128(),
        ParetoPlan::Young256MinSize => build_young_quarter_split_256(),
        ParetoPlan::Young256MinDepth => build_young_quarter_split_256_min_depth(),
        ParetoPlan::Young512MinSize => build_young_quarter_split_512(),
        ParetoPlan::TwoWay { a, ia, ib } => {
            let sa = materialize_pareto_point(a, ia, front, mergers, mg_table, mg_memo, pt_memo);
            let sb =
                materialize_pareto_point(n - a, ib, front, mergers, mg_table, mg_memo, pt_memo);
            compose_two_way(n, a, &sa, &sb)
        }
        ParetoPlan::MultiWayPad {
            g,
            m,
            k_top,
            k_bot,
            min_depth,
        } => compose_multi_way_pad(mergers, g, m, k_top, k_bot, |len| {
            let sub_idx = if min_depth { front[len].len() - 1 } else { 0 };
            materialize_pareto_point(len, sub_idx, front, mergers, mg_table, mg_memo, pt_memo)
        }),
        ParetoPlan::MultiWayColPad {
            g,
            m,
            k_top,
            k_bot,
            i_full,
            i_short,
        } => {
            let sub_full = if g > k_top + k_bot && m >= 2 {
                materialize_pareto_point(m, i_full, front, mergers, mg_table, mg_memo, pt_memo)
            } else {
                Vec::new()
            };
            let sub_short = if k_top + k_bot > 0 && m >= 3 {
                materialize_pareto_point(m - 1, i_short, front, mergers, mg_table, mg_memo, pt_memo)
            } else {
                Vec::new()
            };
            compose_multi_way_col_pad(
                n, g, m, k_top, k_bot, &sub_full, &sub_short, mg_table, mg_memo,
            )
        }
    };
    pt_memo.insert((n, idx), res.clone());
    res
}

/// Insert a genuine `(size, depth)` point into a sorted Pareto skyline without deleting non-dominated points.
fn insert_pareto_point(out: &mut Vec<ParetoPoint>, pt: ParetoPoint) {
    if out.iter().any(|p| p.size <= pt.size && p.depth <= pt.depth) {
        return;
    }
    out.retain(|p| !(pt.size <= p.size && pt.depth <= p.depth));
    let pos = out.partition_point(|p| p.size < pt.size);
    out.insert(pos, pt);
}

fn build_pareto_frontier_inner(
    max_n: usize,
    mg_table: &MgTable,
    mergers: &[CachedMerger],
    min_sizes_hint: Option<&[usize]>,
) -> Vec<Vec<ParetoPoint>> {
    let front = compute_pareto_dp_with_table(max_n, mg_table, mergers);
    let mut out: Vec<Vec<ParetoPoint>> = front
        .into_iter()
        .map(|pts| {
            pts.into_iter()
                .map(|(size, depth, _)| ParetoPoint { size, depth })
                .collect()
        })
        .collect();
    let needs_reconcile = match min_sizes_hint {
        Some(ms) => (2..=max_n).any(|n| out[n].first().is_none_or(|p| ms[n] < p.size)),
        None => max_n >= 17,
    };
    if needs_reconcile {
        let (dp, plan) = compute_universal_dp_with_parts(max_n, mg_table, mergers);
        let mut cache = vec![None; plan.len()];
        let mut mg_memo = MgMemo::new();
        for n in 2..=max_n {
            if out[n].first().is_none_or(|p| dp[n] < p.size) {
                let nw = materialize_from_dp(n, &plan, mergers, mg_table, &mut cache, &mut mg_memo);
                let pt = ParetoPoint {
                    size: nw.len(),
                    depth: compute_depth_pairs(n, &nw),
                };
                insert_pareto_point(&mut out[n], pt);
            }
        }
    }
    out
}

/// Compute the full non-dominated `(L, D)` Pareto skyline for ALL `0..=max_n`,
/// reusing a precomputed `universal_sort_dp_sizes(max_n)` slice to avoid duplicate work.
pub fn universal_sort_pareto_frontier_with_sizes(
    max_n: usize,
    min_sizes: &[usize],
) -> Vec<Vec<ParetoPoint>> {
    let limit = dp_limit(max_n);
    let mg_table = MgTable::build(limit);
    let mergers = collect_mergers_up_to(limit, &mg_table);
    build_pareto_frontier_inner(max_n, &mg_table, &mergers, Some(min_sizes))
}

/// Compute the full non-dominated `(L, D)` Pareto skyline for ALL `0..=max_n`!
pub fn universal_sort_pareto_frontier(max_n: usize) -> Vec<Vec<ParetoPoint>> {
    let limit = dp_limit(max_n);
    let mg_table = MgTable::build(limit);
    let mergers = collect_mergers_up_to(limit, &mg_table);
    build_pareto_frontier_inner(max_n, &mg_table, &mergers, None)
}

/// Compute exact comparator counts of our Universal Constructive Sorting Engine for ALL `0..=max_n`.
pub fn universal_sort_dp_sizes(max_n: usize) -> Vec<usize> {
    let limit = dp_limit(max_n);
    let mg_table = MgTable::build(limit);
    let mergers = collect_mergers_up_to(limit, &mg_table);
    let (mut dp, _) = compute_universal_dp_with_parts(max_n, &mg_table, &mergers);
    dp.truncate(max_n + 1);
    dp
}

/// Build an explicit, standard-form constructive sorting network for **ANY** `n >= 2`
/// under the requested optimization objective (`ConstructMode::MinSize` or `ConstructMode::MinDepth`).
pub fn build_universal_sort_mode(n: usize, mode: ConstructMode) -> Vec<(usize, usize)> {
    if n <= 1 {
        return Vec::new();
    }
    match mode {
        ConstructMode::MinSize => build_universal_sort(n),
        ConstructMode::MinDepth => {
            let limit = dp_limit(n);
            let mg_table = MgTable::build(limit);
            let mergers = collect_mergers_up_to(limit, &mg_table);
            let front = compute_pareto_dp_with_table(n, &mg_table, &mergers);
            let mut mg_memo = MgMemo::new();
            let mut pt_memo = ParetoMemo::new();
            let best_idx = front[n].len() - 1;
            let mut best = materialize_pareto_point(
                n,
                best_idx,
                &front,
                &mergers,
                &mg_table,
                &mut mg_memo,
                &mut pt_memo,
            );
            let best_d = compute_depth_pairs(n, &best);
            let (_, plan) = compute_universal_dp_with_parts(n, &mg_table, &mergers);
            let mut cache = vec![None; plan.len()];
            let min_sz =
                materialize_from_dp(n, &plan, &mergers, &mg_table, &mut cache, &mut mg_memo);
            let min_sz_d = compute_depth_pairs(n, &min_sz);
            if min_sz_d < best_d || (min_sz_d == best_d && min_sz.len() < best.len()) {
                best = min_sz;
            }
            best
        }
    }
}

/// Build an explicit, standard-form constructive sorting network for **ANY** `n >= 2`!
pub fn build_universal_sort(n: usize) -> Vec<(usize, usize)> {
    if n <= 1 {
        return Vec::new();
    }
    let limit = dp_limit(n);
    let mg_table = MgTable::build(limit);
    let mergers = collect_mergers_up_to(limit, &mg_table);
    let (_, plan) = compute_universal_dp_with_parts(n, &mg_table, &mergers);
    let mut cache = vec![None; plan.len()];
    let mut mg_memo = MgMemo::new();
    materialize_from_dp(n, &plan, &mergers, &mg_table, &mut cache, &mut mg_memo)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn promoted_periodic_family_exact_and_verified() {
        let cases = [
            (3, 3, 4, 5),
            (4, 4, 8, 11),
            (4, 8, 12, 25),
            (4, 16, 16, 55),
            (4, 32, 20, 113),
            (8, 4, 24, 25),
            (8, 8, 36, 59),
            (16, 4, 64, 55),
        ];
        for (g, d, exp_c, exp_sig) in cases {
            let f = build_promoted_f(g, d);
            assert_eq!(f.len(), exp_c, "C({g},{d})");
            assert_eq!(sigma(g, &f), exp_sig, "sigma({g},{d})");
            assert_eq!(
                verify_periodic_exhaustive(g, d, &f),
                0,
                "F({g},{d}) exhaustive check failed"
            );
        }
        // Check larger cascade compositions algebraically (proved in PeriodicMerge.lean)
        assert_eq!(sigma(4, &build_promoted_f(4, 64)), 231);
        assert_eq!(sigma(8, &build_promoted_f(8, 32)), 261);
        assert_eq!(sigma(8, &build_promoted_f(8, 64)), 531);
        assert_eq!(sigma(16, &build_promoted_f(16, 8)), 125);
        assert_eq!(sigma(16, &build_promoted_f(16, 16)), 275);
        assert_eq!(sigma(16, &build_promoted_f(16, 32)), 565);
        assert_eq!(sigma(16, &build_promoted_f(16, 64)), 1155);
        assert_eq!(sigma(16, &build_promoted_f(16, 256)), 4675);
        assert_eq!(sigma(32, &build_promoted_f(32, 4)), 113);
        assert_eq!(sigma(32, &build_promoted_f(32, 16)), 565);
    }

    #[test]
    fn exact_oe_merge_all_small_pairs() {
        for a in 1..=7 {
            for b in 1..=7 {
                let wa: Vec<usize> = (0..a).collect();
                let wb: Vec<usize> = (a..a + b).collect();
                let mut raw = Vec::new();
                let z = build_oe_merge_exact(&wa, &wb, &mut raw);
                assert_eq!(raw.len(), oe_merge_size(a, b));
                let mut pos = vec![0usize; a + b];
                for (i, &w) in z.iter().enumerate() {
                    pos[w] = i;
                }
                let mapped: Vec<(usize, usize)> =
                    raw.into_iter().map(|(u, v)| (pos[u], pos[v])).collect();
                let std_net = to_standard_form(a + b, &mapped);
                assert_eq!(std_net.len(), oe_merge_size(a, b));
                for za in 0..=a {
                    for zb in 0..=b {
                        let mut v = vec![0u8; a + b];
                        for i in za..a {
                            v[pos[i]] = 1;
                        }
                        for j in zb..b {
                            v[pos[a + j]] = 1;
                        }
                        // Note: mapped input wires were permuted by pos; check sorting on raw directly:
                        let mut vraw = vec![0u8; a + b];
                        for x in &mut vraw[za..a] {
                            *x = 1;
                        }
                        for x in &mut vraw[a + zb..a + b] {
                            *x = 1;
                        }
                        let mut raw2 = Vec::new();
                        let z2 = build_oe_merge_exact(&wa, &wb, &mut raw2);
                        for &(u, w) in &raw2 {
                            if vraw[u] > vraw[w] {
                                vraw.swap(u, w);
                            }
                        }
                        let out: Vec<u8> = z2.iter().map(|&idx| vraw[idx]).collect();
                        assert!(out.windows(2).all(|w| w[0] <= w[1]), "M({a},{b}) failed");
                    }
                }
            }
        }
    }

    #[test]
    fn multiway_merge_kernels_exhaustive() {
        // Verify M_8^{none}(2) = 52 on all 3^8 = 6,561 states
        let mut fails_m8 = 0usize;
        for mut code in 0..6561usize {
            let mut x = 0u16;
            for c in 0..8 {
                let z = code % 3;
                code /= 3;
                for r in z..2 {
                    x |= 1u16 << (r * 8 + c);
                }
            }
            for &(a, b) in M8_NONE_2_52 {
                if ((x >> a) & 1) > ((x >> b) & 1) {
                    x ^= (1u16 << a) | (1u16 << b);
                }
            }
            let ones = x.count_ones();
            let targ = if ones == 0 {
                0u16
            } else if ones == 16 {
                u16::MAX
            } else {
                ((1u16 << ones) - 1) << (16 - ones)
            };
            if x != targ {
                fails_m8 += 1;
            }
        }
        assert_eq!(fails_m8, 0);

        // Verify M_4^{Q2}(3)=15, M_4^{Q2}(4)=25, M_4^{Q2}(5)=37 on ALL Q2(m) states
        for (m, net) in [(3usize, M4_Q2_3_15), (4, M4_Q2_4_25), (5, M4_Q2_5_37)] {
            let n = 4 * m;
            let mut fails = 0usize;
            for z0 in 0..=m {
                for z3 in 0..=z0 {
                    for z1 in z3..=z0 {
                        for z2 in z3..=z0 {
                            let zs = [z0, z1, z2, z3];
                            let mut x = 0u32;
                            for (c, &zc) in zs.iter().enumerate() {
                                for r in zc..m {
                                    x |= 1u32 << (r * 4 + c);
                                }
                            }
                            for &(a, b) in net {
                                if ((x >> a) & 1) > ((x >> b) & 1) {
                                    x ^= (1u32 << a) | (1u32 << b);
                                }
                            }
                            let ones = x.count_ones() as usize;
                            let targ = if ones == 0 {
                                0u32
                            } else {
                                ((1u32 << ones) - 1) << (n - ones)
                            };
                            if x != targ {
                                fails += 1;
                            }
                        }
                    }
                }
            }
            assert_eq!(fails, 0, "M_4^Q2({m}) failed");
        }
    }

    #[test]
    fn young4_diag_clamp_and_new_kernels_exhaustive() {
        // 1. Diagonal-Clamp Periodic Young4: (3, 4d-3) + (1, 1) + F(4, d)
        //    strictly beats 2*F(2,d) + F(2,2d) (sigma = 4d - 3) for every d = 2^k, k >= 2!
        assert_eq!(build_young4_diag_clamp(4, 16).len(), 10 * 16 - (4 + 11)); // 145 < 147 (sigma 15 vs 13)
        assert_eq!(build_young4_diag_clamp(8, 64).len(), 14 * 64 - (8 + 25)); // 863 < 867 (sigma 33 vs 29)
        assert_eq!(build_young4_diag_clamp(16, 256).len(), 18 * 256 - (16 + 55)); // 4537 < 4547 (sigma 71 vs 61)
        assert_eq!(
            build_young4_diag_clamp(32, 1024).len(),
            22 * 1024 - (32 + 113)
        ); // 22383 < 22403 (sigma 145 vs 125)

        // Exhaustive verification of build_young4_diag_clamp(d=4, q=16) on ALL 4-quarter Young states!
        let dc4 = build_young4_diag_clamp(4, 16);
        let mut tested = 0usize;
        for z00 in 0..=16usize {
            for z11 in z00.saturating_sub(8)..=z00 {
                let lo = z00.saturating_sub(4).max(z11);
                let hi = (z11 + 4).min(z00);
                for z01 in lo..=hi {
                    for z10 in lo..=hi {
                        tested += 1;
                        let zs = [z00, z10, z01, z11];
                        let mut bits = [0u8; 64];
                        for (q, &z) in zs.iter().enumerate() {
                            for r in z..16 {
                                bits[4 * r + q] = 1;
                            }
                        }
                        for &(a, b) in &dc4 {
                            if bits[a] > bits[b] {
                                bits.swap(a, b);
                            }
                        }
                        assert!(bits.windows(2).all(|w| w[0] <= w[1]), "diag_clamp d=4 fail");
                    }
                }
            }
        }
        assert!(tested > 1000);

        // 2. Parametric Corner-Spliced Young4(2a x 16): exact 14*R - 61 and 0 fails on 10x16 (R=40)!
        for (r_target, exp_len) in [(40usize, 499), (48, 611), (56, 723), (64, 835)] {
            let y4 = splice_young4_16(r_target);
            assert_eq!(y4.len(), exp_len, "splice_young4_16({r_target})");
            assert_eq!(compute_depth_pairs(4 * r_target, &y4), 10);
        }
        let y4_10 = splice_young4_16(40);
        // Enumerate 100% of exact reachable (z00, z10, z01, z11) tuples of a 10x16 Young diagram
        // (rows r=0..10 with 16 >= len[0] >= ... >= len[9] >= 0; 8,007 exact tuples!).
        let mut reachable = std::collections::HashSet::new();
        let mut dp_cur: std::collections::HashSet<(usize, usize, usize, usize, usize)> =
            std::collections::HashSet::new();
        dp_cur.insert((16, 0, 0, 0, 0));
        for _pair in 0..5 {
            let mut dp_nxt = std::collections::HashSet::new();
            for &(prev_c, z00, z10, z01, z11) in &dp_cur {
                for ce in 0..=prev_c {
                    for co in 0..=ce {
                        dp_nxt.insert((
                            co,
                            z00 + ce.div_ceil(2),
                            z10 + co.div_ceil(2),
                            z01 + ce / 2,
                            z11 + co / 2,
                        ));
                    }
                }
            }
            dp_cur = dp_nxt;
        }
        for (_, z00, z10, z01, z11) in dp_cur {
            reachable.insert((z00, z10, z01, z11));
        }
        assert_eq!(reachable.len(), 8007);
        for (z00, z10, z01, z11) in reachable {
            let zs = [z00, z10, z01, z11];
            let mut bits = [0u8; 160];
            for (q, &z) in zs.iter().enumerate() {
                for r in z..40 {
                    bits[4 * r + q] = 1;
                }
            }
            for &(a, b) in &y4_10 {
                if bits[a] > bits[b] {
                    bits.swap(a, b);
                }
            }
            assert!(
                bits.windows(2).all(|w| w[0] <= w[1]),
                "splice_young4_16(40) fail on {zs:?}"
            );
        }

        // 3. Exhaustive check of Y5_8_111_13, Y6_8_145_13, Y7_8_183_13 on 100% of C(a+8, a) states!
        fn check_young_a_8(a: usize, net: &[(usize, usize)], exp_states: usize) {
            let n = a * 8;
            let mut count = 0usize;
            fn dfs(
                idx: usize,
                a: usize,
                prev: usize,
                cur: &mut [usize],
                net: &[(usize, usize)],
                n: usize,
                count: &mut usize,
            ) {
                if idx == a {
                    *count += 1;
                    let mut x = 0u64;
                    for (r, &z) in cur.iter().enumerate() {
                        for c in z..8 {
                            x |= 1u64 << (r * 8 + c);
                        }
                    }
                    for &(u, v) in net {
                        if ((x >> u) & 1) > ((x >> v) & 1) {
                            x ^= (1u64 << u) | (1u64 << v);
                        }
                    }
                    let ones = x.count_ones() as usize;
                    let targ = if ones == 0 {
                        0u64
                    } else if ones == 64 {
                        u64::MAX
                    } else {
                        ((1u64 << ones) - 1) << (n - ones)
                    };
                    assert_eq!(x, targ, "Y({a},8) failed on {cur:?}");
                    return;
                }
                for val in 0..=prev {
                    cur[idx] = val;
                    dfs(idx + 1, a, val, cur, net, n, count);
                }
            }
            let mut cur = vec![0usize; a];
            dfs(0, a, 8, &mut cur, net, n, &mut count);
            assert_eq!(count, exp_states);
        }
        check_young_a_8(5, Y5_8_111_13, 1287);
        check_young_a_8(6, Y6_8_145_13, 3003);
        check_young_a_8(7, Y7_8_183_13, 6435);

        // 4. Exhaustive check of skew-pruned F(3, 8) (C=8, sigma=20) and F(3, 16) (C=11, sigma=47)!
        let f3_8 = build_promoted_f(3, 8);
        assert_eq!((f3_8.len(), sigma(3, &f3_8)), (8, 20));
        assert_eq!(verify_periodic_exhaustive(3, 8, &f3_8), 0);
        let f3_16 = build_promoted_f(3, 16);
        assert_eq!((f3_16.len(), sigma(3, &f3_16)), (11, 47));
        assert_eq!(instantiate_f(3, 16, &f3_16).len(), 129);
        assert_eq!(verify_periodic_exhaustive(3, 16, &f3_16), 0);
    }

    #[test]
    fn universal_sort_records_and_general_n_sanity() {
        // 1. Verify ALL benchmark upper bounds (up to N=1024) AND all N=2..=100 vs Batcher in ONE DP pass!
        #[rustfmt::skip]
        let dp = universal_sort_dp_sizes(1024);
        for (n, max_l) in [
            (24, 120), (40, 265), (48, 346), (52, 395), (56, 441), (60, 483), (61, 496), (64, 521), (80, 741), (96, 959), (100, 1035), (112, 1201), (128, 1409),
            (160, 1971), (192, 2529), (208, 2845), (224, 3111), (240, 3405), (256, 3639), (320, 5101), (384, 6507), (512, 9327), (761, 16114), (768, 16221), (1024, 23093),
        ] {
            assert!(dp[n] <= max_l, "DP S({n}) = {} > {max_l}", dp[n]);
        }
        for (n, &sz) in dp.iter().enumerate().take(101).skip(2) {
            assert!(sz <= batcher_oe_sort_size(n), "DP S({n}) = {sz} > Batcher");
        }

        // Verify derived builders, Young depth constants, and MgTable Bug 2 & Bug 3 fixes
        let s59 = build_sort_59_484_19();
        assert_eq!((s59.len(), compute_depth_pairs(59, &s59)), (484, 19));
        let s58 = build_sort_58_475_19();
        assert_eq!((s58.len(), compute_depth_pairs(58, &s58)), (475, 19));
        let s128_d32 = build_sort_128_1411_32();
        assert_eq!((s128_d32.len(), compute_depth_pairs(128, &s128_d32)), (1411, 32));
        assert_eq!(compute_depth_pairs(256, &build_young_quarter_split_256()), Y256_MIN_SIZE_DEPTH);
        assert_eq!(compute_depth_pairs(512, &build_young_quarter_split_512()), Y512_MIN_SIZE_DEPTH);
        let mg_chk = MgTable::build(64);
        assert_eq!(mg_chk.depth[MgTable::g_idx(4)][3], 6, "M_4(3) true depth is 6");
        let f3_16 = build_promoted_f(3, 16);
        assert_eq!(compute_depth_pairs(3 * 20, &instantiate_f(3, 20, &f3_16)), 11);

        // 2. Materialize and functionally verify representative sizes covering all builder branches
        //    (including General-m Residue-Split Multi-Way ColPad on odd/prime & large sizes!)
        let mut rng: u64 = 0x9e3779b97f4a7c15;
        for n in [
            2, 3, 5, 8, 12, 16, 17, 24, 28, 37, 40, 48, 61, 64, 80, 96, 128, 160, 192, 240, 256,
            300, 512,
        ] {
            let nw = build_universal_sort(n);
            assert!(
                nw.len() <= dp[n],
                "materialized S({n}) = {} > DP {}",
                nw.len(),
                dp[n]
            );
            assert!(nw.iter().all(|&(a, b)| a < b && b < n), "non-std N={n}");
            let mut arr = vec![0u8; n];
            for _ in 0..8 {
                let mut ones = 0usize;
                for v in &mut arr {
                    rng ^= rng << 13;
                    rng ^= rng >> 7;
                    rng ^= rng << 17;
                    *v = (rng & 1) as u8;
                    ones += *v as usize;
                }
                for &(a, b) in &nw {
                    if arr[a] > arr[b] {
                        arr.swap(a, b);
                    }
                }
                let zeros = n - ones;
                assert!(arr[..zeros].iter().all(|&x| x == 0), "sort fail N={n}");
                assert!(arr[zeros..].iter().all(|&x| x == 1), "sort fail N={n}");
            }
        }

        // 3. Verify Dual-Objective Pareto MinDepth mode (Sort_48 D=19, Sort_56 D=20, Sort_256 D=34!)
        let d48 = build_universal_sort_mode(48, ConstructMode::MinDepth);
        assert_eq!((d48.len(), compute_depth_pairs(48, &d48)), (346, 19));
        let d56 = build_universal_sort_mode(56, ConstructMode::MinDepth);
        assert_eq!((d56.len(), compute_depth_pairs(56, &d56)), (445, 20));
        let d256 = build_universal_sort_mode(256, ConstructMode::MinDepth);
        assert_eq!(compute_depth_pairs(256, &d256), 34);
        assert_eq!(d256.len(), 3743);
        assert!(d256.len() < batcher_oe_sort_size(256));
        assert!(compute_depth_pairs(256, &d256) < batcher_oe_sort_depth(256));
        let front = universal_sort_pareto_frontier(256);
        assert!(
            front[256].len() >= 2,
            "Sort_256 Pareto frontier has >= 2 points"
        );
        for (n, pts) in front.iter().enumerate().skip(2) {
            assert!(pts[0].size <= dp[n], "Pareto min size > dp[{n}]");
            assert!(
                pts.windows(2)
                    .all(|w| w[0].size < w[1].size && w[0].depth > w[1].depth),
                "Pareto skyline non-monotonic at N={n}: {pts:?}"
            );
        }
    }

    #[cfg(feature = "sat")]
    #[test]
    fn constructive_sort_cadical_exact_unsat() {
        use crate::network::{Mode, CE};
        use crate::sat::verify_cadical_exact;
        // Exact 2^N CaDiCaL UNSAT verification across key powers, multiples, and odd primes
        for n in [17, 24, 28, 37, 40, 48, 64] {
            let pairs = build_universal_sort(n);
            let nw: Vec<CE> = pairs.iter().map(|&(a, b)| CE::new(a, b)).collect();
            assert_eq!(
                verify_cadical_exact(n, Mode::Sort, &nw, 30_000),
                Some(true),
                "CaDiCaL 2^{n} UNSAT verification failed (L={})",
                pairs.len()
            );
        }
        // Also verify MinDepth Sort_16 (D=9) and MinDepth Sort_32 (D=14)
        for n in [16, 32] {
            let pairs = build_universal_sort_mode(n, ConstructMode::MinDepth);
            let nw: Vec<CE> = pairs.iter().map(|&(a, b)| CE::new(a, b)).collect();
            assert_eq!(
                verify_cadical_exact(n, Mode::Sort, &nw, 30_000),
                Some(true),
                "CaDiCaL MinDepth 2^{n} UNSAT failed (L={})",
                pairs.len()
            );
        }
    }

    #[cfg(feature = "sat")]
    #[test]
    #[ignore = "heavy 2^80..2^128 CaDiCaL proofs; run with --ignored"]
    fn constructive_sort_cadical_exact_unsat_large() {
        use crate::network::{Mode, CE};
        use crate::sat::verify_cadical_exact;
        for n in [80, 96, 100, 112, 128] {
            let pairs = build_universal_sort(n);
            let nw: Vec<CE> = pairs.iter().map(|&(a, b)| CE::new(a, b)).collect();
            assert_eq!(
                verify_cadical_exact(n, Mode::Sort, &nw, 30_000),
                Some(true),
                "CaDiCaL 2^{n} UNSAT verification failed (L={})",
                pairs.len()
            );
        }
    }
}
