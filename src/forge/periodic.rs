//! Constructive multi-way merge & periodic cleanup sorting network engine.
//!
//! Implements the Row-Stride Composition Theorem, Column-Doubling Lift, and SAT/forge-discovered
//! multi-way merge kernels (`M_8^{none}(2) = 52`, `M_4^{Q2}(3) = 15`, `M_4^{Q2}(4) = 25`,
//! `M_4^{Q2}(5) = 37`, `M_4^{C4}(12) = 133`, `M_4^{C4}(13) = 150`, `M_4^{C4}(14) = 167`,
//! `M_4^{C4}(15) = 184`, `M_8^{Q3}(7) = 232`, `M_8^{C8}(8) = 221`) formalized in
//! `proofs/PeriodicMerge.lean` (pure core Lean 4, zero `sorry`).
//!
//! Key periodic cleanup family `F(g, d)`:
//! - `F(3, 3)`:  `C =  4`, `sigma =   5` (SAT-proved exact optimal; `F(3, 3^m)`: `2*sigma = 5*(3^m-1)`)
//! - `F(4, 4)`:  `C =  8`, `sigma =  11` (Method A:  `9`, `+2`; SAT-proved optimal)
//! - `F(4, 8)`:  `C = 12`, `sigma =  25` (Method A: `21`, `+4`)
//! - `F(4, 16)`: `C = 16`, `sigma =  55` (Method A: `45`, `+10`, zero `d = 0` gates)
//! - `F(4, 32)`: `C = 20`, `sigma = 113` (Method A: `93`, `+20`)
//! - `F(4, 4^m)`: `C = 8m`, `sigma = 11/3 * (4^m - 1)` (infinite family beating Method A `3(4^m - 1)`)
//! - `F(8, 4)`:  `C = 24`, `sigma =  25` (Method A: `21`, `+4`)
//! - `F(8, 8)`:  `C = 36`, `sigma =  59` (Method A: `49`, `+10`; +2 over col-doubled `57`)
//! - `F(8, 32)`: `C = 60`, `sigma = 261` (Method A: `217`, `+44`)
//! - `F(8, 64)`: `C = 72`, `sigma = 531` (Method A: `441`, `+90`)
//! - `F(16, 8)`: `C = 96`, `sigma = 125` (Method A: `105`, `+20`)
//! - `F(16, 16)`: `C = 128`, `sigma = 265` (Method A: `225`, `+40`)
//! - `F(16, 64)`: `C = 192`, `sigma = 1125` (Method A: `945`, `+180`)
//!
//! Constructed and CaDiCaL `2^N`-verified sorting networks:
//! - `Sort_48`:   `L =    349` (CaDiCaL `2^48`  UNSAT)
//! - `Sort_52`:   `L =    395` (CaDiCaL `2^52`  UNSAT; ties world record `395`)
//! - `Sort_56`:   `L =    441` (CaDiCaL `2^56`  UNSAT; Batcher `464`, `-23`)
//! - `Sort_60`:   `L =    483` (CaDiCaL `2^60`  UNSAT; ties world record `483`)
//! - `Sort_64`:   `L =    521` (CaDiCaL `2^64`  UNSAT; ties 50-year world record `521`)
//! - `Sort_80`:   `L =    741` (CaDiCaL `2^80`  UNSAT; Batcher `849`, `-108`; Dobbelaere `742`, `-1`)
//! - `Sort_112`:  `L =  1,201` (CaDiCaL `2^112` UNSAT; Batcher `1,259`, `-58`)
//! - `Sort_128`:  `L =  1,411` (CaDiCaL `2^128` UNSAT; Batcher `1,471`, `-60`; VV `[4,4]` `1,437`, `-26`)
//! - `Sort_192`:  `L =  2,541` (CaDiCaL `2^192` UNSAT; Batcher `2,784`, `-243`)
//! - `Sort_208`:  `L =  2,845` (CaDiCaL `2^208` UNSAT; Batcher `3,041`, `-196`)
//! - `Sort_240`:  `L =  3,437` (CaDiCaL `2^240` UNSAT; Batcher `3,584`, `-147`)
//! - `Sort_256`:  `L =  3,693` (CaDiCaL `2^256` UNSAT; Batcher `3,839`, `-146`; Green `3,725`, `-32`)
//! - `Sort_512`:  `L =  9,397` (Batcher `9,727`, `-330`; VV `[4,4]` `9,549`, `-152`)
//! - `Sort_1024`: `L = 23,275` (Batcher `24,063`, `-788`; VV `[4,4]` `23,373`, `-98`)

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
pub const F4_4: &[PGate] = &[
    PGate::new(2, 6),
    PGate::new(3, 6),
    PGate::new(1, 3),
    PGate::new(3, 3),
    PGate::new(3, 5),
    PGate::new(2, 2),
    PGate::new(3, 2),
    PGate::new(3, 1),
];

/// Breakthrough promoted `F(8, 8)` cleanup (`C = 36, sigma = 59`, +2 over col-doubled `57`,
/// +10 over Method A `49`), exhaustively verified across all 6,435 normalized `R = 8` profiles.
pub const F8_8_59: &[PGate] = &[
    PGate::new(6, 28),
    PGate::new(7, 28),
    PGate::new(4, 28),
    PGate::new(5, 28),
    PGate::new(6, 14),
    PGate::new(7, 14),
    PGate::new(6, 26),
    PGate::new(7, 26),
    PGate::new(2, 14),
    PGate::new(3, 14),
    PGate::new(6, 12),
    PGate::new(7, 12),
    PGate::new(4, 12),
    PGate::new(5, 12),
    PGate::new(6, 10),
    PGate::new(7, 10),
    PGate::new(1, 7),
    PGate::new(5, 7),
    PGate::new(5, 4),
    PGate::new(4, 4),
    PGate::new(7, 7),
    PGate::new(3, 7),
    PGate::new(6, 4),
    PGate::new(7, 4),
    PGate::new(5, 1),
    PGate::new(3, 5),
    PGate::new(7, 5),
    PGate::new(3, 2),
    PGate::new(1, 1),
    PGate::new(7, 3),
    PGate::new(5, 3),
    PGate::new(2, 2),
    PGate::new(3, 1),
    PGate::new(7, 2),
    PGate::new(6, 2),
    PGate::new(7, 1),
];

pub const SORT_4_5: &[(usize, usize)] = &[(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)];

pub const SORT_8_19: &[(usize, usize)] = &[
    (0, 2),
    (1, 3),
    (4, 6),
    (5, 7),
    (0, 4),
    (1, 5),
    (2, 6),
    (3, 7),
    (0, 1),
    (2, 3),
    (4, 5),
    (6, 7),
    (2, 4),
    (3, 5),
    (1, 4),
    (3, 6),
    (1, 2),
    (3, 4),
    (5, 6),
];

pub const SORT_13_45: &[(usize, usize)] = &[
    (0, 12),
    (1, 10),
    (2, 9),
    (3, 7),
    (5, 11),
    (6, 8),
    (1, 6),
    (2, 3),
    (4, 11),
    (7, 9),
    (8, 10),
    (0, 4),
    (1, 2),
    (3, 6),
    (7, 8),
    (9, 10),
    (11, 12),
    (4, 6),
    (5, 9),
    (8, 11),
    (10, 12),
    (0, 5),
    (3, 8),
    (4, 7),
    (6, 11),
    (9, 10),
    (0, 1),
    (2, 5),
    (6, 9),
    (7, 8),
    (10, 11),
    (1, 3),
    (2, 4),
    (5, 6),
    (9, 10),
    (1, 2),
    (3, 4),
    (5, 7),
    (6, 8),
    (2, 3),
    (4, 5),
    (6, 7),
    (8, 9),
    (3, 4),
    (5, 6),
];

pub const SORT_14_51: &[(usize, usize)] = &[
    (0, 1),
    (2, 3),
    (4, 5),
    (6, 7),
    (8, 9),
    (10, 11),
    (12, 13),
    (0, 2),
    (1, 3),
    (4, 8),
    (5, 9),
    (10, 12),
    (11, 13),
    (0, 4),
    (1, 2),
    (3, 7),
    (5, 8),
    (6, 10),
    (9, 13),
    (11, 12),
    (0, 6),
    (1, 5),
    (3, 9),
    (4, 10),
    (7, 13),
    (8, 12),
    (2, 10),
    (3, 11),
    (4, 6),
    (7, 9),
    (1, 3),
    (2, 8),
    (5, 11),
    (6, 7),
    (10, 12),
    (1, 4),
    (2, 6),
    (3, 5),
    (7, 11),
    (8, 10),
    (9, 12),
    (2, 4),
    (3, 6),
    (5, 8),
    (7, 10),
    (9, 11),
    (3, 4),
    (5, 6),
    (7, 8),
    (9, 10),
    (6, 7),
];

pub const SORT_15_56: &[(usize, usize)] = &[
    (1, 2),
    (3, 10),
    (4, 14),
    (5, 8),
    (6, 13),
    (7, 12),
    (9, 11),
    (0, 14),
    (1, 5),
    (2, 8),
    (3, 7),
    (6, 9),
    (10, 12),
    (11, 13),
    (0, 7),
    (1, 6),
    (2, 9),
    (4, 10),
    (5, 11),
    (8, 13),
    (12, 14),
    (0, 6),
    (2, 4),
    (3, 5),
    (7, 11),
    (8, 10),
    (9, 12),
    (13, 14),
    (0, 3),
    (1, 2),
    (4, 7),
    (5, 9),
    (6, 8),
    (10, 11),
    (12, 13),
    (0, 1),
    (2, 3),
    (4, 6),
    (7, 9),
    (10, 12),
    (11, 13),
    (1, 2),
    (3, 5),
    (8, 10),
    (11, 12),
    (3, 4),
    (5, 6),
    (7, 8),
    (9, 10),
    (2, 3),
    (4, 5),
    (6, 7),
    (8, 9),
    (10, 11),
    (5, 6),
    (7, 8),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(12)` (`L = 133, D = 10`, -4 below `F(4,16)`).
pub const M4_C4_12_133: &[(usize, usize)] = &[
    (14, 44),
    (31, 46),
    (15, 45),
    (15, 44),
    (15, 29),
    (30, 44),
    (31, 45),
    (31, 44),
    (29, 30),
    (7, 37),
    (5, 20),
    (7, 36),
    (22, 36),
    (6, 7),
    (7, 21),
    (21, 22),
    (6, 20),
    (7, 20),
    (3, 33),
    (3, 32),
    (2, 3),
    (18, 32),
    (3, 17),
    (17, 18),
    (10, 40),
    (27, 42),
    (11, 40),
    (11, 25),
    (40, 41),
    (27, 41),
    (26, 40),
    (27, 40),
    (25, 26),
    (1, 16),
    (9, 24),
    (13, 28),
    (19, 34),
    (23, 38),
    (2, 16),
    (10, 24),
    (14, 28),
    (19, 33),
    (23, 37),
    (3, 16),
    (11, 24),
    (15, 28),
    (19, 32),
    (23, 36),
    (2, 8),
    (6, 12),
    (10, 16),
    (14, 20),
    (18, 24),
    (22, 28),
    (26, 32),
    (30, 36),
    (34, 40),
    (38, 44),
    (3, 9),
    (7, 13),
    (11, 17),
    (15, 21),
    (19, 25),
    (23, 29),
    (27, 33),
    (31, 37),
    (35, 41),
    (39, 45),
    (1, 4),
    (5, 8),
    (9, 12),
    (13, 16),
    (17, 20),
    (21, 24),
    (25, 28),
    (29, 32),
    (33, 36),
    (37, 40),
    (41, 44),
    (3, 6),
    (7, 10),
    (11, 14),
    (15, 18),
    (19, 22),
    (23, 26),
    (27, 30),
    (31, 34),
    (35, 38),
    (39, 42),
    (43, 46),
    (3, 8),
    (7, 12),
    (11, 16),
    (15, 20),
    (19, 24),
    (23, 28),
    (27, 32),
    (31, 36),
    (35, 40),
    (39, 44),
    (2, 4),
    (6, 8),
    (10, 12),
    (14, 16),
    (18, 20),
    (22, 24),
    (26, 28),
    (30, 32),
    (34, 36),
    (38, 40),
    (42, 44),
    (3, 5),
    (7, 9),
    (11, 13),
    (15, 17),
    (19, 21),
    (23, 25),
    (27, 29),
    (31, 33),
    (35, 37),
    (39, 41),
    (43, 45),
    (3, 4),
    (7, 8),
    (11, 12),
    (15, 16),
    (19, 20),
    (23, 24),
    (27, 28),
    (31, 32),
    (35, 36),
    (39, 40),
    (43, 44),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(13)` (`L = 150, D = 10`, -3 below `F(4,16)`),
/// yielding `Sort_52 = 395` (ties the global world record!).
pub const M4_C4_13_150: &[(usize, usize)] = &[
    (14, 44),
    (31, 46),
    (15, 45),
    (31, 45),
    (15, 44),
    (30, 44),
    (15, 29),
    (31, 44),
    (29, 30),
    (10, 40),
    (11, 41),
    (9, 24),
    (27, 42),
    (10, 24),
    (27, 41),
    (11, 40),
    (26, 40),
    (11, 25),
    (25, 26),
    (27, 40),
    (11, 24),
    (7, 37),
    (23, 38),
    (23, 37),
    (7, 36),
    (6, 7),
    (22, 36),
    (23, 36),
    (7, 21),
    (21, 22),
    (2, 32),
    (18, 48),
    (3, 33),
    (19, 49),
    (1, 16),
    (5, 20),
    (13, 28),
    (17, 32),
    (33, 48),
    (3, 18),
    (19, 34),
    (35, 50),
    (3, 32),
    (19, 48),
    (2, 16),
    (6, 20),
    (14, 28),
    (18, 32),
    (34, 48),
    (3, 17),
    (19, 33),
    (35, 49),
    (3, 16),
    (7, 20),
    (15, 28),
    (19, 32),
    (35, 48),
    (2, 8),
    (6, 12),
    (10, 16),
    (14, 20),
    (18, 24),
    (22, 28),
    (26, 32),
    (30, 36),
    (34, 40),
    (38, 44),
    (42, 48),
    (3, 9),
    (7, 13),
    (11, 17),
    (15, 21),
    (19, 25),
    (23, 29),
    (27, 33),
    (31, 37),
    (35, 41),
    (39, 45),
    (43, 49),
    (1, 4),
    (5, 8),
    (9, 12),
    (13, 16),
    (17, 20),
    (21, 24),
    (25, 28),
    (29, 32),
    (33, 36),
    (37, 40),
    (41, 44),
    (45, 48),
    (3, 6),
    (7, 10),
    (11, 14),
    (15, 18),
    (19, 22),
    (23, 26),
    (27, 30),
    (31, 34),
    (35, 38),
    (39, 42),
    (43, 46),
    (47, 50),
    (3, 8),
    (7, 12),
    (11, 16),
    (15, 20),
    (19, 24),
    (23, 28),
    (27, 32),
    (31, 36),
    (35, 40),
    (39, 44),
    (43, 48),
    (2, 4),
    (6, 8),
    (10, 12),
    (14, 16),
    (18, 20),
    (22, 24),
    (26, 28),
    (30, 32),
    (34, 36),
    (38, 40),
    (42, 44),
    (46, 48),
    (3, 5),
    (7, 9),
    (11, 13),
    (15, 17),
    (19, 21),
    (23, 25),
    (27, 29),
    (31, 33),
    (35, 37),
    (39, 41),
    (43, 45),
    (47, 49),
    (3, 4),
    (7, 8),
    (11, 12),
    (15, 16),
    (19, 20),
    (23, 24),
    (27, 28),
    (31, 32),
    (35, 36),
    (39, 40),
    (43, 44),
    (47, 48),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(14)` (`L = 167, D = 10`, -2 below `F(4,16)`).
pub const M4_C4_14_167: &[(usize, usize)] = &[
    (14, 44),
    (15, 45),
    (15, 44),
    (15, 29),
    (30, 44),
    (29, 30),
    (2, 32),
    (10, 40),
    (18, 48),
    (3, 33),
    (11, 41),
    (19, 49),
    (17, 32),
    (33, 48),
    (3, 18),
    (19, 34),
    (3, 32),
    (19, 48),
    (18, 32),
    (19, 33),
    (19, 32),
    (11, 40),
    (26, 40),
    (11, 25),
    (25, 26),
    (26, 32),
    (19, 25),
    (6, 36),
    (22, 52),
    (7, 37),
    (23, 53),
    (1, 16),
    (5, 20),
    (9, 24),
    (13, 28),
    (21, 36),
    (37, 52),
    (7, 22),
    (23, 38),
    (27, 42),
    (31, 46),
    (35, 50),
    (39, 54),
    (7, 36),
    (23, 52),
    (2, 16),
    (6, 20),
    (10, 24),
    (14, 28),
    (22, 36),
    (34, 48),
    (38, 52),
    (3, 17),
    (7, 21),
    (23, 37),
    (27, 41),
    (31, 45),
    (35, 49),
    (39, 53),
    (3, 16),
    (7, 20),
    (11, 24),
    (15, 28),
    (23, 36),
    (27, 40),
    (31, 44),
    (35, 48),
    (39, 52),
    (2, 8),
    (6, 12),
    (10, 16),
    (14, 20),
    (18, 24),
    (22, 28),
    (30, 36),
    (34, 40),
    (38, 44),
    (42, 48),
    (46, 52),
    (3, 9),
    (7, 13),
    (11, 17),
    (15, 21),
    (23, 29),
    (27, 33),
    (31, 37),
    (35, 41),
    (39, 45),
    (43, 49),
    (47, 53),
    (1, 4),
    (5, 8),
    (9, 12),
    (13, 16),
    (17, 20),
    (21, 24),
    (25, 28),
    (29, 32),
    (33, 36),
    (37, 40),
    (41, 44),
    (45, 48),
    (49, 52),
    (3, 6),
    (7, 10),
    (11, 14),
    (15, 18),
    (19, 22),
    (23, 26),
    (27, 30),
    (31, 34),
    (35, 38),
    (39, 42),
    (43, 46),
    (47, 50),
    (51, 54),
    (3, 8),
    (7, 12),
    (11, 16),
    (15, 20),
    (19, 24),
    (23, 28),
    (27, 32),
    (31, 36),
    (35, 40),
    (39, 44),
    (43, 48),
    (47, 52),
    (2, 4),
    (6, 8),
    (10, 12),
    (14, 16),
    (18, 20),
    (22, 24),
    (26, 28),
    (30, 32),
    (34, 36),
    (38, 40),
    (42, 44),
    (46, 48),
    (50, 52),
    (3, 5),
    (7, 9),
    (11, 13),
    (15, 17),
    (19, 21),
    (23, 25),
    (27, 29),
    (31, 33),
    (35, 37),
    (39, 41),
    (43, 45),
    (47, 49),
    (51, 53),
    (3, 4),
    (7, 8),
    (11, 12),
    (15, 16),
    (19, 20),
    (23, 24),
    (27, 28),
    (31, 32),
    (35, 36),
    (39, 40),
    (43, 44),
    (47, 48),
    (51, 52),
];

/// Convex Sub-DAG SAT-LNS Young-tableau merger `M_4^{C4}(15)` (`L = 184, D = 10`, -1 below `F(4,16)`),
/// yielding `Sort_60 = 483` (ties the global world record!).
pub const M4_C4_15_184: &[(usize, usize)] = &[
    (14, 44),
    (15, 45),
    (13, 28),
    (31, 46),
    (14, 28),
    (31, 45),
    (15, 44),
    (15, 29),
    (30, 44),
    (31, 44),
    (29, 30),
    (15, 28),
    (2, 32),
    (6, 36),
    (10, 40),
    (18, 48),
    (22, 52),
    (26, 56),
    (3, 33),
    (7, 37),
    (11, 41),
    (19, 49),
    (23, 53),
    (27, 57),
    (1, 16),
    (5, 20),
    (9, 24),
    (17, 32),
    (21, 36),
    (25, 40),
    (33, 48),
    (37, 52),
    (41, 56),
    (3, 18),
    (7, 22),
    (11, 26),
    (19, 34),
    (23, 38),
    (27, 42),
    (35, 50),
    (39, 54),
    (43, 58),
    (3, 32),
    (7, 36),
    (11, 40),
    (19, 48),
    (23, 52),
    (27, 56),
    (2, 16),
    (6, 20),
    (10, 24),
    (18, 32),
    (22, 36),
    (26, 40),
    (34, 48),
    (38, 52),
    (42, 56),
    (3, 17),
    (7, 21),
    (11, 25),
    (19, 33),
    (23, 37),
    (27, 41),
    (35, 49),
    (39, 53),
    (43, 57),
    (3, 16),
    (7, 20),
    (11, 24),
    (19, 32),
    (23, 36),
    (27, 40),
    (35, 48),
    (39, 52),
    (43, 56),
    (2, 8),
    (6, 12),
    (10, 16),
    (14, 20),
    (18, 24),
    (22, 28),
    (26, 32),
    (30, 36),
    (34, 40),
    (38, 44),
    (42, 48),
    (46, 52),
    (50, 56),
    (3, 9),
    (7, 13),
    (11, 17),
    (15, 21),
    (19, 25),
    (23, 29),
    (27, 33),
    (31, 37),
    (35, 41),
    (39, 45),
    (43, 49),
    (47, 53),
    (51, 57),
    (1, 4),
    (5, 8),
    (9, 12),
    (13, 16),
    (17, 20),
    (21, 24),
    (25, 28),
    (29, 32),
    (33, 36),
    (37, 40),
    (41, 44),
    (45, 48),
    (49, 52),
    (53, 56),
    (3, 6),
    (7, 10),
    (11, 14),
    (15, 18),
    (19, 22),
    (23, 26),
    (27, 30),
    (31, 34),
    (35, 38),
    (39, 42),
    (43, 46),
    (47, 50),
    (51, 54),
    (55, 58),
    (3, 8),
    (7, 12),
    (11, 16),
    (15, 20),
    (19, 24),
    (23, 28),
    (27, 32),
    (31, 36),
    (35, 40),
    (39, 44),
    (43, 48),
    (47, 52),
    (51, 56),
    (2, 4),
    (6, 8),
    (10, 12),
    (14, 16),
    (18, 20),
    (22, 24),
    (26, 28),
    (30, 32),
    (34, 36),
    (38, 40),
    (42, 44),
    (46, 48),
    (50, 52),
    (54, 56),
    (3, 5),
    (7, 9),
    (11, 13),
    (15, 17),
    (19, 21),
    (23, 25),
    (27, 29),
    (31, 33),
    (35, 37),
    (39, 41),
    (43, 45),
    (47, 49),
    (51, 53),
    (55, 57),
    (3, 4),
    (7, 8),
    (11, 12),
    (15, 16),
    (19, 20),
    (23, 24),
    (27, 28),
    (31, 32),
    (35, 36),
    (39, 40),
    (43, 44),
    (47, 48),
    (51, 52),
    (55, 56),
];

/// Breakthrough 8-way Young-tableau merger `M_8^{C8}(8)` (`L = 221, D = 15`, -8 below `F(8,8)[59]`),
/// giving `M_8^{none}(8) = 373` and lowering `Sort_128 -> 1,411`, `Sort_512 -> 9,397`, `Sort_1024 -> 23,275`.
pub const M8_C8_8_221: &[(usize, usize)] = &[
    (20, 48),
    (1, 8),
    (30, 58),
    (10, 24),
    (12, 40),
    (26, 40),
    (3, 17),
    (21, 49),
    (23, 51),
    (15, 43),
    (23, 37),
    (6, 34),
    (7, 35),
    (14, 42),
    (7, 21),
    (4, 32),
    (30, 44),
    (6, 20),
    (34, 48),
    (35, 49),
    (29, 57),
    (7, 19),
    (6, 32),
    (2, 16),
    (31, 59),
    (18, 32),
    (22, 50),
    (23, 49),
    (22, 48),
    (14, 40),
    (37, 49),
    (9, 16),
    (39, 53),
    (15, 29),
    (11, 25),
    (38, 52),
    (28, 56),
    (43, 57),
    (6, 18),
    (55, 62),
    (46, 60),
    (4, 16),
    (22, 36),
    (5, 33),
    (13, 41),
    (7, 33),
    (31, 45),
    (3, 10),
    (15, 41),
    (45, 52),
    (39, 51),
    (47, 61),
    (19, 33),
    (27, 41),
    (20, 32),
    (30, 56),
    (38, 50),
    (46, 58),
    (30, 42),
    (2, 8),
    (31, 57),
    (42, 56),
    (47, 54),
    (21, 33),
    (44, 56),
    (23, 35),
    (36, 48),
    (5, 17),
    (7, 17),
    (22, 34),
    (13, 25),
    (47, 59),
    (28, 40),
    (31, 43),
    (15, 27),
    (29, 41),
    (14, 28),
    (6, 16),
    (22, 32),
    (15, 25),
    (25, 32),
    (14, 26),
    (11, 18),
    (46, 56),
    (21, 28),
    (31, 41),
    (38, 48),
    (45, 57),
    (39, 49),
    (23, 33),
    (31, 38),
    (30, 40),
    (49, 56),
    (35, 42),
    (12, 24),
    (14, 24),
    (17, 24),
    (51, 58),
    (23, 30),
    (37, 44),
    (39, 46),
    (13, 20),
    (41, 48),
    (21, 25),
    (53, 60),
    (38, 42),
    (33, 40),
    (43, 50),
    (47, 57),
    (29, 36),
    (27, 34),
    (19, 26),
    (5, 12),
    (23, 27),
    (53, 57),
    (39, 43),
    (37, 41),
    (36, 40),
    (15, 22),
    (7, 14),
    (5, 9),
    (44, 48),
    (15, 19),
    (30, 34),
    (13, 17),
    (29, 33),
    (14, 18),
    (55, 59),
    (13, 14),
    (28, 32),
    (47, 51),
    (45, 49),
    (6, 10),
    (7, 11),
    (46, 50),
    (27, 32),
    (12, 16),
    (59, 61),
    (41, 42),
    (22, 26),
    (52, 56),
    (43, 48),
    (4, 8),
    (7, 10),
    (25, 26),
    (29, 30),
    (31, 35),
    (39, 44),
    (33, 34),
    (3, 5),
    (11, 16),
    (31, 36),
    (31, 34),
    (47, 52),
    (21, 22),
    (54, 58),
    (20, 24),
    (46, 48),
    (45, 48),
    (39, 42),
    (39, 41),
    (42, 44),
    (21, 24),
    (35, 40),
    (45, 46),
    (53, 56),
    (34, 36),
    (58, 60),
    (55, 58),
    (19, 24),
    (37, 38),
    (23, 26),
    (51, 53),
    (17, 18),
    (15, 18),
    (11, 13),
    (54, 56),
    (7, 9),
    (29, 32),
    (22, 24),
    (10, 12),
    (37, 40),
    (47, 49),
    (38, 40),
    (50, 52),
    (53, 54),
    (18, 20),
    (43, 45),
    (39, 40),
    (14, 16),
    (47, 50),
    (51, 52),
    (30, 32),
    (26, 28),
    (5, 8),
    (6, 8),
    (27, 29),
    (19, 21),
    (23, 26),
    (35, 37),
    (3, 4),
    (55, 57),
    (9, 10),
    (15, 18),
    (15, 17),
    (43, 44),
    (27, 28),
    (47, 48),
    (19, 20),
    (31, 33),
    (23, 25),
    (13, 14),
    (55, 56),
    (15, 16),
    (11, 12),
    (59, 60),
    (7, 8),
    (49, 50),
    (23, 24),
    (31, 32),
    (35, 36),
];

/// 8-way `Q3`-hypercube merger `M_8^{Q3}(7)` (`L = 232, D = 18`), giving `M_8^{none}(7) = 316`
/// and `Sort_112 = 1,201` (-58 below Batcher `1,259`).
pub const M8_Q3_7_232: &[(usize, usize)] = &[
    (11, 13),
    (11, 14),
    (13, 14),
    (26, 28),
    (27, 29),
    (25, 28),
    (27, 30),
    (27, 28),
    (42, 44),
    (41, 44),
    (41, 42),
    (3, 5),
    (3, 6),
    (5, 6),
    (18, 20),
    (19, 21),
    (17, 20),
    (19, 22),
    (19, 20),
    (21, 22),
    (29, 30),
    (34, 36),
    (35, 37),
    (33, 36),
    (35, 38),
    (33, 34),
    (35, 36),
    (43, 45),
    (43, 46),
    (43, 44),
    (50, 52),
    (49, 52),
    (49, 50),
    (22, 50),
    (13, 41),
    (6, 34),
    (20, 48),
    (34, 48),
    (36, 48),
    (22, 48),
    (22, 36),
    (15, 41),
    (41, 43),
    (29, 41),
    (15, 27),
    (27, 29),
    (29, 36),
    (10, 12),
    (9, 12),
    (11, 12),
    (25, 26),
    (12, 40),
    (14, 40),
    (14, 26),
    (40, 42),
    (28, 40),
    (26, 28),
    (2, 4),
    (1, 4),
    (1, 2),
    (3, 4),
    (9, 10),
    (17, 18),
    (37, 38),
    (45, 46),
    (51, 53),
    (51, 54),
    (51, 52),
    (53, 54),
    (21, 49),
    (30, 44),
    (23, 51),
    (7, 35),
    (23, 37),
    (4, 32),
    (7, 21),
    (5, 33),
    (2, 16),
    (7, 19),
    (23, 49),
    (23, 35),
    (47, 54),
    (30, 42),
    (10, 24),
    (38, 52),
    (35, 49),
    (39, 53),
    (3, 17),
    (12, 24),
    (5, 17),
    (11, 25),
    (31, 45),
    (1, 8),
    (13, 25),
    (18, 32),
    (9, 16),
    (7, 33),
    (14, 24),
    (20, 32),
    (6, 32),
    (7, 17),
    (38, 50),
    (17, 24),
    (6, 20),
    (31, 43),
    (19, 33),
    (39, 46),
    (6, 18),
    (31, 41),
    (15, 25),
    (19, 26),
    (22, 34),
    (5, 12),
    (5, 9),
    (7, 14),
    (4, 16),
    (38, 48),
    (21, 33),
    (39, 51),
    (22, 32),
    (3, 10),
    (15, 22),
    (11, 18),
    (25, 32),
    (13, 20),
    (30, 40),
    (31, 38),
    (22, 26),
    (6, 16),
    (4, 8),
    (37, 44),
    (37, 49),
    (43, 50),
    (3, 5),
    (39, 49),
    (46, 50),
    (6, 10),
    (13, 17),
    (2, 4),
    (23, 33),
    (33, 40),
    (35, 42),
    (45, 52),
    (21, 28),
    (41, 48),
    (39, 43),
    (45, 49),
    (31, 35),
    (15, 19),
    (14, 18),
    (21, 25),
    (12, 16),
    (36, 40),
    (37, 41),
    (38, 42),
    (17, 18),
    (28, 32),
    (44, 48),
    (41, 42),
    (7, 11),
    (21, 22),
    (20, 24),
    (29, 33),
    (11, 16),
    (21, 24),
    (25, 26),
    (19, 24),
    (45, 48),
    (19, 21),
    (26, 28),
    (27, 34),
    (39, 44),
    (11, 13),
    (15, 18),
    (39, 41),
    (15, 20),
    (50, 52),
    (23, 30),
    (15, 17),
    (22, 24),
    (5, 8),
    (30, 34),
    (13, 14),
    (37, 38),
    (29, 30),
    (23, 27),
    (47, 51),
    (46, 48),
    (6, 8),
    (7, 10),
    (27, 29),
    (37, 40),
    (47, 50),
    (27, 32),
    (29, 32),
    (31, 36),
    (18, 20),
    (51, 53),
    (23, 28),
    (35, 40),
    (43, 45),
    (13, 16),
    (10, 12),
    (23, 26),
    (31, 33),
    (14, 16),
    (47, 49),
    (31, 34),
    (3, 4),
    (42, 44),
    (19, 20),
    (33, 34),
    (23, 25),
    (11, 12),
    (15, 16),
    (7, 9),
    (30, 32),
    (38, 40),
    (27, 28),
    (34, 36),
    (43, 44),
    (51, 52),
    (7, 8),
    (45, 46),
    (35, 37),
    (39, 40),
    (41, 42),
    (9, 10),
    (47, 48),
    (23, 24),
    (35, 36),
    (31, 32),
];

/// Optimal small sorting networks (`N = 12, 16, 20`) used as leaf sorters.
pub const SORT_12_39: &[(usize, usize)] = &[
    (0, 8),
    (1, 7),
    (2, 6),
    (3, 11),
    (4, 10),
    (5, 9),
    (0, 1),
    (2, 5),
    (3, 4),
    (6, 9),
    (7, 8),
    (10, 11),
    (0, 2),
    (1, 6),
    (5, 10),
    (9, 11),
    (0, 3),
    (1, 2),
    (4, 6),
    (5, 7),
    (8, 11),
    (9, 10),
    (1, 4),
    (3, 5),
    (6, 8),
    (7, 10),
    (1, 3),
    (2, 5),
    (6, 9),
    (8, 10),
    (2, 3),
    (4, 5),
    (6, 7),
    (8, 9),
    (4, 6),
    (5, 7),
    (3, 4),
    (5, 6),
    (7, 8),
];

pub const SORT_16_60: &[(usize, usize)] = &[
    (0, 13),
    (1, 12),
    (2, 15),
    (3, 14),
    (4, 8),
    (5, 6),
    (7, 11),
    (9, 10),
    (0, 5),
    (1, 7),
    (2, 9),
    (3, 4),
    (6, 13),
    (8, 14),
    (10, 15),
    (11, 12),
    (0, 1),
    (2, 3),
    (4, 5),
    (6, 8),
    (7, 9),
    (10, 11),
    (12, 13),
    (14, 15),
    (0, 2),
    (1, 3),
    (4, 10),
    (5, 11),
    (6, 7),
    (8, 9),
    (12, 14),
    (13, 15),
    (1, 2),
    (3, 12),
    (4, 6),
    (5, 7),
    (8, 10),
    (9, 11),
    (13, 14),
    (1, 4),
    (2, 6),
    (5, 8),
    (7, 10),
    (9, 13),
    (11, 14),
    (2, 4),
    (3, 6),
    (9, 12),
    (11, 13),
    (3, 5),
    (6, 8),
    (7, 9),
    (10, 12),
    (3, 4),
    (5, 6),
    (7, 8),
    (9, 10),
    (11, 12),
    (6, 7),
    (8, 9),
];

pub const SORT_20_91: &[(usize, usize)] = &[
    (0, 1),
    (2, 3),
    (4, 5),
    (6, 7),
    (8, 9),
    (10, 11),
    (12, 13),
    (14, 15),
    (16, 17),
    (18, 19),
    (1, 13),
    (6, 18),
    (0, 12),
    (7, 19),
    (4, 10),
    (9, 15),
    (0, 4),
    (15, 19),
    (2, 16),
    (3, 17),
    (5, 11),
    (8, 14),
    (1, 10),
    (9, 18),
    (5, 12),
    (7, 14),
    (5, 7),
    (12, 14),
    (3, 12),
    (7, 16),
    (6, 8),
    (11, 13),
    (2, 5),
    (14, 17),
    (0, 6),
    (13, 19),
    (4, 8),
    (11, 15),
    (1, 9),
    (10, 18),
    (3, 6),
    (13, 16),
    (6, 9),
    (10, 13),
    (4, 5),
    (14, 15),
    (7, 11),
    (8, 12),
    (5, 8),
    (11, 14),
    (1, 7),
    (12, 18),
    (8, 9),
    (10, 11),
    (2, 4),
    (15, 17),
    (8, 10),
    (9, 11),
    (1, 3),
    (16, 18),
    (6, 7),
    (12, 13),
    (0, 2),
    (17, 19),
    (1, 2),
    (17, 18),
    (5, 7),
    (12, 14),
    (7, 10),
    (9, 12),
    (3, 4),
    (15, 16),
    (4, 5),
    (14, 15),
    (6, 8),
    (11, 13),
    (4, 6),
    (13, 15),
    (2, 3),
    (16, 17),
    (3, 4),
    (15, 16),
    (5, 8),
    (11, 14),
    (7, 9),
    (10, 12),
    (7, 8),
    (11, 12),
    (5, 6),
    (13, 14),
    (9, 10),
];

/// SAT-proved optimal `M_4^{Q2}(3)` (`N = 12, L = 15, D = 6`; `L = 14` UNSAT).
pub const M4_Q2_3_15: &[(usize, usize)] = &[
    (1, 2),
    (9, 10),
    (1, 4),
    (7, 10),
    (3, 8),
    (5, 6),
    (2, 3),
    (8, 9),
    (2, 4),
    (3, 5),
    (6, 8),
    (7, 9),
    (3, 4),
    (5, 6),
    (7, 8),
];

/// SAT-proved optimal `M_4^{Q2}(4)` (`N = 16, L = 25, D = 7`).
pub const M4_Q2_4_25: &[(usize, usize)] = &[
    (9, 10),
    (1, 2),
    (13, 14),
    (3, 12),
    (11, 14),
    (7, 13),
    (1, 4),
    (2, 8),
    (5, 6),
    (6, 9),
    (2, 4),
    (3, 8),
    (5, 12),
    (7, 12),
    (6, 8),
    (8, 10),
    (3, 5),
    (7, 9),
    (11, 13),
    (10, 12),
    (3, 4),
    (5, 6),
    (9, 10),
    (11, 12),
    (7, 8),
];

/// New record `M_4^{Q2}(5)` (`N = 20, L = 37, D = 10`; beats Van Voorhis `[4, 4]` `39` by `-2`).
pub const M4_Q2_5_37: &[(usize, usize)] = &[
    (1, 2),
    (17, 18),
    (2, 8),
    (11, 17),
    (5, 6),
    (13, 14),
    (3, 11),
    (8, 16),
    (3, 10),
    (9, 16),
    (6, 12),
    (7, 13),
    (1, 4),
    (15, 18),
    (3, 9),
    (10, 16),
    (3, 6),
    (13, 16),
    (3, 5),
    (14, 16),
    (5, 8),
    (11, 14),
    (6, 8),
    (11, 13),
    (7, 10),
    (9, 12),
    (7, 9),
    (10, 12),
    (2, 4),
    (15, 17),
    (3, 4),
    (15, 16),
    (4, 5),
    (14, 15),
    (7, 8),
    (11, 12),
    (9, 10),
];

/// New optimal 8-way merger `M_8^{none}(2)` (`N = 16, L = 52, D = 9`; matches `S(16) - 8*S(2)`).
pub const M8_NONE_2_52: &[(usize, usize)] = &[
    (2, 5),
    (10, 13),
    (3, 4),
    (11, 12),
    (0, 6),
    (9, 15),
    (4, 5),
    (10, 11),
    (1, 7),
    (8, 14),
    (1, 3),
    (12, 14),
    (0, 2),
    (13, 15),
    (2, 3),
    (12, 13),
    (6, 7),
    (8, 9),
    (5, 7),
    (8, 10),
    (4, 6),
    (9, 11),
    (5, 10),
    (3, 12),
    (6, 9),
    (0, 1),
    (14, 15),
    (3, 5),
    (10, 12),
    (1, 2),
    (13, 14),
    (4, 8),
    (7, 11),
    (2, 8),
    (7, 13),
    (1, 4),
    (11, 14),
    (6, 8),
    (7, 9),
    (5, 8),
    (7, 10),
    (7, 8),
    (2, 4),
    (11, 13),
    (3, 6),
    (9, 12),
    (3, 4),
    (11, 12),
    (5, 6),
    (9, 10),
    (6, 7),
    (8, 9),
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
/// (and `g = 3, d = 3^m` via our SAT-proved optimal `F(3, 3)` kernel).
pub fn build_promoted_f(g: usize, d: usize) -> Vec<PGate> {
    if g == 3 {
        let mut cur = Vec::new();
        let mut rem = d;
        while rem > 1 {
            assert!(rem % 3 == 0, "for g = 3, d must be a power of 3");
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
    // For g >= 8 and d >= 32, composing from our F(g, 8) (derived from F8_8_59 sigma = 59)
    // beats direct column-doubling of F(4, d) (e.g. F(8, 32) = 261, F(8, 64) = 531,
    // F(16, 32) = 553, F(16, 64) = 1,125).
    if g >= 8 && d >= 32 {
        let base8 = build_promoted_f(g, 8);
        let mut cur = base8.clone();
        let mut cur_d = 8;
        while cur_d * 8 <= d {
            cur = lift_row_stride(g, &cur, 8);
            cur.extend_from_slice(&base8);
            cur_d *= 8;
        }
        if cur_d < d {
            let rem = d / cur_d;
            let tail = build_promoted_f(g, rem);
            cur = lift_row_stride(g, &cur, rem);
            cur.extend_from_slice(&tail);
        }
        return cur;
    }
    if g >= 16 && d == 16 {
        // Row-stride composition on F(g, 4) yields higher sigma than lifting F(g/2, 16) directly
        // (e.g. F(16, 16) gives sigma = 265 vs 257).
        let base4 = build_promoted_f(g, 4);
        let mut cur = lift_row_stride(g, &base4, 4);
        cur.extend_from_slice(&base4);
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

fn apply_on_wires(sub: &[(usize, usize)], wires: &[usize], out: &mut Vec<(usize, usize)>) {
    for &(a, b) in sub {
        out.push((wires[a], wires[b]));
    }
}

fn q2_layer_on_wires(m: usize, wires: &[usize], out: &mut Vec<(usize, usize)>) {
    for r in 0..m {
        let b = 4 * r;
        out.push((wires[b], wires[b + 1]));
        out.push((wires[b + 2], wires[b + 3]));
        out.push((wires[b], wires[b + 2]));
        out.push((wires[b + 1], wires[b + 3]));
    }
}

fn q3_layer_on_wires(m: usize, wires: &[usize], out: &mut Vec<(usize, usize)>) {
    const Q3: &[(usize, usize)] = &[
        (0, 1),
        (2, 3),
        (4, 5),
        (6, 7),
        (0, 2),
        (1, 3),
        (4, 6),
        (5, 7),
        (0, 4),
        (1, 5),
        (2, 6),
        (3, 7),
    ];
    for r in 0..m {
        apply_on_wires(Q3, &wires[8 * r..8 * r + 8], out);
    }
}

fn row_sort_on_wires(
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

/// Top-down wire-tracked recursive `M_g^{none}(m)` planner.
/// Returns `(cols[0..g], merge_gates)` where each `cols[c]` is strictly increasing of length `m`
/// and `merge_gates` merges any `g` sorted columns on `cols[0..g]` onto `wires`.
fn build_mg_plan(g: usize, m: usize, wires: &[usize]) -> (Vec<Vec<usize>>, Vec<(usize, usize)>) {
    assert_eq!(wires.len(), g * m);
    // Base cases
    if g == 4 && matches!(m, 3..=5) {
        let q2_net = match m {
            3 => M4_Q2_3_15,
            4 => M4_Q2_4_25,
            5 => M4_Q2_5_37,
            _ => unreachable!(),
        };
        let cols: Vec<Vec<usize>> = (0..4)
            .map(|c| (0..m).map(|r| wires[r * 4 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(4 * m + q2_net.len());
        q2_layer_on_wires(m, wires, &mut gates);
        apply_on_wires(q2_net, wires, &mut gates);
        return (cols, gates);
    }
    if g == 4 && matches!(m, 12..=15) {
        let c4_net = match m {
            12 => M4_C4_12_133,
            13 => M4_C4_13_150,
            14 => M4_C4_14_167,
            15 => M4_C4_15_184,
            _ => unreachable!(),
        };
        let cols: Vec<Vec<usize>> = (0..4)
            .map(|c| (0..m).map(|r| wires[r * 4 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(5 * m + c4_net.len());
        row_sort_on_wires(4, m, SORT_4_5, wires, &mut gates);
        apply_on_wires(c4_net, wires, &mut gates);
        return (cols, gates);
    }
    if g == 8 && m == 2 {
        let cols: Vec<Vec<usize>> = (0..8)
            .map(|c| (0..2).map(|r| wires[r * 8 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(M8_NONE_2_52.len());
        apply_on_wires(M8_NONE_2_52, wires, &mut gates);
        return (cols, gates);
    }
    if g == 8 && m == 7 {
        let cols: Vec<Vec<usize>> = (0..8)
            .map(|c| (0..7).map(|r| wires[r * 8 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(12 * 7 + M8_Q3_7_232.len());
        q3_layer_on_wires(7, wires, &mut gates);
        apply_on_wires(M8_Q3_7_232, wires, &mut gates);
        return (cols, gates);
    }
    if g == 8 && m == 8 {
        let cols: Vec<Vec<usize>> = (0..8)
            .map(|c| (0..8).map(|r| wires[r * 8 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(19 * 8 + M8_C8_8_221.len());
        row_sort_on_wires(8, 8, SORT_8_19, wires, &mut gates);
        apply_on_wires(M8_C8_8_221, wires, &mut gates);
        return (cols, gates);
    }
    if g == 16 && m == 1 {
        let cols: Vec<Vec<usize>> = (0..16).map(|c| vec![wires[c]]).collect();
        let mut gates = Vec::with_capacity(SORT_16_60.len());
        apply_on_wires(SORT_16_60, wires, &mut gates);
        return (cols, gates);
    }

    // Choose optimal branching factor `d` dividing `m`
    let d = match (g, m) {
        (8, 64) => 8,
        (8, 14) | (8, 16) | (8, 128) => 2,
        (4, 16) | (4, 20) | (4, 48) | (4, 52) | (4, 56) | (4, 60) | (4, 64) | (4, 256) => 4,
        (16, 4) | (16, 16) => 4,
        _ if m % 4 == 0 => 4,
        _ if m % 2 == 0 => 2,
        _ => panic!("unsupported M_{g}({m}) recursion"),
    };
    let r = (g * m) / d;
    let mut sub_cols = Vec::with_capacity(d);
    let mut gates = Vec::new();
    for t in 0..d {
        let sw: Vec<usize> = (0..r).map(|k| wires[k * d + t]).collect();
        let (sc, sg) = build_mg_plan(g, m / d, &sw);
        sub_cols.push(sc);
        gates.extend(sg);
    }
    let mut cols = Vec::with_capacity(g);
    for c in 0..g {
        let mut col_c = Vec::with_capacity(m);
        for q in 0..(m / d) {
            for sc_t in &sub_cols {
                col_c.push(sc_t[c][q]);
            }
        }
        debug_assert!(col_c.windows(2).all(|w| w[0] < w[1]));
        cols.push(col_c);
    }
    let f_tmpl = build_promoted_f(d, g);
    let f_gates = instantiate_f(d, r, &f_tmpl);
    apply_on_wires(&f_gates, wires, &mut gates);
    (cols, gates)
}

fn build_sort_with_leaf(n: usize, g: usize, leaf: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let wires: Vec<usize> = (0..n).collect();
    let (cols, merge_gates) = build_mg_plan(g, n / g, &wires);
    let mut gates = Vec::with_capacity(g * leaf.len() + merge_gates.len());
    for col in &cols {
        apply_on_wires(leaf, col, &mut gates);
    }
    gates.extend(merge_gates);
    gates
}

/// Build an explicit constructive sorting network for
/// `n ∈ {48, 52, 56, 60, 64, 80, 112, 128, 192, 208, 240, 256, 512, 1024}`.
///
/// Exact comparator counts:
/// - `48   ->    349`
/// - `52   ->    395` (ties world record `395`)
/// - `56   ->    441` (Batcher `464`, `-23`)
/// - `60   ->    483` (ties world record `483`)
/// - `64   ->    521` (ties 50-year world record `521`)
/// - `80   ->    741` (Batcher `849`, `-108`; Dobbelaere `742`, `-1`)
/// - `112  ->  1,201` (Batcher `1,259`, `-58`)
/// - `128  ->  1,411` (Batcher `1,471`, `-60`; VV `[4,4]` `1,437`, `-26`)
/// - `192  ->  2,541` (Batcher `2,784`, `-243`)
/// - `208  ->  2,845` (Batcher `3,041`, `-196`)
/// - `240  ->  3,437` (Batcher `3,584`, `-147`)
/// - `256  ->  3,693` (Batcher `3,839`, `-146`; Green `3,725`, `-32`)
/// - `512  ->  9,397` (Batcher `9,727`, `-330`; VV `[4,4]` `9,549`, `-152`)
/// - `1024 -> 23,275` (Batcher `24,063`, `-788`; VV `[4,4]` `23,373`, `-98`)
pub fn build_constructive_sort(n: usize) -> Option<Vec<(usize, usize)>> {
    match n {
        48 => Some(build_sort_with_leaf(48, 4, SORT_12_39)),
        52 => Some(build_sort_with_leaf(52, 4, SORT_13_45)),
        56 => Some(build_sort_with_leaf(56, 4, SORT_14_51)),
        60 => Some(build_sort_with_leaf(60, 4, SORT_15_56)),
        64 => Some(build_sort_with_leaf(64, 4, SORT_16_60)),
        80 => Some(build_sort_with_leaf(80, 4, SORT_20_91)),
        112 => Some(build_sort_with_leaf(112, 8, SORT_14_51)),
        128 => Some(build_sort_with_leaf(128, 8, SORT_16_60)),
        192 => {
            let s48 = build_sort_with_leaf(48, 4, SORT_12_39);
            Some(build_sort_with_leaf(192, 4, &s48))
        }
        208 => {
            let s52 = build_sort_with_leaf(52, 4, SORT_13_45);
            Some(build_sort_with_leaf(208, 4, &s52))
        }
        240 => {
            let s60 = build_sort_with_leaf(60, 4, SORT_15_56);
            Some(build_sort_with_leaf(240, 4, &s60))
        }
        256 => Some(build_sort_with_leaf(256, 16, SORT_16_60)),
        512 => {
            let s64 = build_sort_with_leaf(64, 4, SORT_16_60);
            Some(build_sort_with_leaf(512, 8, &s64))
        }
        1024 => {
            let s128 = build_sort_with_leaf(128, 8, SORT_16_60);
            Some(build_sort_with_leaf(1024, 8, &s128))
        }
        _ => None,
    }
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
        assert_eq!(sigma(16, &build_promoted_f(16, 16)), 265);
        assert_eq!(sigma(16, &build_promoted_f(16, 32)), 553);
        assert_eq!(sigma(16, &build_promoted_f(16, 64)), 1125);
    }

    #[test]
    fn multiway_merge_kernels_exhaustive() {
        // Verify M_8^{none}(2) = 52 on all 3^8 - 9 = 6,544 unsorted states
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
    fn constructive_sort_sizes_and_sanity() {
        let expected = [
            (48, 349),
            (52, 395),
            (56, 441),
            (60, 483),
            (64, 521),
            (80, 741),
            (112, 1201),
            (128, 1411),
            (192, 2541),
            (208, 2845),
            (240, 3437),
            (256, 3693),
            (512, 9397),
            (1024, 23275),
        ];
        let mut rng: u64 = 0x9e3779b97f4a7c15;
        for (n, exp_l) in expected {
            let nw = build_constructive_sort(n).unwrap();
            assert_eq!(nw.len(), exp_l, "S({n}) size mismatch");
            assert!(compute_depth_pairs(n, &nw) > 0);
            assert!(nw.iter().all(|&(a, b)| a < b && b < n));
            // Deterministic pseudo-random 0-1 verification
            let trials = if n <= 256 { 256 } else { 64 };
            let mut arr = vec![0u8; n];
            for _ in 0..trials {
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
                assert!(arr[..zeros].iter().all(|&x| x == 0));
                assert!(arr[zeros..].iter().all(|&x| x == 1));
            }
        }
    }

    #[cfg(feature = "sat")]
    #[test]
    fn constructive_sort_cadical_exact_unsat() {
        use crate::network::{Mode, CE};
        use crate::sat::verify_cadical_exact;
        for (n, exp_l) in [
            (48, 349),
            (52, 395),
            (56, 441),
            (60, 483),
            (64, 521),
            (80, 741),
            (112, 1201),
            (128, 1411),
        ] {
            let pairs = build_constructive_sort(n).unwrap();
            assert_eq!(pairs.len(), exp_l);
            let nw: Vec<CE> = pairs.iter().map(|&(a, b)| CE::new(a, b)).collect();
            assert_eq!(
                verify_cadical_exact(n, Mode::Sort, &nw, 30_000),
                Some(true),
                "CaDiCaL 2^{n} UNSAT verification failed"
            );
        }
    }
}
