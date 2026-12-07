//! Constructive multi-way merge & periodic cleanup sorting network engine.
//!
//! Implements the Row-Stride Composition Theorem, Column-Doubling Lift, and SAT/forge-discovered
//! multi-way merge kernels (`M_8^{none}(2) = 52`, `M_4^{Q2}(3) = 15`, `M_4^{Q2}(4) = 25`,
//! `M_4^{Q2}(5) = 37`) formalized in `proofs/PeriodicMerge.lean` (pure core Lean 4, zero `sorry`).
//!
//! Key periodic cleanup family `F(g, d)`:
//! - `F(4, 4)`:  `C =  8`, `sigma =  11` (Method A:  `9`, `+2`; SAT-proved optimal)
//! - `F(4, 8)`:  `C = 12`, `sigma =  25` (Method A: `21`, `+4`)
//! - `F(4, 16)`: `C = 16`, `sigma =  55` (Method A: `45`, `+10`, zero `d = 0` gates)
//! - `F(4, 32)`: `C = 20`, `sigma = 113` (Method A: `93`, `+20`)
//! - `F(4, 4^m)`: `C = 8m`, `sigma = 11/3 * (4^m - 1)` (infinite family beating Method A `3(4^m - 1)`)
//! - `F(8, 4)`:  `C = 24`, `sigma =  25` (Method A: `21`, `+4`)
//! - `F(8, 8)`:  `C = 36`, `sigma =  57` (Method A: `49`, `+8`)
//! - `F(16, 16)`: `C = 128`, `sigma = 265` (Method A: `225`, `+40`)
//!
//! Constructed and CaDiCaL `2^N`-verified sorting networks (all strictly beating Batcher and
//! Van Voorhis `[4, 4]` at `N = 80, 128, 256, 512, 1024`):
//! - `Sort_48`:   `L =    349`, `D = 20` (CaDiCaL `2^48`  UNSAT)
//! - `Sort_64`:   `L =    521`, `D = 23` (CaDiCaL `2^64`  UNSAT; matches Van Voorhis 1971)
//! - `Sort_80`:   `L =    741`, `D = 29` (CaDiCaL `2^80`  UNSAT; Batcher `849`, `-108`)
//! - `Sort_128`:  `L =  1,415`, `D = 29` (CaDiCaL `2^128` UNSAT; Batcher `1,471`, `-56`; VV `[4,4]` `1,437`, `-22`)
//! - `Sort_256`:  `L =  3,693`, `D = 40` (CaDiCaL `2^256` UNSAT; Batcher `3,839`, `-146`; Green `3,725`, `-32`)
//! - `Sort_512`:  `L =  9,415`, `D = 49` (Batcher `9,727`, `-312`; VV `[4,4]` `9,549`, `-134`)
//! - `Sort_1024`: `L = 23,309`, `D = 64` (Batcher `24,063`, `-754`; VV `[4,4]` `23,373`, `-64`)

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

/// Construct our promoted periodic cleanup network `F(g, d)` for powers of two `g >= 2, d >= 2`.
pub fn build_promoted_f(g: usize, d: usize) -> Vec<PGate> {
    assert!(g >= 2 && g.is_power_of_two(), "g must be a power of 2 >= 2");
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
    if g >= 16 && d >= 16 && d.trailing_zeros() % 2 == 0 {
        // Row-stride composition on F(g, 4) yields higher sigma than lifting F(g/2, d) directly
        // when d = 4^m (e.g. F(16, 16) gives sigma = 265 vs 257).
        let base4 = build_promoted_f(g, 4);
        let mut cur = base4.clone();
        let mut cur_d = 4;
        while cur_d < d {
            cur = lift_row_stride(g, &cur, 4);
            cur.extend_from_slice(&base4);
            cur_d *= 4;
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
    if g == 8 && m == 2 {
        let cols: Vec<Vec<usize>> = (0..8)
            .map(|c| (0..2).map(|r| wires[r * 8 + c]).collect())
            .collect();
        let mut gates = Vec::with_capacity(M8_NONE_2_52.len());
        apply_on_wires(M8_NONE_2_52, wires, &mut gates);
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
        (8, 16) | (8, 64) => 8,
        (4, 12) | (4, 16) | (4, 20) | (4, 48) | (4, 64) | (4, 256) => 4,
        (8, 8) | (16, 4) | (16, 16) => 4,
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

/// Build an explicit constructive sorting network for `n ∈ {48, 64, 80, 128, 256, 512, 1024}`.
///
/// Exact comparator counts:
/// - `48   ->    349`
/// - `64   ->    521`
/// - `80   ->    741` (Batcher `849`, `-108`)
/// - `128  ->  1,415` (Batcher `1,471`, `-56`; VV `[4,4]` `1,437`, `-22`)
/// - `256  ->  3,693` (Batcher `3,839`, `-146`; Green `3,725`, `-32`)
/// - `512  ->  9,415` (Batcher `9,727`, `-312`; VV `[4,4]` `9,549`, `-134`)
/// - `1024 -> 23,309` (Batcher `24,063`, `-754`; VV `[4,4]` `23,373`, `-64`)
pub fn build_constructive_sort(n: usize) -> Option<Vec<(usize, usize)>> {
    match n {
        48 => Some(build_sort_with_leaf(48, 4, SORT_12_39)),
        64 => Some(build_sort_with_leaf(64, 4, SORT_16_60)),
        80 => Some(build_sort_with_leaf(80, 4, SORT_20_91)),
        128 => Some(build_sort_with_leaf(128, 8, SORT_16_60)),
        256 => Some(build_sort_with_leaf(256, 16, SORT_16_60)),
        512 => {
            let s64 = build_sort_with_leaf(64, 4, SORT_16_60);
            Some(build_sort_with_leaf(512, 8, &s64))
        }
        1024 => {
            let s256 = build_sort_with_leaf(256, 16, SORT_16_60);
            Some(build_sort_with_leaf(1024, 4, &s256))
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
            (4, 4, 8, 11),
            (4, 8, 12, 25),
            (4, 16, 16, 55),
            (4, 32, 20, 113),
            (8, 4, 24, 25),
            (8, 8, 36, 57),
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
        // Check F(4, 64) and F(16, 16) algebraically (proved in PeriodicMerge.lean)
        assert_eq!(sigma(4, &build_promoted_f(4, 64)), 231);
        assert_eq!(sigma(16, &build_promoted_f(16, 16)), 265);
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
            (48, 349, 20),
            (64, 521, 23),
            (80, 741, 29),
            (128, 1415, 29),
            (256, 3693, 40),
            (512, 9415, 49),
            (1024, 23309, 64),
        ];
        let mut rng: u64 = 0x9e3779b97f4a7c15;
        for (n, exp_l, exp_d) in expected {
            let nw = build_constructive_sort(n).unwrap();
            assert_eq!(nw.len(), exp_l, "S({n}) size mismatch");
            assert_eq!(compute_depth_pairs(n, &nw), exp_d, "S({n}) depth mismatch");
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
        for (n, exp_l) in [(48, 349), (64, 521), (80, 741), (128, 1415)] {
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
