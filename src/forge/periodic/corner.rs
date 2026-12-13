//! Lifting a finite Young merger through coupled residue classes.
//! See paper/corner_lift.tex for the exceptional profiles and the proof
//! that the first binary fold absorbs their errors.
use super::{
    build_promoted_f, build_young_128, build_young_columns, build_young_quarter_split_256,
    build_young_quarter_split_512, inst_f_count, instantiate_f, lift_row_stride, splice_young4_16,
    to_standard_form, F4_2, M8_C8_8_221_13, SORT_64_521_20,
};

type Gate = (usize, usize);
const SIDE: usize = 256;
const WIDTH: usize = SIDE * SIDE;
const YOUNG_SIZE: usize = 1_997_811;

pub(super) fn size(n: usize) -> Option<usize> {
    let column_size = match n {
        65_536 => 3_639,
        131_072 => 9_327,
        262_144 => 23_093,
        524_288 => 56_139,
        _ => return None,
    };
    let k = n / WIDTH;
    let cleanup = if k == 1 {
        0
    } else {
        inst_f_count(k, WIDTH, &build_promoted_f(k, SIDE))
    };
    Some(SIDE * column_size + k * (SIDE * 3_639 + YOUNG_SIZE) + cleanup)
}

// Each quadrant occupies one residue modulo four. Its recursive output
// ranks therefore feed the four sorted columns of the next merger.
fn cell(side: usize, r: usize, c: usize) -> usize {
    if side == 8 {
        return 8 * r + c;
    }
    4 * cell(side / 2, r / 2, c / 2) + 2 * (r % 2) + c % 2
}

fn join(side: usize) -> Vec<Gate> {
    let s = side / 16;
    let rows = side * side / 4;
    let slice = splice_young4_16(rows / s);
    if s == 1 {
        return slice;
    }
    let mut gates = Vec::new();
    for i in 0..s {
        let wire = |j| 4 * (s * (j / 4) + i) + j % 4;
        gates.extend(slice.iter().map(|&(a, b)| (wire(a), wire(b))));
    }
    // Ordering is essential. The ordinary promoted F(4,s) may start
    // with radix four, which fails on the exceptional slices.
    let half = s / 2;
    let mut fold = lift_row_stride(4, F4_2, half);
    if half > 1 {
        fold.extend(build_promoted_f(4, half));
    }
    gates.extend(instantiate_f(4, rows, &fold));
    gates
}

fn young(side: usize) -> Vec<Gate> {
    if side == 8 {
        return M8_C8_8_221_13.to_vec();
    }
    let sub = young(side / 2);
    let mut gates = Vec::new();
    for q in 0..4 {
        gates.extend(sub.iter().map(|&(a, b)| (4 * a + q, 4 * b + q)));
    }
    gates.extend(join(side));
    gates
}

pub(super) fn build(n: usize) -> Vec<Gate> {
    let k = n / WIDTH;
    let len = size(n).expect("unsupported corner lift");
    let sorter = build_young_quarter_split_256();
    let long = match k {
        1 => sorter.clone(),
        2 => build_young_quarter_split_512(),
        4 => build_young_columns(4, SORT_64_521_20),
        8 => build_young_columns(8, &build_young_128()),
        _ => unreachable!(),
    };
    let mut raw = Vec::with_capacity(len);
    let wire = |r: usize, c: usize| k * cell(SIDE, r / k, c) + r % k;
    for r in 0..k * SIDE {
        raw.extend(sorter.iter().map(|&(a, b)| (wire(r, a), wire(r, b))));
    }
    for c in 0..SIDE {
        raw.extend(long.iter().map(|&(a, b)| (wire(a, c), wire(b, c))));
    }
    let tile = young(SIDE);
    for i in 0..k {
        raw.extend(tile.iter().map(|&(a, b)| (k * a + i, k * b + i)));
    }
    if k > 1 {
        raw.extend(instantiate_f(k, WIDTH, &build_promoted_f(k, SIDE)));
    }
    assert_eq!(raw.len(), len);
    to_standard_form(n, &raw)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::forge::periodic::{compute_depth_pairs, verify_periodic_exhaustive};

    #[test]
    fn binary_fold_is_essential() {
        let net = join(64);
        let mut bits = (0..4096)
            .map(|j| j / 4 >= [9, 6, 6, 1][j % 4])
            .collect::<Vec<_>>();
        let split = 4 * (14 * 256 - 61);
        let run = |bits: &mut Vec<bool>, gates: &[Gate]| {
            for &(a, b) in gates {
                if bits[a] && !bits[b] {
                    bits.swap(a, b);
                }
            }
        };
        run(&mut bits, &net[..split]);
        let mut wrong = bits.clone();
        run(&mut wrong, &instantiate_f(4, 1024, &build_promoted_f(4, 4)));
        assert!(!wrong.is_sorted());
        run(&mut bits, &net[split..]);
        assert!(bits.is_sorted());
    }

    #[test]
    fn rectangle_costs_and_cleanup() {
        for (k, expected) in [
            (1, 3_860_979),
            (2, 8_770_535),
            (4, 19_725_605),
            (8, 44_096_051),
        ] {
            assert_eq!(size(k * WIDTH), Some(expected));
        }
        assert_eq!(verify_periodic_exhaustive(8, 8, &build_promoted_f(8, 8)), 0);
    }

    #[test]
    fn full_square() {
        smoke(1, 164);
    }

    #[test]
    #[ignore = "materializes up to 44 million gates"]
    fn full_rectangles() {
        for (k, depth) in [(2, 180), (4, 204), (8, 235)] {
            smoke(k, depth);
        }
    }

    fn smoke(k: usize, depth: usize) {
        let n = k * WIDTH;
        let net = build(n);
        assert_eq!(compute_depth_pairs(n, &net), depth);
        let mut seed = 43_u64;
        let mut v = (0..n)
            .map(|i| {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                if i % 2 == 0 {
                    seed & (seed >> 1)
                } else {
                    seed
                }
            })
            .collect::<Vec<_>>();
        for (a, b) in net {
            assert!(a < b && b < n);
            (v[a], v[b]) = (v[a] & v[b], v[a] | v[b]);
        }
        assert!(v.windows(2).all(|w| w[0] & !w[1] == 0));
    }
}
