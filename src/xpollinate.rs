//! Exact network cross-pollination (`N <= 64`):
//! - Constant-propagation wire fixing (`N -> N - 1`) with forward permutation pushing
//! - Sorter -> Median backward dependency cone projection
//! - Exhaustive CaDiCaL-verified redundant gate pruning.

use crate::network::{compute_depth, Mode, CE};
use crate::sat::verify_cadical_exact;

/// Fix `wire_idx = const_val` (`false = 0`, `true = 1`) and push the induced permutation forward
/// so the resulting `(N - 1)`-wire network is 100% standard for all `2 * N` choices.
pub fn fix_wire_reduce(
    n: usize,
    nw: &[CE],
    wire_idx: usize,
    const_val: bool,
    append_mid_ce: bool,
) -> Vec<CE> {
    let mut val_id: Vec<usize> = (0..n)
        .map(|w| {
            if w < wire_idx {
                w
            } else if w == wire_idx {
                usize::MAX
            } else {
                w - 1
            }
        })
        .collect();
    let mut out = Vec::with_capacity(nw.len());

    let mut emit_pair = |a_phys: usize, b_phys: usize, vid: &mut [usize]| {
        let (mut a, mut b) = (vid[a_phys], vid[b_phys]);
        if a > b {
            std::mem::swap(&mut a, &mut b);
            vid.swap(a_phys, b_phys);
        }
        out.push(CE {
            i: a as u8,
            j: b as u8,
        });
    };

    for &ce in nw {
        let (i, j) = (ce.i as usize, ce.j as usize);
        if val_id[i] == usize::MAX {
            if const_val {
                val_id.swap(i, j);
            }
        } else if val_id[j] == usize::MAX {
            if !const_val {
                val_id.swap(i, j);
            }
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

/// Backward dependency cone of the middle median wire(s): `{n/2}` (odd) or `{n/2 - 1, n/2}` (even).
pub fn median_backward_cone(n: usize, nw: &[CE]) -> Vec<CE> {
    let m = n / 2;
    let mut needed = if n % 2 == 1 {
        1u64 << m
    } else {
        (1u64 << (m - 1)) | (1u64 << m)
    };
    let mut keep = vec![false; nw.len()];
    for idx in (0..nw.len()).rev() {
        let cm = (1u64 << nw[idx].i) | (1u64 << nw[idx].j);
        if (cm & needed) != 0 {
            keep[idx] = true;
            needed |= cm;
        }
    }
    nw.iter()
        .enumerate()
        .filter(|&(i, _)| keep[i])
        .map(|(_, &c)| c)
        .collect()
}

/// Strip every redundant comparator using exact CaDiCaL UNSAT verification.
pub fn sat_prune_redundant(n: usize, mode: Mode, nw: &[CE], per_check_ms: u64) -> Vec<CE> {
    let mut cur = if mode == Mode::Median {
        median_backward_cone(n, nw)
    } else {
        nw.to_vec()
    };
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

/// Best `(N - 1)` reduction across all `2 * N` wire-fixing choices (`wire = 0` or `1`).
pub fn best_wire_fix_reduction(
    n: usize,
    mode: Mode,
    nw: &[CE],
    prune_sat: bool,
) -> (usize, usize, Vec<CE>) {
    let append_mid = mode == Mode::Median && n % 2 == 0;
    let mut best: Option<(usize, usize, Vec<CE>)> = None;
    for w in 0..n {
        for v in [false, true] {
            let mut cand = fix_wire_reduce(n, nw, w, v, append_mid);
            if mode == Mode::Median {
                cand = median_backward_cone(n - 1, &cand);
            }
            let key = (cand.len(), compute_depth(&cand));
            if best.as_ref().is_none_or(|&(bl, bd, _)| key < (bl, bd)) {
                best = Some((key.0, key.1, cand));
            }
        }
    }
    let (_, _, mut cand) = best.unwrap();
    if prune_sat {
        cand = sat_prune_redundant(n - 1, mode, &cand, 2500);
    }
    (cand.len(), compute_depth(&cand), cand)
}
