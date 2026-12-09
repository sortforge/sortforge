//! Exact network cross-pollination (`N <= 64`):
//! - Constant-propagation wire fixing (`N -> N - 1`) with forward permutation pushing
//! - Sorter -> Median backward dependency cone projection
//! - Exhaustive CaDiCaL-verified redundant gate pruning.

use crate::network::{compute_depth, Mode, CE};
use crate::sat::verify_cadical_exact;
use crate::verify::cluster::verify_selection_cg64;

/// Fix `wire_idx = const_val` (`false = 0`, `true = 1`) and push the induced permutation forward
/// so the resulting `(N - 1)`-wire network is 100% standard.
fn fix_wire_reduce(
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

    if append_mid_ce && n.is_multiple_of(2) {
        let m = n / 2;
        if val_id[m - 1] != usize::MAX && val_id[m] != usize::MAX {
            emit_pair(m - 1, m, &mut val_id);
        }
    }
    out
}

/// Backward dependency cone of the middle median wire(s): `{n/2}` (odd) or `{n/2 - 1, n/2}` (even).
/// Uses a `Vec<bool>` bitset so any `n` is safe without `u64` shift overflow.
fn median_backward_cone(n: usize, nw: &[CE]) -> Vec<CE> {
    if n < 2 {
        return Vec::new();
    }
    let m = n / 2;
    let mut needed = vec![false; n];
    if !n.is_multiple_of(2) {
        needed[m] = true;
    } else {
        needed[m - 1] = true;
        needed[m] = true;
    }
    let mut keep = vec![false; nw.len()];
    for idx in (0..nw.len()).rev() {
        let (i, j) = (nw[idx].i as usize, nw[idx].j as usize);
        if needed[i] || needed[j] {
            keep[idx] = true;
            needed[i] = true;
            needed[j] = true;
        }
    }
    nw.iter()
        .enumerate()
        .filter(|&(i, _)| keep[i])
        .map(|(_, &c)| c)
        .collect()
}

fn verify_candidate_valid(n: usize, mode: Mode, nw: &[CE], timeout_ms: u64) -> bool {
    if mode != Mode::Sort {
        if let Some(ok) = verify_selection_cg64(n, mode, nw) {
            return ok;
        }
    }
    verify_cadical_exact(n, mode, nw, timeout_ms) == Some(true)
}

/// Strip every redundant comparator using exact verification.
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
        if !verify_candidate_valid(n, mode, &cur, per_check_ms) {
            cur.insert(idx, saved);
        }
    }
    cur
}

/// Best verified `(N - 1)` reduction across sound wire-fixing choices.
/// - `Sort`: all `2 * N` choices (`v in {0, 1}`) are mathematically sound.
/// - `Median` (even `N`): checks both `v = 0` and `v = 1` and verifies candidate validity on `N - 1`
///   because non-median wires in a median network may permute the middle output slot.
/// - `TopK(k)`: only `v = 0` (`false`) preserves `TopK(k)` (fixing a wire to `1` computes `TopK(k-1)`).
/// - `Trimmed(t)`: cannot preserve `Trimmed(t)` via single-wire fixing; panics cleanly.
pub fn best_wire_fix_reduction(
    n: usize,
    mode: Mode,
    nw: &[CE],
    prune_sat: bool,
) -> (usize, usize, Vec<CE>) {
    assert!(n >= 2, "wire-fix reduction requires N >= 2");
    let vals: &[bool] = match mode {
        Mode::Sort => &[false, true],
        Mode::Median => {
            assert!(
                n.is_multiple_of(2),
                "median wire-fix reduction requires even N"
            );
            &[false, true]
        }
        Mode::TopK(k) => {
            assert!(
                k < n - 1,
                "TopK({k}) wire-fix reduction requires k < N - 1"
            );
            &[false]
        }
        Mode::Trimmed(t) => {
            panic!("wire-fix reduction does not preserve Trimmed({t}) across N -> N - 1")
        }
    };

    let append_mid = mode == Mode::Median && n.is_multiple_of(2);
    let mut best: Option<(usize, usize, Vec<CE>)> = None;
    for w in 0..n {
        for &v in vals {
            let mut cand = fix_wire_reduce(n, nw, w, v, append_mid);
            if mode == Mode::Median {
                cand = median_backward_cone(n - 1, &cand);
            }
            let key = (cand.len(), compute_depth(&cand));
            if best.as_ref().is_some_and(|&(bl, bd, _)| key >= (bl, bd)) {
                continue;
            }
            if mode != Mode::Sort && !verify_candidate_valid(n - 1, mode, &cand, 2500) {
                continue;
            }
            best = Some((key.0, key.1, cand));
        }
    }
    let (_, _, mut cand) = best.expect("no valid (N-1) wire-fix reduction found");
    if prune_sat {
        cand = sat_prune_redundant(n - 1, mode, &cand, 2500);
    }
    (cand.len(), compute_depth(&cand), cand)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_even_median_wire_fix_valid() {
        // Optimal Sort_6 network is also a valid even-N Median(6) network.
        let nw: Vec<CE> = [
            (0, 5), (1, 3), (2, 4),
            (1, 2), (3, 4),
            (0, 3), (2, 5),
            (0, 1), (2, 3), (4, 5),
            (1, 2), (3, 4),
        ]
        .into_iter()
        .map(|(a, b)| CE::new(a, b))
        .collect();
        let (_, _, red) = best_wire_fix_reduction(6, Mode::Median, &nw, false);
        assert_eq!(verify_selection_cg64(5, Mode::Median, &red), Some(true));
    }
}
