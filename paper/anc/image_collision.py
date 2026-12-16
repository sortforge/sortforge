#!/usr/bin/env python3
"""Exact rational verifier for the Depth-1 Image-Collision sorting network bound.

Verifies all arithmetic claims supporting the unconditional
6.927805 N log_2 N + O(N) sorting-network upper bound using exact int/Fraction
arithmetic only:
  1. size_check: rho^154 <= 2^(-15) at rho = 9347/10000 and R0 = 2^208
  2. transfer: ReserveLiftRate period-rate bound <= 6927805 / 10^6
  3. sparse: exact 7-interval cover on [0, 2^(-15)] x [0, 1]
  4. continuum: exact 14-strip adaptive binary cover on [2^(-15), 1/2] x [0, 1]

Usage:
  python3 paper/anc/image_collision.py [paper/anc/image_collision.json]
  python3 paper/anc/image_collision.py paper/anc/image_collision.json --emit-lean proofs/ImageCollisionCert.lean
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

S_GRID = 1 << 30
U_SCALE = 1 << 28
M_WT = 100000
K_SCALE = 10000
RHO_NUM = 9347
RHO_DEN = 10000
RHO = Fraction(RHO_NUM, RHO_DEN)
PMAX_SPARSE = Fraction(1, 32768)

R0 = 1 << 208
B0 = R0 - 80
J0 = 1 << 20
T_SWEEP0 = (B0 + 9) // 4
C_UPPER_MILLIONTHS = 6927805


def log_unit(n: int, d: int) -> tuple[int, int]:
    """Exact replica of SubtreeBudgetNegLog.logUnit."""
    assert 0 < d <= n <= 2 * d
    a = n - d
    b = n + d
    aa = a * a
    bb = b * b
    lo1 = (U_SCALE * a) // b
    hi1 = (U_SCALE * a + b - 1) // b
    lo3 = (lo1 * aa) // bb
    hi3 = (hi1 * aa + bb - 1) // bb
    lo5 = (lo3 * aa) // bb
    hi5 = (hi3 * aa + bb - 1) // bb
    lo7 = (lo5 * aa) // bb
    hi7 = (hi5 * aa + bb - 1) // bb
    lo9 = (lo7 * aa) // bb
    hi9 = (hi7 * aa + bb - 1) // bb
    lo11 = (lo9 * aa) // bb
    hi11 = (hi9 * aa + bb - 1) // bb
    hi13 = (hi11 * aa + bb - 1) // bb
    low = (
        (2 * lo1) // 1
        + (2 * lo3) // 3
        + (2 * lo5) // 5
        + (2 * lo7) // 7
        + (2 * lo9) // 9
        + (2 * lo11) // 11
    )
    high = (
        (2 * hi1) // 1
        + (2 * hi3 + 2) // 3
        + (2 * hi5 + 4) // 5
        + (2 * hi7 + 6) // 7
        + (2 * hi9 + 8) // 9
        + (2 * hi11 + 10) // 11
        + hi13
    )
    return low, high


LN2_LO, LN2_HI = log_unit(2, 1)


def shift_count(x: int) -> int:
    k = 0
    while x < S_GRID:
        x *= 2
        k += 1
    return k


def neg_log(x: int) -> tuple[int, int]:
    """Exact replica of SubtreeBudgetNegLog.negLog."""
    assert 0 < x <= S_GRID
    k = shift_count(x)
    lo, hi = log_unit(x * (1 << k), S_GRID)
    return k * LN2_LO - hi, k * LN2_HI - lo


def entropy_lo(x: int) -> int:
    return x * neg_log(x)[0] + (S_GRID - x) * neg_log(S_GRID - x)[0]


def entropy_hi(x: int) -> int:
    return x * neg_log(x)[1] + (S_GRID - x) * neg_log(S_GRID - x)[1]


def tangent_with(x: int, c: int, nl_hi: int) -> int:
    return x * (nl_hi - U_SCALE) + c * U_SCALE


def weights_ok(w0: int, w1: int, v0: int, v1: int) -> bool:
    if w0 <= 0 or w1 <= 0 or v0 <= 0 or v1 <= 0:
        return False
    a_val = (w0 ** 3) * (v0 ** 4)
    b_val = (w1 ** 3) * (v1 ** 4)
    return (M_WT ** 7) * (a_val + b_val) * (RHO_DEN ** 8) <= 2 * (RHO_NUM ** 8) * a_val * b_val


def check_leaf(p0: int, p1: int, z0: int, z1: int, w0: int, w1: int, v0: int, v1: int) -> bool:
    if not weights_ok(w0, w1, v0, v1):
        return False
    pc = (p0 + p1) // 2
    zc = (z0 + z1) // 2
    if (pc * zc) % S_GRID != 0:
        return False
    dc = (pc * zc) // S_GRID
    lc = pc - dc
    rc = pc + dc
    if dc <= 0 or lc <= 0 or rc >= S_GRID:
        return False
    u = min(v0, v1) - M_WT if (v0 > M_WT and v1 > M_WT) else 0
    a = v0 - M_WT - u if v0 > M_WT + u else 0
    b = v1 - M_WT - u if v1 > M_WT + u else 0

    e0 = entropy_lo(p0)
    e1 = entropy_lo(p1)
    eh0 = entropy_hi(p0)
    n_lc = neg_log(lc)[1]
    n_slc = neg_log(S_GRID - lc)[1]
    n_rc = neg_log(rc)[1]
    n_src = neg_log(S_GRID - rc)[1]
    n_dc = neg_log(dc)[1]

    num_lo = 3 * (38 * S_GRID * e1 - 25 * p1 * z1 * LN2_HI) - 60 * p1 * (S_GRID - p0) * U_SCALE
    den_lo = 100 * p1 * (S_GRID - p0) * U_SCALE
    num_hi = 3 * (38 * S_GRID * eh0 - 25 * p0 * z0 * LN2_LO) - 60 * p0 * (S_GRID - p1) * U_SCALE
    den_hi = 100 * p0 * (S_GRID - p1) * U_SCALE
    if num_lo < 0 or num_hi < 0:
        return False
    klo = (num_lo * K_SCALE) // den_lo
    khi = (num_hi * K_SCALE + den_hi - 1) // den_hi

    verts = []
    for p, e_p in ((p0, e0), (p1, e1)):
        for z in (z0, z1):
            if (p * z) % S_GRID != 0:
                return False
            d = (p * z) // S_GRID
            l = p - d
            r = p + d
            tl = tangent_with(l, lc, n_lc)
            tsl = tangent_with(S_GRID - l, S_GRID - lc, n_slc)
            tr = tangent_with(r, rc, n_rc)
            tsr = tangent_with(S_GRID - r, S_GRID - rc, n_src)
            td = tangent_with(d, dc, n_dc)
            ent = (
                76 * M_WT * e_p
                - 25 * (M_WT + u) * (tl + tsr + 2 * td)
                - (13 * v0 + 25 * a) * (tl + tsl)
                - (13 * v1 + 25 * b) * (tr + tsr)
                + 50 * u * d * LN2_LO
            ) * S_GRID
            poly = (
                20
                * (
                    2 * M_WT * (pc * (2 * p - pc) - S_GRID * p)
                    + v0 * l * (S_GRID - l)
                    + v1 * r * (S_GRID - r)
                )
                * U_SCALE
            )
            ay = ent + poly
            ax_lo = (
                2 * M_WT * p * (S_GRID - p)
                + w0 * (lc * (2 * l - lc) - S_GRID * l)
                + w1 * (rc * (2 * r - rc) - S_GRID * r)
            )
            ax_hi = (
                2 * M_WT * (S_GRID * p - pc * (2 * p - pc))
                - w0 * l * (S_GRID - l)
                - w1 * r * (S_GRID - r)
            )
            xp = p * (S_GRID - p)
            verts.append((ax_lo, ax_hi, ay, xp))

    if all(ax_lo >= 0 and ay >= 0 for ax_lo, _, ay, _ in verts):
        return True
    if 4 * u >= 3 * M_WT:
        return False
    for ax_lo, ax_hi, ay, xp in verts:
        if 8 * M_WT * xp + 3 * ax_lo <= 0:
            return False
        if 8 * u * xp - 3 * ax_hi < 0:
            return False
        if K_SCALE * ay + 25 * U_SCALE * klo * ax_lo < 0:
            return False
        if K_SCALE * ay + 25 * U_SCALE * khi * ax_lo < 0:
            return False
    return True


def check_tree(p0: int, p1: int, z0: int, z1: int, node: list) -> int:
    tag = node[0]
    if tag == "L":
        w0, w1, v0, v1 = node[1], node[2], node[3], node[4]
        assert check_leaf(p0, p1, z0, z1, w0, w1, v0, v1), (
            f"Leaf failed at ({p0}, {p1}, {z0}, {z1}) with {(w0, w1, v0, v1)}"
        )
        return 1
    if tag == "P":
        assert (p0 + p1) % 2 == 0
        pm = (p0 + p1) // 2
        return check_tree(p0, pm, z0, z1, node[1]) + check_tree(pm, p1, z0, z1, node[2])
    if tag == "Z":
        assert (z0 + z1) % 2 == 0
        zm = (z0 + z1) // 2
        return check_tree(p0, p1, z0, zm, node[1]) + check_tree(p0, p1, zm, z1, node[2])
    raise ValueError(f"Unknown node tag: {tag}")


def verify_size_and_transfer() -> dict[str, int]:
    assert (RHO_NUM ** 154) * (2 ** 15) <= (RHO_DEN ** 154), "rho^154 <= 2^-15 failed"
    depth = (154 * (R0 + 32) + 14) // 15
    p_den = 2
    period_num = (
        100000 * (J0 + 9) * depth
        + (J0 + 8) * 179435 * R0 * p_den
        + 100000 * (420 * J0 + 2 + 264 * T_SWEEP0) * p_den
    )
    period_den = 100000 * J0 * p_den
    assert 1000000 * period_num <= C_UPPER_MILLIONTHS * (B0 * period_den), "transfer rate failed"
    return {"depth_num": 154, "depth_den": 15, "c_upper_millionths": C_UPPER_MILLIONTHS}


def _neg_log_hi_rat(num: int, den: int) -> Fraction:
    k = 0
    x = num
    while x < den:
        x *= 2
        k += 1
    lo, _ = log_unit(x, den)
    return Fraction(k * LN2_HI - lo, U_SCALE)


def _log_t_lo_rat(num: int, den: int) -> Fraction:
    lo, _ = log_unit(num, den)
    return Fraction(lo, U_SCALE)


def verify_sparse(sparse_entries: list[dict]) -> int:
    ln2_r_lo = Fraction(LN2_LO, U_SCALE)
    lnp_lo = 15 * ln2_r_lo
    cursor = Fraction(0, 1)
    for idx, entry in enumerate(sparse_entries):
        z0 = Fraction(entry["z0"][0], entry["z0"][1])
        z1 = Fraction(entry["z1"][0], entry["z1"][1])
        assert z0 == cursor and z0 < z1, f"Sparse interval {idx} does not partition [0,1]"
        cursor = z1
        w0 = Fraction(entry["w0"][0], entry["w0"][1])
        w1 = Fraction(entry["w1"][0], entry["w1"][1])
        v0 = Fraction(entry["v0"][0], entry["v0"][1])
        v1 = Fraction(entry["v1"][0], entry["v1"][1])
        a = Fraction(entry["a"][0], entry["a"][1])
        b = Fraction(entry["b"][0], entry["b"][1])
        u = Fraction(entry["u"][0], entry["u"][1])
        assert w0 > 0 and w1 > 0 and v0 > 0 and v1 > 0
        assert a >= 0 and b >= 0 and u >= 0
        assert v0 <= 1 + a + u and v1 <= 1 + b + u
        assert Fraction(1, 1) / (w0 ** 3 * v0 ** 4) + Fraction(1, 1) / (w1 ** 3 * v1 ** 4) <= 2 * RHO ** 8

        zc = (z0 + z1) / 2
        ec = 1 - zc
        tc = 1 + zc
        nl_ec_hi = _neg_log_hi_rat(ec.numerator, ec.denominator)
        nl_zc_hi = _neg_log_hi_rat(zc.numerator, zc.denominator)
        ln_tc_lo = _log_t_lo_rat(tc.numerator, tc.denominator)

        c_j = 1 + u
        c_l = Fraction(13, 25) * v0 + a
        c_r = Fraction(13, 25) * v1 + b

        for z in (z0, z1):
            e = 1 - z
            t = 1 + z
            ax = 2 - w0 * e - w1 * t - 2 * PMAX_SPARSE
            assert ax >= 0, f"Sparse interval {idx} X-margin failed at z={z}"
            k_lnp = Fraction(76, 25) - c_j * t - c_l * e - c_r * t
            assert k_lnp >= 0, f"Sparse interval {idx} k_lnp < 0 at z={z}"
            ay = (
                k_lnp * lnp_lo
                - (c_j + c_l) * (e * (nl_ec_hi - 1) + ec)
                - 2 * c_j * (z * (nl_zc_hi - 1) + zc)
                + c_r * (t * (ln_tc_lo + 1) - tc)
                + 2 * u * z * ln2_r_lo
                + Fraction(76, 25) * (1 - PMAX_SPARSE)
                - c_j * t
                - c_l * e
                - c_r * t
                + Fraction(4, 5) * (v0 * e + v1 * t - 2 - (v0 + 4 * v1) * PMAX_SPARSE)
            )
            assert ay >= 0, f"Sparse interval {idx} Y-margin failed at z={z}"
    assert cursor == Fraction(1, 1), "Sparse intervals do not reach 1"
    return len(sparse_entries)


def verify_continuum(strips: dict[str, list]) -> int:
    total_leaves = 0
    for s in range(2, 16):
        key = str(s)
        assert key in strips, f"Missing strip {s}"
        p_lo = S_GRID >> s
        p_hi = S_GRID >> (s - 1)
        total_leaves += check_tree(p_lo, p_hi, 0, S_GRID, strips[key])
    return total_leaves


def _render_tree_lean(node: list) -> str:
    tag = node[0]
    if tag == "L":
        return f"(.leaf {node[1]} {node[2]} {node[3]} {node[4]})"
    if tag == "P":
        return f"(.splitP {_render_tree_lean(node[1])} {_render_tree_lean(node[2])})"
    if tag == "Z":
        return f"(.splitZ {_render_tree_lean(node[1])} {_render_tree_lean(node[2])})"
    raise ValueError(f"Unknown node tag: {tag}")


def emit_lean_cert(strips: dict[str, list], out_path: Path) -> None:
    lines = [
        "module",
        "",
        "public import SubtreeBudgetNegLog",
        "",
        "/-!",
        "# `ImageCollisionCert`: Adaptive Dyadic Certificate for Depth-1 Image-Collision",
        "",
        "Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).",
        "Defines the executable integer checker (`weightsOk`, `checkLeaf`, `checkTree`) and",
        "verifies all 14 dyadic strips `[2^-k, 2^(1-k)] x [0, 1]` (`2 <= k <= 15`) via",
        "`decide +kernel`.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace ImageCollisionCert",
        "",
        "open SubtreeBudgetNegLog",
        "",
        "def M_wt : Nat := 100000",
        "def K_scale : Nat := 10000",
        "",
        "def entropyLo (x : Nat) : Int :=",
        "  (x : Int) * (negLog x).1 + ((S_grid - x : Nat) : Int) * (negLog (S_grid - x)).1",
        "",
        "def entropyHi (x : Nat) : Int :=",
        "  (x : Int) * (negLog x).2 + ((S_grid - x : Nat) : Int) * (negLog (S_grid - x)).2",
        "",
        "def tangentWith (x c : Nat) (nlHi : Int) : Int :=",
        "  (x : Int) * (nlHi - (U_scale : Int)) + (c : Int) * (U_scale : Int)",
        "",
        "def weightsOk (w0 w1 v0 v1 : Nat) : Bool :=",
        "  if w0 == 0 || w1 == 0 || v0 == 0 || v1 == 0 then false",
        "  else",
        "    let A := w0 ^ 3 * v0 ^ 4",
        "    let B := w1 ^ 3 * v1 ^ 4",
        "    decide (M_wt ^ 7 * (A + B) * 10000 ^ 8 <= 2 * 9347 ^ 8 * A * B)",
        "",
        "def derivedU (v0 v1 : Nat) : Nat :=",
        "  if M_wt < v0 && M_wt < v1 then min v0 v1 - M_wt else 0",
        "",
        "def derivedA (v0 v1 : Nat) : Nat :=",
        "  let u := derivedU v0 v1",
        "  if M_wt + u < v0 then v0 - M_wt - u else 0",
        "",
        "def derivedB (v0 v1 : Nat) : Nat :=",
        "  let u := derivedU v0 v1",
        "  if M_wt + u < v1 then v1 - M_wt - u else 0",
        "",
        "def ayVert (p z pc dc lc rc w0 w1 v0 v1 : Nat) (eP n_lc n_slc n_rc n_src n_dc : Int) : Int :=",
        "  let _ := (w0, w1)",
        "  let u := derivedU v0 v1",
        "  let a := derivedA v0 v1",
        "  let b := derivedB v0 v1",
        "  let d := (p * z) / S_grid",
        "  let l := p - d",
        "  let r := p + d",
        "  let tl := tangentWith l lc n_lc",
        "  let tsl := tangentWith (S_grid - l) (S_grid - lc) n_slc",
        "  let tr := tangentWith r rc n_rc",
        "  let tsr := tangentWith (S_grid - r) (S_grid - rc) n_src",
        "  let td := tangentWith d dc n_dc",
        "  let ent : Int :=",
        "    (76 * (M_wt : Int) * eP",
        "      - 25 * ((M_wt + u : Nat) : Int) * (tl + tsr + 2 * td)",
        "      - ((13 * v0 + 25 * a : Nat) : Int) * (tl + tsl)",
        "      - ((13 * v1 + 25 * b : Nat) : Int) * (tr + tsr)",
        "      + 50 * (u : Int) * (d : Int) * (ln2Bounds.1 : Int)) * (S_grid : Int)",
        "  let poly : Int :=",
        "    20 * (2 * (M_wt : Int) * ((pc : Int) * (2 * (p : Int) - (pc : Int)) - (S_grid : Int) * (p : Int))",
        "      + (v0 : Int) * (l : Int) * ((S_grid - l : Nat) : Int)",
        "      + (v1 : Int) * (r : Int) * ((S_grid - r : Nat) : Int)) * (U_scale : Int)",
        "  ent + poly",
        "",
        "def axLoVert (p z lc rc w0 w1 : Nat) : Int :=",
        "  let d := (p * z) / S_grid",
        "  let l := p - d",
        "  let r := p + d",
        "  2 * (M_wt : Int) * (p : Int) * ((S_grid - p : Nat) : Int)",
        "    + (w0 : Int) * ((lc : Int) * (2 * (l : Int) - (lc : Int)) - (S_grid : Int) * (l : Int))",
        "    + (w1 : Int) * ((rc : Int) * (2 * (r : Int) - (rc : Int)) - (S_grid : Int) * (r : Int))",
        "",
        "def axHiVert (p z pc w0 w1 : Nat) : Int :=",
        "  let d := (p * z) / S_grid",
        "  let l := p - d",
        "  let r := p + d",
        "  2 * (M_wt : Int) * ((S_grid : Int) * (p : Int) - (pc : Int) * (2 * (p : Int) - (pc : Int)))",
        "    - (w0 : Int) * (l : Int) * ((S_grid - l : Nat) : Int)",
        "    - (w1 : Int) * (r : Int) * ((S_grid - r : Nat) : Int)",
        "",
        "def checkVertDirect (p z pc dc lc rc w0 w1 v0 v1 : Nat)",
        "    (eP n_lc n_slc n_rc n_src n_dc : Int) : Bool :=",
        "  (p * z) % S_grid == 0 &&",
        "  decide (0 <= axLoVert p z lc rc w0 w1) &&",
        "  decide (0 <= ayVert p z pc dc lc rc w0 w1 v0 v1 eP n_lc n_slc n_rc n_src n_dc)",
        "",
        "def checkVertComb (p z pc dc lc rc w0 w1 v0 v1 klo khi : Nat)",
        "    (eP n_lc n_slc n_rc n_src n_dc : Int) : Bool :=",
        "  let u := derivedU v0 v1",
        "  let axLo := axLoVert p z lc rc w0 w1",
        "  let axHi := axHiVert p z pc w0 w1",
        "  let ay := ayVert p z pc dc lc rc w0 w1 v0 v1 eP n_lc n_slc n_rc n_src n_dc",
        "  let xp : Int := (p : Int) * ((S_grid - p : Nat) : Int)",
        "  (p * z) % S_grid == 0 &&",
        "  decide (0 < 8 * (M_wt : Int) * xp + 3 * axLo) &&",
        "  decide (0 <= 8 * (u : Int) * xp - 3 * axHi) &&",
        "  decide (0 <= (K_scale : Int) * ay + 25 * (U_scale : Int) * (klo : Int) * axLo) &&",
        "  decide (0 <= (K_scale : Int) * ay + 25 * (U_scale : Int) * (khi : Int) * axLo)",
        "",
        "def checkLeaf (p0 p1 z0 z1 w0 w1 v0 v1 : Nat) : Bool :=",
        "  if !weightsOk w0 w1 v0 v1 then false",
        "  else",
        "    let pc := (p0 + p1) / 2",
        "    let zc := (z0 + z1) / 2",
        "    if (pc * zc) % S_grid != 0 then false",
        "    else",
        "      let dc := (pc * zc) / S_grid",
        "      let lc := pc - dc",
        "      let rc := pc + dc",
        "      if dc == 0 || lc == 0 || S_grid <= rc then false",
        "      else",
        "        let e0 := entropyLo p0",
        "        let e1 := entropyLo p1",
        "        let eh0 := entropyHi p0",
        "        let n_lc := (negLog lc).2",
        "        let n_slc := (negLog (S_grid - lc)).2",
        "        let n_rc := (negLog rc).2",
        "        let n_src := (negLog (S_grid - rc)).2",
        "        let n_dc := (negLog dc).2",
        "        let direct :=",
        "          checkVertDirect p0 z0 pc dc lc rc w0 w1 v0 v1 e0 n_lc n_slc n_rc n_src n_dc &&",
        "          checkVertDirect p0 z1 pc dc lc rc w0 w1 v0 v1 e0 n_lc n_slc n_rc n_src n_dc &&",
        "          checkVertDirect p1 z0 pc dc lc rc w0 w1 v0 v1 e1 n_lc n_slc n_rc n_src n_dc &&",
        "          checkVertDirect p1 z1 pc dc lc rc w0 w1 v0 v1 e1 n_lc n_slc n_rc n_src n_dc",
        "        if direct then true",
        "        else",
        "          let u := derivedU v0 v1",
        "          let numLo : Int :=",
        "            3 * (38 * (S_grid : Int) * e1 - 25 * (p1 : Int) * (z1 : Int) * (ln2Bounds.2 : Int))",
        "            - 60 * (p1 : Int) * ((S_grid - p0 : Nat) : Int) * (U_scale : Int)",
        "          let denLo : Nat := 100 * p1 * (S_grid - p0) * U_scale",
        "          let numHi : Int :=",
        "            3 * (38 * (S_grid : Int) * eh0 - 25 * (p0 : Int) * (z0 : Int) * (ln2Bounds.1 : Int))",
        "            - 60 * (p0 : Int) * ((S_grid - p1 : Nat) : Int) * (U_scale : Int)",
        "          let denHi : Nat := 100 * p0 * (S_grid - p1) * U_scale",
        "          if !(decide (4 * u < 3 * M_wt) && decide (0 <= numLo) && decide (0 <= numHi)) then false",
        "          else",
        "            let klo : Nat := (numLo.toNat * K_scale) / denLo",
        "            let khi : Nat := (numHi.toNat * K_scale + denHi - 1) / denHi",
        "            checkVertComb p0 z0 pc dc lc rc w0 w1 v0 v1 klo khi e0 n_lc n_slc n_rc n_src n_dc &&",
        "            checkVertComb p0 z1 pc dc lc rc w0 w1 v0 v1 klo khi e0 n_lc n_slc n_rc n_src n_dc &&",
        "            checkVertComb p1 z0 pc dc lc rc w0 w1 v0 v1 klo khi e1 n_lc n_slc n_rc n_src n_dc &&",
        "            checkVertComb p1 z1 pc dc lc rc w0 w1 v0 v1 klo khi e1 n_lc n_slc n_rc n_src n_dc",
        "",
        "inductive CellTree where",
        "  | leaf (w0 w1 v0 v1 : Nat)",
        "  | splitP (c0 c1 : CellTree)",
        "  | splitZ (c0 c1 : CellTree)",
        "  deriving Repr",
        "",
        "def checkTree (p0 p1 z0 z1 : Nat) : CellTree -> Bool",
        "  | .leaf w0 w1 v0 v1 => checkLeaf p0 p1 z0 z1 w0 w1 v0 v1",
        "  | .splitP c0 c1 =>",
        "      (p0 + p1) % 2 == 0 &&",
        "      let pm := (p0 + p1) / 2",
        "      checkTree p0 pm z0 z1 c0 && checkTree pm p1 z0 z1 c1",
        "  | .splitZ c0 c1 =>",
        "      (z0 + z1) % 2 == 0 &&",
        "      let zm := (z0 + z1) / 2",
        "      checkTree p0 p1 z0 zm c0 && checkTree p0 p1 zm z1 c1",
        "",
    ]

    for s in range(2, 16):
        p_lo = S_GRID >> s
        p_hi = S_GRID >> (s - 1)
        tree_str = _render_tree_lean(strips[str(s)])
        lines.append(f"def stripTree{s} : CellTree :=")
        lines.append(f"  {tree_str}")
        lines.append("")
        lines.append(f"theorem strip{s}_ok : checkTree {p_lo} {p_hi} 0 S_grid stripTree{s} = true := by")
        lines.append("  decide +kernel")
        lines.append("")

    lines.append("end ImageCollisionCert")
    lines.append("")
    lines.append("end")
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv: list[str]) -> int:
    args = argv[1:]
    emit_path: Path | None = None
    json_path = Path(__file__).resolve().with_suffix(".json")
    i = 0
    while i < len(args):
        if args[i] == "--emit-lean":
            emit_path = Path(args[i + 1])
            i += 2
        else:
            json_path = Path(args[i])
            i += 1

    data = json.loads(json_path.read_text(encoding="utf-8"))
    size_res = verify_size_and_transfer()
    n_sparse = verify_sparse(data["sparse"])
    n_leaves = verify_continuum(data["strips"])

    if emit_path is not None:
        emit_lean_cert(data["strips"], emit_path)

    print(
        f"OK: rho={RHO_NUM}/{RHO_DEN}, depth={size_res['depth_num']}/{size_res['depth_den']}, "
        f"c_upper={size_res['c_upper_millionths']}/10^6, "
        f"sparse={n_sparse} intervals, continuum={n_leaves} leaves across 14 strips"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
