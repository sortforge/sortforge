module

public import SplitPriceSpline2D

/-!
# `SplitPriceSplineAA`: `AA` Two-Variable Rule and High-`A` Corollaries

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Completes the spline inequality layer by proving `ineq_AA` for all rational
`p, z ∈ [0, 1]` and `r ∈ [p * z, min p z]`, plus the six high-`A` rule
inequalities (`ineq_AF`, `ineq_AP_low`, `ineq_AP_high`, `ineq_AL1`, `ineq_AL2`,
`ineq_A_opp`).
-/

@[expose] public section

namespace SplitPriceSpline2D

open SplitPriceCert SplitPriceSplineCore SplitPriceSpline1D
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private theorem aaCorner_to_rat {p z di dj : Nat} (hp : p ≤ ckDen) (hz : z ≤ ckDen)
    (hck : checkAACorner p z di dj = true) :
    let pq := (p : Rat) / (ckDen : Rat); let zq := (z : Rat) / (ckDen : Rat)
    let f := fun r =>
      let w := r + (286 / 1000 : Rat) * (1 - pq - zq + r) + (403 / 1000 : Rat) * (pq - r) + (403 / 1000 : Rat) * (zq - r)
      let v := 1 - (513 / 1000 : Rat) * (1 - pq - zq + r)
      2 * v + h w + h v - (G pq + G zq + (di : Rat) / (2 * (Sh : Rat)) + (dj : Rat) / (2 * (Sh : Rat)))
    0 ≤ f (pq * zq) ∧ 0 ≤ f (min pq zq) := by
  have hck_pos : 0 < ckDen := by unfold ckDen; decide
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  let den2 := ckDen * ckDen; let d1000 := 1000 * den2
  have hcheck : ∀ R : Nat, p * z ≤ R → R ≤ p * ckDen → R ≤ z * ckDen →
      let z0 := den2 + R - p * ckDen - z * ckDen
      let nw := 1000 * R + 286 * z0 + 403 * (p * ckDen - R) + 403 * (z * ckDen - R)
      let nv := 1000 * (den2 - z0) + 487 * z0
      1000 * ckDen * gEvalFrac p ckDen + 1000 * ckDen * gEvalFrac z ckDen + (di + dj) * D * d1000 ≤
      4 * nv * Sh * D + 2 * hTree.evalFrac nw d1000 + 2 * hTree.evalFrac nv d1000 →
      let pq := (p : Rat) / (ckDen : Rat); let zq := (z : Rat) / (ckDen : Rat); let rq := (R : Rat) / (den2 : Rat)
      0 ≤ 2 * (1 - (513 / 1000 : Rat) * (1 - pq - zq + rq)) +
          h (rq + (286 / 1000 : Rat) * (1 - pq - zq + rq) + (403 / 1000 : Rat) * (pq - rq) + (403 / 1000 : Rat) * (zq - rq)) +
          h (1 - (513 / 1000 : Rat) * (1 - pq - zq + rq)) -
          (G pq + G zq + (di : Rat) / (2 * (Sh : Rat)) + (dj : Rat) / (2 * (Sh : Rat))) := by
    intro R hR0 hRp hRz z0 nw nv hle
    have hor_le : p * ckDen + z * ckDen - R ≤ den2 := by have := nat_or_le_sq hp hz; simp only [den2]; omega
    have hz0_le : z0 ≤ den2 := by simp only [z0]; omega
    have hsum_den2 : R + z0 + (p * ckDen - R) + (z * ckDen - R) = den2 := by
      have : p * ckDen ≤ den2 := Nat.mul_le_mul_right _ hp; simp only [z0]; omega
    have hnw_le : nw ≤ d1000 := by
      have : 286 * z0 ≤ 1000 * z0 := Nat.mul_le_mul_right _ (by decide)
      have : 403 * (p * ckDen - R) ≤ 1000 * (p * ckDen - R) := Nat.mul_le_mul_right _ (by decide)
      have : 403 * (z * ckDen - R) ≤ 1000 * (z * ckDen - R) := Nat.mul_le_mul_right _ (by decide)
      simp only [nw, d1000]; omega
    have hnv_le : nv ≤ d1000 := by
      have : 487 * z0 ≤ 1000 * z0 := Nat.mul_le_mul_right _ (by decide)
      simp only [nv, d1000]; omega
    have hgp := g_evalFrac_mul hck_pos hp; have hgz := g_evalFrac_mul hck_pos hz
    have hhw := h_evalFrac_mul (show 0 < d1000 by unfold d1000 den2 ckDen; decide) hnw_le
    have hhv := h_evalFrac_mul (show 0 < d1000 by unfold d1000 den2 ckDen; decide) hnv_le
    have hr := Rat.natCast_le_natCast.mpr hle; clear hle
    have hden2_rat : (den2 : Rat) = 160 * 160 := by simp only [den2, Rat.natCast_mul, hck_rat]
    have hd1000_rat : (d1000 : Rat) = 1000 * (160 * 160) := by simp only [d1000, Rat.natCast_mul, hden2_rat]; grind
    have hz0_eq : (z0 : Rat) = 160 * 160 + (R : Rat) - (p : Rat) * 160 - (z : Rat) * 160 := by
      have hs1 : p * ckDen ≤ den2 + R := by have : p * ckDen ≤ den2 := Nat.mul_le_mul_right _ hp; omega
      have hs2 : z * ckDen ≤ den2 + R - p * ckDen := by omega
      simp only [z0, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hs2, rat_natCast_sub hs1, den2, hck_rat]
    have hnw_eq : (nw : Rat) = 1000 * (R : Rat) + 286 * (z0 : Rat) + 403 * ((p : Rat) * 160 - (R : Rat)) + 403 * ((z : Rat) * 160 - (R : Rat)) := by
      simp only [nw, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hRp, rat_natCast_sub hRz, hck_rat]; grind
    have hnv_eq : (nv : Rat) = 1000 * (160 * 160 - (z0 : Rat)) + 487 * (z0 : Rat) := by
      simp only [nv, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hz0_le, hden2_rat]; grind
    have haw : (nw : Rat) / (d1000 : Rat) = (R : Rat) / (den2 : Rat) + (286 / 1000 : Rat) * (1 - (p : Rat) / (ckDen : Rat) - (z : Rat) / (ckDen : Rat) + (R : Rat) / (den2 : Rat)) +
        (403 / 1000 : Rat) * ((p : Rat) / (ckDen : Rat) - (R : Rat) / (den2 : Rat)) + (403 / 1000 : Rat) * ((z : Rat) / (ckDen : Rat) - (R : Rat) / (den2 : Rat)) := by
      rw [hnw_eq, hz0_eq, hd1000_rat, hden2_rat, hck_rat]; grind
    have hav : (nv : Rat) / (d1000 : Rat) = 1 - (513 / 1000 : Rat) * (1 - (p : Rat) / (ckDen : Rat) - (z : Rat) / (ckDen : Rat) + (R : Rat) / (den2 : Rat)) := by
      rw [hnv_eq, hz0_eq, hd1000_rat, hden2_rat, hck_rat]; grind
    rw [haw] at hhw; rw [hav] at hhv
    simp only [Rat.natCast_add, Rat.natCast_mul] at hr hgp hgz hhw hhv
    rw [hgp, hgz, hhw, hhv, hnv_eq, hz0_eq, hSh_rat, hD_rat, hck_rat, hden2_rat, hd1000_rat] at hr
    rw [hSh_rat, hck_rat, hden2_rat]
    exact unscale_pos (S := 2 * 1000 * 1000000000 * 131072 * (160 * 160)) (by grind) (by grind)
  simp only [checkAACorner, Bool.and_eq_true, decide_eq_true_eq] at hck
  have hpz_le : p * z ≤ z * ckDen := by have := Nat.mul_le_mul_right z hp; rw [Nat.mul_comm ckDen z] at this; exact this
  have h1 := hcheck (p * z) (Nat.le_refl _) (Nat.mul_le_mul_left p hz) hpz_le hck.1
  have hmin_ge : p * z ≤ min p z * ckDen := by
    by_cases h : p ≤ z
    · rw [Nat.min_eq_left h]; exact Nat.mul_le_mul_left p hz
    · rw [Nat.min_eq_right (by omega)]; exact hpz_le
  have h2 := hcheck (min p z * ckDen) hmin_ge
    (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) hck.2
  have e1 : ((p * z : Nat) : Rat) / (den2 : Rat) = ((p : Rat) / (ckDen : Rat)) * ((z : Rat) / (ckDen : Rat)) := by simp only [den2, Rat.natCast_mul, hck_rat]; grind
  have e2 : ((min p z * ckDen : Nat) : Rat) / (den2 : Rat) = min ((p : Rat) / (ckDen : Rat)) ((z : Rat) / (ckDen : Rat)) := by
    by_cases h : p ≤ z
    · rw [Nat.min_eq_left h, Rat.min_def]; have : (p : Rat) ≤ (z : Rat) := Rat.natCast_le_natCast.mpr h
      simp only [den2, Rat.natCast_mul, hck_rat] at *; split <;> grind
    · rw [Nat.min_eq_right (by omega), Rat.min_def]; have : (z : Rat) < (p : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
      simp only [den2, Rat.natCast_mul, hck_rat] at *; split <;> grind
  rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩

private theorem ineq_AA_ordered {p z r : Rat}
    (hr1 : p * z ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ z)
    {c1 c2 : Nat × Nat × Nat} (hc1 : c1 ∈ coarseCells) (hc2 : c2 ∈ coarseCells) (hle_c : c1.1 ≤ c2.1)
    (hp_lo : (c1.1 : Rat) / (ckDen : Rat) ≤ p) (hp_hi : p ≤ (c1.2.1 : Rat) / (ckDen : Rat))
    (hz_lo : (c2.1 : Rat) / (ckDen : Rat) ≤ z) (hz_hi : z ≤ (c2.2.1 : Rat) / (ckDen : Rat)) :
    let w := r + (286 / 1000 : Rat) * (1 - p - z + r) + (403 / 1000 : Rat) * (p - r) + (403 / 1000 : Rat) * (z - r)
    let v := 1 - (513 / 1000 : Rat) * (1 - p - z + r)
    G p + G z ≤ 2 * v + h w + h v := by
  have hrel_n := coarse_cells_disjoint_or_eq hc1 hc2
  have ⟨hb1_lt, hb1_le, _⟩ := coarse_cell_props hc1
  have ⟨hb2_lt, hb2_le, _⟩ := coarse_cell_props hc2
  have ⟨hck00, hck01, hck10, hck11⟩ := coarse_aa_checked c1 hc1 c2 hc2 hle_c
  have ⟨_, hGp⟩ := coarse_h_and_G_bound hc1 hp_lo hp_hi
  have ⟨_, hGz⟩ := coarse_h_and_G_bound hc2 hz_lo hz_hi
  rcases c1 with ⟨a1, b1, d1⟩; rcases c2 with ⟨a2, b2, d2⟩
  simp only at hp_lo hp_hi hz_lo hz_hi hrel_n hb1_lt hb1_le hb2_lt hb2_le hck00 hck01 hck10 hck11 hGp hGz hle_c
  let aq1 := (a1 : Rat) / (ckDen : Rat); let bq1 := (b1 : Rat) / (ckDen : Rat)
  let aq2 := (a2 : Rat) / (ckDen : Rat); let bq2 := (b2 : Rat) / (ckDen : Rat)
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hne1 : aq1 ≠ bq1 := by have : (a1 : Rat) < (b1 : Rat) := Rat.natCast_lt_natCast.mpr hb1_lt; simp only [aq1, bq1, hck_rat]; grind
  have hne2 : aq2 ≠ bq2 := by have : (a2 : Rat) < (b2 : Rat) := Rat.natCast_lt_natCast.mpr hb2_lt; simp only [aq2, bq2, hck_rat]; grind
  let M : Rat → Rat → Rat → Rat := fun x y t =>
    let w := t + (286 / 1000 : Rat) * (1 - x - y + t) + (403 / 1000 : Rat) * (x - t) + (403 / 1000 : Rat) * (y - t)
    let v := 1 - (513 / 1000 : Rat) * (1 - x - y + t)
    2 * v + h w + h v - (chord G aq1 bq1 x + chord G aq2 bq2 y + (d1 : Rat) / (2 * (Sh : Rat)) + (d2 : Rat) / (2 * (Sh : Rat)))
  have hc00 : 0 ≤ M aq1 aq2 (aq1 * aq2) ∧ 0 ≤ M aq1 aq2 (min aq1 aq2) := by
    have := aaCorner_to_rat (by omega) (by omega) hck00; simp only [M, chord_at_left G hne1, chord_at_left G hne2]; exact this
  have hc01 : 0 ≤ M aq1 bq2 (aq1 * bq2) ∧ 0 ≤ M aq1 bq2 (min aq1 bq2) := by
    have := aaCorner_to_rat (by omega) hb2_le hck01; simp only [M, chord_at_left G hne1, chord_at_right G hne2]; exact this
  have hc10 : 0 ≤ M bq1 aq2 (bq1 * aq2) ∧ 0 ≤ M bq1 aq2 (min bq1 aq2) := by
    have := aaCorner_to_rat hb1_le (by omega) hck10; simp only [M, chord_at_right G hne1, chord_at_left G hne2]; exact this
  have hc11 : 0 ≤ M bq1 bq2 (bq1 * bq2) ∧ 0 ≤ M bq1 bq2 (min bq1 bq2) := by
    have := aaCorner_to_rat hb1_le hb2_le hck11; simp only [M, chord_at_right G hne1, chord_at_right G hne2]; exact this
  clear hc1 hc2 hck00 hck01 hck10 hck11
  have hrel : bq1 ≤ aq2 ∨ bq2 ≤ aq1 ∨ (aq1 = aq2 ∧ bq1 = bq2) := by
    rcases hrel_n with h | h | h
    · left; have : (b1 : Rat) ≤ (a2 : Rat) := Rat.natCast_le_natCast.mpr h; simp only [bq1, aq2, hck_rat]; grind
    · right; left; have : (b2 : Rat) ≤ (a1 : Rat) := Rat.natCast_le_natCast.mpr h; simp only [bq2, aq1, hck_rat]; grind
    · right; right; cases h; exact ⟨rfl, rfl⟩
  have hdom1 : ∀ x, aq1 ≤ x → x ≤ bq1 → 0 ≤ x ∧ x ≤ 1 := fun x h1 h2 => by
    have : (0 : Rat) ≤ (a1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have : (b1 : Rat) ≤ (ckDen : Rat) := Rat.natCast_le_natCast.mpr hb1_le
    simp only [aq1, bq1, hck_rat] at *; exact ⟨by grind, by grind⟩
  have hdom2 : ∀ y, aq2 ≤ y → y ≤ bq2 → 0 ≤ y ∧ y ≤ 1 := fun y h1 h2 => by
    have : (0 : Rat) ≤ (a2 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have : (b2 : Rat) ≤ (ckDen : Rat) := Rat.natCast_le_natCast.mpr hb2_le
    simp only [aq2, bq2, hck_rat] at *; exact ⟨by grind, by grind⟩
  have hM_seg : ∀ x1 y1 t1 x2 y2 t2 lam, 0 ≤ x1 → x1 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 → x1 * y1 ≤ t1 → t1 ≤ x1 → t1 ≤ y1 →
      0 ≤ x2 → x2 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → x2 * y2 ≤ t2 → t2 ≤ x2 → t2 ≤ y2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M x1 y1 t1 + lam * M x2 y2 t2 ≤
        M ((1 - lam) * x1 + lam * x2) ((1 - lam) * y1 + lam * y2) ((1 - lam) * t1 + lam * t2) := by
    intro x1 y1 t1 x2 y2 t2 lam hx10 hx11 hy10 hy11 ht10 ht11 ht12 hx20 hx21 hy20 hy21 ht20 ht21 ht22 hl0 hl1
    have hxy1 := rat_mul_nonneg hx10 hy10; have hxy2 := rat_mul_nonneg hx20 hy20
    have hor1 := rat_mul_nonneg (show 0 ≤ 1 - x1 by grind) (show 0 ≤ 1 - y1 by grind)
    have hor2 := rat_mul_nonneg (show 0 ≤ 1 - x2 by grind) (show 0 ≤ 1 - y2 by grind)
    have hw := h_concave
      (by grind : 0 ≤ t1 + (286 / 1000 : Rat) * (1 - x1 - y1 + t1) + (403 / 1000 : Rat) * (x1 - t1) + (403 / 1000 : Rat) * (y1 - t1)) (by grind)
      (by grind : 0 ≤ t2 + (286 / 1000 : Rat) * (1 - x2 - y2 + t2) + (403 / 1000 : Rat) * (x2 - t2) + (403 / 1000 : Rat) * (y2 - t2)) (by grind) hl0 hl1
    have hv := h_concave (by grind : 0 ≤ 1 - (513 / 1000 : Rat) * (1 - x1 - y1 + t1)) (by grind)
      (by grind : 0 ≤ 1 - (513 / 1000 : Rat) * (1 - x2 - y2 + t2)) (by grind) hl0 hl1
    have ew : (1 - lam) * (t1 + (286 / 1000 : Rat) * (1 - x1 - y1 + t1) + (403 / 1000 : Rat) * (x1 - t1) + (403 / 1000 : Rat) * (y1 - t1)) +
        lam * (t2 + (286 / 1000 : Rat) * (1 - x2 - y2 + t2) + (403 / 1000 : Rat) * (x2 - t2) + (403 / 1000 : Rat) * (y2 - t2)) =
        ((1 - lam) * t1 + lam * t2) + (286 / 1000 : Rat) * (1 - ((1 - lam) * x1 + lam * x2) - ((1 - lam) * y1 + lam * y2) + ((1 - lam) * t1 + lam * t2)) +
        (403 / 1000 : Rat) * (((1 - lam) * x1 + lam * x2) - ((1 - lam) * t1 + lam * t2)) + (403 / 1000 : Rat) * (((1 - lam) * y1 + lam * y2) - ((1 - lam) * t1 + lam * t2)) := by grind
    have ev : (1 - lam) * (1 - (513 / 1000 : Rat) * (1 - x1 - y1 + t1)) + lam * (1 - (513 / 1000 : Rat) * (1 - x2 - y2 + t2)) =
        1 - (513 / 1000 : Rat) * (1 - ((1 - lam) * x1 + lam * x2) - ((1 - lam) * y1 + lam * y2) + ((1 - lam) * t1 + lam * t2)) := by grind
    rw [ew] at hw; rw [ev] at hv; simp only [M, chord_affine G hne1, chord_affine G hne2]; grind
  have hM := coarse_cell_2d_min M hrel
    (fun x y hx1 hx2 hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have bx := hdom1 x hx1 hx2; have by' := hdom2 y hy1 hy2
      have h := hM_seg x y u x y v lam bx.1 bx.2 by'.1 by'.2 hu1 (by rw [Rat.min_def] at hu2; split at hu2 <;> grind) (by rw [Rat.min_def] at hu2; split at hu2 <;> grind)
        bx.1 bx.2 by'.1 by'.2 hv1 (by rw [Rat.min_def] at hv2; split at hv2 <;> grind) (by rw [Rat.min_def] at hv2; split at hv2 <;> grind) hl0 hl1
      rwa [show (1 - lam) * x + lam * x = x by grind, show (1 - lam) * y + lam * y = y by grind] at h)
    (fun y hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have by' := hdom2 y hy1 hy2; have bu := hdom1 u hu1 hu2; have bv := hdom1 v hv1 hv2
      have h := hM_seg u y (u * y) v y (v * y) lam bu.1 bu.2 by'.1 by'.2 Rat.le_refl (by have := rat_mul_nonneg bu.1 (show 0 ≤ 1 - y by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - u by grind) by'.1; grind)
        bv.1 bv.2 by'.1 by'.2 Rat.le_refl (by have := rat_mul_nonneg bv.1 (show 0 ≤ 1 - y by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - v by grind) by'.1; grind) hl0 hl1
      rwa [show (1 - lam) * y + lam * y = y by grind, show (1 - lam) * (u * y) + lam * (v * y) = ((1 - lam) * u + lam * v) * y by grind] at h)
    (fun x hx1 hx2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have bx := hdom1 x hx1 hx2; have bu := hdom2 u hu1 hu2; have bv := hdom2 v hv1 hv2
      have h := hM_seg x u (x * u) x v (x * v) lam bx.1 bx.2 bu.1 bu.2 Rat.le_refl (by have := rat_mul_nonneg bx.1 (show 0 ≤ 1 - u by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - x by grind) bu.1; grind)
        bx.1 bx.2 bv.1 bv.2 Rat.le_refl (by have := rat_mul_nonneg bx.1 (show 0 ≤ 1 - v by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - x by grind) bv.1; grind) hl0 hl1
      rwa [show (1 - lam) * x + lam * x = x by grind, show (1 - lam) * (x * u) + lam * (x * v) = x * ((1 - lam) * u + lam * v) by grind] at h)
    (fun x1 y1 x2 y2 lam hx11 hx12 hy11 hy12 hle1 hx21 hx22 hy21 hy22 hle2 hl0 hl1 => by
      have b1x := hdom1 x1 hx11 hx12; have b1y := hdom2 y1 hy11 hy12; have b2x := hdom1 x2 hx21 hx22; have b2y := hdom2 y2 hy21 hy22
      exact hM_seg x1 y1 x1 x2 y2 x2 lam b1x.1 b1x.2 b1y.1 b1y.2 (by have := rat_mul_nonneg b1x.1 (show 0 ≤ 1 - y1 by grind); grind) Rat.le_refl hle1
        b2x.1 b2x.2 b2y.1 b2y.2 (by have := rat_mul_nonneg b2x.1 (show 0 ≤ 1 - y2 by grind); grind) Rat.le_refl hle2 hl0 hl1)
    (fun x1 y1 x2 y2 lam hx11 hx12 hy11 hy12 hle1 hx21 hx22 hy21 hy22 hle2 hl0 hl1 => by
      have b1x := hdom1 x1 hx11 hx12; have b1y := hdom2 y1 hy11 hy12; have b2x := hdom1 x2 hx21 hx22; have b2y := hdom2 y2 hy21 hy22
      exact hM_seg x1 y1 y1 x2 y2 y2 lam b1x.1 b1x.2 b1y.1 b1y.2 (by have := rat_mul_nonneg (show 0 ≤ 1 - x1 by grind) b1y.1; grind) hle1 Rat.le_refl
        b2x.1 b2x.2 b2y.1 b2y.2 (by have := rat_mul_nonneg (show 0 ≤ 1 - x2 by grind) b2y.1; grind) hle2 Rat.le_refl hl0 hl1)
    hc00 hc01 hc10 hc11 hp_lo hp_hi hz_lo hz_hi hr1 hr2 hr3
  simp only [M] at hM; grind

theorem ineq_AA {p z r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hr1 : p * z ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ z) :
    let w := r + (286 / 1000 : Rat) * (1 - p - z + r) + (403 / 1000 : Rat) * (p - r) + (403 / 1000 : Rat) * (z - r)
    let v := 1 - (513 / 1000 : Rat) * (1 - p - z + r)
    G p + G z ≤ 2 * v + h w + h v := by
  obtain ⟨c1, hc1, hp_lo, hp_hi⟩ := exists_coarse_cell hp0 hp1
  obtain ⟨c2, hc2, hz_lo, hz_hi⟩ := exists_coarse_cell hz0 hz1
  by_cases hle : c1.1 ≤ c2.1
  · exact ineq_AA_ordered hr1 hr2 hr3 hc1 hc2 hle hp_lo hp_hi hz_lo hz_hi
  · have h := ineq_AA_ordered (by grind) hr3 hr2 hc2 hc1 (by omega) hz_lo hz_hi hp_lo hp_hi
    have ew : r + (286 / 1000 : Rat) * (1 - z - p + r) + (403 / 1000 : Rat) * (z - r) + (403 / 1000 : Rat) * (p - r) =
        r + (286 / 1000 : Rat) * (1 - p - z + r) + (403 / 1000 : Rat) * (p - r) + (403 / 1000 : Rat) * (z - r) := by grind
    have ev : 1 - (513 / 1000 : Rat) * (1 - z - p + r) = 1 - (513 / 1000 : Rat) * (1 - p - z + r) := by grind
    simp only at h ⊢; rw [ew, ev] at h; grind

/-! ### High-`A` single-variable / separated corollaries -/

theorem ineq_AF {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := p + (595 / 1000 : Rat) * (1 - p)
    G p + V ≤ 2 * q - 3 / 8 + h q + h (3 / 8) := by
  have h1 := ineq_high_ge hp0 hp1; have h2 := high_a_const_all.1; grind

theorem ineq_AP_low {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := p + (595 / 1000 : Rat) * (1 - p)
    G p + 2 * V ≤ 2 * q + 1 / 8 + h q + h (1 / 4) + h (3 / 8) := by
  have h1 := ineq_high_ge hp0 hp1; have h2 := high_a_const_all.2.1; grind

theorem ineq_AP_high {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := p + (595 / 1000 : Rat) * (1 - p)
    G p + 2 * V ≤ 2 * q - 1 + h q + h (1 / 2) + B := by
  have h1 := ineq_high_ge hp0 hp1; have h2 := high_a_const_all.2.2.1; grind

theorem ineq_AL1 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := p + (595 / 1000 : Rat) * (1 - p)
    G p + B ≤ 2 * q + 1 / 2 + h q + h (1 / 4) := by
  have h1 := ineq_high_ge hp0 hp1; have h2 := high_a_const_all.2.2.2.1; grind

theorem ineq_AL2 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let q := p + (595 / 1000 : Rat) * (1 - p)
    G p + C ≤ 2 * q + (2000 - 3 * 168) / 1000 + h q + h (832 / 1000) := by
  have h1 := ineq_high_ge hp0 hp1; have h2 := high_a_const_all.2.2.2.2.1; grind

theorem ineq_A_opp {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let u := p + (595 / 1000 : Rat) * (1 - p)
    let v := (405 / 1000 : Rat) * q
    G p + G (1 - q) ≤ 2 * u + 2 * (1 - v) - 1 + h u + h v := by
  have h1 := ineq_high_ge hp0 hp1
  have h2 := ineq_high_ge (show 0 ≤ 1 - q by grind) (show 1 - q ≤ 1 by grind)
  have h3 := high_a_const_all.2.2.2.2.2
  have hsym := h_symm (show 0 ≤ (405 / 1000 : Rat) * q by grind) (show (405 / 1000 : Rat) * q ≤ 1 by grind)
  have e : 1 - (405 / 1000 : Rat) * q = 1 - q + (595 / 1000 : Rat) * (1 - (1 - q)) := by grind
  rw [e] at hsym; grind

end SplitPriceSpline2D
