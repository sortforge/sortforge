module

public import SplitPriceSpline1D

/-!
# `SplitPriceSplineHPool`: `H pool` (`d = 1, 2`) Inequalities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves `ineq_H_pool_1` and `ineq_H_pool_2` over ALL rational `p ∈ [0, 1]` and
`r ∈ [p/2, min(1/2, p)]`.
-/

@[expose] public section

namespace SplitPriceSpline1D

open SplitPriceCert SplitPriceSplineCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private def hPoolGap (d : Nat) (Gc a b p r : Rat) : Rat :=
  let nw := r + b * (p - r)
  let nv := 1 / 2 + p - r + a * (1 / 2 - p + r)
  ((d + 1 : Nat) : Rat) * nv + ((d - 1 : Nat) : Rat) * nw + h nw + h nv - ((d : Rat) * p + h p + Gc)

private theorem checkHPoolAt_to_rat {p d Gcn a b : Nat} (hp : p ≤ D)
    (ha : a ≤ 1000) (hb : b ≤ 1000) (hck : checkHPoolAt p d Gcn a b = true) :
    let pq := (p : Rat) / (D : Rat)
    let Gc := (Gcn : Rat) / (Vd : Rat)
    0 ≤ hPoolGap d Gc ((a : Rat) / 1000) ((b : Rat) / 1000) pq (pq / 2) ∧
    0 ≤ hPoolGap d Gc ((a : Rat) / 1000) ((b : Rat) / 1000) pq (min (1 / 2) pq) := by
  have hD_pos : 0 < D := by unfold D; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hVd_rat : (Vd : Rat) = 1000000 := by unfold Vd; decide
  have hcheck : ∀ R2 : Nat, R2 ≤ 2 * p → R2 ≤ D → p ≤ R2 →
      let nw := 1000 * R2 + b * (2 * p - R2)
      let nv := 1000 * (D + 2 * p - R2) + a * (D + R2 - 2 * p)
      d * 1000 * (2 * p) * Sh * D + 2000 * hTree.evalFrac p D + Gcn * 2000000 * D * D ≤
      ((d + 1) * nv + (d - 1) * nw) * Sh * D + hTree.evalFrac nw (2000 * D) + hTree.evalFrac nv (2000 * D) →
      0 ≤ hPoolGap d ((Gcn : Rat) / (Vd : Rat)) ((a : Rat) / 1000) ((b : Rat) / 1000)
            ((p : Rat) / (D : Rat)) ((R2 : Rat) / (2 * (D : Rat))) := by
    intro R2 hR1 hR2 hR3 nw nv hle
    have hnw_le : nw ≤ 2000 * D := by have : b * (2 * p - R2) ≤ 1000 * (2 * p - R2) := Nat.mul_le_mul_right _ hb; omega
    have hnv_le : nv ≤ 2000 * D := by have : a * (D + R2 - 2 * p) ≤ 1000 * (D + R2 - 2 * p) := Nat.mul_le_mul_right _ ha; omega
    have hhp := h_evalFrac_mul hD_pos hp
    have hhw := h_evalFrac_mul (show 0 < 2000 * D by omega) hnw_le
    have hhv := h_evalFrac_mul (show 0 < 2000 * D by omega) hnv_le
    have hr := Rat.natCast_le_natCast.mpr hle
    clear hle
    have hnw_eq : (nw : Rat) = 1000 * (R2 : Rat) + (b : Rat) * (2 * (p : Rat) - (R2 : Rat)) := by
      simp only [nw, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hR1]; grind
    have hnv_eq : (nv : Rat) = 1000 * ((D : Rat) + 2 * (p : Rat) - (R2 : Rat)) + (a : Rat) * ((D : Rat) + (R2 : Rat) - 2 * (p : Rat)) := by
      have hsub1 : R2 ≤ D + 2 * p := by omega
      have hsub2 : 2 * p ≤ D + R2 := by omega
      simp only [nv, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hsub1, rat_natCast_sub hsub2]; grind
    have hnw_arg : (nw : Rat) / ((2000 * D : Nat) : Rat) =
        (R2 : Rat) / (2 * (D : Rat)) + ((b : Rat) / 1000) * ((p : Rat) / (D : Rat) - (R2 : Rat) / (2 * (D : Rat))) := by
      rw [hnw_eq, Rat.natCast_mul, hD_rat]; grind
    have hnv_arg : (nv : Rat) / ((2000 * D : Nat) : Rat) =
        1 / 2 + (p : Rat) / (D : Rat) - (R2 : Rat) / (2 * (D : Rat)) +
        ((a : Rat) / 1000) * (1 / 2 - (p : Rat) / (D : Rat) + (R2 : Rat) / (2 * (D : Rat))) := by
      rw [hnv_eq, Rat.natCast_mul, hD_rat]; grind
    rw [hnw_arg] at hhw; rw [hnv_arg] at hhv
    simp only [Rat.natCast_add, Rat.natCast_mul] at hr hhp hhw hhv
    rw [hhp, hhw, hhv, hnw_eq, hnv_eq, hSh_rat, hD_rat] at hr
    unfold hPoolGap; rw [hD_rat, hVd_rat]
    exact unscale_pos (S := 2000 * 1000000000 * 131072 * 131072) (by grind) (by grind)
  simp only [checkHPoolAt, Bool.and_eq_true, decide_eq_true_eq] at hck
  have h1 := hcheck p (by omega) hp (Nat.le_refl _) hck.1
  have h2 := hcheck (min D (2 * p)) (Nat.min_le_right _ _) (Nat.min_le_left _ _) (by omega) hck.2
  have he1 : (p : Rat) / (2 * (D : Rat)) = ((p : Rat) / (D : Rat)) / 2 := by rw [hD_rat]; grind
  have he2 : ((min D (2 * p) : Nat) : Rat) / (2 * (D : Rat)) = min (1 / 2) ((p : Rat) / (D : Rat)) := by
    by_cases hle : D ≤ 2 * p
    · have hmn : min D (2 * p) = D := Nat.min_eq_left hle
      have : (D : Rat) ≤ 2 * (p : Rat) := by have := Rat.natCast_le_natCast.mpr hle; simpa [Rat.natCast_mul] using this
      rw [hmn, Rat.min_def, hD_rat] at *; split <;> grind
    · have hmn : min D (2 * p) = 2 * p := Nat.min_eq_right (by omega)
      have : 2 * (p : Rat) < (D : Rat) := by have := Rat.natCast_lt_natCast.mpr (show 2 * p < D by omega); simpa [Rat.natCast_mul] using this
      rw [hmn, Rat.min_def, Rat.natCast_mul, hD_rat] at *; split <;> grind
  rw [he1] at h1; rw [he2] at h2; exact ⟨h1, h2⟩

private theorem ineq_H_pool_gen {d Gcn a b : Nat} (ha : a ≤ 1000) (hb : b ≤ 1000)
    (hall : ∀ k ∈ knotList, checkHPoolAt k.1 d Gcn a b = true)
    {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    0 ≤ hPoolGap d ((Gcn : Rat) / (Vd : Rat)) ((a : Rat) / 1000) ((b : Rat) / 1000) p r := by
  let aq : Rat := (a : Rat) / 1000; let bq : Rat := (b : Rat) / 1000
  let Gc : Rat := (Gcn : Rat) / (Vd : Rat)
  have ha0 : 0 ≤ aq := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (by grind)
  have ha1 : aq ≤ 1 := by have : (a : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr ha; simp only [aq]; grind
  have hb0 : 0 ≤ bq := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) (by grind)
  have hb1 : bq ≤ 1 := by have : (b : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr hb; simp only [bq]; grind
  have hconc_r : ∀ u v lam, p / 2 ≤ u → u ≤ min (1 / 2) p → p / 2 ≤ v → v ≤ min (1 / 2) p → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * hPoolGap d Gc aq bq p u + lam * hPoolGap d Gc aq bq p v ≤ hPoolGap d Gc aq bq p ((1 - lam) * u + lam * v) := by
    intro u v lam hu1 hu2 hv1 hv2 hl0 hl1
    have hnw : ∀ t, p / 2 ≤ t → t ≤ min (1 / 2) p → 0 ≤ t + bq * (p - t) ∧ t + bq * (p - t) ≤ 1 := fun t ht1 ht2 => by
      have htp : t ≤ p := by rw [Rat.min_def] at ht2; split at ht2 <;> grind
      have := rat_mul_nonneg hb0 (show 0 ≤ p - t by grind)
      have := rat_mul_nonneg (show 0 ≤ 1 - bq by grind) (show 0 ≤ p - t by grind); grind
    have hnv : ∀ t, p / 2 ≤ t → t ≤ min (1 / 2) p → 0 ≤ 1 / 2 + p - t + aq * (1 / 2 - p + t) ∧ 1 / 2 + p - t + aq * (1 / 2 - p + t) ≤ 1 := fun t ht1 ht2 => by
      have htp : t ≤ p := by rw [Rat.min_def] at ht2; split at ht2 <;> grind
      have ht2' : t ≤ 1 / 2 := by rw [Rat.min_def] at ht2; split at ht2 <;> grind
      have := rat_mul_nonneg ha0 (show 0 ≤ 1 / 2 - p + t by grind)
      have := rat_mul_nonneg (show 0 ≤ 1 - aq by grind) (show 0 ≤ 1 / 2 - p + t by grind); grind
    have hw := h_comp_affine_concave (α := 1 - bq) (β := bq * p) (fun t h1 h2 => by have := hnw t h1 h2; grind) (fun t h1 h2 => by have := hnw t h1 h2; grind) hu1 hu2 hv1 hv2 hl0 hl1
    have hv' := h_comp_affine_concave (α := aq - 1) (β := 1 / 2 + p + aq * (1 / 2 - p)) (fun t h1 h2 => by have := hnv t h1 h2; grind) (fun t h1 h2 => by have := hnv t h1 h2; grind) hu1 hu2 hv1 hv2 hl0 hl1
    have heq_w : ∀ t, t + bq * (p - t) = (1 - bq) * t + bq * p := fun t => by grind
    have heq_v : ∀ t, 1 / 2 + p - t + aq * (1 / 2 - p + t) = (aq - 1) * t + (1 / 2 + p + aq * (1 / 2 - p)) := fun t => by grind
    unfold hPoolGap; simp only [heq_w, heq_v]; grind
  have hmin_r : r ≤ min (1 / 2) p := by rw [Rat.min_def]; split <;> grind
  apply concave_interval_min hconc_r _ _ hr1 hmin_r
  all_goals
    have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
    have hD_rat : (D : Rat) = 131072 := by unfold D; decide
    have ⟨seg, hseg, hlo1, hhi1, _⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf
      (by have := rat_mul_nonneg hp0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDnn; grind)
    have hval := toSegs_valid hTree 0 D tree_wf seg hseg
    have ⟨hk1, hk2⟩ := seg_endpoints_in_knotList hseg
    have hc1 : checkHPoolAt seg.1 d Gcn a b = true := hall (seg.1, seg.2.2.1) hk1
    have hc2 : checkHPoolAt seg.2.1 d Gcn a b = true := hall (seg.2.1, seg.2.2.2.1) hk2
    have hck1 := checkHPoolAt_to_rat (Nat.le_trans (Nat.le_of_lt hval.1) hval.2.2) ha hb hc1
    have hck2 := checkHPoolAt_to_rat hval.2.2 ha hb hc2
    have hside := seg_half_side hseg
    clear hall hk1 hk2 hc1 hc2 hconc_r
    have hps1 : (seg.1 : Rat) / (D : Rat) ≤ p := by rw [hD_rat] at *; grind
    have hps2 : p ≤ (seg.2.1 : Rat) / (D : Rat) := by rw [hD_rat] at *; grind
    have hdom : ∀ x, (seg.1 : Rat) / (D : Rat) ≤ x → x ≤ (seg.2.1 : Rat) / (D : Rat) →
        0 ≤ x ∧ x ≤ 1 ∧ (seg.1 : Rat) ≤ x * (D : Rat) ∧ x * (D : Rat) ≤ (seg.2.1 : Rat) := fun x hx1 hx2 => by
      have h0 : (0 : Rat) ≤ (seg.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      have h1 : (seg.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hval.2.2
      rw [hD_rat] at *; exact ⟨by grind, by grind, by grind, by grind⟩
  · apply concave_interval_min (f := fun x => hPoolGap d Gc aq bq x (x / 2)) _ hck1.1 hck2.1 hps1 hps2
    clear hck1 hck2; intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
    let c := (1 - lam) * x + lam * y
    have hc1 : (seg.1 : Rat) / (D : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - (seg.1 : Rat) / (D : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - (seg.1 : Rat) / (D : Rat) by grind); grind
    have hc2 : c ≤ (seg.2.1 : Rat) / (D : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (seg.2.1 : Rat) / (D : Rat) - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (seg.2.1 : Rat) / (D : Rat) - y by grind); grind
    have bx := hdom x hx1 hx2; have by' := hdom y hy1 hy2; have bc := hdom c hc1 hc2
    have haff : h c = (1 - lam) * h x + lam * h y := by
      rw [h_eq_segLine hseg bc.2.2.1 bc.2.2.2, h_eq_segLine hseg bx.2.2.1 bx.2.2.2, h_eq_segLine hseg by'.2.2.1 by'.2.2.2, segLine_affine]
    have hw := h_comp_affine_concave (α := (1 + bq) / 2) (β := 0) (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ (1 + bq) / 2 by grind) bu.1; grind)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ 1 - (1 + bq) / 2 by grind) bu.1; grind) hx1 hx2 hy1 hy2 hl0 hl1
    have hv' := h_comp_affine_concave (α := (1 - aq) / 2) (β := (1 + aq) / 2) (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ (1 - aq) / 2 by grind) bu.1; grind)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ (1 - aq) / 2 by grind) (show 0 ≤ 1 - u by grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
    have ew : ∀ u, u / 2 + bq * (u - u / 2) = ((1 + bq) / 2) * u + 0 := fun u => by grind
    have ev : ∀ u, 1 / 2 + u - u / 2 + aq * (1 / 2 - u + u / 2) = ((1 - aq) / 2) * u + (1 + aq) / 2 := fun u => by grind
    unfold hPoolGap; simp only [ew, ev]; change _ ≤ _ + h (((1 + bq) / 2) * c + 0) + h (((1 - aq) / 2) * c + (1 + aq) / 2) - (_ + h c + _); rw [haff]; grind
  · apply concave_interval_min (f := fun x => hPoolGap d Gc aq bq x (min (1 / 2) x)) _ hck1.2 hck2.2 hps1 hps2
    clear hck1 hck2; intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
    let c := (1 - lam) * x + lam * y
    have hc1 : (seg.1 : Rat) / (D : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - (seg.1 : Rat) / (D : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - (seg.1 : Rat) / (D : Rat) by grind); grind
    have hc2 : c ≤ (seg.2.1 : Rat) / (D : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (seg.2.1 : Rat) / (D : Rat) - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (seg.2.1 : Rat) / (D : Rat) - y by grind); grind
    have bx := hdom x hx1 hx2; have by' := hdom y hy1 hy2; have bc := hdom c hc1 hc2
    have haff : h c = (1 - lam) * h x + lam * h y := by
      rw [h_eq_segLine hseg bc.2.2.1 bc.2.2.2, h_eq_segLine hseg bx.2.2.1 bx.2.2.2, h_eq_segLine hseg by'.2.2.1 by'.2.2.2, segLine_affine]
    rcases hside with hle | hge
    · have hmin_eq : ∀ u, (seg.1 : Rat) / (D : Rat) ≤ u → u ≤ (seg.2.1 : Rat) / (D : Rat) → min (1 / 2) u = u := fun u h1 h2 => by
        have : (seg.2.1 : Rat) ≤ 65536 := Rat.natCast_le_natCast.mpr hle
        rw [Rat.min_def]; rw [hD_rat] at h2; split <;> grind
      have hw := h_comp_affine_concave (α := 1) (β := 0) (fun u h1 h2 => by have := hdom u h1 h2; grind) (fun u h1 h2 => by have := hdom u h1 h2; grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hwx : x + bq * (x - x) = 1 * x + 0 := by grind
      have hwy : y + bq * (y - y) = 1 * y + 0 := by grind
      have hwc : c + bq * (c - c) = 1 * c + 0 := by grind
      have hvx : 1 / 2 + x - x + aq * (1 / 2 - x + x) = (1 + aq) / 2 := by grind
      have hvy : 1 / 2 + y - y + aq * (1 / 2 - y + y) = (1 + aq) / 2 := by grind
      have hvc : 1 / 2 + c - c + aq * (1 / 2 - c + c) = (1 + aq) / 2 := by grind
      change (1 - lam) * hPoolGap d Gc aq bq x (min (1 / 2) x) + lam * hPoolGap d Gc aq bq y (min (1 / 2) y) ≤ hPoolGap d Gc aq bq c (min (1 / 2) c)
      rw [hmin_eq x hx1 hx2, hmin_eq y hy1 hy2, hmin_eq c hc1 hc2]
      unfold hPoolGap; rw [hwx, hwy, hwc, hvx, hvy, hvc, haff]; grind
    · have hmin_eq : ∀ u, (seg.1 : Rat) / (D : Rat) ≤ u → u ≤ (seg.2.1 : Rat) / (D : Rat) → min (1 / 2) u = 1 / 2 := fun u h1 h2 => by
        have : (65536 : Rat) ≤ (seg.1 : Rat) := Rat.natCast_le_natCast.mpr hge
        rw [Rat.min_def]; rw [hD_rat] at h1; split <;> grind
      have hw := h_comp_affine_concave (α := bq) (β := (1 - bq) / 2)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg hb0 bu.1; grind)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg hb0 (show 0 ≤ 1 - u by grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hv' := h_comp_affine_concave (α := 1 - aq) (β := aq)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ 1 - aq by grind) bu.1; grind)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have := rat_mul_nonneg (show 0 ≤ 1 - aq by grind) (show 0 ≤ 1 - u by grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hwx : 1 / 2 + bq * (x - 1 / 2) = bq * x + (1 - bq) / 2 := by grind
      have hwy : 1 / 2 + bq * (y - 1 / 2) = bq * y + (1 - bq) / 2 := by grind
      have hwc : 1 / 2 + bq * (c - 1 / 2) = bq * c + (1 - bq) / 2 := by grind
      have hvx : 1 / 2 + x - 1 / 2 + aq * (1 / 2 - x + 1 / 2) = (1 - aq) * x + aq := by grind
      have hvy : 1 / 2 + y - 1 / 2 + aq * (1 / 2 - y + 1 / 2) = (1 - aq) * y + aq := by grind
      have hvc : 1 / 2 + c - 1 / 2 + aq * (1 / 2 - c + 1 / 2) = (1 - aq) * c + aq := by grind
      change (1 - lam) * hPoolGap d Gc aq bq x (min (1 / 2) x) + lam * hPoolGap d Gc aq bq y (min (1 / 2) y) ≤ hPoolGap d Gc aq bq c (min (1 / 2) c)
      rw [hmin_eq x hx1 hx2, hmin_eq y hy1 hy2, hmin_eq c hc1 hc2]
      unfold hPoolGap; rw [hwx, hwy, hwc, hvx, hvy, hvc, haff]; grind

theorem ineq_H_pool_1 {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    let w := r + (413 / 1000 : Rat) * (p - r)
    let v := 1 / 2 + p - r + (134 / 1000 : Rat) * (1 / 2 - p + r)
    p + h p + B ≤ 2 * v + h w + h v := by
  have hall : ∀ k ∈ knotList, checkHPoolAt k.1 1 Bn 134 413 = true := fun k hk => by
    have := List.all_eq_true.mp h_pool_cert k hk; simp only [Bool.and_eq_true] at this; exact this.1
  have hres := ineq_H_pool_gen (d := 1) (Gcn := Bn) (a := 134) (b := 413) (by decide) (by decide) hall hp0 hp1 hr1 hr2 hr3
  unfold hPoolGap at hres; unfold B; grind

theorem ineq_H_pool_2 {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    let w := r + (575 / 1000 : Rat) * (p - r)
    let v := 1 / 2 + p - r + (243 / 1000 : Rat) * (1 / 2 - p + r)
    2 * p + h p + C ≤ 3 * v + w + h w + h v := by
  have hall : ∀ k ∈ knotList, checkHPoolAt k.1 2 Cn 243 575 = true := fun k hk => by
    have := List.all_eq_true.mp h_pool_cert k hk; simp only [Bool.and_eq_true] at this; exact this.2
  have hres := ineq_H_pool_gen (d := 2) (Gcn := Cn) (a := 243) (b := 575) (by decide) (by decide) hall hp0 hp1 hr1 hr2 hr3
  unfold hPoolGap at hres; unfold C; grind

end SplitPriceSpline1D
