module

public import SplitPriceSpline1D

/-!
# `SplitPriceSplineAH`: `AH` (`d = 1, 2`) and High-`A` Rule Inequalities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves `ineq_AH_1` and `ineq_AH_2` over ALL rational `p ∈ [0, 1]` and
`r ∈ [p/2, min(1/2, p)]`, plus the 6 `A` corollaries (`AF`, `AP low`, `AP high`,
`AL1`, `AL2`, `A opp`).
-/

@[expose] public section

namespace SplitPriceSpline1D

open SplitPriceCert SplitPriceSplineCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private def ahGap (d : Nat) (Gc a b l j p r : Rat) : Rat :=
  let zero := 1 / 2 - p + r
  let nw := r + b * zero + l * (p - r) + j * (1 / 2 - r)
  let nv := 1 - zero + a * zero
  let nhi := nv - (1 - l) * (p - r)
  2 * nv + ((d - 1 : Nat) : Rat) * nhi + h nw + h nv - (G p + Gc)

private theorem checkAHAt_to_rat {m d Gcn a b l j : Nat} (hm : m ≤ meshDen)
    (ha : a ≤ 1000) (hb : b ≤ 1000) (hl : l ≤ 1000) (hj : j ≤ 1000)
    (hck : checkAHAt m d Gcn a b l j = true) :
    let pq := (m : Rat) / (meshDen : Rat)
    let Gc := (Gcn : Rat) / (Vd : Rat)
    0 ≤ ahGap d Gc ((a : Rat) / 1000) ((b : Rat) / 1000) ((l : Rat) / 1000) ((j : Rat) / 1000) pq (pq / 2) ∧
    0 ≤ ahGap d Gc ((a : Rat) / 1000) ((b : Rat) / 1000) ((l : Rat) / 1000) ((j : Rat) / 1000) pq (min (1 / 2) pq) := by
  have hMd_pos : 0 < meshDen := by unfold meshDen D; decide
  have hMd_rat : (meshDen : Rat) = 655360 := by unfold meshDen D; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hVd_rat : (Vd : Rat) = 1000000 := by unfold Vd; decide
  let den2 := 2 * meshDen
  have hcheck : ∀ R2 : Nat, R2 ≤ 2 * m → R2 ≤ meshDen → m ≤ R2 →
      let zero2 := den2 + R2 - 2 * m - meshDen
      let nw := 1000 * R2 + b * zero2 + l * (2 * m - R2) + j * (meshDen - R2)
      let nv := 1000 * (den2 - zero2) + a * zero2
      let nhi := nv - (1000 - l) * (2 * m - R2)
      2000 * gEvalFrac m meshDen + 2 * Gcn * 1000000 * D * den2 ≤
      2 * (2 * nv + (d - 1) * nhi) * Sh * D + 2 * hTree.evalFrac nw (1000 * den2) + 2 * hTree.evalFrac nv (1000 * den2) →
      0 ≤ ahGap d ((Gcn : Rat) / (Vd : Rat)) ((a : Rat) / 1000) ((b : Rat) / 1000) ((l : Rat) / 1000) ((j : Rat) / 1000)
            ((m : Rat) / (meshDen : Rat)) ((R2 : Rat) / (den2 : Rat)) := by
    intro R2 hR1 hR2 hR3 zero2 nw nv nhi hle
    have hz_le : zero2 ≤ den2 := by omega
    have hnw_le : nw ≤ 1000 * den2 := by
      have h1 : b * zero2 ≤ 1000 * zero2 := Nat.mul_le_mul_right _ hb
      have h2 : l * (2 * m - R2) ≤ 1000 * (2 * m - R2) := Nat.mul_le_mul_right _ hl
      have h3 : j * (meshDen - R2) ≤ 1000 * (meshDen - R2) := Nat.mul_le_mul_right _ hj
      omega
    have hnv_le : nv ≤ 1000 * den2 := by have : a * zero2 ≤ 1000 * zero2 := Nat.mul_le_mul_right _ ha; omega
    have hhi_sub : (1000 - l) * (2 * m - R2) ≤ nv := by
      have h1 : (1000 - l) * (2 * m - R2) ≤ 1000 * (2 * m - R2) := Nat.mul_le_mul_right _ (by omega); omega
    have hgg := g_evalFrac_mul hMd_pos hm
    have hhw := h_evalFrac_mul (show 0 < 1000 * den2 by omega) hnw_le
    have hhv := h_evalFrac_mul (show 0 < 1000 * den2 by omega) hnv_le
    have hr := Rat.natCast_le_natCast.mpr hle
    clear hle
    have hden2_rat : (den2 : Rat) = 2 * 655360 := by simp only [den2, Rat.natCast_mul, hMd_rat]; grind
    have hz_eq : (zero2 : Rat) = (meshDen : Rat) - 2 * (m : Rat) + (R2 : Rat) := by
      have hs1 : 2 * m ≤ den2 + R2 := by omega
      have hs2 : meshDen ≤ den2 + R2 - 2 * m := by omega
      simp only [zero2, rat_natCast_sub hs2, rat_natCast_sub hs1, Rat.natCast_add, Rat.natCast_mul, den2]; grind
    have hnw_eq : (nw : Rat) = 1000 * (R2 : Rat) + (b : Rat) * (zero2 : Rat) + (l : Rat) * (2 * (m : Rat) - (R2 : Rat)) + (j : Rat) * ((meshDen : Rat) - (R2 : Rat)) := by
      simp only [nw, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hR1, rat_natCast_sub hR2]; grind
    have hnv_eq : (nv : Rat) = 1000 * ((den2 : Rat) - (zero2 : Rat)) + (a : Rat) * (zero2 : Rat) := by
      simp only [nv, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hz_le]; grind
    have hnhi_eq : (nhi : Rat) = (nv : Rat) - (1000 - (l : Rat)) * (2 * (m : Rat) - (R2 : Rat)) := by
      simp only [nhi, rat_natCast_sub hhi_sub, Rat.natCast_mul, rat_natCast_sub hl, rat_natCast_sub hR1]; grind
    have hnw_arg : (nw : Rat) / ((1000 * den2 : Nat) : Rat) =
        (R2 : Rat) / (den2 : Rat) + ((b : Rat) / 1000) * (1 / 2 - (m : Rat) / (meshDen : Rat) + (R2 : Rat) / (den2 : Rat)) +
        ((l : Rat) / 1000) * ((m : Rat) / (meshDen : Rat) - (R2 : Rat) / (den2 : Rat)) +
        ((j : Rat) / 1000) * (1 / 2 - (R2 : Rat) / (den2 : Rat)) := by
      rw [hnw_eq, hz_eq, Rat.natCast_mul, hden2_rat, hMd_rat]; grind
    have hnv_arg : (nv : Rat) / ((1000 * den2 : Nat) : Rat) =
        1 - (1 / 2 - (m : Rat) / (meshDen : Rat) + (R2 : Rat) / (den2 : Rat)) +
        ((a : Rat) / 1000) * (1 / 2 - (m : Rat) / (meshDen : Rat) + (R2 : Rat) / (den2 : Rat)) := by
      rw [hnv_eq, hz_eq]; simp only [den2, Rat.natCast_mul, hMd_rat]; grind
    rw [hnw_arg] at hhw; rw [hnv_arg] at hhv
    simp only [Rat.natCast_add, Rat.natCast_mul] at hr hgg hhw hhv
    rw [hgg, hhw, hhv, hnhi_eq, hnv_eq, hz_eq, hSh_rat, hD_rat, hden2_rat, hMd_rat] at hr
    unfold ahGap; rw [hden2_rat, hMd_rat, hVd_rat]
    exact unscale_pos (S := 2000 * 1000000000 * 131072 * (2 * 655360)) (by grind) (by grind)
  simp only [checkAHAt, Bool.and_eq_true, decide_eq_true_eq] at hck
  have h1 := hcheck m (by omega) hm (Nat.le_refl _) hck.1
  have h2 := hcheck (min meshDen (2 * m)) (Nat.min_le_right _ _) (Nat.min_le_left _ _) (by omega) hck.2
  have he1 : (m : Rat) / (den2 : Rat) = ((m : Rat) / (meshDen : Rat)) / 2 := by simp only [den2, Rat.natCast_mul, hMd_rat]; grind
  have he2 : ((min meshDen (2 * m) : Nat) : Rat) / (den2 : Rat) = min (1 / 2) ((m : Rat) / (meshDen : Rat)) := by
    by_cases hle : meshDen ≤ 2 * m
    · have hmn : min meshDen (2 * m) = meshDen := Nat.min_eq_left hle
      have : (meshDen : Rat) ≤ 2 * (m : Rat) := by have := Rat.natCast_le_natCast.mpr hle; simpa [Rat.natCast_mul] using this
      rw [hmn, Rat.min_def]; simp only [den2, Rat.natCast_mul, hMd_rat] at *; split <;> grind
    · have hmn : min meshDen (2 * m) = 2 * m := Nat.min_eq_right (by omega)
      have : 2 * (m : Rat) < (meshDen : Rat) := by have := Rat.natCast_lt_natCast.mpr (show 2 * m < meshDen by omega); simpa [Rat.natCast_mul] using this
      rw [hmn, Rat.min_def]; simp only [den2, Rat.natCast_mul, hMd_rat] at *; split <;> grind
  rw [he1] at h1; rw [he2] at h2; exact ⟨h1, h2⟩

private theorem ineq_AH_gen {d Gcn a b l j : Nat}
    (ha : a ≤ 1000) (hb : b ≤ 1000) (hl : l ≤ 1000) (hj : j ≤ 1000)
    (hall : ∀ m ∈ meshList, checkAHAt m d Gcn a b l j = true)
    {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    0 ≤ ahGap d ((Gcn : Rat) / (Vd : Rat)) ((a : Rat) / 1000) ((b : Rat) / 1000) ((l : Rat) / 1000) ((j : Rat) / 1000) p r := by
  let aq : Rat := (a : Rat) / 1000; let bq : Rat := (b : Rat) / 1000
  let lq : Rat := (l : Rat) / 1000; let jq : Rat := (j : Rat) / 1000
  let Gc : Rat := (Gcn : Rat) / (Vd : Rat)
  have h01 : 0 ≤ aq ∧ aq ≤ 1 ∧ 0 ≤ bq ∧ bq ≤ 1 ∧ 0 ≤ lq ∧ lq ≤ 1 ∧ 0 ≤ jq ∧ jq ≤ 1 := by
    have ha' : (a : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr ha
    have hb' : (b : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr hb
    have hl' : (l : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr hl
    have hj' : (j : Rat) ≤ 1000 := Rat.natCast_le_natCast.mpr hj
    have h0a : (0 : Rat) ≤ (a : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h0b : (0 : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h0l : (0 : Rat) ≤ (l : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h0j : (0 : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    simp only [aq, bq, lq, jq]; refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
  have hnw_dom : ∀ u t, 0 ≤ u → u ≤ 1 → u / 2 ≤ t → t ≤ u → t ≤ 1 / 2 →
      0 ≤ t + bq * (1 / 2 - u + t) + lq * (u - t) + jq * (1 / 2 - t) ∧
      t + bq * (1 / 2 - u + t) + lq * (u - t) + jq * (1 / 2 - t) ≤ 1 := fun u t hu0 hu1 ht1 ht2 ht3 => by
    have := rat_mul_nonneg h01.2.2.1 (show 0 ≤ 1 / 2 - u + t by grind)
    have := rat_mul_nonneg h01.2.2.2.2.1 (show 0 ≤ u - t by grind)
    have := rat_mul_nonneg h01.2.2.2.2.2.2.1 (show 0 ≤ 1 / 2 - t by grind)
    have := rat_mul_nonneg (show 0 ≤ 1 - bq by grind) (show 0 ≤ 1 / 2 - u + t by grind)
    have := rat_mul_nonneg (show 0 ≤ 1 - lq by grind) (show 0 ≤ u - t by grind)
    have := rat_mul_nonneg (show 0 ≤ 1 - jq by grind) (show 0 ≤ 1 / 2 - t by grind); grind
  have hnv_dom : ∀ u t, 0 ≤ u → u ≤ 1 → u / 2 ≤ t → t ≤ u → t ≤ 1 / 2 →
      0 ≤ 1 - (1 / 2 - u + t) + aq * (1 / 2 - u + t) ∧ 1 - (1 / 2 - u + t) + aq * (1 / 2 - u + t) ≤ 1 := fun u t hu0 hu1 ht1 ht2 ht3 => by
    have := rat_mul_nonneg h01.1 (show 0 ≤ 1 / 2 - u + t by grind)
    have := rat_mul_nonneg (show 0 ≤ 1 - aq by grind) (show 0 ≤ 1 / 2 - u + t by grind); grind
  have hconc_r : ∀ u v lam, p / 2 ≤ u → u ≤ min (1 / 2) p → p / 2 ≤ v → v ≤ min (1 / 2) p → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * ahGap d Gc aq bq lq jq p u + lam * ahGap d Gc aq bq lq jq p v ≤ ahGap d Gc aq bq lq jq p ((1 - lam) * u + lam * v) := by
    intro u v lam hu1 hu2 hv1 hv2 hl0 hl1
    have ht_ok : ∀ t, p / 2 ≤ t → t ≤ min (1 / 2) p → t ≤ p ∧ t ≤ 1 / 2 := fun t _ h2 => by rw [Rat.min_def] at h2; split at h2 <;> grind
    have hw := h_comp_affine_concave (α := 1 + bq - lq - jq) (β := bq * (1 / 2 - p) + lq * p + jq / 2)
      (fun t h1 h2 => by have := hnw_dom p t hp0 hp1 h1 (ht_ok t h1 h2).1 (ht_ok t h1 h2).2; grind)
      (fun t h1 h2 => by have := hnw_dom p t hp0 hp1 h1 (ht_ok t h1 h2).1 (ht_ok t h1 h2).2; grind) hu1 hu2 hv1 hv2 hl0 hl1
    have hv' := h_comp_affine_concave (α := aq - 1) (β := 1 - (1 / 2 - p) + aq * (1 / 2 - p))
      (fun t h1 h2 => by have := hnv_dom p t hp0 hp1 h1 (ht_ok t h1 h2).1 (ht_ok t h1 h2).2; grind)
      (fun t h1 h2 => by have := hnv_dom p t hp0 hp1 h1 (ht_ok t h1 h2).1 (ht_ok t h1 h2).2; grind) hu1 hu2 hv1 hv2 hl0 hl1
    have ew : ∀ t, t + bq * (1 / 2 - p + t) + lq * (p - t) + jq * (1 / 2 - t) = (1 + bq - lq - jq) * t + (bq * (1 / 2 - p) + lq * p + jq / 2) := fun t => by grind
    have ev : ∀ t, 1 - (1 / 2 - p + t) + aq * (1 / 2 - p + t) = (aq - 1) * t + (1 - (1 / 2 - p) + aq * (1 / 2 - p)) := fun t => by grind
    unfold ahGap; simp only [ew, ev]; grind
  have hmin_r : r ≤ min (1 / 2) p := by rw [Rat.min_def]; split <;> grind
  apply concave_interval_min hconc_r _ _ hr1 hmin_r
  all_goals
    obtain ⟨mLo, mHi, seg, k, hmemLo, hmemHi, hlo_hi, hhi_md, hseg, hk, hpLo, hpHi, hin⟩ := exists_mesh_interval hp0 hp1
    have hck1 := checkAHAt_to_rat (Nat.le_trans hlo_hi hhi_md) ha hb hl hj (hall mLo hmemLo)
    have hck2 := checkAHAt_to_rat hhi_md ha hb hl hj (hall mHi hmemHi)
    have hside := seg_half_side hseg
    have hMd_rat : (meshDen : Rat) = 655360 := by unfold meshDen D; decide
    have hD_rat : (D : Rat) = 131072 := by unfold D; decide
    clear hall hmemLo hmemHi hconc_r
    have hGaff : ∀ x y lam, (mLo : Rat) / (meshDen : Rat) ≤ x → x ≤ (mHi : Rat) / (meshDen : Rat) →
        (mLo : Rat) / (meshDen : Rat) ≤ y → y ≤ (mHi : Rat) / (meshDen : Rat) → 0 ≤ lam → lam ≤ 1 →
        G ((1 - lam) * x + lam * y) = (1 - lam) * G x + lam * G y := fun x y lam hx1 hx2 hy1 hy2 hl0 hl1 => by
      let c := (1 - lam) * x + lam * y
      have hc1 : (mLo : Rat) / (meshDen : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - (mLo : Rat) / (meshDen : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - (mLo : Rat) / (meshDen : Rat) by grind); grind
      have hc2 : c ≤ (mHi : Rat) / (meshDen : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - y by grind); grind
      have bx := hin x hx1 hx2; have by' := hin y hy1 hy2; have bc := hin c hc1 hc2
      unfold G s; rw [h_eq_segLine hseg bc.1 bc.2.1, h_eq_segLine hseg bx.1 bx.2.1, h_eq_segLine hseg by'.1 by'.2.1,
                      sShift_on_seg hk bc.2.2.1 bc.2.2.2, sShift_on_seg hk bx.2.2.1 bx.2.2.2, sShift_on_seg hk by'.2.2.1 by'.2.2.2,
                      segLine_affine, sShiftSeg_affine]; grind
    have hdom : ∀ u, (mLo : Rat) / (meshDen : Rat) ≤ u → u ≤ (mHi : Rat) / (meshDen : Rat) → 0 ≤ u ∧ u ≤ 1 := fun u h1 h2 => by
      have h0 : (0 : Rat) ≤ (mLo : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      have hhi : (mHi : Rat) ≤ (meshDen : Rat) := Rat.natCast_le_natCast.mpr hhi_md
      rw [hMd_rat] at *; exact ⟨by grind, by grind⟩
  · apply concave_interval_min (f := fun u => ahGap d Gc aq bq lq jq u (u / 2)) _ hck1.1 hck2.1 hpLo hpHi
    clear hck1 hck2; intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
    have hw := h_comp_affine_concave (α := (1 - bq + lq - jq) / 2) (β := (bq + jq) / 2)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := hnw_dom u (u / 2) bu.1 bu.2 Rat.le_refl (by grind) (by grind); grind)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := hnw_dom u (u / 2) bu.1 bu.2 Rat.le_refl (by grind) (by grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
    have hv' := h_comp_affine_concave (α := (1 - aq) / 2) (β := (1 + aq) / 2)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := hnv_dom u (u / 2) bu.1 bu.2 Rat.le_refl (by grind) (by grind); grind)
      (fun u h1 h2 => by have bu := hdom u h1 h2; have := hnv_dom u (u / 2) bu.1 bu.2 Rat.le_refl (by grind) (by grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
    have ew : ∀ u, u / 2 + bq * (1 / 2 - u + u / 2) + lq * (u - u / 2) + jq * (1 / 2 - u / 2) = ((1 - bq + lq - jq) / 2) * u + (bq + jq) / 2 := fun u => by grind
    have ev : ∀ u, 1 - (1 / 2 - u + u / 2) + aq * (1 / 2 - u + u / 2) = ((1 - aq) / 2) * u + (1 + aq) / 2 := fun u => by grind
    have hGa := hGaff x y lam hx1 hx2 hy1 hy2 hl0 hl1
    unfold ahGap; simp only [ew, ev]; rw [hGa]; grind
  · apply concave_interval_min (f := fun u => ahGap d Gc aq bq lq jq u (min (1 / 2) u)) _ hck1.2 hck2.2 hpLo hpHi
    clear hck1 hck2; intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
    let c := (1 - lam) * x + lam * y
    have hc1 : (mLo : Rat) / (meshDen : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - (mLo : Rat) / (meshDen : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - (mLo : Rat) / (meshDen : Rat) by grind); grind
    have hc2 : c ≤ (mHi : Rat) / (meshDen : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - y by grind); grind
    have hGa := hGaff x y lam hx1 hx2 hy1 hy2 hl0 hl1
    clear hGaff
    rcases hside with hle | hge
    · have hmin_eq : ∀ u, (mLo : Rat) / (meshDen : Rat) ≤ u → u ≤ (mHi : Rat) / (meshDen : Rat) → min (1 / 2) u = u := fun u h1 h2 => by
        have bu := hin u h1 h2; have : (seg.2.1 : Rat) ≤ 65536 := Rat.natCast_le_natCast.mpr hle
        rw [Rat.min_def]; rw [hD_rat] at bu; split <;> grind
      have hw := h_comp_affine_concave (α := 1 - jq) (β := (bq + jq) / 2)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hu := hmin_eq u h1 h2; have := hnw_dom u u bu.1 bu.2 (by grind) Rat.le_refl (by rw [Rat.min_def] at hu; split at hu <;> grind); grind)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hu := hmin_eq u h1 h2; have := hnw_dom u u bu.1 bu.2 (by grind) Rat.le_refl (by rw [Rat.min_def] at hu; split at hu <;> grind); grind) hx1 hx2 hy1 hy2 hl0 hl1
      have ew : ∀ u, u + bq * (1 / 2 - u + u) + lq * (u - u) + jq * (1 / 2 - u) = (1 - jq) * u + (bq + jq) / 2 := fun u => by grind
      have ev : ∀ u, 1 - (1 / 2 - u + u) + aq * (1 / 2 - u + u) = (1 + aq) / 2 := fun u => by grind
      change (1 - lam) * ahGap d Gc aq bq lq jq x (min (1 / 2) x) + lam * ahGap d Gc aq bq lq jq y (min (1 / 2) y) ≤ ahGap d Gc aq bq lq jq c (min (1 / 2) c)
      rw [hmin_eq x hx1 hx2, hmin_eq y hy1 hy2, hmin_eq c hc1 hc2]
      clear hmin_eq hin hdom hnw_dom hnv_dom
      unfold ahGap; dsimp only; rw [ew x, ew y, ew c, ev x, ev y, ev c, hGa]; grind
    · have hmin_eq : ∀ u, (mLo : Rat) / (meshDen : Rat) ≤ u → u ≤ (mHi : Rat) / (meshDen : Rat) → min (1 / 2) u = 1 / 2 ∧ 1 / 2 ≤ u := fun u h1 h2 => by
        have bu := hin u h1 h2; have : (65536 : Rat) ≤ (seg.1 : Rat) := Rat.natCast_le_natCast.mpr hge
        have hhalf : (1 / 2 : Rat) ≤ u := by rw [hD_rat] at bu; grind
        exact ⟨by rw [Rat.min_def]; simp [hhalf], hhalf⟩
      have hw := h_comp_affine_concave (α := lq - bq) (β := 1 / 2 + bq - lq / 2)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hh := (hmin_eq u h1 h2).2; have := hnw_dom u (1 / 2) bu.1 bu.2 (by grind) hh Rat.le_refl; grind)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hh := (hmin_eq u h1 h2).2; have := hnw_dom u (1 / 2) bu.1 bu.2 (by grind) hh Rat.le_refl; grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hv' := h_comp_affine_concave (α := 1 - aq) (β := aq)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hh := (hmin_eq u h1 h2).2; have := hnv_dom u (1 / 2) bu.1 bu.2 (by grind) hh Rat.le_refl; grind)
        (fun u h1 h2 => by have bu := hdom u h1 h2; have hh := (hmin_eq u h1 h2).2; have := hnv_dom u (1 / 2) bu.1 bu.2 (by grind) hh Rat.le_refl; grind) hx1 hx2 hy1 hy2 hl0 hl1
      have ew : ∀ u, 1 / 2 + bq * (1 / 2 - u + 1 / 2) + lq * (u - 1 / 2) + jq * (1 / 2 - 1 / 2) = (lq - bq) * u + (1 / 2 + bq - lq / 2) := fun u => by grind
      have ev : ∀ u, 1 - (1 / 2 - u + 1 / 2) + aq * (1 / 2 - u + 1 / 2) = (1 - aq) * u + aq := fun u => by grind
      change (1 - lam) * ahGap d Gc aq bq lq jq x (min (1 / 2) x) + lam * ahGap d Gc aq bq lq jq y (min (1 / 2) y) ≤ ahGap d Gc aq bq lq jq c (min (1 / 2) c)
      rw [(hmin_eq x hx1 hx2).1, (hmin_eq y hy1 hy2).1, (hmin_eq c hc1 hc2).1]
      clear hmin_eq hin hdom hnw_dom hnv_dom
      unfold ahGap; dsimp only; rw [ew x, ew y, ew c, ev x, ev y, ev c, hGa]; grind

theorem ineq_AH_1 {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    let zero := 1 / 2 - p + r
    let w := r + (16 / 1000 : Rat) * zero + (49 / 1000 : Rat) * (p - r) + (942 / 1000 : Rat) * (1 / 2 - r)
    let v := 1 - zero + (348 / 1000 : Rat) * zero
    G p + B ≤ 2 * v + h w + h v := by
  have hall : ∀ m ∈ meshList, checkAHAt m 1 Bn 348 16 49 942 = true := fun m hm => by
    have := List.all_eq_true.mp ah_cert m hm; simp only [Bool.and_eq_true] at this; exact this.1
  have hres := ineq_AH_gen (d := 1) (Gcn := Bn) (a := 348) (b := 16) (l := 49) (j := 942)
    (by decide) (by decide) (by decide) (by decide) hall hp0 hp1 hr1 hr2 hr3
  unfold ahGap at hres; unfold B; grind

theorem ineq_AH_2 {p r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr1 : p / 2 ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ 1 / 2) :
    let zero := 1 / 2 - p + r
    let w := r + (181 / 1000 : Rat) * zero + (662 / 1000 : Rat) * (p - r) + (337 / 1000 : Rat) * (1 / 2 - r)
    let v := 1 - zero + (448 / 1000 : Rat) * zero
    let nhi := v - (338 / 1000 : Rat) * (p - r)
    G p + C ≤ 2 * v + nhi + h w + h v := by
  have hall : ∀ m ∈ meshList, checkAHAt m 2 Cn 448 181 662 337 = true := fun m hm => by
    have := List.all_eq_true.mp ah_cert m hm; simp only [Bool.and_eq_true] at this; exact this.2
  have hres := ineq_AH_gen (d := 2) (Gcn := Cn) (a := 448) (b := 181) (l := 662) (j := 337)
    (by decide) (by decide) (by decide) (by decide) hall hp0 hp1 hr1 hr2 hr3
  unfold ahGap at hres; unfold C; grind

end SplitPriceSpline1D
