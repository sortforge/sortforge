module

public import SplitPriceSplineConst

/-!
# `SplitPriceSpline1D`: Univariate Split-Price Rule Inequalities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves `ineq_high_ge` (and `ineq_AF`, `ineq_AP_low`, `ineq_AP_high`, `ineq_AL1`, `ineq_AL2`,
`ineq_A_opp`), `ineq_P_pool`, `ineq_H_pool_1`, `ineq_H_pool_2`, `ineq_AH_1`, and `ineq_AH_2`
over ALL rational `p ∈ [0, 1]` and `r ∈ [p/2, min(1/2, p)]`.
-/

@[expose] public section

namespace SplitPriceSpline1D

open SplitPriceCert SplitPriceSplineCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

theorem unscale_pos {S lhs rhs : Rat} (hS : 0 < S) (h : lhs * S ≤ rhs * S) : lhs ≤ rhs := by
  by_cases hle : lhs ≤ rhs
  · exact hle
  · exfalso; have := Rat.mul_lt_mul_of_pos_right (show rhs < lhs by grind) hS; grind

theorem segLine_affine (s : Seg) (x y lam : Rat) :
    segLine s ((1 - lam) * x + lam * y) = (1 - lam) * segLine s x + lam * segLine s y := by
  rcases s with ⟨a, b, y0, y1, m⟩; unfold segLine
  have hS : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hSD : (Sh : Rat) * (D : Rat) ≠ 0 := by grind
  apply rat_mul_right_cancel hSD; rw [Rat.div_mul_cancel hSD]
  have hx := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - x * (D : Rat)) + (y1 : Rat) * (x * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
  have hy := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - y * (D : Rat)) + (y1 : Rat) * (y * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
  grind

theorem sShiftSeg_affine (k : Nat) (x y lam : Rat) :
    sShiftSeg k ((1 - lam) * x + lam * y) = (1 - lam) * sShiftSeg k x + lam * sShiftSeg k y := by
  unfold sShiftSeg; grind

theorem h_comp_affine_concave {α β a b : Rat}
    (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ α * x + β) (h1 : ∀ x, a ≤ x → x ≤ b → α * x + β ≤ 1)
    {x y lam : Rat} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * h (α * x + β) + lam * h (α * y + β) ≤ h (α * ((1 - lam) * x + lam * y) + β) := by
  have heq : (1 - lam) * (α * x + β) + lam * (α * y + β) = α * ((1 - lam) * x + lam * y) + β := by grind
  rw [← heq]; exact h_concave (h0 x hx1 hx2) (h1 x hx1 hx2) (h0 y hy1 hy2) (h1 y hy1 hy2) hl0 hl1

private theorem checkHighAt_to_rat {m : Nat} (hm : m ≤ meshDen) (hck : checkHighAt m meshDen = true) :
    let p := (m : Rat) / (meshDen : Rat)
    let v := (405 / 1000 : Rat) * p + 595 / 1000
    KHighQ + G p ≤ 2 * v + h v := by
  have hmd_pos : 0 < meshDen := by unfold meshDen D; decide
  have hnv_le : 405 * m + 595 * meshDen ≤ 1000 * meshDen := by omega
  have hden_pos : 0 < 1000 * meshDen := by omega
  have hh := h_evalFrac_mul hden_pos hnv_le
  have hg := g_evalFrac_mul hmd_pos hm
  simp only [checkHighAt, decide_eq_true_eq] at hck
  have hr : ((1000 * gEvalFrac m meshDen + 2 * KHigh * 1000000 * D * meshDen : Nat) : Rat) ≤
      ((4 * (405 * m + 595 * meshDen) * Sh * D + 2 * hTree.evalFrac (405 * m + 595 * meshDen) (1000 * meshDen) : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hck
  clear hck
  have hSh : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hD : (D : Rat) = 131072 := by unfold D; decide
  have hMd : (meshDen : Rat) = 655360 := by unfold meshDen D; decide
  have hKn : (KHigh : Rat) = 652075 := by unfold KHigh; decide
  have hKH : KHighQ = 652075 / 1000000 := by unfold KHighQ KHigh Vd; grind
  have harg : ((405 * m + 595 * meshDen : Nat) : Rat) / ((1000 * meshDen : Nat) : Rat) =
      (405 / 1000 : Rat) * ((m : Rat) / (meshDen : Rat)) + 595 / 1000 := by
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, hMd]; grind
  rw [harg] at hh
  simp only [Rat.natCast_add, Rat.natCast_mul] at hr hh hg
  rw [hh, hg, hSh, hD, hMd, hKn] at hr
  exact unscale_pos (S := 2000 * 1000000000 * 131072 * 655360) (by grind) (by rw [hKH]; grind)

theorem ineq_high_ge {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    KHighQ + G p ≤ 2 * ((405 / 1000 : Rat) * p + 595 / 1000) + h ((405 / 1000 : Rat) * p + 595 / 1000) := by
  have hall : ∀ m ∈ meshList, checkHighAt m meshDen = true := by
    have hc := high_a_rules_cert; unfold checkHighAndARules at hc
    simp only [Bool.and_eq_true] at hc; exact List.all_eq_true.mp hc.1.1.1.1.1.1
  obtain ⟨mLo, mHi, seg, k, hmemLo, hmemHi, hlo_hi, hhi_md, hseg, hk, hpLo, hpHi, hin⟩ := exists_mesh_interval hp0 hp1
  let f : Rat → Rat := fun x => 2 * ((405 / 1000 : Rat) * x + 595 / 1000) + h ((405 / 1000 : Rat) * x + 595 / 1000) - (KHighQ + G x)
  have hmd_pos : (0 : Rat) < (meshDen : Rat) := by unfold meshDen D; decide
  have ha_ge0 : 0 ≤ (mLo : Rat) / (meshDen : Rat) := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hmd_pos
  have hb_le1 : (mHi : Rat) / (meshDen : Rat) ≤ 1 := by
    have : (mHi : Rat) ≤ (meshDen : Rat) := Rat.natCast_le_natCast.mpr hhi_md
    have h1 := rat_div_nonneg (show 0 ≤ (meshDen : Rat) - (mHi : Rat) by grind) hmd_pos
    have h2 : ((meshDen : Rat) - (mHi : Rat)) / (meshDen : Rat) = 1 - (mHi : Rat) / (meshDen : Rat) := by
      apply rat_mul_right_cancel (show (meshDen : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (mHi : Rat)) (show (meshDen : Rat) ≠ 0 by grind); grind
    grind
  have hconc : ∀ x y lam, (mLo : Rat) / (meshDen : Rat) ≤ x → x ≤ (mHi : Rat) / (meshDen : Rat) →
      (mLo : Rat) / (meshDen : Rat) ≤ y → y ≤ (mHi : Rat) / (meshDen : Rat) → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * f x + lam * f y ≤ f ((1 - lam) * x + lam * y) := by
    intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
    let c := (1 - lam) * x + lam * y
    have hc1 : (mLo : Rat) / (meshDen : Rat) ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - (mLo : Rat) / (meshDen : Rat) by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - (mLo : Rat) / (meshDen : Rat) by grind); grind
    have hc2 : c ≤ (mHi : Rat) / (meshDen : Rat) := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - y by grind); grind
    have hGx : G x = (V + 1 + segLine seg x) / 2 + sShiftSeg k x - 213 / 1000 := by
      have ⟨a, b, c', d'⟩ := hin x hx1 hx2; unfold G s; rw [h_eq_segLine hseg a b, sShift_on_seg hk c' d']; grind
    have hGy : G y = (V + 1 + segLine seg y) / 2 + sShiftSeg k y - 213 / 1000 := by
      have ⟨a, b, c', d'⟩ := hin y hy1 hy2; unfold G s; rw [h_eq_segLine hseg a b, sShift_on_seg hk c' d']; grind
    have hGc : G c = (V + 1 + segLine seg c) / 2 + sShiftSeg k c - 213 / 1000 := by
      have ⟨a, b, c', d'⟩ := hin c hc1 hc2; unfold G s; rw [h_eq_segLine hseg a b, sShift_on_seg hk c' d']; grind
    have hGaff : G c = (1 - lam) * G x + lam * G y := by
      rw [hGc, hGx, hGy, segLine_affine, sShiftSeg_affine]; grind
    have hhc := h_comp_affine_concave (α := 405 / 1000) (β := 595 / 1000) (fun u hu1 hu2 => by grind) (fun u hu1 hu2 => by grind) hx1 hx2 hy1 hy2 hl0 hl1
    simp only [f]; change _ ≤ 2 * ((405 / 1000 : Rat) * c + 595 / 1000) + h ((405 / 1000 : Rat) * c + 595 / 1000) - (KHighQ + G c)
    rw [hGaff]; grind
  have hfa : 0 ≤ f ((mLo : Rat) / (meshDen : Rat)) := by
    have := checkHighAt_to_rat (by omega) (hall mLo hmemLo); simp only [f]; grind
  have hfb : 0 ≤ f ((mHi : Rat) / (meshDen : Rat)) := by
    have := checkHighAt_to_rat hhi_md (hall mHi hmemHi); simp only [f]; grind
  have := concave_interval_min hconc hfa hfb hpLo hpHi; simp only [f] at this; grind

private theorem checkPPoolAt_to_rat {num den : Nat} (hden : 0 < den) (hle : num ≤ den) (hck : checkPPoolAt num den = true) :
    let p := (num : Rat) / (den : Rat)
    let w := (581 / 1000 : Rat) * p
    let v := (735 / 1000 : Rat) * p + 265 / 1000
    2 * V + h p ≤ G (w + v - p) + (p - 2 * w) + h v + h w := by
  have hd1 : 0 < 1000 * den := by omega
  have hw_le : 581 * num ≤ 1000 * den := by omega
  have hv_le : 735 * num + 265 * den ≤ 1000 * den := by omega
  have hg_le : 316 * num + 265 * den ≤ 1000 * den := by omega
  have hhp := h_evalFrac_mul hden hle
  have hhw := h_evalFrac_mul hd1 hw_le
  have hhv := h_evalFrac_mul hd1 hv_le
  have hgg := g_evalFrac_mul hd1 hg_le
  simp only [checkPPoolAt, decide_eq_true_eq] at hck
  have hden_pos : (0 : Rat) < (den : Rat) := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; simpa using this
  have hden_ne : (den : Rat) ≠ 0 := by grind
  have hSh : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hD : (D : Rat) = 131072 := by unfold D; decide
  have hVn : (Vn : Rat) = 1400002 := by unfold Vn; decide
  have hV : V = 1400002 / 1000000 := by unfold V Vn Vd; grind
  have hp_arg : ∀ a b : Nat, ((a * num + b * den : Nat) : Rat) / ((1000 * den : Nat) : Rat) =
      ((a : Rat) / 1000) * ((num : Rat) / (den : Rat)) + (b : Rat) / 1000 := fun a b => by
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
    have h1000 : ((1000 : Nat) : Rat) = 1000 := rfl
    rw [h1000]
    apply rat_mul_right_cancel (show 1000 * (den : Rat) ≠ 0 by grind)
    rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (num : Rat)) hden_ne; grind
  have hw_arg : ((581 * num : Nat) : Rat) / ((1000 * den : Nat) : Rat) = (581 / 1000 : Rat) * ((num : Rat) / (den : Rat)) := by
    have := hp_arg 581 0; simp only [Nat.zero_mul, Nat.add_zero] at this; rw [this]; grind
  have hv_arg : ((735 * num + 265 * den : Nat) : Rat) / ((1000 * den : Nat) : Rat) =
      (735 / 1000 : Rat) * ((num : Rat) / (den : Rat)) + 265 / 1000 := by
    rw [hp_arg 735 265]; grind
  have hg_arg : ((316 * num + 265 * den : Nat) : Rat) / ((1000 * den : Nat) : Rat) =
      (581 / 1000 : Rat) * ((num : Rat) / (den : Rat)) + ((735 / 1000 : Rat) * ((num : Rat) / (den : Rat)) + 265 / 1000) - (num : Rat) / (den : Rat) := by
    rw [hp_arg 316 265]; grind
  rw [hw_arg] at hhw; rw [hv_arg] at hhv; rw [hg_arg] at hgg
  have hr : ((2000 * hTree.evalFrac num den + 4 * Vn * 1000000 * D * den + 324 * num * Sh * D : Nat) : Rat) ≤
      ((gEvalFrac (316 * num + 265 * den) (1000 * den) + 2 * hTree.evalFrac (735 * num + 265 * den) (1000 * den) + 2 * hTree.evalFrac (581 * num) (1000 * den) : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hck
  clear hck hp_arg hw_arg hv_arg hg_arg
  simp only [Rat.natCast_add, Rat.natCast_mul] at hr hhp hhw hhv hgg
  rw [hhp, hhw, hhv, hgg, hSh, hD, hVn] at hr
  have hnd := Rat.div_mul_cancel (a := (num : Rat)) hden_ne
  have hSpos : 0 < 2000 * 1000000000 * 131072 * (den : Rat) := by
    have := Rat.mul_lt_mul_of_pos_left hden_pos (show (0 : Rat) < 2000 * 1000000000 * 131072 by grind); simpa using this
  exact unscale_pos hSpos (by rw [hV]; grind)

private theorem zero_mem_knotList : (0, 0) ∈ knotList := by decide
private theorem D_mem_knotList : (D, 0) ∈ knotList := by
  have hk := knot_list_cert; unfold checkKnotList at hk; simp only [beq_iff_eq] at hk
  rw [hk]; exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem p_pool_tilt_interval (j : Nat) (hj1 : 5 ≤ j) (hj2 : j ≤ 11) :
    ∃ (a b c d : Nat), 0 < b ∧ a ≤ b ∧ 0 < d ∧ c ≤ d ∧
      checkPPoolAt a b = true ∧ checkPPoolAt c d = true ∧
      (∀ x : Rat, (a : Rat) / (b : Rat) ≤ x → x ≤ (c : Rat) / (d : Rat) →
        (j : Rat) ≤ 20 * ((316 / 1000 : Rat) * x + 265 / 1000) ∧
        20 * ((316 / 1000 : Rat) * x + 265 / 1000) ≤ ((j + 1 : Nat) : Rat)) ∧
      (∀ x : Rat, 0 ≤ x → x ≤ 1 →
        (j : Rat) ≤ 20 * ((316 / 1000 : Rat) * x + 265 / 1000) →
        20 * ((316 / 1000 : Rat) * x + 265 / 1000) ≤ ((j + 1 : Nat) : Rat) →
        (a : Rat) / (b : Rat) ≤ x ∧ x ≤ (c : Rat) / (d : Rat)) := by
  have hcp := p_pool_cert; unfold checkPPool at hcp; simp only [Bool.and_eq_true] at hcp
  have hk_all := List.all_eq_true.mp hcp.1
  have he_all := List.all_eq_true.mp hcp.2
  have h0_ok : checkPPoolAt 0 D = true := hk_all (0, 0) zero_mem_knotList
  have hD_ok : checkPPoolAt D D = true := hk_all (D, 0) D_mem_knotList
  have he0 : checkPPoolAt 35 316 = true := he_all (35, 316) (by decide)
  have he1 : checkPPoolAt 85 316 = true := he_all (85, 316) (by decide)
  have he2 : checkPPoolAt 135 316 = true := he_all (135, 316) (by decide)
  have he3 : checkPPoolAt 185 316 = true := he_all (185, 316) (by decide)
  have he4 : checkPPoolAt 235 316 = true := he_all (235, 316) (by decide)
  have he5 : checkPPoolAt 285 316 = true := he_all (285, 316) (by decide)
  have hD_pos : 0 < D := by unfold D; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hj_cases : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, D, 35, 316, hD_pos, Nat.zero_le _, by decide, by decide, h0_ok, he0, fun x h1 h2 => by grind, fun x hx0 _ _ h2 => by grind⟩
  · exact ⟨35, 316, 85, 316, by decide, by decide, by decide, by decide, he0, he1, fun x h1 h2 => by grind, fun x _ _ h1 h2 => by grind⟩
  · exact ⟨85, 316, 135, 316, by decide, by decide, by decide, by decide, he1, he2, fun x h1 h2 => by grind, fun x _ _ h1 h2 => by grind⟩
  · exact ⟨135, 316, 185, 316, by decide, by decide, by decide, by decide, he2, he3, fun x h1 h2 => by grind, fun x _ _ h1 h2 => by grind⟩
  · exact ⟨185, 316, 235, 316, by decide, by decide, by decide, by decide, he3, he4, fun x h1 h2 => by grind, fun x _ _ h1 h2 => by grind⟩
  · exact ⟨235, 316, 285, 316, by decide, by decide, by decide, by decide, he4, he5, fun x h1 h2 => by grind, fun x _ _ h1 h2 => by grind⟩
  · exact ⟨285, 316, D, D, by decide, by decide, hD_pos, Nat.le_refl _, he5, hD_ok, fun x h1 h2 => by rw [hD_rat] at h2; grind, fun x _ hx1 h1 _ => by rw [hD_rat]; grind⟩

theorem ineq_P_pool {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let w := (581 / 1000 : Rat) * p
    let v := (735 / 1000 : Rat) * p + 265 / 1000
    2 * V + h p ≤ G (w + v - p) + (p - 2 * w) + h v + h w := by
  have hcp := p_pool_cert; unfold checkPPool at hcp; simp only [Bool.and_eq_true] at hcp
  have hk_all := List.all_eq_true.mp hcp.1
  have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
  have hDpos : (0 : Rat) < (D : Rat) := by unfold D; decide
  have ⟨seg, hseg, hlo1, hhi1, _⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf
    (by have := rat_mul_nonneg hp0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDnn; grind)
  have hval := toSegs_valid hTree 0 D tree_wf seg hseg
  have ⟨hk1, hk2⟩ := seg_endpoints_in_knotList hseg
  let g : Rat → Rat := fun x => (316 / 1000 : Rat) * x + 265 / 1000
  obtain ⟨k, hk, hgk1, hgk2⟩ := exists_s_seg (p := g p) (by simp only [g]; grind) (by simp only [g]; grind)
  have hk_range : 5 ≤ k ∧ k ≤ 11 := by
    have h1 : (k : Rat) ≤ 20 * ((316 / 1000 : Rat) * p + 265 / 1000) := hgk1
    have h2 : 20 * ((316 / 1000 : Rat) * p + 265 / 1000) ≤ ((k + 1 : Nat) : Rat) := hgk2
    have hlt1 : (k : Rat) < ((12 : Nat) : Rat) := by grind
    have hgt4 : ((4 : Nat) : Rat) < (k : Rat) := by rw [Rat.natCast_add] at h2; grind
    exact ⟨by have := Rat.natCast_lt_natCast.mp hgt4; omega, by have := Rat.natCast_lt_natCast.mp hlt1; omega⟩
  obtain ⟨a2, b2, c2, d2, hb2, hab2, hd2, hcd2, hck_a2, hck_c2, hin2, hp2⟩ := p_pool_tilt_interval k hk_range.1 hk_range.2
  have ⟨hpa2, hpc2⟩ := hp2 p hp0 hp1 hgk1 hgk2
  have hps1 : (seg.1 : Rat) / (D : Rat) ≤ p := by
    have hdiv := rat_div_nonneg (show 0 ≤ p * (D : Rat) - (seg.1 : Rat) by grind) hDpos
    have hre : (p * (D : Rat) - (seg.1 : Rat)) / (D : Rat) = p - (seg.1 : Rat) / (D : Rat) := by
      apply rat_mul_right_cancel (show (D : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (seg.1 : Rat)) (show (D : Rat) ≠ 0 by grind); grind
    grind
  have hps2 : p ≤ (seg.2.1 : Rat) / (D : Rat) := by
    have hdiv := rat_div_nonneg (show 0 ≤ (seg.2.1 : Rat) - p * (D : Rat) by grind) hDpos
    have hre : ((seg.2.1 : Rat) - p * (D : Rat)) / (D : Rat) = (seg.2.1 : Rat) / (D : Rat) - p := by
      apply rat_mul_right_cancel (show (D : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (seg.2.1 : Rat)) (show (D : Rat) ≠ 0 by grind); grind
    grind
  let f : Rat → Rat := fun x =>
    G (g x) + (x - 2 * ((581 / 1000 : Rat) * x)) + h ((735 / 1000 : Rat) * x + 265 / 1000) + h ((581 / 1000 : Rat) * x) - (2 * V + h x)
  have hseg_le : seg.1 ≤ D := Nat.le_trans (Nat.le_of_lt hval.1) hval.2.2
  have hck1 : checkPPoolAt seg.1 D = true := hk_all (seg.1, seg.2.2.1) hk1
  have hck2 : checkPPoolAt seg.2.1 D = true := hk_all (seg.2.1, seg.2.2.2.1) hk2
  have hD_pos : 0 < D := by unfold D; decide
  have hfa1 : 0 ≤ f ((seg.1 : Rat) / (D : Rat)) := by
    have := checkPPoolAt_to_rat hD_pos hseg_le hck1; simp only [f, g]; grind
  have hfb1 : 0 ≤ f ((seg.2.1 : Rat) / (D : Rat)) := by
    have := checkPPoolAt_to_rat hD_pos hval.2.2 hck2; simp only [f, g]; grind
  have hfa2 : 0 ≤ f ((a2 : Rat) / (b2 : Rat)) := by
    have := checkPPoolAt_to_rat hb2 hab2 hck_a2; simp only [f, g]; grind
  have hfb2 : 0 ≤ f ((c2 : Rat) / (d2 : Rat)) := by
    have := checkPPoolAt_to_rat hd2 hcd2 hck_c2; simp only [f, g]; grind
  clear hcp hk_all hk1 hk2 hck1 hck2 hck_a2 hck_c2
  let lo := max ((seg.1 : Rat) / (D : Rat)) ((a2 : Rat) / (b2 : Rat))
  let hi := min ((seg.2.1 : Rat) / (D : Rat)) ((c2 : Rat) / (d2 : Rat))
  have hflo : 0 ≤ f lo := by unfold lo; by_cases h : (seg.1 : Rat) / (D : Rat) ≤ (a2 : Rat) / (b2 : Rat) <;> simp [Rat.max_def, h, hfa1, hfa2]
  have hfhi : 0 ≤ f hi := by unfold hi; by_cases h : (seg.2.1 : Rat) / (D : Rat) ≤ (c2 : Rat) / (d2 : Rat) <;> simp [Rat.min_def, h, hfb1, hfb2]
  have hlo_p : lo ≤ p := by unfold lo; grind
  have hp_hi : p ≤ hi := by unfold hi; grind
  have hres : 0 ≤ f p := by
    have hconc : ∀ x y lam, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → 0 ≤ lam → lam ≤ 1 →
        (1 - lam) * f x + lam * f y ≤ f ((1 - lam) * x + lam * y) := by
      clear hfa1 hfb1 hfa2 hfb2 hflo hfhi hlo_p hp_hi hps1 hps2 hpa2 hpc2 hlo1 hhi1 hgk1 hgk2 hp2
      intro x y lam hx1 hx2 hy1 hy2 hl0 hl1
      let c := (1 - lam) * x + lam * y
      have hbounds : ∀ u, lo ≤ u → u ≤ hi → 0 ≤ u ∧ u ≤ 1 ∧ (seg.1 : Rat) ≤ u * (D : Rat) ∧ u * (D : Rat) ≤ (seg.2.1 : Rat) ∧
          (k : Rat) ≤ 20 * g u ∧ 20 * g u ≤ ((k + 1 : Nat) : Rat) := fun u hu1 hu2 => by
        have h1 : (seg.1 : Rat) / (D : Rat) ≤ u := by unfold lo at hu1; exact Rat.le_trans (by rw [Rat.max_def]; split <;> grind) hu1
        have h2 : u ≤ (seg.2.1 : Rat) / (D : Rat) := by unfold hi at hu2; exact Rat.le_trans hu2 (by rw [Rat.min_def]; split <;> grind)
        have h3 : (a2 : Rat) / (b2 : Rat) ≤ u := by unfold lo at hu1; exact Rat.le_trans (by rw [Rat.max_def]; split <;> grind) hu1
        have h4 : u ≤ (c2 : Rat) / (d2 : Rat) := by unfold hi at hu2; exact Rat.le_trans hu2 (by rw [Rat.min_def]; split <;> grind)
        have huD1 : (seg.1 : Rat) ≤ u * (D : Rat) := by
          have := rat_mul_nonneg (show 0 ≤ u - (seg.1 : Rat) / (D : Rat) by grind) hDnn
          have hc := Rat.div_mul_cancel (a := (seg.1 : Rat)) (show (D : Rat) ≠ 0 by grind); grind
        have huD2 : u * (D : Rat) ≤ (seg.2.1 : Rat) := by
          have := rat_mul_nonneg (show 0 ≤ (seg.2.1 : Rat) / (D : Rat) - u by grind) hDnn
          have hc := Rat.div_mul_cancel (a := (seg.2.1 : Rat)) (show (D : Rat) ≠ 0 by grind); grind
        have hu0 : 0 ≤ u := by
          have : (0 : Rat) ≤ (seg.1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
          have := rat_div_nonneg (show 0 ≤ u * (D : Rat) by grind) hDpos; rw [Rat.mul_div_cancel (by grind)] at this; exact this
        have hu1' : u ≤ 1 := by
          have : (seg.2.1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hval.2.2
          have := rat_div_nonneg (show 0 ≤ (D : Rat) - u * (D : Rat) by grind) hDpos
          have hc : ((D : Rat) - u * (D : Rat)) / (D : Rat) = 1 - u := by
            apply rat_mul_right_cancel (show (D : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; grind
          grind
        exact ⟨hu0, hu1', huD1, huD2, (hin2 u h3 h4).1, (hin2 u h3 h4).2⟩
      have hc1 : lo ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ x - lo by grind); have := rat_mul_nonneg hl0 (show 0 ≤ y - lo by grind); grind
      have hc2 : c ≤ hi := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ hi - x by grind); have := rat_mul_nonneg hl0 (show 0 ≤ hi - y by grind); grind
      have bx := hbounds x hx1 hx2; have by' := hbounds y hy1 hy2; have bc := hbounds c hc1 hc2
      have h_aff : h c = (1 - lam) * h x + lam * h y := by
        rw [h_eq_segLine hseg bc.2.2.1 bc.2.2.2.1, h_eq_segLine hseg bx.2.2.1 bx.2.2.2.1, h_eq_segLine hseg by'.2.2.1 by'.2.2.2.1, segLine_affine]
      have hs_aff : s (g c) = (1 - lam) * s (g x) + lam * s (g y) := by
        unfold s; rw [sShift_on_seg hk bc.2.2.2.2.1 bc.2.2.2.2.2, sShift_on_seg hk bx.2.2.2.2.1 bx.2.2.2.2.2, sShift_on_seg hk by'.2.2.2.2.1 by'.2.2.2.2.2]
        have hgc : g c = (1 - lam) * g x + lam * g y := by simp only [g]; grind
        rw [hgc, sShiftSeg_affine]; grind
      have hhg := h_comp_affine_concave (α := 316 / 1000) (β := 265 / 1000) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hhv := h_comp_affine_concave (α := 735 / 1000) (β := 265 / 1000) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) hx1 hx2 hy1 hy2 hl0 hl1
      have hhw := h_comp_affine_concave (α := 581 / 1000) (β := 0) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) (fun u hu1 hu2 => by have := hbounds u hu1 hu2; grind) hx1 hx2 hy1 hy2 hl0 hl1
      simp only [f, G, g] at *; grind
    exact concave_interval_min hconc hflo hfhi hlo_p hp_hi
  simp only [f, g] at hres; grind

end SplitPriceSpline1D
