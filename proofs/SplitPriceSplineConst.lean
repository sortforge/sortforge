module

public import SplitPriceTilt

/-!
# `SplitPriceSplineConst`: Constant Rule Inequalities & Segment/Mesh Helpers

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Extracts all 17 constant transition inequalities from `const_rules_cert` and the 6
high-A constant bounds from `high_a_rules_cert`, plus `seg_endpoints_in_knotList`,
`seg_half_side`, and `mesh_interval` for 1D spline proofs.
-/

@[expose] public section

namespace SplitPriceSpline1D

open SplitPriceCert SplitPriceSplineCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

theorem h_evalFrac_mul {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((hTree.evalFrac num den : Nat) : Rat) = h ((num : Rat) / (den : Rat)) * ((Sh : Rat) * (D : Rat) * (den : Rat)) := by
  have h1 := h_evalFrac_eq hden hle
  have hS : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hd : (den : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; grind
  rw [← h1]; exact (Rat.div_mul_cancel (by grind)).symm

theorem g_evalFrac_mul {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((gEvalFrac num den : Nat) : Rat) = G ((num : Rat) / (den : Rat)) * (2 * (Sh : Rat) * (D : Rat) * (den : Rat)) := by
  have h1 := gEvalFrac_eq hden hle
  have hS : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hd : (den : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; grind
  rw [← h1]; exact (Rat.div_mul_cancel (by grind)).symm

theorem h_at_1000 (k : Nat) (hk : k ≤ 1000) :
    ((hTree.evalFrac k 1000 : Nat) : Rat) = h ((k : Rat) / 1000) * (1000 * (Sh : Rat) * (D : Rat)) := by
  have := h_evalFrac_mul (num := k) (den := 1000) (by omega) hk; grind

private theorem scaled_const_le {lhs rhs : Rat}
    (h : lhs * (1000 * (Sh : Rat) * (D : Rat)) ≤ rhs * (1000 * (Sh : Rat) * (D : Rat))) : lhs ≤ rhs := by
  have hpos : (0 : Rat) < 1000 * (Sh : Rat) * (D : Rat) := by
    have hS : (0 : Rat) < (Sh : Rat) := by unfold Sh; decide
    have hD : (0 : Rat) < (D : Rat) := by unfold D; decide
    have := Rat.mul_lt_mul_of_pos_left hD hS; grind
  by_cases hle : lhs ≤ rhs
  · exact hle
  · exfalso; have := Rat.mul_lt_mul_of_pos_right (show rhs < lhs by grind) hpos; grind

theorem const_rules_all :
    (3 * V + 2 ≤ B + C + 1 / 2 + h (1 / 2)) ∧
    (4 * V + 2 ≤ 2 * B + C + h (1 / 2)) ∧
    (4 * V ≤ 5 / 4 + 2 * h (1 / 4) + 2 * h (3 / 8)) ∧
    (B + V + 3 / 8 ≤ 3 / 2 + h (3 / 4) + h (3 / 8)) ∧
    (C + V + 3 / 8 ≤ 3 * (832 / 1000) + h (832 / 1000) + h (3 / 8)) ∧
    (B + 2 * V + 1 / 2 ≤ 3 / 2 + 5 / 8 + h (3 / 4) + h (3 / 8) + h (1 / 4)) ∧
    (C + 2 * V + 1 / 2 ≤ 3 * (832 / 1000) + 5 / 8 + h (832 / 1000) + h (3 / 8) + h (1 / 4)) ∧
    (2 * V + 1 + Ddisc ≤ C + h (1 / 2)) ∧
    (2 * V ≤ 1 / 2 + h (1 / 2) + h (1 / 4) + Ddisc) ∧
    (C + 2 * V + 1 ≤ 3 * (832 / 1000) + B + h (1 / 2) + h (832 / 1000)) ∧
    (B + B + 1 ≤ 3 + h (3 / 4) + h (3 / 4)) ∧
    (B + C + 1 ≤ 3 / 2 + 3 * (832 / 1000) + h (3 / 4) + h (832 / 1000)) ∧
    (C + B + 1 ≤ 3 * (832 / 1000) + 3 / 2 + h (832 / 1000) + h (3 / 4)) ∧
    (C + C + 1 ≤ 3 * (832 / 1000) + 3 * (832 / 1000) + h (832 / 1000) + h (832 / 1000)) ∧
    (B + B ≤ 3 / 2 + h (1 / 2) + h (3 / 4)) ∧
    (C + B ≤ 3 * (832 / 1000) + h (1 / 2) + h (832 / 1000)) ∧
    (2 * C ≤ 3 * (832 / 1000) + 5 / 8 + h (3 / 8) + h (832 / 1000)) := by
  have hc := const_rules_cert
  unfold checkConstRules at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h500 := h_at_1000 500 (by decide); have h250 := h_at_1000 250 (by decide)
  have h375 := h_at_1000 375 (by decide); have h750 := h_at_1000 750 (by decide)
  have h832 := h_at_1000 832 (by decide)
  rw [show ((500 : Nat) : Rat) / 1000 = 1 / 2 by grind] at h500
  rw [show ((250 : Nat) : Rat) / 1000 = 1 / 4 by grind] at h250
  rw [show ((375 : Nat) : Rat) / 1000 = 3 / 8 by grind] at h375
  rw [show ((750 : Nat) : Rat) / 1000 = 3 / 4 by grind] at h750
  generalize hTree.evalFrac 500 1000 = e500 at h500 hc
  generalize hTree.evalFrac 250 1000 = e250 at h250 hc
  generalize hTree.evalFrac 375 1000 = e375 at h375 hc
  generalize hTree.evalFrac 750 1000 = e750 at h750 hc
  generalize hTree.evalFrac 832 1000 = e832 at h832 hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩ := hc
  have hSh : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hD : (D : Rat) = 131072 := by unfold D; decide
  have hV : V = 1400002 / 1000000 := by unfold V Vn Vd; grind
  have hB : B = 1882990 / 1000000 := by unfold B Bn Vd; grind
  have hC : C = 2567980 / 1000000 := by unfold C Cn Vd; grind
  have hDd : Ddisc = 25000 / 1000000 := by unfold Ddisc Dn Vd; grind
  have hVn : (Vn : Rat) = 1400002 := by unfold Vn; decide
  have hBn : (Bn : Rat) = 1882990 := by unfold Bn; decide
  have hCn : (Cn : Rat) = 2567980 := by unfold Cn; decide
  have hDn : (Dn : Rat) = 25000 := by unfold Dn; decide
  have hU2 : Sh * D * 1000 / 2 = 500 * Sh * D := by decide
  have hU4 : 5 * (Sh * D * 1000) / 4 = 1250 * Sh * D := by decide
  rw [hU2] at h1 h9; rw [hU4] at h3
  have toR : ∀ {a b : Nat}, a ≤ b → (a : Rat) ≤ (b : Rat) := fun h => Rat.natCast_le_natCast.mpr h
  have solve : ∀ {a b : Nat} {lhs rhs : Rat}, a ≤ b →
      ((a : Rat) ≤ (b : Rat) → lhs * (1000 * (Sh : Rat) * (D : Rat)) ≤ rhs * (1000 * (Sh : Rat) * (D : Rat))) →
      lhs ≤ rhs := fun hab imp => scaled_const_le (imp (toR hab))
  have step : ∀ {a b : Nat} {lhs rhs : Rat}, a ≤ b →
      ((a : Rat) ≤ (b : Rat) → lhs * (1000 * 1000000000 * 131072) ≤ rhs * (1000 * 1000000000 * 131072)) →
      lhs ≤ rhs := fun hab imp => solve hab (fun r => by rw [hSh, hD]; exact imp r)
  rw [hSh, hD] at h500 h250 h375 h750 h832
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply step h1; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, hSh, hD, hVn, hBn, hCn] at r; rw [hV, hB, hC]; grind
  · apply step h2; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, hSh, hD, hVn, hBn, hCn] at r; rw [hV, hB, hC]; grind
  · apply step h3; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h250, h375, hSh, hD, hVn] at r; rw [hV]; grind
  · apply step h4; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h750, h375, hSh, hD, hVn, hBn] at r; rw [hV, hB]; grind
  · apply step h5; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h832, h375, hSh, hD, hVn, hCn] at r; rw [hV, hC]; grind
  · apply step h6; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h750, h375, h250, hSh, hD, hVn, hBn] at r; rw [hV, hB]; grind
  · apply step h7; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h832, h375, h250, hSh, hD, hVn, hCn] at r; rw [hV, hC]; grind
  · apply step h8; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, hSh, hD, hVn, hCn, hDn] at r; rw [hV, hC, hDd]; grind
  · apply step h9; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, h250, hSh, hD, hVn, hDn] at r; rw [hV, hDd]; grind
  · apply step h10; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, h832, hSh, hD, hVn, hBn, hCn] at r; rw [hV, hB, hC]; grind
  · apply step h11; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h750, hSh, hD, hBn] at r; rw [hB]; grind
  · apply step h12; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h750, h832, hSh, hD, hBn, hCn] at r; rw [hB, hC]; grind
  · apply step h13; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h832, h750, hSh, hD, hBn, hCn] at r; rw [hB, hC]; grind
  · apply step h14; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h832, hSh, hD, hCn] at r; rw [hC]; grind
  · apply step h15; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, h750, hSh, hD, hBn] at r; rw [hB]; grind
  · apply step h16; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, h832, hSh, hD, hBn, hCn] at r; rw [hB, hC]; grind
  · apply step h17; clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h375, h832, hSh, hD, hCn] at r; rw [hC]; grind

theorem high_a_const_all :
    (3 / 8 + V ≤ KHighQ + h (3 / 8)) ∧
    (2 * V ≤ KHighQ + 1 / 8 + h (1 / 4) + h (3 / 8)) ∧
    (1 + 2 * V ≤ KHighQ + h (1 / 2) + B) ∧
    (B ≤ KHighQ + 1 / 2 + h (1 / 4)) ∧
    (C ≤ KHighQ + (2000 - 3 * 168) / 1000 + h (832 / 1000)) ∧
    (1 ≤ 2 * KHighQ) := by
  have hc := high_a_rules_cert
  unfold checkHighAndARules at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h500 := h_at_1000 500 (by decide); have h250 := h_at_1000 250 (by decide)
  have h375 := h_at_1000 375 (by decide); have h832 := h_at_1000 832 (by decide)
  rw [show ((500 : Nat) : Rat) / 1000 = 1 / 2 by grind] at h500
  rw [show ((250 : Nat) : Rat) / 1000 = 1 / 4 by grind] at h250
  rw [show ((375 : Nat) : Rat) / 1000 = 3 / 8 by grind] at h375
  generalize hTree.evalFrac 500 1000 = e500 at h500 hc
  generalize hTree.evalFrac 250 1000 = e250 at h250 hc
  generalize hTree.evalFrac 375 1000 = e375 at h375 hc
  generalize hTree.evalFrac 832 1000 = e832 at h832 hc
  obtain ⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  have hSh : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hD : (D : Rat) = 131072 := by unfold D; decide
  have hV : V = 1400002 / 1000000 := by unfold V Vn Vd; grind
  have hB : B = 1882990 / 1000000 := by unfold B Bn Vd; grind
  have hC : C = 2567980 / 1000000 := by unfold C Cn Vd; grind
  have hKH : KHighQ = 652075 / 1000000 := by unfold KHighQ KHigh Vd; grind
  have hVn : (Vn : Rat) = 1400002 := by unfold Vn; decide
  have hBn : (Bn : Rat) = 1882990 := by unfold Bn; decide
  have hCn : (Cn : Rat) = 2567980 := by unfold Cn; decide
  have hKn : (KHigh : Rat) = 652075 := by unfold KHigh; decide
  have toR : ∀ {a b : Nat}, a ≤ b → (a : Rat) ≤ (b : Rat) := fun h => Rat.natCast_le_natCast.mpr h
  have step : ∀ {a b : Nat} {lhs rhs : Rat}, a ≤ b →
      ((a : Rat) ≤ (b : Rat) → lhs * (1000 * 1000000000 * 131072) ≤ rhs * (1000 * 1000000000 * 131072)) →
      lhs ≤ rhs := fun hab imp => scaled_const_le (by rw [hSh, hD]; exact imp (toR hab))
  rw [hSh, hD] at h500 h250 h375 h832
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply step h1; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h375, hSh, hD, hVn, hKn] at r; rw [hV, hKH]; grind
  · apply step h2; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h250, h375, hSh, hD, hVn, hKn] at r; rw [hV, hKH]; grind
  · apply step h3; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h500, hSh, hD, hVn, hBn, hKn] at r; rw [hV, hB, hKH]; grind
  · apply step h4; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h250, hSh, hD, hBn, hKn] at r; rw [hB, hKH]; grind
  · apply step h5; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_add, Rat.natCast_mul, h832, hSh, hD, hCn, hKn] at r; rw [hC, hKH]; grind
  · apply step h6; clear h1 h2 h3 h4 h5 h6; intro r; simp only [Rat.natCast_mul, hSh, hD, hKn] at r; rw [hKH]; grind

private theorem knot_pair_mem_of_seg : ∀ (segs : List Seg), checkSegsChain segs = true →
    ∀ s ∈ segs, (s.1, s.2.2.1) ∈ segs.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] ∧
                (s.2.1, s.2.2.2.1) ∈ segs.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] := by
  intro segs; induction segs with
  | nil => intro _ _ hs; cases hs
  | cons u us ih =>
    intro hch s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · refine ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_self ..)), ?_⟩
      cases us with
      | nil =>
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
        rcases s with ⟨a, b, y0, y1, m⟩; simp only at hch ⊢; rw [hch.1, hch.2]; simp
      | cons v vs =>
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
        apply List.mem_append_left
        have hmem : (v.1, v.2.2.1) ∈ (s :: v :: vs).map (fun x => (x.1, x.2.2.1)) :=
          List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases s with ⟨a, b, y0, y1, m⟩; rcases v with ⟨a2, b2, y0', y1', m2⟩
        simp only at hch hmem ⊢; rw [hch.1.1.1, hch.1.1.2]; exact hmem
    · have hch' : checkSegsChain us = true := by cases us with | nil => cases hs' | cons v vs => simp only [checkSegsChain, Bool.and_eq_true] at hch; exact hch.2
      have ⟨h1, h2⟩ := ih hch' s hs'
      have lift : ∀ x, x ∈ us.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] → x ∈ (u :: us).map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] := fun x hx => by
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · left; right; exact h
        · right; exact h
      exact ⟨lift _ h1, lift _ h2⟩

theorem seg_endpoints_in_knotList {s : Seg} (hs : s ∈ hTree.toSegs) :
    (s.1, s.2.2.1) ∈ knotList ∧ (s.2.1, s.2.2.2.1) ∈ knotList := by
  have hk := knot_list_cert; unfold checkKnotList at hk; simp only [beq_iff_eq] at hk
  have hch : checkSegsChain hTree.toSegs = true := by
    have htp := tree_props_cert; unfold checkTreeProps at htp
    revert htp; generalize hTree.toSegs = segs; intro htp
    cases segs with | nil => simp at htp | cons s0 rest => simp only [Bool.and_eq_true] at htp; exact htp.2.1.2
  rw [hk]; exact knot_pair_mem_of_seg hTree.toSegs hch s hs

private theorem segs_half_side_cert :
    hTree.toSegs.all (fun s => decide (s.2.1 ≤ 65536 ∨ 65536 ≤ s.1)) = true := by decide +kernel

theorem seg_half_side {s : Seg} (hs : s ∈ hTree.toSegs) : s.2.1 ≤ 65536 ∨ 65536 ≤ s.1 := by
  have := List.all_eq_true.mp segs_half_side_cert s hs; exact of_decide_eq_true this

/-- Every `p ∈ [0, 1]` lies in an interval `[mLo / meshDen, mHi / meshDen]` with both endpoints in `meshList`,
    contained inside one `hTree` segment and one `sShift` segment (and one side of `1/2`). -/
theorem exists_mesh_interval {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (mLo mHi : Nat) (seg : Seg) (k : Nat),
      mLo ∈ meshList ∧ mHi ∈ meshList ∧ mLo ≤ mHi ∧ mHi ≤ meshDen ∧
      seg ∈ hTree.toSegs ∧ k < 20 ∧
      (mLo : Rat) / (meshDen : Rat) ≤ p ∧ p ≤ (mHi : Rat) / (meshDen : Rat) ∧
      ∀ x : Rat, (mLo : Rat) / (meshDen : Rat) ≤ x → x ≤ (mHi : Rat) / (meshDen : Rat) →
        (seg.1 : Rat) ≤ x * (D : Rat) ∧ x * (D : Rat) ≤ (seg.2.1 : Rat) ∧
        (k : Rat) ≤ 20 * x ∧ 20 * x ≤ ((k + 1 : Nat) : Rat) := by
  have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
  have ⟨seg, hseg, hlo1, hhi1, _⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf
    (by have := rat_mul_nonneg hp0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDnn; grind)
  obtain ⟨k, hk, hlo2, hhi2⟩ := exists_s_seg hp0 hp1
  let a1 := 5 * seg.1; let b1 := 5 * seg.2.1
  let a2 := k * (meshDen / 20); let b2 := (k + 1) * (meshDen / 20)
  have hmd : meshDen = 5 * D := rfl
  have hmd20 : 20 * (meshDen / 20) = meshDen := by unfold meshDen D; decide
  have hmd_pos : (0 : Rat) < (meshDen : Rat) := by unfold meshDen D; decide
  have hD_val : (D : Rat) = 131072 := by unfold D; decide
  have hmd_val : (meshDen : Rat) = 655360 := by unfold meshDen D; decide
  have hdiv_val : ((meshDen / 20 : Nat) : Rat) = 32768 := by unfold meshDen D; decide
  have hval := toSegs_valid hTree 0 D tree_wf seg hseg
  have ⟨hk1, hk2⟩ := seg_endpoints_in_knotList hseg
  have ha1_mem : a1 ∈ meshList := List.mem_append_left _ (List.mem_map.mpr ⟨(seg.1, seg.2.2.1), hk1, rfl⟩)
  have hb1_mem : b1 ∈ meshList := List.mem_append_left _ (List.mem_map.mpr ⟨(seg.2.1, seg.2.2.2.1), hk2, rfl⟩)
  have ha2_mem : a2 ∈ meshList := List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
  have hb2_mem : b2 ∈ meshList := List.mem_append_right _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
  let mLo := max a1 a2; let mHi := min b1 b2
  have hmLo_mem : mLo ∈ meshList := by by_cases h : a1 ≤ a2 <;> simp [mLo, Nat.max_def, h, ha1_mem, ha2_mem]
  have hmHi_mem : mHi ∈ meshList := by by_cases h : b1 ≤ b2 <;> simp [mHi, Nat.min_def, h, hb1_mem, hb2_mem]
  have ha1_le : (a1 : Rat) ≤ p * (meshDen : Rat) := by simp only [a1, Rat.natCast_mul]; rw [hmd_val]; rw [hD_val] at hlo1; grind
  have ha2_le : (a2 : Rat) ≤ p * (meshDen : Rat) := by simp only [a2, Rat.natCast_mul]; rw [hmd_val, hdiv_val]; grind
  have hb1_ge : p * (meshDen : Rat) ≤ (b1 : Rat) := by simp only [b1, Rat.natCast_mul]; rw [hmd_val]; rw [hD_val] at hhi1; grind
  have hb2_ge : p * (meshDen : Rat) ≤ (b2 : Rat) := by simp only [b2, Rat.natCast_mul]; rw [hmd_val, hdiv_val]; grind
  have hmLo_le : (mLo : Rat) ≤ p * (meshDen : Rat) := by by_cases h : a1 ≤ a2 <;> simp [mLo, Nat.max_def, h] <;> grind
  have hmHi_ge : p * (meshDen : Rat) ≤ (mHi : Rat) := by by_cases h : b1 ≤ b2 <;> simp [mHi, Nat.min_def, h] <;> grind
  have hlo_hi : mLo ≤ mHi := Rat.natCast_le_natCast.mp (by grind)
  have hhi_md : mHi ≤ meshDen := by
    have : b1 ≤ meshDen := by have := hval.2.2; unfold meshDen; omega
    omega
  refine ⟨mLo, mHi, seg, k, hmLo_mem, hmHi_mem, hlo_hi, hhi_md, hseg, hk, ?_, ?_, ?_⟩
  · have hdiv := rat_div_nonneg (show 0 ≤ p * (meshDen : Rat) - (mLo : Rat) by grind) hmd_pos
    have hre : (p * (meshDen : Rat) - (mLo : Rat)) / (meshDen : Rat) = p - (mLo : Rat) / (meshDen : Rat) := by
      apply rat_mul_right_cancel (show (meshDen : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (mLo : Rat)) (show (meshDen : Rat) ≠ 0 by grind); grind
    grind
  · have hdiv := rat_div_nonneg (show 0 ≤ (mHi : Rat) - p * (meshDen : Rat) by grind) hmd_pos
    have hre : ((mHi : Rat) - p * (meshDen : Rat)) / (meshDen : Rat) = (mHi : Rat) / (meshDen : Rat) - p := by
      apply rat_mul_right_cancel (show (meshDen : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (mHi : Rat)) (show (meshDen : Rat) ≠ 0 by grind); grind
    grind
  · intro x hx1 hx2
    have h1 := rat_mul_nonneg (show 0 ≤ x - (mLo : Rat) / (meshDen : Rat) by grind) (show 0 ≤ (meshDen : Rat) by grind)
    have h2 := rat_mul_nonneg (show 0 ≤ (mHi : Rat) / (meshDen : Rat) - x by grind) (show 0 ≤ (meshDen : Rat) by grind)
    have hc1 := Rat.div_mul_cancel (a := (mLo : Rat)) (show (meshDen : Rat) ≠ 0 by grind)
    have hc2 := Rat.div_mul_cancel (a := (mHi : Rat)) (show (meshDen : Rat) ≠ 0 by grind)
    have hx_lo : (mLo : Rat) ≤ x * (meshDen : Rat) := by
      have : (x - (mLo : Rat) / (meshDen : Rat)) * (meshDen : Rat) = x * (meshDen : Rat) - (mLo : Rat) := by grind
      grind
    have hx_hi : x * (meshDen : Rat) ≤ (mHi : Rat) := by
      have : ((mHi : Rat) / (meshDen : Rat) - x) * (meshDen : Rat) = (mHi : Rat) - x * (meshDen : Rat) := by grind
      grind
    have ha1' : 5 * (seg.1 : Rat) ≤ (mLo : Rat) := by have := Rat.natCast_le_natCast.mpr (show 5 * seg.1 ≤ mLo from Nat.le_max_left _ _); simpa [Rat.natCast_mul] using this
    have ha2' : (k : Rat) * ((meshDen / 20 : Nat) : Rat) ≤ (mLo : Rat) := by have := Rat.natCast_le_natCast.mpr (show k * (meshDen / 20) ≤ mLo from Nat.le_max_right _ _); simpa [Rat.natCast_mul] using this
    have hb1' : (mHi : Rat) ≤ 5 * (seg.2.1 : Rat) := by have := Rat.natCast_le_natCast.mpr (show mHi ≤ 5 * seg.2.1 from Nat.min_le_left _ _); simpa [Rat.natCast_mul] using this
    have hb2' : (mHi : Rat) ≤ ((k + 1 : Nat) : Rat) * ((meshDen / 20 : Nat) : Rat) := by have := Rat.natCast_le_natCast.mpr (show mHi ≤ (k + 1) * (meshDen / 20) from Nat.min_le_right _ _); simpa [Rat.natCast_mul] using this
    rw [hmd_val] at hx_lo hx_hi; rw [hdiv_val] at ha2' hb2'; rw [hD_val]
    exact ⟨by grind, by grind, by grind, by grind⟩

end SplitPriceSpline1D
