module

public import SubtreeBudgetLog

/-!
# `SubtreeBudgetAtanh`: Exact 6-Term `atanh` Bounds from `DarbouxLog`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves `atanhPoly_le_ln` and `ln_le_atanhPoly_add` on `0 ≤ y ≤ 1/3` directly from
`DarbouxLog.intInv` and `DarbouxLog.sumRange_pow_bounds`.
-/

@[expose] public section

namespace SubtreeBudgetAtanh

open DarbouxLog SubtreeBudgetLog

/-- 6-term `2 atanh(y)` partial sum: `2 (y + y^3/3 + ... + y^11/11)`. -/
def atanhPoly (y : Rat) : Rat :=
  2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7 + y ^ 9 / 9 + y ^ 11 / 11)

private theorem darbouxHi_one_sub_eq {y : Rat} (hy0 : 0 ≤ y) (hy1 : y < 1) {M : Nat} (hM : 0 < M) :
    darbouxHi (1 - y) 1 M =
      sumRange M (fun i => (y / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * y / (M : Rat))) := by
  have hpos : 0 < 1 - y := by grind
  rw [← sumRange_rev M (fun i => (y / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * y / (M : Rat)))]
  unfold darbouxHi
  refine sumRange_congr M _ _ fun j hj => ?_
  have hidx : M - 1 - j + 1 = M - j := by omega
  rw [hidx]
  have hMj : ((M - j : Nat) : Rat) = (M : Rat) - (j : Rat) := by
    have hadd : M - j + j = M := Nat.sub_add_cancel (by omega)
    have := congrArg (fun n : Nat => (n : Rat)) hadd
    rw [Rat.natCast_add] at this; grind
  rw [show 1 - (1 - y) = y by grind, hMj]
  have hden : 1 - ((M : Rat) - (j : Rat)) * y / (M : Rat) =
      ((M : Rat) * (1 - y) + (j : Rat) * y) / (M : Rat) := by
    have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
      rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by have := rat_natCast_pos hM; grind)]
    rw [h1, rat_div_sub_div]; congr 1; grind
  rw [hden]
  have hdpos : 0 < (M : Rat) * (1 - y) + (j : Rat) * y := by
    have := darboux_denom_pos hpos (by grind : 1 - y ≤ 1) hM j
    simpa [show 1 - (1 - y) = y by grind] using this
  exact (rat_div_div_cancel (by have := rat_natCast_pos hM; grind) (by grind)).symm

private theorem darbouxLo_one_sub_eq {y : Rat} (hy0 : 0 ≤ y) (hy1 : y < 1) {M : Nat} (hM : 0 < M) :
    darbouxLo (1 - y) 1 M =
      sumRange M (fun i => (y / (M : Rat)) / (1 - (i : Rat) * y / (M : Rat))) := by
  have hpos : 0 < 1 - y := by grind
  rw [← sumRange_rev M (fun i => (y / (M : Rat)) / (1 - (i : Rat) * y / (M : Rat)))]
  unfold darbouxLo
  refine sumRange_congr M _ _ fun j hj => ?_
  have hMj : ((M - 1 - j : Nat) : Rat) = (M : Rat) - ((j + 1 : Nat) : Rat) := by
    have hadd : M - 1 - j + (j + 1) = M := by omega
    have := congrArg (fun n : Nat => (n : Rat)) hadd
    rw [Rat.natCast_add] at this; grind
  rw [show 1 - (1 - y) = y by grind, hMj]
  have hden : 1 - ((M : Rat) - ((j + 1 : Nat) : Rat)) * y / (M : Rat) =
      ((M : Rat) * (1 - y) + ((j + 1 : Nat) : Rat) * y) / (M : Rat) := by
    have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
      rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by have := rat_natCast_pos hM; grind)]
    rw [h1, rat_div_sub_div]; congr 1; grind
  rw [hden]
  have hdpos : 0 < (M : Rat) * (1 - y) + ((j + 1 : Nat) : Rat) * y := by
    have := darboux_denom_pos hpos (by grind : 1 - y ≤ 1) hM (j + 1)
    simpa [show 1 - (1 - y) = y by grind] using this
  exact (rat_div_div_cancel (by have := rat_natCast_pos hM; grind) (by grind)).symm

private theorem darbouxLo_one_add_eq {y : Rat} (hy0 : 0 ≤ y) {M : Nat} (hM : 0 < M) :
    darbouxLo 1 (1 + y) M =
      sumRange M (fun i => (y / (M : Rat)) / (1 + ((i + 1 : Nat) : Rat) * y / (M : Rat))) := by
  unfold darbouxLo
  refine sumRange_congr M _ _ fun j _ => ?_
  rw [show 1 + y - 1 = y by grind]
  have hden : 1 + ((j + 1 : Nat) : Rat) * y / (M : Rat) =
      ((M : Rat) * 1 + ((j + 1 : Nat) : Rat) * y) / (M : Rat) := by
    have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
      rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by have := rat_natCast_pos hM; grind)]
    rw [h1, rat_div_add_div]; congr 1; grind
  rw [hden]
  have hdpos : 0 < (M : Rat) * 1 + ((j + 1 : Nat) : Rat) * y := by
    have := darboux_denom_pos (by grind : (0 : Rat) < 1) (by grind : 1 ≤ 1 + y) hM (j + 1)
    simpa [show 1 + y - 1 = y by grind] using this
  exact (rat_div_div_cancel (by have := rat_natCast_pos hM; grind) (by grind)).symm

private theorem darbouxHi_one_add_eq {y : Rat} (hy0 : 0 ≤ y) {M : Nat} (hM : 0 < M) :
    darbouxHi 1 (1 + y) M =
      sumRange M (fun i => (y / (M : Rat)) / (1 + (i : Rat) * y / (M : Rat))) := by
  unfold darbouxHi
  refine sumRange_congr M _ _ fun j _ => ?_
  rw [show 1 + y - 1 = y by grind]
  have hden : 1 + (j : Rat) * y / (M : Rat) =
      ((M : Rat) * 1 + (j : Rat) * y) / (M : Rat) := by
    have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
      rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by have := rat_natCast_pos hM; grind)]
    rw [h1, rat_div_add_div]; congr 1; grind
  rw [hden]
  have hdpos : 0 < (M : Rat) * 1 + (j : Rat) * y := by
    have := darboux_denom_pos (by grind : (0 : Rat) < 1) (by grind : 1 ≤ 1 + y) hM j
    simpa [show 1 + y - 1 = y by grind] using this
  exact (rat_div_div_cancel (by have := rat_natCast_pos hM; grind) (by grind)).symm

private theorem pair_inv_eq {c u : Rat} (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) :
    c / (1 - u) + c / (1 + u) = (2 * c) / (1 - u ^ 2) := by
  have h12 : 1 - u ^ 2 = (1 - u) * (1 + u) := by grind
  have hne : 1 - u ^ 2 ≠ 0 := by
    rw [h12]; intro h
    by_cases hu : 1 - u = 0
    · exact h1 hu
    · have := congrArg (fun x => (1 - u)⁻¹ * x) h
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel (1 - u) hu, Rat.one_mul, Rat.mul_zero] at this
      exact h2 this
  have hmul : (c / (1 - u) + c / (1 + u)) * (1 - u ^ 2) = 2 * c := by
    rw [h12, Rat.add_mul, ← Rat.mul_assoc, rat_div_mul_cancel h1,
        Rat.mul_comm (1 - u) (1 + u), ← Rat.mul_assoc, rat_div_mul_cancel h2]; grind
  have h3 := rat_div_mul_cancel (a := 2 * c) hne
  rw [← h3] at hmul
  have h4 := congrArg (fun x => x * (1 - u ^ 2)⁻¹) hmul
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel (1 - u ^ 2) hne] using h4

/-- Lower bound: `atanhPoly y ≤ ln ((1 + y) / (1 - y))` for `0 ≤ y ≤ 1/3`. -/
theorem atanhPoly_le_ln {y : Rat} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    QReal.ofRat (atanhPoly y) ≤ ln ((1 + y) / (1 - y)) := by
  by_cases hyz : y = 0
  · subst hyz
    rw [show ((1 + 0 : Rat) / (1 - 0)) = 1 by grind, ln_one]
    exact QReal.ofRat_le_ofRat.mpr (by unfold atanhPoly; grind)
  have hpos1 : 0 < 1 - y := by grind
  have hpos2 : 0 < 1 + y := by grind
  rw [ln_div hpos2 hpos1, QReal.sub_eq_add_neg, ln_of_ge_one (by grind : 1 ≤ 1 + y),
      ln_of_lt_one hpos1 (by grind), QReal.neg_neg]
  have hstep : ∀ M : Nat, 0 < M →
      atanhPoly y ≤ darbouxHi (1 - y) 1 M + darbouxLo 1 (1 + y) M := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    rw [darbouxHi_one_sub_eq hy0 (by grind) hM, darbouxLo_one_add_eq hy0 hM, ← sumRange_add]
    have hpoly :
        sumRange M (fun i =>
          let u := ((i + 1 : Nat) : Rat) * y / (M : Rat)
          (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10))) ≤
        sumRange M (fun i =>
          (y / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * y / (M : Rat)) +
          (y / (M : Rat)) / (1 + ((i + 1 : Nat) : Rat) * y / (M : Rat))) := by
      refine sumRange_mono M _ _ fun i hi => ?_
      let u := ((i + 1 : Nat) : Rat) * y / (M : Rat)
      change (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) ≤
        (y / (M : Rat)) / (1 - u) + (y / (M : Rat)) / (1 + u)
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) hy0) hMpos
      have hu_le : u ≤ y := by
        rw [rat_div_le_iff hMpos, Rat.mul_comm y (M : Rat)]
        exact rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hy0
      have h1u2 : 0 < 1 - u ^ 2 := by
        have := rat_mul_le_mul_of_nonneg_right (by grind : u ≤ 1 / 3) hu0
        have := Rat.mul_le_mul_of_nonneg_left (by grind : u ≤ 1 / 3) (by grind : (0 : Rat) ≤ 1 / 3)
        grind
      rw [pair_inv_eq (by grind) (by grind), rat_le_div_iff h1u2]
      have hgeom : (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) * (1 - u ^ 2) = 1 - u ^ 12 := by grind
      have hu12 : 0 ≤ u ^ 12 := rat_pow_nonneg hu0 12
      have hrew : (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) * (1 - u ^ 2) =
          (2 * (y / (M : Rat))) * (1 - u ^ 12) := by
        rw [show (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) * (1 - u ^ 2) =
            (2 * (y / (M : Rat))) * ((u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) * (1 - u ^ 2)) by grind, hgeom]
      rw [hrew]
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - u ^ 12 ≤ 1)
        (rat_mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_div_nonneg hy0 hMpos))
      simpa using this
    have hb0 := (sumRange_pow_bounds 0 hy0 hM).2
    have hb2 := (sumRange_pow_bounds 2 hy0 hM).2
    have hb4 := (sumRange_pow_bounds 4 hy0 hM).2
    have hb6 := (sumRange_pow_bounds 6 hy0 hM).2
    have hb8 := (sumRange_pow_bounds 8 hy0 hM).2
    have hb10 := (sumRange_pow_bounds 10 hy0 hM).2
    have hsplit :
        sumRange M (fun i =>
          let u := ((i + 1 : Nat) : Rat) * y / (M : Rat)
          (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10))) =
        2 * (sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 0) +
             sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 2) +
             sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 4) +
             sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 6) +
             sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 8) +
             sumRange M (fun i => (y / (M : Rat)) * (((i + 1 : Nat) : Rat) * y / (M : Rat)) ^ 10)) := by
      simp only [← sumRange_add, ← sumRange_smul]; congr 1; funext i; grind
    rw [hsplit] at hpoly; unfold atanhPoly; grind
  intro ε hε
  have hc : 0 ≤ (y * y) / ((1 - y) * (1 - y)) :=
    rat_div_nonneg (rat_mul_nonneg hy0 hy0) (rat_mul_pos hpos1 hpos1)
  obtain ⟨N, hNp, hNlt⟩ := rat_exists_div_lt hc hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.const, CSeq.add, darbouxCSeq]
  have h1 := hstep (n + 1) (Nat.succ_pos n)
  have h2 := darbouxHi_sub_darbouxLo_le hpos1 (by grind : 1 - y ≤ 1) (Nat.succ_pos n)
  rw [show 1 - (1 - y) = y by grind] at h2
  have hdiv : (y * y) / (((n + 1 : Nat) : Rat) * (1 - y) * (1 - y)) =
      ((y * y) / ((1 - y) * (1 - y))) / ((n + 1 : Nat) : Rat) := by
    rw [rat_div_div (by have := rat_mul_pos hpos1 hpos1; grind)
      (by have := rat_natCast_pos (Nat.succ_pos n); grind)]
    congr 1; grind
  have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNp)
    (Rat.natCast_le_natCast.mpr (by omega : N ≤ n + 1))
  grind

/-- Upper bound: `ln ((1 + y) / (1 - y)) ≤ atanhPoly y + y^13` for `0 ≤ y ≤ 1/3`. -/
theorem ln_le_atanhPoly_add {y : Rat} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    ln ((1 + y) / (1 - y)) ≤ QReal.ofRat (atanhPoly y + y ^ 13) := by
  by_cases hyz : y = 0
  · subst hyz
    rw [show ((1 + 0 : Rat) / (1 - 0)) = 1 by grind, ln_one]
    exact QReal.ofRat_le_ofRat.mpr (by unfold atanhPoly; grind)
  have hpos1 : 0 < 1 - y := by grind
  have hpos2 : 0 < 1 + y := by grind
  rw [ln_div hpos2 hpos1, QReal.sub_eq_add_neg, ln_of_ge_one (by grind : 1 ≤ 1 + y),
      ln_of_lt_one hpos1 (by grind), QReal.neg_neg]
  have hstep : ∀ M : Nat, 0 < M →
      darbouxLo (1 - y) 1 M + darbouxHi 1 (1 + y) M ≤ atanhPoly y + y ^ 13 := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    rw [darbouxLo_one_sub_eq hy0 (by grind) hM, darbouxHi_one_add_eq hy0 hM, ← sumRange_add]
    have hpoly :
        sumRange M (fun i =>
          (y / (M : Rat)) / (1 - (i : Rat) * y / (M : Rat)) +
          (y / (M : Rat)) / (1 + (i : Rat) * y / (M : Rat))) ≤
        sumRange M (fun i =>
          let u := (i : Rat) * y / (M : Rat)
          (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + (9 / 4) * u ^ 12)) := by
      refine sumRange_mono M _ _ fun i hi => ?_
      let u := (i : Rat) * y / (M : Rat)
      change (y / (M : Rat)) / (1 - u) + (y / (M : Rat)) / (1 + u) ≤
        (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + (9 / 4) * u ^ 12)
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) hy0) hMpos
      have hu_le : u ≤ y := by
        rw [rat_div_le_iff hMpos, Rat.mul_comm y (M : Rat)]
        exact rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hy0
      have h1u2 : (8 / 9 : Rat) ≤ 1 - u ^ 2 := by
        have := rat_mul_le_mul_of_nonneg_right (by grind : u ≤ 1 / 3) hu0
        have := Rat.mul_le_mul_of_nonneg_left (by grind : u ≤ 1 / 3) (by grind : (0 : Rat) ≤ 1 / 3)
        grind
      rw [pair_inv_eq (by grind) (by grind), rat_div_le_iff (by grind : 0 < 1 - u ^ 2)]
      have hgeom : (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) * (1 - u ^ 2) = 1 - u ^ 12 := by grind
      have hu12 : 0 ≤ u ^ 12 := rat_pow_nonneg hu0 12
      have htail : 2 * u ^ 12 ≤ (9 / 4 : Rat) * u ^ 12 * (1 - u ^ 2) := by
        have := Rat.mul_le_mul_of_nonneg_left h1u2 (rat_mul_nonneg (by grind : (0 : Rat) ≤ 9 / 4) hu12)
        grind
      have hinner : (2 : Rat) ≤
          (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + (9 / 4) * u ^ 12) * (1 - u ^ 2) := by
        have : (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + (9 / 4) * u ^ 12) * (1 - u ^ 2) =
            2 * (1 - u ^ 12) + (9 / 4) * u ^ 12 * (1 - u ^ 2) := by
          rw [Rat.add_mul, Rat.mul_assoc, hgeom]
        rw [this]; grind
      have := Rat.mul_le_mul_of_nonneg_left hinner (rat_div_nonneg hy0 hMpos)
      simpa [Rat.mul_assoc, Rat.mul_comm (2 : Rat)] using this
    have hb0 := (sumRange_pow_bounds 0 hy0 hM).1
    have hb2 := (sumRange_pow_bounds 2 hy0 hM).1
    have hb4 := (sumRange_pow_bounds 4 hy0 hM).1
    have hb6 := (sumRange_pow_bounds 6 hy0 hM).1
    have hb8 := (sumRange_pow_bounds 8 hy0 hM).1
    have hb10 := (sumRange_pow_bounds 10 hy0 hM).1
    have hb12 := (sumRange_pow_bounds 12 hy0 hM).1
    have hsplit :
        sumRange M (fun i =>
          let u := (i : Rat) * y / (M : Rat)
          (y / (M : Rat)) * (2 * (u ^ 0 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10) + (9 / 4) * u ^ 12)) =
        2 * (sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 0) +
             sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 2) +
             sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 4) +
             sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 6) +
             sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 8) +
             sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 10)) +
        (9 / 4) * sumRange M (fun i => (y / (M : Rat)) * ((i : Rat) * y / (M : Rat)) ^ 12) := by
      simp only [← sumRange_add, ← sumRange_smul]; congr 1; funext i; grind
    rw [hsplit] at hpoly
    have hy13 : 0 ≤ y ^ 13 := rat_pow_nonneg hy0 13
    unfold atanhPoly; grind
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simp only [CSeq.const, CSeq.add, darbouxCSeq]
  have h1 := hstep (n + 1) (Nat.succ_pos n)
  have h2 := darbouxLo_le_darbouxHi (by grind : (0 : Rat) < 1) (by grind : 1 ≤ 1 + y) (Nat.succ_pos n)
  grind

end SubtreeBudgetAtanh

end
