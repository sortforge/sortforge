module

public import PolarSweepTreeNet

/-!
# `PolarSweepTreeBound`: Predicted Bins & Template Disagreement Bound on `Bern(p)^{2^d}`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines the uniform root CDF `unifCDF`, the predicted bin `stopBin`, and proves
`treeNet_bern_disagree_le`: for every `p ∈ [0, 1]`, there exists a threshold `j < K` such that
the expected Hamming distance on `Bern(p)^{2^d}` between `applyCEs (buildTreeNet K d (unifCDF K))`
and the template `w ↦ decide (j ≤ predBin w)` is at most `4 * 2^d / K`.
-/

@[expose] public section

namespace PolarSweepTreeBound

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase PolarSweepTreeVar PolarSweepTreeQ PolarSweepTreeEnt PolarSweepTreeTail PolarSweepTreeScore PolarSweepBern PolarSweepTreeNet

def unifCDF (K : Nat) (i : Nat) : Rat := (i : Rat) / (K : Rat)

theorem isCDF_unifCDF {K : Nat} (hK : 0 < K) : IsCDF K (unifCDF K) := by
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  refine ⟨by unfold unifCDF; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind,
          by unfold unifCDF; rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)],
          fun i _ => ?_⟩
  unfold unifCDF; exact rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr (by omega)) hKp

def stopBin (K : Nat) (F : Nat → Rat) : Nat :=
  ((List.range K).find? fun j => decide (F j ≤ 1 / (K : Rat) ∧ 1 - F (j + 1) ≤ 1 / (K : Rat))).getD 0

theorem stopBin_spec {K : Nat} {F : Nat → Rat} (hstop : stopPred K F = true) :
    stopBin K F < K ∧ F (stopBin K F) ≤ 1 / (K : Rat) ∧ 1 - F (stopBin K F + 1) ≤ 1 / (K : Rat) := by
  unfold stopBin
  cases hf : (List.range K).find? fun j => decide (F j ≤ 1 / (K : Rat) ∧ 1 - F (j + 1) ≤ 1 / (K : Rat)) with
  | none =>
    rcases List.any_eq_true.mp hstop with ⟨j, hj, hjp⟩
    exact absurd (List.find?_eq_none.mp hf j hj) (by simp [hjp])
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hjp := List.find?_some hf; simp only [decide_eq_true_eq] at hjp
    exact ⟨hj, hjp.1, hjp.2⟩

theorem exists_bin_for_prob {K : Nat} (hK : 0 < K) {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ j < K, unifCDF K j ≤ p ∧ p ≤ unifCDF K (j + 1) := by
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  suffices ∀ n : Nat, 0 < n → ∀ q : Rat, 0 ≤ q → q ≤ (n : Rat) → ∃ j < n, (j : Rat) ≤ q ∧ q ≤ ((j + 1 : Nat) : Rat) by
    obtain ⟨j, hj, h1, h2⟩ := this K hK (p * (K : Rat)) (rat_mul_nonneg hp0 (by grind))
      (by have := rat_mul_le_mul_of_nonneg_right hp1 (by grind : (0 : Rat) ≤ (K : Rat)); grind)
    refine ⟨j, hj, ?_, ?_⟩
    · unfold unifCDF; exact (rat_div_le_iff hKp).mpr h1
    · unfold unifCDF; exact (rat_le_div_iff hKp).mpr h2
  intro n hn; induction n with
  | zero => omega
  | succ r ih =>
    intro q hq0 hq1
    by_cases hr : r = 0
    · subst hr; exact ⟨0, by omega, hq0, hq1⟩
    · by_cases hqr : q ≤ (r : Rat)
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) q hq0 hqr; exact ⟨j, by omega, h1, h2⟩
      · exact ⟨r, by omega, by grind, hq1⟩

theorem treeNet_bern_disagree_le {m h K d : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (hK : K = 2 ^ h)
    (hd : d = 8 * 2 ^ m * (h + 1))
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2)
    (hp_lt : ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288) < 4 * ((2 ^ m : Nat) : Rat))
    {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let F0 := unifCDF K
    let net := buildTreeNet K d F0
    let pred : Nat → Nat := fun w => stopBin K (leafCDF K d F0 w)
    ∃ j < K, bernExpect (2 ^ d) p (fun x =>
      sumRange (2 ^ d) (fun w => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)) ≤
      4 * ((2 ^ d : Nat) : Rat) / (K : Rat) := by
  intro F0 net pred
  have hKpos : 0 < K := by rw [hK]; exact Nat.pow_pos (by decide)
  have hK4 : 4 ≤ K := by rw [hK]; exact Nat.le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hh4)
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hKpos
  have hF0 : IsCDF K F0 := isCDF_unifCDF hKpos
  obtain ⟨j, hj, hp_lo, hp_hi⟩ := exists_bin_for_prob hKpos hp0 hp1
  refine ⟨j, hj, ?_⟩
  have hswap : bernExpect (2 ^ d) p (fun x =>
      sumRange (2 ^ d) (fun w => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)) =
      sumRange (2 ^ d) (fun w => bernExpect (2 ^ d) p (fun x =>
        if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)) := by
    suffices ∀ N, bernExpect (2 ^ d) p (fun x => sumRange N (fun w => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)) =
        sumRange N (fun w => bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)) from this (2 ^ d)
    intro N; induction N with
    | zero => simp only [sumRange]; exact bernExpect_const _ _ 0
    | succ k ih => simp only [sumRange, bernExpect_add, ih]
  rw [hswap]
  have hterm : ∀ w, w < 2 ^ d →
      bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0) ≤
        (if stopPred K (leafCDF K d F0 w) then (0 : Rat) else 1) +
        (if stopPred K (leafCDF K d F0 w) && decide (pred w = j) then (1 : Rat) else 0) +
        1 / (K : Rat) := fun w hw => by
    have hbd1 : bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0) ≤ 1 := by
      calc bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != decide (j ≤ pred w) then (1 : Rat) else 0)
          ≤ bernExpect (2 ^ d) p (fun _ => (1 : Rat)) :=
            bernExpect_mono hp0 hp1 fun x => by
              cases (applyCEs net (extWord x) w != decide (j ≤ pred w))
              · simp only [Bool.false_eq_true, ↓reduceIte]; grind
              · simp only [↓reduceIte]; exact Rat.le_refl
        _ = 1 := bernExpect_const (2 ^ d) p 1
    have hinv_nn : (0 : Rat) ≤ 1 / (K : Rat) := rat_div_nonneg (by grind) hKp
    cases hst : stopPred K (leafCDF K d F0 w)
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; grind
    · simp only [↓reduceIte, Bool.true_and]
      by_cases hpj : pred w = j
      · simp only [decide_eq_true hpj, ↓reduceIte]; grind
      · simp only [decide_eq_false hpj, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
        have ⟨hpk, hlo, hhi⟩ := stopBin_spec hst
        have hG : IsCDF K (leafCDF K d F0 w) := isCDF_leafCDF K d hF0 w
        have hmonoG : ∀ a b, a ≤ b → b ≤ K → leafCDF K d F0 w a ≤ leafCDF K d F0 w b := fun a b hab hb => by
          induction b with
          | zero => rw [show a = 0 by omega]; exact Rat.le_refl
          | succ k ih =>
            by_cases hak : a = k + 1
            · rw [hak]; exact Rat.le_refl
            · exact Rat.le_trans (ih (by omega) (by omega)) (hG.2.2 k (by omega))
        have hmarg := buildTreeNet_marginal K d F0 w hw p
        by_cases hlt : pred w < j
        · have hdec : decide (j ≤ pred w) = false := decide_eq_false (by omega)
          have hprob : bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != false then (1 : Rat) else 0) =
              1 - leafProb K d F0 w p := by
            calc bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != false then (1 : Rat) else 0)
                = bernExpect (2 ^ d) p (fun x => (1 : Rat) - (if applyCEs net (extWord x) w then (0 : Rat) else 1)) :=
                  bernExpect_congr fun x => by cases applyCEs net (extWord x) w <;> simp <;> grind
              _ = bernExpect (2 ^ d) p (fun _ => (1 : Rat)) -
                  bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w then (0 : Rat) else 1) := bernExpect_sub ..
              _ = 1 - leafProb K d F0 w p := by rw [bernExpect_const, hmarg]
          rw [hdec, hprob]
          have h1 := leafProb_mono K d F0 w (isCDF_bounds hF0 j (by omega)).1 hp_lo hp1
          rw [leafProb_at_root] at h1
          have h2 := hmonoG (pred w + 1) j (by omega) (by omega)
          grind
        · have hdec : decide (j ≤ pred w) = true := decide_eq_true (by omega)
          have hprob : bernExpect (2 ^ d) p (fun x => if applyCEs net (extWord x) w != true then (1 : Rat) else 0) =
              leafProb K d F0 w p := by
            rw [← hmarg]; exact bernExpect_congr fun x => by cases applyCEs net (extWord x) w <;> simp
          rw [hdec, hprob]
          have h1 := leafProb_mono K d F0 w hp0 hp_hi (isCDF_bounds hF0 (j + 1) (by omega)).2
          rw [leafProb_at_root] at h1
          have h2 := hmonoG (j + 1) (pred w) (by dsimp only [pred] at *; omega) (by dsimp only [pred] at *; omega)
          grind
  have hsum := sumRange_mono (2 ^ d) _ _ hterm
  rw [sumRange_add, sumRange_add, sumRange_const] at hsum
  have hunf : sumRange (2 ^ d) (fun w => if stopPred K (leafCDF K d F0 w) then (0 : Rat) else 1) ≤
      ((2 ^ d : Nat) : Rat) / (K : Rat) := by
    rw [sum_leafUnfinished_eq, hd]
    have htail := depth_tail_le hh4 hhm hK hln2_gt hln2_le hp_lt hF0
    have hle : 1 / ((2 ^ (h + 1) : Nat) : Rat) ≤ 1 / (K : Rat) := by
      rw [hK]; exact rat_div_le_div_of_nonneg_left (by grind) (rat_natCast_pos (Nat.pow_pos (by decide)))
        (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans htail hle) (rat_natCast_nonneg (2 ^ (8 * 2 ^ m * (h + 1))))
    rw [show ((2 ^ (8 * 2 ^ m * (h + 1)) : Nat) : Rat) * (1 / (K : Rat)) = ((2 ^ (8 * 2 ^ m * (h + 1)) : Nat) : Rat) / (K : Rat) by
      rw [Rat.div_def, Rat.div_def]; grind] at this
    exact this
  have hbin : sumRange (2 ^ d) (fun w => if stopPred K (leafCDF K d F0 w) && decide (pred w = j) then (1 : Rat) else 0) ≤
      2 * ((2 ^ d : Nat) : Rat) / (K : Rat) := by
    have hhalf : (1 / 2 : Rat) * sumRange (2 ^ d) (fun w => if stopPred K (leafCDF K d F0 w) && decide (pred w = j) then (1 : Rat) else 0) ≤
        sumRange (2 ^ d) (fun w => leafCDF K d F0 w (j + 1) - leafCDF K d F0 w j) := by
      rw [← sumRange_smul]; refine sumRange_mono (2 ^ d) _ _ fun w _ => ?_
      have hG := isCDF_leafCDF K d hF0 w
      cases hst : stopPred K (leafCDF K d F0 w)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; have := hG.2.2 j hj; grind
      · by_cases hpj : pred w = j
        · simp only [Bool.true_and, decide_eq_true hpj, ↓reduceIte, Rat.mul_one]
          have ⟨_, hlo, hhi⟩ := stopBin_spec hst
          have hlo' : leafCDF K d F0 w j ≤ 1 / (K : Rat) := hpj ▸ hlo
          have hhi' : 1 - leafCDF K d F0 w (j + 1) ≤ 1 / (K : Rat) := hpj ▸ hhi
          have hinv4 : 1 / (K : Rat) ≤ 1 / 4 := rat_div_le_div_of_nonneg_left (by grind) (by grind) (Rat.natCast_le_natCast.mpr hK4)
          grind
        · simp only [Bool.true_and, decide_eq_false hpj, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; have := hG.2.2 j hj; grind
    rw [sumRange_sub, sum_leafCDF_eq, sum_leafCDF_eq] at hhalf
    have hdiff : ((2 ^ d : Nat) : Rat) * F0 (j + 1) - ((2 ^ d : Nat) : Rat) * F0 j = ((2 ^ d : Nat) : Rat) / (K : Rat) := by
      have hfac : ((2 ^ d : Nat) : Rat) * F0 (j + 1) - ((2 ^ d : Nat) : Rat) * F0 j = ((2 ^ d : Nat) : Rat) * (F0 (j + 1) - F0 j) := by grind
      rw [hfac]; dsimp only [F0]; unfold unifCDF
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl, rat_div_sub_div,
          show (j : Rat) + 1 - (j : Rat) = 1 by grind, Rat.div_def, Rat.div_def]; grind
    rw [hdiff] at hhalf; grind
  have hlast : ((2 ^ d : Nat) : Rat) * (1 / (K : Rat)) = ((2 ^ d : Nat) : Rat) / (K : Rat) := by
    rw [Rat.div_def, Rat.div_def]; grind
  grind

end PolarSweepTreeBound

end
