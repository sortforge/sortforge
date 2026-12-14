module

public import PolarSweepTreeTail

/-!
# `PolarSweepTreeScore`: Tail-Score Potential & Exponential Depth Tail (`polar_sweep.tex` Lemma 1)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines `nodeScore`, proves:
1. `sum_high_active_le`: `∑_{t < D} Pr[active ∧ max u > 31/32] ≤ 12 (m + 1) (1 + 2^19)`.
2. `expected_active_steps_le`: total expected active steps `≤ treePrice m h ln2Lo`.
3. `depth_tail_le`: at depth `d = 8 * 2^m * (h + 1)`, `Pr[active at d] ≤ 1 / 2^(h + 1)`.
-/

@[expose] public section

namespace PolarSweepTreeScore

open DarbouxLog SubtreeBudgetLog PolarSweepTreeVar PolarSweepTreeQ PolarSweepTreeEnt PolarSweepTreeTail

/-! ### Section 1: Node Score Potential & High-Mass Active Step Bound -/

def medBinIdx (K : Nat) (F : Nat → Rat) : Option Nat :=
  (List.range K).find? fun j => decide ((1 / 2 : Rat) < binMass F j)

def nodeScore (h K : Nat) (F : Nat → Rat) : QReal :=
  match medBinIdx K F with
  | some j => scoreTail h (F j) + scoreTail h (1 - F (j + 1))
  | none => 0

private theorem isCDF_mono {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) {a b : Nat} (hab : a ≤ b) (hb : b ≤ K) :
    F a ≤ F b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Rat.le_refl
  | succ k ih => by_cases hak : a = k + 1; · rw [hak]; exact Rat.le_refl
                 · exact Rat.le_trans (ih (by omega) (by omega)) (hF.2.2 k (by omega))

private theorem medBin_unique {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) {i j : Nat}
    (hi : i < K) (hj : j < K) (hmi : 1 / 2 < binMass F i) (hmj : 1 / 2 < binMass F j) : i = j :=
  Classical.byContradiction fun hne => by
    have haux : ∀ a b, a < b → b < K → 1 / 2 < binMass F a → 1 / 2 < binMass F b → False := fun a b hab hb ha' hb' => by
      have hmid := isCDF_mono hF (by omega : a + 1 ≤ b) (by omega)
      have ⟨ha0, _⟩ := isCDF_bounds hF a (by omega); have ⟨_, hb1⟩ := isCDF_bounds hF (b + 1) (by omega)
      unfold binMass at ha' hb'; grind
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact haux i j h hj hmi hmj
    · exact haux j i h hi hmj hmi

private theorem medBinIdx_eq_some {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) {j : Nat}
    (hj : j < K) (hm : 1 / 2 < binMass F j) : medBinIdx K F = some j := by
  unfold medBinIdx
  cases h : (List.range K).find? fun i => decide ((1 / 2 : Rat) < binMass F i) with
  | none =>
    have hfalse := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at hfalse; exact absurd hm hfalse
  | some i =>
    have hi_mem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hi_p := List.find?_some h; simp only [decide_eq_true_eq] at hi_p
    rw [medBin_unique hF hi_mem hj hi_p hm]

private theorem treeExpectStoppedQ_mono_act (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → QReal),
      IsCDF K F → (∀ s G, IsCDF K G → (s = false → stopPred K G = false) → f s G ≤ g s G) →
      treeExpectStoppedQ K t st F f ≤ treeExpectStoppedQ K t st F g
  | 0, st, F, _, _, hF, hfg => hfg _ F hF fun h => by cases st <;> cases hs : stopPred K F <;> simp_all
  | t + 1, st, F, f, g, hF, hfg => QReal.smul_le_smul_of_nonneg (by grind) (QReal.add_le_add
      (treeExpectStoppedQ_mono_act K t (st || stopPred K F) (childCDF false F) f g (isCDF_child hF false) hfg)
      (treeExpectStoppedQ_mono_act K t (st || stopPred K F) (childCDF true F) f g (isCDF_child hF true) hfg))

private theorem high_step_drift {m h K : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (hK : K = 2 ^ h)
    {G : Nat → Rat} (hG : IsCDF K G) (hstop : stopPred K G = false) (hbig : hasBigBin K G = true) :
    let M := ((2 * (m + 1) : Nat) : Rat) • ln 2
    let fz : Bool → (Nat → Rat) → QReal := fun s H => if s then M else nodeScore h K H
    (1 / 6 : Rat) • ln 2 ≤ (1 / 2 : Rat) • (fz (stopPred K (childCDF false G)) (childCDF false G) +
      fz (stopPred K (childCDF true G)) (childCDF true G)) - nodeScore h K G := by
  intro M fz
  rcases List.any_eq_true.mp hbig with ⟨j, hj, hbj⟩
  rw [List.mem_range] at hj; simp only [decide_eq_true_eq] at hbj
  let a := G j; let b := 1 - G (j + 1)
  have ⟨ha0, _⟩ := isCDF_bounds hG j (by omega); have ⟨_, hg1⟩ := isCDF_bounds hG (j + 1) (by omega)
  have hb0 : 0 ≤ b := by dsimp only [b]; grind
  have hab_lt : a + b < 1 / 32 := by dsimp only [a, b]; unfold binMass at hbj; grind
  have hG0_med : 1 / 2 < binMass (childCDF false G) j := by
    unfold binMass childCDF; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (2 * G (j + 1) - G (j + 1) * G (j + 1)) - (2 * G j - G j * G j) = 1 - (2 * a - a * a) - b * b := by dsimp only [a, b]; grind
    have ha2 : 0 ≤ a * a := rat_mul_nonneg ha0 ha0
    have hb2 : b * b ≤ (1 / 32) * (1 / 32) := by
      have := rat_mul_le_mul_of_nonneg_right (show b ≤ 1 / 32 by grind) hb0
      have := rat_mul_le_mul_of_nonneg_right (show b ≤ 1 / 32 by grind) (by grind : (0 : Rat) ≤ 1 / 32); grind
    rw [h1]; grind
  have hG1_med : 1 / 2 < binMass (childCDF true G) j := by
    unfold binMass childCDF; simp only [↓reduceIte]
    have h1 : G (j + 1) * G (j + 1) - G j * G j = 1 - a * a - (2 * b - b * b) := by dsimp only [a, b]; grind
    have hb2 : 0 ≤ b * b := rat_mul_nonneg hb0 hb0
    have ha2 : a * a ≤ (1 / 32) * (1 / 32) := by
      have := rat_mul_le_mul_of_nonneg_right (show a ≤ 1 / 32 by grind) ha0
      have := rat_mul_le_mul_of_nonneg_right (show a ≤ 1 / 32 by grind) (by grind : (0 : Rat) ≤ 1 / 32); grind
    rw [h1]; grind
  have hnode_le_M : ∀ H, IsCDF K H → nodeScore h K H ≤ M := fun H _ => by
    unfold nodeScore; cases medBinIdx K H with
    | none => rw [← QReal.smul_zero ((2 * (m + 1) : Nat) : Rat)]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg _) (ln_nonneg (by grind))
    | some k =>
      have hsum := QReal.add_le_add (scoreTail_bounds hh4 hhm (H k)).2 (scoreTail_bounds hh4 hhm (1 - H (k + 1))).2
      rwa [← QReal.add_smul, ← Rat.natCast_add, show (m + 1) + (m + 1) = 2 * (m + 1) by omega] at hsum
  have hfz_ge : ∀ side, nodeScore h K (childCDF side G) ≤ fz (stopPred K (childCDF side G)) (childCDF side G) := fun side => by
    dsimp only [fz]; cases stopPred K (childCDF side G)
    · exact QReal.le_refl _
    · exact hnode_le_M _ (isCDF_child hG side)
  have hS : nodeScore h K G = scoreTail h a + scoreTail h b := by
    unfold nodeScore; rw [medBinIdx_eq_some hG hj (by grind)]
  have hS0 : nodeScore h K (childCDF false G) = scoreTail h (2 * a - a * a) + scoreTail h (b * b) := by
    unfold nodeScore; rw [medBinIdx_eq_some (isCDF_child hG false) hj hG0_med]
    unfold childCDF; simp only [Bool.false_eq_true, ↓reduceIte]
    have : 1 - (2 * G (j + 1) - G (j + 1) * G (j + 1)) = b * b := by dsimp only [b]; grind
    rw [this]
  have hS1 : nodeScore h K (childCDF true G) = scoreTail h (a * a) + scoreTail h (2 * b - b * b) := by
    unfold nodeScore; rw [medBinIdx_eq_some (isCDF_child hG true) hj hG1_med]
    unfold childCDF; simp only [↓reduceIte]
    have : 1 - G (j + 1) * G (j + 1) = 2 * b - b * b := by dsimp only [b]; grind
    rw [this]
  have hnot_stop : 1 / (K : Rat) < a ∨ 1 / (K : Rat) < b := by
    have hfalse := List.any_eq_false.mp hstop j (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at hfalse; dsimp only [a, b]; grind
  have h2a_nn : 0 ≤ 2 * a - a * a := (isCDF_bounds (isCDF_child hG false) j (by omega)).1
  have h2b_nn : 0 ≤ 2 * b - b * b := by
    have := (isCDF_bounds (isCDF_child hG true) (j + 1) (by omega)).2; unfold childCDF at this; simp only [↓reduceIte] at this; dsimp only [b]; grind
  have ha_lt : a < 1 / 32 := by dsimp only [a, b] at hab_lt hb0 ⊢; grind
  have hb_lt : b < 1 / 32 := by dsimp only [a, b] at hab_lt ha0 ⊢; grind
  have h2a_le1 : 2 * a - a * a ≤ 1 := by have := rat_mul_nonneg ha0 ha0; grind
  have h2b_le1 : 2 * b - b * b ≤ 1 := by have := rat_mul_nonneg hb0 hb0; grind
  have hda := scoreTail_double hh4 ha0 ha_lt h2a_nn (by have := rat_mul_nonneg ha0 ha0; grind) h2a_le1
  have hdb := scoreTail_double hh4 hb0 hb_lt h2b_nn (by have := rat_mul_nonneg hb0 hb0; grind) h2b_le1
  have hma := scoreTail_anti hh4 (rat_mul_nonneg ha0 ha0) (show a * a ≤ a by have := rat_mul_le_mul_of_nonneg_right (show a ≤ 1 by grind) ha0; grind) (by grind)
  have hmb := scoreTail_anti hh4 (rat_mul_nonneg hb0 hb0) (show b * b ≤ b by have := rat_mul_le_mul_of_nonneg_right (show b ≤ 1 by grind) hb0; grind) (by grind)
  have hhalf_drift : (1 / 2 : Rat) • ln 2 - ln (5 / 4) ≤ (1 / 2 : Rat) • (nodeScore h K (childCDF false G) + nodeScore h K (childCDF true G)) - nodeScore h K G := by
    rw [hS, hS0, hS1]
    have hsum_ge : (scoreTail h a + scoreTail h b) + (scoreTail h a + scoreTail h b) + ln 2 - (2 : Rat) • ln (5 / 4) ≤
        (scoreTail h (2 * a - a * a) + scoreTail h (b * b)) + (scoreTail h (a * a) + scoreTail h (2 * b - b * b)) := by
      have h2l : (2 : Rat) • ln (5 / 4) = ln (5 / 4) + ln (5 / 4) := by rw [show (2 : Rat) = 1 + 1 by grind, QReal.add_smul, QReal.one_smul]
      rcases hnot_stop with hlt | hlt
      · have htot := QReal.add_le_add (QReal.add_le_add hda hmb) (QReal.add_le_add (scoreTail_sq hh4 (hK ▸ hlt) (by grind)) hdb)
        refine QReal.le_trans ?_ htot
        rw [show (scoreTail h a + scoreTail h b) + (scoreTail h a + scoreTail h b) + ln 2 - (2 : Rat) • ln (5 / 4) =
            (scoreTail h a - ln (5 / 4) + scoreTail h b) + (scoreTail h a + ln 2 + (scoreTail h b - ln (5 / 4))) by
          rw [h2l]; simp only [QReal.sub_eq_add_neg, QReal.neg_add]; ac_rfl]; exact QReal.le_refl _
      · have htot := QReal.add_le_add (QReal.add_le_add hda (scoreTail_sq hh4 (hK ▸ hlt) (by grind))) (QReal.add_le_add hma hdb)
        refine QReal.le_trans ?_ htot
        rw [show (scoreTail h a + scoreTail h b) + (scoreTail h a + scoreTail h b) + ln 2 - (2 : Rat) • ln (5 / 4) =
            (scoreTail h a - ln (5 / 4) + (scoreTail h b + ln 2)) + (scoreTail h a + (scoreTail h b - ln (5 / 4))) by
          rw [h2l]; simp only [QReal.sub_eq_add_neg, QReal.neg_add]; ac_rfl]; exact QReal.le_refl _
    have hsm := qreal_sub_le_sub (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) hsum_ge) (QReal.le_refl (scoreTail h a + scoreTail h b))
    refine QReal.le_trans ?_ hsm
    have hcancel : (1 / 2 : Rat) • ((scoreTail h a + scoreTail h b) + (scoreTail h a + scoreTail h b) + ln 2 - (2 : Rat) • ln (5 / 4)) -
        (scoreTail h a + scoreTail h b) = (1 / 2 : Rat) • ln 2 - ln (5 / 4) := by
      simp only [QReal.smul_sub, QReal.smul_add, QReal.smul_smul, show (1 / 2 : Rat) * 2 = 1 by grind, QReal.one_smul]
      have hd : ∀ x : QReal, (1 / 2 : Rat) • x + (1 / 2 : Rat) • x = x := fun x => by
        rw [← QReal.add_smul, show (1 / 2 : Rat) + 1 / 2 = 1 by grind, QReal.one_smul]
      have hre1 : ((1 / 2 : Rat) • scoreTail h a + (1 / 2 : Rat) • scoreTail h b) +
          ((1 / 2 : Rat) • scoreTail h a + (1 / 2 : Rat) • scoreTail h b) =
          ((1 / 2 : Rat) • scoreTail h a + (1 / 2 : Rat) • scoreTail h a) +
          ((1 / 2 : Rat) • scoreTail h b + (1 / 2 : Rat) • scoreTail h b) := by ac_rfl
      rw [hre1, hd, hd]; simp only [QReal.sub_eq_add_neg]
      have : (scoreTail h a + scoreTail h b + (1 / 2 : Rat) • ln 2 + -ln (5 / 4)) + -(scoreTail h a + scoreTail h b) =
          ((1 / 2 : Rat) • ln 2 + -ln (5 / 4)) + ((scoreTail h a + scoreTail h b) + -(scoreTail h a + scoreTail h b)) := by ac_rfl
      rw [this, QReal.add_neg_cancel, QReal.add_zero]
    rw [hcancel]; exact QReal.le_refl _
  have hln54_le : ln (5 / 4) ≤ (1 / 3 : Rat) • ln 2 := by
    have h3 := ln_mono (by grind : (0 : Rat) < (5 / 4) ^ 3) (by grind : (5 / 4 : Rat) ^ 3 ≤ 2)
    rw [ln_pow (by grind) 3] at h3
    have hm := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 3) h3
    rwa [QReal.smul_smul, show (1 / 3 : Rat) * ((3 : Nat) : Rat) = 1 by rw [show ((3 : Nat) : Rat) = 3 from rfl]; grind, QReal.one_smul] at hm
  have h16 : (1 / 6 : Rat) • ln 2 ≤ (1 / 2 : Rat) • ln 2 - ln (5 / 4) := by
    have := qreal_sub_le_sub (QReal.le_refl ((1 / 2 : Rat) • ln 2)) hln54_le
    rwa [← QReal.sub_smul, show (1 / 2 : Rat) - 1 / 3 = 1 / 6 by grind] at this
  exact QReal.le_trans h16 (QReal.le_trans hhalf_drift
    (qreal_sub_le_sub (QReal.smul_le_smul_of_nonneg (by grind) (QReal.add_le_add (hfz_ge false) (hfz_ge true))) (QReal.le_refl _)))

theorem sum_high_active_le {m h K : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (hK : K = 2 ^ h)
    {F : Nat → Rat} (hF : IsCDF K F) (D : Nat) :
    sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && hasBigBin K G then (1 : Rat) else 0)) ≤
      12 * ((m + 1 : Nat) : Rat) * (1 + 524288) := by
  let M : QReal := ((2 * (m + 1) : Nat) : Rat) • ln 2
  let fz : Bool → (Nat → Rat) → QReal := fun s G => if s then M else nodeScore h K G
  let S : Nat → QReal := fun t => treeExpectStoppedQ K t false F fz
  let hi : Nat → Rat := fun t => treeExpectStopped K t false F (fun st G => if !st && hasBigBin K G then (1 : Rat) else 0)
  let med : Nat → Rat := fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G && hasMedBin K G then (1 : Rat) else 0)
  have hM_nn : 0 ≤ M := by rw [← QReal.smul_zero ((2 * (m + 1) : Nat) : Rat)]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg _) (ln_nonneg (by grind))
  have hfz_bd : ∀ s G, IsCDF K G → 0 ≤ fz s G ∧ fz s G ≤ M := fun s G _ => by
    dsimp only [fz]; cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold nodeScore; cases medBinIdx K G with
      | none => exact ⟨QReal.le_refl 0, hM_nn⟩
      | some j =>
        have h1 := scoreTail_bounds hh4 hhm (G j); have h2 := scoreTail_bounds hh4 hhm (1 - G (j + 1))
        refine ⟨by have := QReal.add_le_add h1.1 h2.1; rwa [QReal.add_zero] at this, ?_⟩
        have := QReal.add_le_add h1.2 h2.2
        rwa [← QReal.add_smul, ← Rat.natCast_add, show (m + 1) + (m + 1) = 2 * (m + 1) by omega] at this
    · exact ⟨hM_nn, QReal.le_refl M⟩
  have hstep : ∀ t, hi t • ((1 / 6 : Rat) • ln 2) ≤ (S (t + 1) - S t) + med t • M := fun t => by
    dsimp only [hi, S, med]
    rw [← treeExpectStoppedQ_smul_const, treeExpectStoppedQ_succ_right, ← treeExpectStoppedQ_sub,
        ← treeExpectStoppedQ_smul_const, ← treeExpectStoppedQ_add]
    refine treeExpectStoppedQ_mono_act K t false F _ _ hF fun s G hG hst => ?_
    cases s
    · cases hb : hasBigBin K G
      · cases hm : hasMedBin K G
        · simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, QReal.zero_smul, QReal.add_zero]
          have hnone : medBinIdx K G = none := List.find?_eq_none.mpr fun j hj => by have := List.any_eq_false.mp hm j hj; simpa using this
          have h0 : fz false G = 0 := by dsimp only [fz]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold nodeScore; rw [hnone]
          rw [h0, QReal.sub_eq_add_neg, qreal_neg_zero, QReal.add_zero]
          have hnn := QReal.add_le_add (hfz_bd (false || stopPred K (childCDF false G)) _ (isCDF_child hG false)).1
            (hfz_bd (false || stopPred K (childCDF true G)) _ (isCDF_child hG true)).1
          rw [QReal.add_zero] at hnn; have := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) hnn; rwa [QReal.smul_zero] at this
        · simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, QReal.zero_smul, QReal.one_smul]
          have hnn := QReal.add_le_add (hfz_bd (false || stopPred K (childCDF false G)) _ (isCDF_child hG false)).1
            (hfz_bd (false || stopPred K (childCDF true G)) _ (isCDF_child hG true)).1
          rw [QReal.add_zero] at hnn
          have hch : 0 ≤ (1 / 2 : Rat) • (fz (false || stopPred K (childCDF false G)) (childCDF false G) +
              fz (false || stopPred K (childCDF true G)) (childCDF true G)) := by
            have := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) hnn; rwa [QReal.smul_zero] at this
          have := QReal.add_le_add hch (qreal_sub_nonneg_iff.mpr (hfz_bd false G hG).2)
          rw [QReal.zero_add] at this
          have hre : (1 / 2 : Rat) • (fz (false || stopPred K (childCDF false G)) (childCDF false G) +
              fz (false || stopPred K (childCDF true G)) (childCDF true G)) + (M - fz false G) =
              ((1 / 2 : Rat) • (fz (false || stopPred K (childCDF false G)) (childCDF false G) +
                fz (false || stopPred K (childCDF true G)) (childCDF true G)) - fz false G) + M := by simp only [QReal.sub_eq_add_neg]; ac_rfl
          rwa [hre] at this
      · simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, QReal.one_smul, QReal.zero_smul, QReal.add_zero, Bool.false_or]
        exact high_step_drift hh4 hhm hK hG (hst rfl) hb
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, QReal.zero_smul, QReal.add_zero, Bool.true_or]
      dsimp only [fz]; simp only [↓reduceIte]
      rw [show M + M = (2 : Rat) • M by rw [show (2 : Rat) = 1 + 1 by grind, QReal.add_smul, QReal.one_smul],
          QReal.smul_smul, show (1 / 2 : Rat) * 2 = 1 by grind, QReal.one_smul, QReal.sub_self]; exact QReal.le_refl 0
  have hsum := sumRangeQ_mono D _ _ (fun t _ => hstep t)
  rw [sumRangeQ_smul_const, sumRangeQ_add, sumRangeQ_telescope, sumRangeQ_smul_const] at hsum
  have hS0 : 0 ≤ S 0 := by dsimp only [S]; rw [← treeExpectStoppedQ_const K 0 0 false F]; exact treeExpectStoppedQ_mono K 0 false F _ _ hF fun s G hG => (hfz_bd s G hG).1
  have hSD : S D ≤ M := by dsimp only [S]; rw [← treeExpectStoppedQ_const K M D false F]; exact treeExpectStoppedQ_mono K D false F _ _ hF fun s G hG => (hfz_bd s G hG).2
  have hdiff : S D - S 0 ≤ M := by have := QReal.add_le_add hSD (qreal_neg_le_neg hS0); rwa [qreal_neg_zero, QReal.add_zero] at this
  have hmed_le : sumRange D med ≤ 524288 := sum_medium_active_le hF D
  have hmed_q : sumRange D med • M ≤ (524288 : Rat) • M := by
    have := QReal.smul_le_smul_of_nonneg (show (0 : Rat) ≤ 524288 - sumRange D med by grind) hM_nn
    rw [QReal.smul_zero, QReal.sub_smul] at this; exact qreal_sub_nonneg_iff.mp this
  have htot := QReal.le_trans hsum (QReal.add_le_add hdiff hmed_q)
  rw [QReal.smul_smul, show M + (524288 : Rat) • M = (1 + 524288 : Rat) • M by rw [QReal.add_smul, QReal.one_smul],
      show (1 + 524288 : Rat) • M = ((1 + 524288 : Rat) * ((2 * (m + 1) : Nat) : Rat)) • ln 2 by dsimp only [M]; rw [QReal.smul_smul]] at htot
  have hrat := le_of_smul_ln2_le htot
  rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl] at hrat; grind

/-! ### Section 2: Total Expected Active Steps & Exponential Depth Tail -/

theorem expected_active_steps_le {m h K : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (hK : K = 2 ^ h)
    {F : Nat → Rat} (hF : IsCDF K F)
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2) (D : Nat) :
    sumRange D (fun t => treeExpectStopped K t false F (fun st _ => if st then (0 : Rat) else 1)) ≤
      ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288) := by
  have hsplit : sumRange D (fun t => treeExpectStopped K t false F (fun st _ => if st then (0 : Rat) else 1)) =
      sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then (1 : Rat) else 0)) +
      sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && hasBigBin K G then (1 : Rat) else 0)) := by
    rw [← sumRange_add]; refine sumRange_congr D _ _ fun t _ => ?_
    rw [← treeExpectStopped_add]; congr 1; funext s G; cases s <;> cases hasBigBin K G <;> simp <;> grind
  rw [hsplit]
  have h1 := sum_low_active_le hK hF hln2_gt hln2_le D
  have h2 := sum_high_active_le hh4 hhm hK hF D; grind

private theorem treeExpectStopped_active_true (K : Nat) :
    ∀ (t : Nat) (F : Nat → Rat), treeExpectStopped K t true F (fun st _ => if st then (0 : Rat) else 1) = 0
  | 0, _ => rfl
  | t + 1, F => by simp only [treeExpectStopped, Bool.true_or, treeExpectStopped_active_true K t]; grind

private theorem treeExpectStopped_active_split (K : Nat) :
    ∀ (t1 t2 : Nat) (st : Bool) (F : Nat → Rat),
      treeExpectStopped K (t1 + t2) st F (fun s _ => if s then (0 : Rat) else 1) =
      treeExpectStopped K t1 st F (fun s G => if s then (0 : Rat) else
        treeExpectStopped K t2 false G (fun s' _ => if s' then (0 : Rat) else 1))
  | 0, t2, st, F => by
    simp only [Nat.zero_add, treeExpectStopped]
    cases hs : st || stopPred K F
    · have hst : st = false := by cases st <;> simp at hs ⊢
      subst hst; rfl
    · cases t2 with
      | zero => simp [treeExpectStopped, hs]
      | succ k => simp only [treeExpectStopped, hs, treeExpectStopped_active_true]; grind
  | t1 + 1, t2, st, F => by
    rw [Nat.succ_add]; simp only [treeExpectStopped, treeExpectStopped_active_split K t1 t2]

theorem depth_tail_le {m h K : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (hK : K = 2 ^ h)
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2)
    (hp_lt : ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) + 12 * ((m + 1 : Nat) : Rat) * (1 + 524288) < 4 * ((2 ^ m : Nat) : Rat))
    {F : Nat → Rat} (hF : IsCDF K F) :
    treeExpectStopped K (8 * 2 ^ m * (h + 1)) false F (fun st _ => if st then (0 : Rat) else 1) ≤
      1 / ((2 ^ (h + 1) : Nat) : Rat) := by
  let B := 8 * 2 ^ m
  have hBpos : 0 < B := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hmono_le : ∀ (a b : Nat) (G : Nat → Rat), a ≤ b →
      treeExpectStopped K b false G (fun st _ => if st then (0 : Rat) else 1) ≤
      treeExpectStopped K a false G (fun st _ => if st then (0 : Rat) else 1) := fun a b G hab => by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Rat.le_refl
    | succ k ih => by_cases hak : a = k + 1; · rw [hak]; exact Rat.le_refl
                   · exact Rat.le_trans (treeExpectStopped_active_mono K k false G) (ih (by omega))
  have hblock : ∀ G, IsCDF K G → treeExpectStopped K B false G (fun st _ => if st then (0 : Rat) else 1) ≤ 1 / 2 := fun G hG => by
    have hsum := expected_active_steps_le hh4 hhm hK hG hln2_gt hln2_le B
    have hlo : (B : Rat) * treeExpectStopped K B false G (fun st _ => if st then (0 : Rat) else 1) ≤
        sumRange B (fun t => treeExpectStopped K t false G (fun st _ => if st then (0 : Rat) else 1)) := by
      rw [← sumRange_const]; exact sumRange_mono B _ _ fun t ht => hmono_le t B G (by omega)
    have hBcast : (B : Rat) = 8 * ((2 ^ m : Nat) : Rat) := by dsimp only [B]; rw [Rat.natCast_mul]; rfl
    have hBp : (0 : Rat) < (B : Rat) := rat_natCast_pos hBpos
    have hprod : (B : Rat) * treeExpectStopped K B false G (fun st _ => if st then (0 : Rat) else 1) ≤ (B : Rat) / 2 := by grind
    have := rat_div_le_div_of_pos_right hprod hBp
    rw [Rat.mul_comm, rat_mul_div_cancel (by grind), rat_div_div (by grind) (by grind),
        Rat.mul_comm 2 (B : Rat), ← rat_div_div (by grind) (by grind),
        Rat.div_def (B : Rat), Rat.mul_inv_cancel (B : Rat) (by grind)] at this
    exact this
  suffices ∀ k : Nat, treeExpectStopped K (B * k) false F (fun st _ => if st then (0 : Rat) else 1) ≤
      1 / ((2 ^ k : Nat) : Rat) from this (h + 1)
  intro k; induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.pow_zero, show ((1 : Nat) : Rat) = 1 from rfl, show (1 : Rat) / 1 = 1 by grind]
    simp only [treeExpectStopped]; cases stopPred K F <;> simp <;> grind
  | succ r ih =>
    rw [Nat.mul_succ, treeExpectStopped_active_split]
    have hle := treeExpectStopped_mono K (B * r) false F
      (fun s G => if s then (0 : Rat) else treeExpectStopped K B false G (fun s' _ => if s' then (0 : Rat) else 1))
      (fun s _ => (1 / 2 : Rat) * (if s then (0 : Rat) else 1)) hF
      fun s G hG => by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_one]; exact hblock G hG
        · simp
    rw [treeExpectStopped_smul] at hle
    have h2r : (0 : Rat) < ((2 ^ r : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have hpow : 1 / ((2 ^ (r + 1) : Nat) : Rat) = (1 / 2 : Rat) * (1 / ((2 ^ r : Nat) : Rat)) := by
      rw [Nat.pow_succ, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl, ← rat_div_div (by grind) (by grind)]
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rw [hpow]
    exact Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_left ih (by grind : (0 : Rat) ≤ 1 / 2))

end PolarSweepTreeScore

end
