module

public import PolarSweepTreeVar

/-!
# `PolarSweepTreeQ`: `QReal` Range Sums & Stopped-Tree Expectations

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `sumRangeQ`, `treeExpectStoppedQ`, their linearity/monotonicity/telescoping lemmas,
and `le_of_smul_ln2_le` shared by `PolarSweepTreeEnt` and `PolarSweepTreeScore`.
-/

@[expose] public section

namespace PolarSweepTreeQ

open DarbouxLog SubtreeBudgetLog PolarSweepTreeVar

def sumRangeQ : Nat → (Nat → QReal) → QReal
  | 0, _ => 0
  | k + 1, f => sumRangeQ k f + f k

theorem sumRangeQ_add (n : Nat) (f g : Nat → QReal) :
    sumRangeQ n (fun j => f j + g j) = sumRangeQ n f + sumRangeQ n g := by
  induction n with | zero => simp only [sumRangeQ, QReal.add_zero] | succ k ih => simp only [sumRangeQ, ih]; ac_rfl

theorem sumRangeQ_sub (n : Nat) (f g : Nat → QReal) :
    sumRangeQ n (fun j => f j - g j) = sumRangeQ n f - sumRangeQ n g := by
  induction n with
  | zero => simp only [sumRangeQ, QReal.sub_self]
  | succ k ih => rw [sumRangeQ, sumRangeQ, sumRangeQ, ih]; simp only [QReal.sub_eq_add_neg, QReal.neg_add]; ac_rfl

theorem sumRangeQ_smul (n : Nat) (c : Rat) (f : Nat → QReal) :
    sumRangeQ n (fun j => c • f j) = c • sumRangeQ n f := by
  induction n with | zero => simp only [sumRangeQ, QReal.smul_zero] | succ k ih => simp only [sumRangeQ, ih, QReal.smul_add]

theorem sumRangeQ_smul_const (n : Nat) (f : Nat → Rat) (x : QReal) :
    sumRangeQ n (fun j => f j • x) = sumRange n f • x := by
  induction n with | zero => simp only [sumRangeQ, sumRange, QReal.zero_smul] | succ k ih => simp only [sumRangeQ, sumRange, ih, QReal.add_smul]

theorem sumRangeQ_mono (n : Nat) (f g : Nat → QReal) (h : ∀ j, j < n → f j ≤ g j) :
    sumRangeQ n f ≤ sumRangeQ n g := by
  induction n with | zero => exact QReal.le_refl 0 | succ k ih => exact QReal.add_le_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h k (Nat.lt_succ_self k))

theorem sumRangeQ_congr (n : Nat) (f g : Nat → QReal) (h : ∀ j, j < n → f j = g j) :
    sumRangeQ n f = sumRangeQ n g := by
  induction n with | zero => rfl | succ k ih => simp only [sumRangeQ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem sumRangeQ_const (n : Nat) (c : QReal) : sumRangeQ n (fun _ => c) = (n : Rat) • c := by
  induction n with
  | zero => simp only [sumRangeQ]; rw [show ((0 : Nat) : Rat) = 0 from rfl, QReal.zero_smul]
  | succ k ih => simp only [sumRangeQ, ih, Rat.natCast_add, QReal.add_smul]; rw [show ((1 : Nat) : Rat) = 1 from rfl, QReal.one_smul]

theorem sumRangeQ_telescope (n : Nat) (F : Nat → QReal) :
    sumRangeQ n (fun j => F (j + 1) - F j) = F n - F 0 := by
  induction n with
  | zero => simp only [sumRangeQ, QReal.sub_self]
  | succ k ih =>
    rw [sumRangeQ, ih]; simp only [QReal.sub_eq_add_neg]
    have hre : (F k + -F 0) + (F (k + 1) + -F k) = (F (k + 1) + -F 0) + (F k + -F k) := by ac_rfl
    rw [hre, QReal.add_neg_cancel, QReal.add_zero]

theorem sumRangeQ_telescope_rev (n : Nat) (F : Nat → QReal) :
    sumRangeQ n (fun j => F j - F (j + 1)) = F 0 - F n := by
  induction n with
  | zero => simp only [sumRangeQ, QReal.sub_self]
  | succ k ih =>
    rw [sumRangeQ, ih]; simp only [QReal.sub_eq_add_neg]
    have hre : (F 0 + -F k) + (F k + -F (k + 1)) = (F 0 + -F (k + 1)) + (-F k + F k) := by ac_rfl
    rw [hre, QReal.neg_add_cancel, QReal.add_zero]

theorem sumRangeQ_ofRat (n : Nat) (f : Nat → Rat) :
    sumRangeQ n (fun j => QReal.ofRat (f j)) = QReal.ofRat (sumRange n f) := by
  induction n with | zero => rfl | succ k ih => simp only [sumRangeQ, sumRange, ih, QReal.ofRat_add]

def treeExpectStoppedQ (K : Nat) : Nat → Bool → (Nat → Rat) → (Bool → (Nat → Rat) → QReal) → QReal
  | 0, st, F, f => f (st || stopPred K F) F
  | t + 1, st, F, f =>
    let st' := st || stopPred K F
    (1 / 2 : Rat) • (treeExpectStoppedQ K t st' (childCDF false F) f + treeExpectStoppedQ K t st' (childCDF true F) f)

theorem treeExpectStoppedQ_mono (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → QReal),
      IsCDF K F → (∀ s G, IsCDF K G → f s G ≤ g s G) →
      treeExpectStoppedQ K t st F f ≤ treeExpectStoppedQ K t st F g
  | 0, _, F, _, _, hF, hfg => hfg _ F hF
  | t + 1, st, F, f, g, hF, hfg => QReal.smul_le_smul_of_nonneg (by grind) (QReal.add_le_add
      (treeExpectStoppedQ_mono K t (st || stopPred K F) (childCDF false F) f g (isCDF_child hF false) hfg)
      (treeExpectStoppedQ_mono K t (st || stopPred K F) (childCDF true F) f g (isCDF_child hF true) hfg))

theorem treeExpectStoppedQ_add (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → QReal),
      treeExpectStoppedQ K t st F (fun s G => f s G + g s G) =
      treeExpectStoppedQ K t st F f + treeExpectStoppedQ K t st F g
  | 0, _, _, _, _ => rfl
  | t + 1, st, F, f, g => by simp only [treeExpectStoppedQ, treeExpectStoppedQ_add K t, QReal.smul_add]; ac_rfl

theorem treeExpectStoppedQ_sub (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → QReal),
      treeExpectStoppedQ K t st F (fun s G => f s G - g s G) =
      treeExpectStoppedQ K t st F f - treeExpectStoppedQ K t st F g
  | 0, _, _, _, _ => rfl
  | t + 1, st, F, f, g => by
    rw [treeExpectStoppedQ, treeExpectStoppedQ, treeExpectStoppedQ, treeExpectStoppedQ_sub K t, treeExpectStoppedQ_sub K t]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.smul_add, QReal.smul_neg]; ac_rfl

theorem treeExpectStoppedQ_smul_const (K : Nat) (x : QReal) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f : Bool → (Nat → Rat) → Rat),
      treeExpectStoppedQ K t st F (fun s G => f s G • x) = treeExpectStopped K t st F f • x
  | 0, _, _, _ => rfl
  | t + 1, st, F, f => by simp only [treeExpectStoppedQ, treeExpectStopped, treeExpectStoppedQ_smul_const K x t, ← QReal.add_smul, QReal.smul_smul]; congr 1; grind

theorem treeExpectStoppedQ_ofRat (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f : Bool → (Nat → Rat) → Rat),
      treeExpectStoppedQ K t st F (fun s G => QReal.ofRat (f s G)) = QReal.ofRat (treeExpectStopped K t st F f)
  | 0, _, _, _ => rfl
  | t + 1, st, F, f => by simp only [treeExpectStoppedQ, treeExpectStopped, treeExpectStoppedQ_ofRat K t, ← QReal.ofRat_add, ← qreal_ofRat_mul]; congr 1; grind

theorem treeExpectStoppedQ_const (K : Nat) (c : QReal) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat), treeExpectStoppedQ K t st F (fun _ _ => c) = c
  | 0, _, _ => rfl
  | t + 1, st, F => by
    simp only [treeExpectStoppedQ, treeExpectStoppedQ_const K c t]
    rw [show c + c = (1 : Rat) • c + (1 : Rat) • c by rw [QReal.one_smul], ← QReal.add_smul,
        QReal.smul_smul, show (1 / 2 : Rat) * (1 + 1) = 1 by grind, QReal.one_smul]

theorem treeExpectStoppedQ_succ_right (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f : Bool → (Nat → Rat) → QReal),
      treeExpectStoppedQ K (t + 1) st F f =
      treeExpectStoppedQ K t st F (fun s G => (1 / 2 : Rat) •
        (f (s || stopPred K (childCDF false G)) (childCDF false G) +
         f (s || stopPred K (childCDF true G)) (childCDF true G)))
  | 0, _, _, _ => rfl
  | t + 1, st, F, f => by
    change (1 / 2 : Rat) • (treeExpectStoppedQ K (t + 1) (st || stopPred K F) (childCDF false F) f +
      treeExpectStoppedQ K (t + 1) (st || stopPred K F) (childCDF true F) f) =
      (1 / 2 : Rat) • (treeExpectStoppedQ K t (st || stopPred K F) (childCDF false F) _ +
      treeExpectStoppedQ K t (st || stopPred K F) (childCDF true F) _)
    rw [treeExpectStoppedQ_succ_right K t (st || stopPred K F) (childCDF false F) f,
        treeExpectStoppedQ_succ_right K t (st || stopPred K F) (childCDF true F) f]

theorem le_of_smul_ln2_le {a b : Rat} (h : a • ln 2 ≤ b • ln 2) : a ≤ b :=
  Classical.byContradiction fun hba => by
    have h1 := QReal.smul_le_smul_of_nonneg (show 0 ≤ a - b by grind) ln_two_ge_two_thirds
    rw [← qreal_ofRat_mul] at h1
    have h2 : (a - b) • ln 2 ≤ QReal.ofRat 0 := by
      have := qreal_sub_le_sub h (QReal.le_refl (b • ln 2)); rwa [QReal.sub_self, ← QReal.sub_smul] at this
    have := QReal.ofRat_le_ofRat.mp (QReal.le_trans h1 h2); grind

end PolarSweepTreeQ

end
