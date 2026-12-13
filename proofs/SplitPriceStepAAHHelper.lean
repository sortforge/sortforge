module

public import SplitPriceStepHH
public import SplitPriceSplineAH
public import SplitPriceSplineAA

/-!
# `SplitPriceStepAAHHelper`: Rate Tables & Lemmas for `A + A/H` and `Abar + Abar/L`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides the threshold tables, monotonicity/ordering, unbooked-credit bound, and
spline inequality dispatch for `stepAAH`.
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

def aahA {S : Nat} : GuardRole S → Nat | .A _ => 487 | .H1 _ | .H1p _ => 348 | .H2 _ => 448
def aahB {S : Nat} : GuardRole S → Nat | .A _ => 286 | .H1 _ | .H1p _ => 16  | .H2 _ => 181
def aahL {S : Nat} : GuardRole S → Nat | .A _ => 403 | .H1 _ | .H1p _ => 49  | .H2 _ => 662
def aahJ {S : Nat} : GuardRole S → Nat | .A _ => 403 | .H1 _ | .H1p _ => 942 | .H2 _ => 337

def aahLoFn {S : Nat} (refl : Bool) (r2 : GuardRole S) (x z : Bool) (u : Fin 1000) : Bool :=
  match refl, x, z with
  | true, true, true => thresh (1000 - aahA r2) u
  | true, _, _ => false
  | false, false, false => thresh (aahB r2) u
  | false, true, false => thresh (aahL r2) u
  | false, false, true => thresh (aahJ r2) u
  | false, true, true => true

def aahHiFn {S : Nat} (refl : Bool) (r2 : GuardRole S) (x z : Bool) (u : Fin 1000) : Bool :=
  match refl, x, z with
  | true, true, true => thresh (1000 - aahB r2) u
  | true, false, true => thresh (1000 - aahL r2) u
  | true, true, false => thresh (1000 - aahJ r2) u
  | true, false, false => false
  | false, false, false => thresh (aahA r2) u
  | false, _, _ => true

theorem aah_mono_ord {S : Nat} (refl : Bool) (r2 : GuardRole S) :
    (∀ x z u, aahLoFn refl r2 x z u = true → aahHiFn refl r2 x z u = true) ∧
    (∀ x x' z z' u u', (x = true → x' = true) → (z = true → z' = true) → u.val ≤ u'.val →
      (aahLoFn refl r2 x z u = true → aahLoFn refl r2 x' z' u' = true) ∧
      (aahHiFn refl r2 x z u = true → aahHiFn refl r2 x' z' u' = true)) := by
  have hba : aahB r2 ≤ aahA r2 := by cases r2 <;> simp [aahA, aahB]
  have hbl : aahB r2 ≤ aahL r2 := by cases r2 <;> simp [aahB, aahL]
  have hbj : aahB r2 ≤ aahJ r2 := by cases r2 <;> simp [aahB, aahJ]
  have ha1 : aahA r2 ≤ 1000 := by cases r2 <;> simp [aahA]
  have hl1 : aahL r2 ≤ 1000 := by cases r2 <;> simp [aahL]
  have hj1 : aahJ r2 ≤ 1000 := by cases r2 <;> simp [aahJ]
  refine ⟨fun x z u h => ?_, fun x x' z z' u u' hx hz hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases refl <;> cases x <;> cases z <;> simp only [aahLoFn, aahHiFn] at h ⊢ <;>
      first | rfl | cases h | exact thresh_le_mono (by omega) u h
  · have hm : ∀ a b, a ≤ b → thresh a u = true → thresh b u' = true := fun a b hab ht =>
      thresh_le_mono hab u' (by simp only [thresh, decide_eq_true_eq] at ht ⊢; exact Nat.le_trans ht hu)
    cases refl <;> cases x <;> cases x' <;> cases z <;> cases z' <;>
      simp only [aahLoFn] at h ⊢ <;>
      (try exact absurd (hx rfl) (by decide)) <;> (try exact absurd (hz rfl) (by decide)) <;>
      (try rfl) <;> (try cases h) <;> first | exact hm _ _ (Nat.le_refl _) h | exact hm _ _ hbl h | exact hm _ _ hbj h
  · have hm : ∀ a b, a ≤ b → thresh a u = true → thresh b u' = true := fun a b hab ht =>
      thresh_le_mono hab u' (by simp only [thresh, decide_eq_true_eq] at ht ⊢; exact Nat.le_trans ht hu)
    cases refl <;> cases x <;> cases x' <;> cases z <;> cases z' <;>
      simp only [aahHiFn] at h ⊢ <;>
      (try exact absurd (hx rfl) (by decide)) <;> (try exact absurd (hz rfl) (by decide)) <;>
      (try rfl) <;> (try cases h) <;> first | exact hm _ _ (Nat.le_refl _) h | exact hm _ _ (by omega) h

def aahR2Credit {S : Nat} (r2 : GuardRole S) (z : Rat) : Rat :=
  match r2 with | .H1 _ => B | .H1p _ => B - Ddisc | .H2 _ => C | .A _ => G z

theorem aah_credit_ineq {S : Nat} (r2 : GuardRole S) {p z r : Rat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hr1 : p * z ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ z)
    (hz_fair : ∀ s, roleFair r2 = some s → z = 1 / 2) :
    let zero := 1 - p - z + r
    let w := r + ((aahB r2 : Rat) / 1000) * zero + ((aahL r2 : Rat) / 1000) * (p - r) + ((aahJ r2 : Rat) / 1000) * (z - r)
    let v := 1 - zero + ((aahA r2 : Rat) / 1000) * zero
    let sec := v - (1 - (aahL r2 : Rat) / 1000) * (p - r)
    G p + aahR2Credit r2 z ≤
      2 * v + (roleDeg r2 - 1) * sec + h w + h v := by
  have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  cases r2 with
  | A _ =>
    have hi := ineq_AA hp0 hp1 hz0 hz1 hr1 hr2 hr3
    simp only [roleDeg, aahA, aahB, aahL, aahJ, aahR2Credit]
    rw [show ((286 : Nat) : Rat) / 1000 = 286 / 1000 by grind, show ((403 : Nat) : Rat) / 1000 = 403 / 1000 by grind,
        show ((487 : Nat) : Rat) / 1000 = 487 / 1000 by grind]
    have ev : 1 - (1 - p - z + r) + (487 / 1000 : Rat) * (1 - p - z + r) = 1 - (513 / 1000 : Rat) * (1 - p - z + r) := by grind
    rw [ev]; grind
  | H1 s | H1p s =>
    have hz : z = 1 / 2 := hz_fair s rfl; subst hz
    have hi := ineq_AH_1 hp0 hp1 (by grind) hr2 hr3
    simp only [roleDeg, aahA, aahB, aahL, aahJ, aahR2Credit]
    rw [show ((16 : Nat) : Rat) / 1000 = 16 / 1000 by grind, show ((49 : Nat) : Rat) / 1000 = 49 / 1000 by grind,
        show ((942 : Nat) : Rat) / 1000 = 942 / 1000 by grind, show ((348 : Nat) : Rat) / 1000 = 348 / 1000 by grind]
    have e0 : 1 - p - 1 / 2 + r = 1 / 2 - p + r := by grind
    rw [e0]; grind
  | H2 s =>
    have hz : z = 1 / 2 := hz_fair s rfl; subst hz
    have hi := ineq_AH_2 hp0 hp1 (by grind) hr2 hr3
    simp only [roleDeg, aahA, aahB, aahL, aahJ, aahR2Credit]
    rw [show ((181 : Nat) : Rat) / 1000 = 181 / 1000 by grind, show ((662 : Nat) : Rat) / 1000 = 662 / 1000 by grind,
        show ((337 : Nat) : Rat) / 1000 = 337 / 1000 by grind, show ((448 : Nat) : Rat) / 1000 = 448 / 1000 by grind]
    have e0 : 1 - p - 1 / 2 + r = 1 / 2 - p + r := by grind
    rw [e0]; grind

theorem aah_bk_le {n S : Nat} (refl : Bool) (g : Obs S) (r2 : GuardRole S) (gx gz bL bH : Bool)
    (hord : bL = true → bH = true) :
    let sec := if refl then (if !gx && gz then bH else bL) else (if gx && !gz then bL else bH)
    let fst := if refl then (if !gx && gz then bL else bH) else (if gx && !gz then bH else bL)
    (if refl then 2 * (1 - indBool bL) + (roleDeg r2 - 1) * (1 - indBool sec)
     else 2 * indBool bH + (roleDeg r2 - 1) * indBool sec) ≤
      wireUnbooked (if refl then .Abar g else .A g : WireState n S) fst +
      wireUnbooked (roleWire (n := n) refl r2) sec + (if fst ≠ sec then 1 else 0) := by
  have hd1 : ∀ b, wireUnbooked (if refl then .Abar g else .A g : WireState n S) b =
      if refl then 1 - indBool b else indBool b := fun b => by cases refl <;> cases b <;> simp [wireUnbooked, indBool] <;> grind
  have hd2 : ∀ b, wireUnbooked (roleWire (n := n) refl r2) b =
      roleDeg r2 * (if refl then 1 - indBool b else indBool b) := fun b => by
    cases r2 <;> cases refl <;> cases b <;> simp [roleWire, roleDeg, wireUnbooked, indBool] <;> grind
  dsimp only; rw [hd1, hd2]
  cases refl <;> cases gx <;> cases gz <;> cases bL <;> cases bH <;>
    simp only [indBool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.and_true, ne_eq, not_false_eq_true, not_true_eq_false] <;>
    first | exact absurd (hord rfl) (by decide) | grind

theorem aahFn_congr {S : Nat} (refl : Bool) (r2 : GuardRole S) (x z : Bool) (u1 u2 : Fin 1000)
    (ha : thresh (if refl then 1000 - aahA r2 else aahA r2) u1 = thresh (if refl then 1000 - aahA r2 else aahA r2) u2)
    (hb : thresh (if refl then 1000 - aahB r2 else aahB r2) u1 = thresh (if refl then 1000 - aahB r2 else aahB r2) u2)
    (hl : thresh (if refl then 1000 - aahL r2 else aahL r2) u1 = thresh (if refl then 1000 - aahL r2 else aahL r2) u2)
    (hj : thresh (if refl then 1000 - aahJ r2 else aahJ r2) u1 = thresh (if refl then 1000 - aahJ r2 else aahJ r2) u2) :
    aahLoFn refl r2 x z u1 = aahLoFn refl r2 x z u2 ∧ aahHiFn refl r2 x z u1 = aahHiFn refl r2 x z u2 := by
  cases refl <;> cases x <;> cases z <;> simp only [aahLoFn, aahHiFn, Bool.false_eq_true, ↓reduceIte] at ha hb hl hj ⊢ <;>
    constructor <;> first | assumption | trivial

end SplitPriceStepRole
