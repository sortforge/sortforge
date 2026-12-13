module

public import SplitPriceCoupledEval

/-!
# `SplitPriceStepCore`: `StepOut` Interface, Wire-Update Sums, and Universal Stability Theorem

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines the single-gate `StepOut` record, exact local delta lemmas for updating
2, 3, or 4 distinct wires of a state, reflection helpers (`flipBool`, `flipSeed`),
and the universal `active_credit_step` stability theorem used by all active rules.
-/

@[expose] public section

namespace SplitPriceStepCore

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceRules SplitPriceCoupledEval
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

structure StepOut {n S : Nat} (net1 : Net n) (c : CE n) (idx : Fin S)
    (st : Fin n → WireState n S) where
  st' : Fin n → WireState n S
  booked : (Fin S → Fin 1000) → Rat
  active : Bool
  f1 : Option (Fin S)
  f2 : Option (Fin S)
  valid' : StateValid (idx.val + 1) st'
  ext' : ExtremeInv (net1 ++ [c]) st'
  backward : ∀ ω y', Admissible st' ω y' → ∃ y,
    Admissible st ω y ∧ c.applyBool y = y' ∧
    booked ω ≤ totalUnbooked st y + (if y c.lo ≠ y c.hi then 1 else 0) - totalUnbooked st' y'
  fuel_drop : totalFuel st' + (if active then 1 else 0) ≤ totalFuel st
  fg_drop : ∀ s : Fin S,
    totalFgBudget st' s +
      (if f1 = some s then 1 else 0) + (if f2 = some s then 1 else 0) ≤
    totalFgBudget st s + (if s = idx then 7 else 0)
  credit_step : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ (pinned : Fin S → Bool),
    totalCredit (seedLaw t pinned) st ≤
      expProd (seedLaw t pinned) booked + totalCredit (seedLaw t pinned) st' +
      (if active then 1992 * t + 150 * (pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2) else 0)

/-! ### Part 1: Exact Local Delta Lemmas for `sumFinRat` and `foldr` -/

def upd {n : Nat} {α : Type} (f : Fin n → α) (w : Fin n) (v : α) : Fin n → α :=
  fun i => if i = w then v else f i

theorem sumFinRat_upd {n : Nat} (f : Fin n → Rat) (w : Fin n) (v : Rat) :
    sumFinRat (upd f w v) + f w = sumFinRat f + v := by
  unfold sumFinRat
  have hgo : ∀ (l : List (Fin n)), l.Nodup → w ∈ l →
      sumListRat (upd f w v) l + f w = sumListRat f l + v := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro hnd hm; rw [List.nodup_cons] at hnd; simp only [sumListRat]
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hrest : sumListRat (upd f w v) as = sumListRat f as := by
          have h0 : ∀ b ∈ as, upd f w v b = f b := fun b hb => by
            unfold upd; have : b ≠ w := fun h => hnd.1 (h ▸ hb); simp [this]
          clear hnd ih hm; induction as with
          | nil => rfl
          | cons x xs ihx => simp only [sumListRat, h0 x (List.mem_cons_self ..), ihx (fun b hb => h0 b (List.mem_cons_of_mem _ hb))]
        simp only [upd, ↓reduceIte, hrest]; grind
      · have hne : a ≠ w := fun h => hnd.1 (h ▸ hm')
        have h1 := ih hnd.2 hm'
        have ha : upd f w v a = f a := by simp [upd, hne]
        rw [ha]; grind
  exact hgo _ (List.nodup_finRange n) (List.mem_finRange w)

theorem foldr_upd_nat {n : Nat} (f : Fin n → Nat) (w : Fin n) (v : Nat) :
    (List.finRange n).foldr (fun i acc => upd f w v i + acc) 0 + f w =
    (List.finRange n).foldr (fun i acc => f i + acc) 0 + v := by
  have hgo : ∀ (l : List (Fin n)), l.Nodup → w ∈ l →
      l.foldr (fun i acc => upd f w v i + acc) 0 + f w =
      l.foldr (fun i acc => f i + acc) 0 + v := by
    intro l; induction l with
    | nil => intro _ hm; cases hm
    | cons a as ih =>
      intro hnd hm; rw [List.nodup_cons] at hnd; simp only [List.foldr_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hrest : as.foldr (fun i acc => upd f w v i + acc) 0 = as.foldr (fun i acc => f i + acc) 0 := by
          have h0 : ∀ b ∈ as, upd f w v b = f b := fun b hb => by
            unfold upd; have : b ≠ w := fun h => hnd.1 (h ▸ hb); simp [this]
          clear hnd ih hm; induction as with
          | nil => rfl
          | cons x xs ihx => simp only [List.foldr_cons, h0 x (List.mem_cons_self ..), ihx (fun b hb => h0 b (List.mem_cons_of_mem _ hb))]
        rw [hrest]; simp only [upd, ↓reduceIte]; omega
      · have hne : a ≠ w := fun h => hnd.1 (h ▸ hm')
        have h1 := ih hnd.2 hm'
        have ha : upd f w v a = f a := by simp [upd, hne]
        rw [ha]; omega
  exact hgo _ (List.nodup_finRange n) (List.mem_finRange w)

theorem sumFinRat_upd2 {n : Nat} (f : Fin n → Rat) {w1 w2 : Fin n} (h12 : w1 ≠ w2) (v1 v2 : Rat) :
    sumFinRat (upd (upd f w1 v1) w2 v2) + f w1 + f w2 = sumFinRat f + v1 + v2 := by
  have h2 := sumFinRat_upd (upd f w1 v1) w2 v2
  have h1 := sumFinRat_upd f w1 v1
  simp only [upd, Ne.symm h12, ↓reduceIte] at h2; grind

theorem sumFinRat_upd3 {n : Nat} (f : Fin n → Rat) {w1 w2 w3 : Fin n}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (v1 v2 v3 : Rat) :
    sumFinRat (upd (upd (upd f w1 v1) w2 v2) w3 v3) + f w1 + f w2 + f w3 = sumFinRat f + v1 + v2 + v3 := by
  have h3 := sumFinRat_upd (upd (upd f w1 v1) w2 v2) w3 v3
  have h12' := sumFinRat_upd2 f h12 v1 v2
  simp only [upd, Ne.symm h13, Ne.symm h23, ↓reduceIte] at h3; grind

theorem sumFinRat_upd4 {n : Nat} (f : Fin n → Rat) {w1 w2 w3 w4 : Fin n}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (v1 v2 v3 v4 : Rat) :
    sumFinRat (upd (upd (upd (upd f w1 v1) w2 v2) w3 v3) w4 v4) + f w1 + f w2 + f w3 + f w4 =
      sumFinRat f + v1 + v2 + v3 + v4 := by
  have h4 := sumFinRat_upd (upd (upd (upd f w1 v1) w2 v2) w3 v3) w4 v4
  have h123 := sumFinRat_upd3 f h12 h13 h23 v1 v2 v3
  simp only [upd, Ne.symm h14, Ne.symm h24, Ne.symm h34, ↓reduceIte] at h4; grind

theorem foldr_upd2_nat {n : Nat} (f : Fin n → Nat) {w1 w2 : Fin n} (h12 : w1 ≠ w2) (v1 v2 : Nat) :
    (List.finRange n).foldr (fun i acc => upd (upd f w1 v1) w2 v2 i + acc) 0 + f w1 + f w2 =
      (List.finRange n).foldr (fun i acc => f i + acc) 0 + v1 + v2 := by
  have h2 := foldr_upd_nat (upd f w1 v1) w2 v2
  have h1 := foldr_upd_nat f w1 v1
  have heq : upd f w1 v1 w2 = f w2 := by simp [upd, Ne.symm h12]
  rw [heq] at h2; omega

theorem foldr_upd3_nat {n : Nat} (f : Fin n → Nat) {w1 w2 w3 : Fin n}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (v1 v2 v3 : Nat) :
    (List.finRange n).foldr (fun i acc => upd (upd (upd f w1 v1) w2 v2) w3 v3 i + acc) 0 + f w1 + f w2 + f w3 =
      (List.finRange n).foldr (fun i acc => f i + acc) 0 + v1 + v2 + v3 := by
  have h3 := foldr_upd_nat (upd (upd f w1 v1) w2 v2) w3 v3
  have h12' := foldr_upd2_nat f h12 v1 v2
  have heq : upd (upd f w1 v1) w2 v2 w3 = f w3 := by simp [upd, Ne.symm h13, Ne.symm h23]
  rw [heq] at h3; omega

theorem foldr_upd4_nat {n : Nat} (f : Fin n → Nat) {w1 w2 w3 w4 : Fin n}
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (v1 v2 v3 v4 : Nat) :
    (List.finRange n).foldr (fun i acc => upd (upd (upd (upd f w1 v1) w2 v2) w3 v3) w4 v4 i + acc) 0 + f w1 + f w2 + f w3 + f w4 =
      (List.finRange n).foldr (fun i acc => f i + acc) 0 + v1 + v2 + v3 + v4 := by
  have h4 := foldr_upd_nat (upd (upd (upd f w1 v1) w2 v2) w3 v3) w4 v4
  have h123 := foldr_upd3_nat f h12 h13 h23 v1 v2 v3
  have heq : upd (upd (upd f w1 v1) w2 v2) w3 v3 w4 = f w4 := by simp [upd, Ne.symm h14, Ne.symm h24, Ne.symm h34]
  rw [heq] at h4; omega

theorem comp_upd {n : Nat} {α β : Type} (g : α → β) (f : Fin n → α) (w : Fin n) (v : α) :
    (fun i => g (upd f w v i)) = upd (fun i => g (f i)) w (g v) := by
  funext i; unfold upd; split <;> rfl

/-! ### Part 2: Lipschitz Coupled Differences & Universal Active Stability Theorem -/

private theorem rat_abs_le_both {a b : Rat} (h : a.abs ≤ b) : a ≤ b ∧ -a ≤ b := by
  unfold Rat.abs at h; split at h <;> grind

theorem h_coupled_diff {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (bad : (Fin S → Fin 1999) → Rat) (hbad_nn : ∀ q, 0 ≤ bad q)
    (f : Obs S) (g : (Fin S → Fin 1999) → Bool) (hfg : ∀ q, f (projX q) ≠ g q → 1 ≤ bad q) :
    h (expProd (coupledLaw t pinned) (fun q => indBool (g q))) -
      h (expProd (seedLaw t pinned) (fun ω => indBool (f ω))) ≤
      64 * expProd (coupledLaw t pinned) bad := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have hps := seedLaw_isProb ht0 (by grind) pinned
  have hb1 : 0 ≤ expProd (coupledLaw t pinned) (fun q => indBool (g q)) ∧
      expProd (coupledLaw t pinned) (fun q => indBool (g q)) ≤ 1 := by
    refine ⟨expProd_nonneg _ (fun j => (hp j).1) _ (fun q => by cases g q <;> decide), ?_⟩
    have h1 := expProd_mono _ (fun j => (hp j).1) (fun q => indBool (g q)) (fun _ => 1) (fun q => by cases g q <;> decide)
    rwa [expProd_const _ hp 1] at h1
  have hb2 := expProd_indBool_bounds hps f
  have hl := rat_abs_le_both (h_lipschitz hb1.1 hb1.2 hb2.1 hb2.2)
  have hdiff := coupled_bool_diff_le ht0 ht1 pinned bad hbad_nn (fun q => f (projX q)) g hfg
  rw [expProd_projX t pinned (fun ω => indBool (f ω))] at hdiff
  have hd : (expProd (coupledLaw t pinned) (fun q => indBool (g q)) -
      expProd (seedLaw t pinned) (fun ω => indBool (f ω))).abs ≤ expProd (coupledLaw t pinned) bad := by
    unfold Rat.abs at hdiff ⊢; split at hdiff <;> split <;> grind
  have h1 := hl.1
  have h2 : 64 * (expProd (coupledLaw t pinned) (fun q => indBool (g q)) -
      expProd (seedLaw t pinned) (fun ω => indBool (f ω))).abs ≤ 64 * expProd (coupledLaw t pinned) bad := by grind
  grind

theorem G_coupled_diff {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (bad : (Fin S → Fin 1999) → Rat) (hbad_nn : ∀ q, 0 ≤ bad q)
    (f : Obs S) (g : (Fin S → Fin 1999) → Bool) (hfg : ∀ q, f (projX q) ≠ g q → 1 ≤ bad q) :
    G (expProd (coupledLaw t pinned) (fun q => indBool (g q))) -
      G (expProd (seedLaw t pinned) (fun ω => indBool (f ω))) ≤
      33 * expProd (coupledLaw t pinned) bad ∧
    G (1 - expProd (coupledLaw t pinned) (fun q => indBool (g q))) -
      G (1 - expProd (seedLaw t pinned) (fun ω => indBool (f ω))) ≤
      33 * expProd (coupledLaw t pinned) bad := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have hps := seedLaw_isProb ht0 (by grind) pinned
  have hb1 : 0 ≤ expProd (coupledLaw t pinned) (fun q => indBool (g q)) ∧
      expProd (coupledLaw t pinned) (fun q => indBool (g q)) ≤ 1 := by
    refine ⟨expProd_nonneg _ (fun j => (hp j).1) _ (fun q => by cases g q <;> decide), ?_⟩
    have h1 := expProd_mono _ (fun j => (hp j).1) (fun q => indBool (g q)) (fun _ => 1) (fun q => by cases g q <;> decide)
    rwa [expProd_const _ hp 1] at h1
  have hb2 := expProd_indBool_bounds hps f
  have hdiff := coupled_bool_diff_le ht0 ht1 pinned bad hbad_nn (fun q => f (projX q)) g hfg
  rw [expProd_projX t pinned (fun ω => indBool (f ω))] at hdiff
  have hd : (expProd (coupledLaw t pinned) (fun q => indBool (g q)) -
      expProd (seedLaw t pinned) (fun ω => indBool (f ω))).abs ≤ expProd (coupledLaw t pinned) bad := by
    unfold Rat.abs at hdiff ⊢; split at hdiff <;> split <;> grind
  have hlip1 := (rat_abs_le_both (G_lipschitz hb1.1 hb1.2 hb2.1 hb2.2)).1
  have hlip2 := (rat_abs_le_both (G_lipschitz
    (show 0 ≤ 1 - expProd (coupledLaw t pinned) (fun q => indBool (g q)) by grind)
    (show 1 - expProd (coupledLaw t pinned) (fun q => indBool (g q)) ≤ 1 by grind)
    (show 0 ≤ 1 - expProd (seedLaw t pinned) (fun ω => indBool (f ω)) by grind)
    (show 1 - expProd (seedLaw t pinned) (fun ω => indBool (f ω)) ≤ 1 by grind))).1
  have hd2 : ((1 - expProd (coupledLaw t pinned) (fun q => indBool (g q))) -
      (1 - expProd (seedLaw t pinned) (fun ω => indBool (f ω)))).abs =
      (expProd (coupledLaw t pinned) (fun q => indBool (g q)) -
      expProd (seedLaw t pinned) (fun ω => indBool (f ω))).abs := by
    unfold Rat.abs; split <;> split <;> grind
  rw [hd2] at hlip2; exact ⟨by grind, by grind⟩

def badOf {S : Nat} (ts : List (Fin S × Nat)) (q : Fin S → Fin 1999) : Rat :=
  sumListRat (fun p => indBool (thresh p.2 (projU q p.1) != thresh p.2 (projX q p.1))) ts

theorem badOf_nonneg {S : Nat} (ts : List (Fin S × Nat)) (q : Fin S → Fin 1999) : 0 ≤ badOf ts q := by
  unfold badOf; induction ts with
  | nil => simp [sumListRat]
  | cons a as ih =>
    simp only [sumListRat]
    have h1 : 0 ≤ indBool (thresh a.2 (projU q a.1) != thresh a.2 (projX q a.1)) := by
      cases (thresh a.2 (projU q a.1) != thresh a.2 (projX q a.1)) <;> decide
    grind

theorem badOf_ge_one_of_mem {S : Nat} {ts : List (Fin S × Nat)} {p : Fin S × Nat} (hp : p ∈ ts)
    {q : Fin S → Fin 1999} (hne : thresh p.2 (projU q p.1) ≠ thresh p.2 (projX q p.1)) :
    1 ≤ badOf ts q := by
  unfold badOf; induction ts with
  | nil => cases hp
  | cons a as ih =>
    simp only [sumListRat]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have h1 : indBool (thresh p.2 (projU q p.1) != thresh p.2 (projX q p.1)) = 1 := by
        cases h1' : thresh p.2 (projU q p.1) <;> cases h2' : thresh p.2 (projX q p.1) <;> simp_all [indBool]
      have hnn := badOf_nonneg as q; unfold badOf at hnn; rw [h1]; grind
    · have h2 := ih hp'
      have h1 : 0 ≤ indBool (thresh a.2 (projU q a.1) != thresh a.2 (projX q a.1)) := by
        cases (thresh a.2 (projU q a.1) != thresh a.2 (projX q a.1)) <;> decide
      grind

theorem active_credit_step {n S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) (idx : Fin S) (f1 f2 : Option (Fin S))
    (oldWires newWires : List (WireState n S)) (hold_len : oldWires.length ≤ 4)
    (booked : (Fin S → Fin 1000) → Rat) (hbk_lo : ∀ ω, -3 ≤ booked ω)
    (hunpinned : pinned idx = false → (∀ s, f1 = some s → pinned s = false) → (∀ s, f2 = some s → pinned s = false) →
      ∃ (ts : List (Fin S × Nat)) (bookedH : (Fin S → Fin 1999) → Rat) (newCredH : Rat),
        ts.length ≤ 6 ∧ (∀ p ∈ ts, pinned p.1 = false ∧ p.2 ≤ 1000) ∧
        (∀ q, booked (projX q) = bookedH q ∨ (bookedH q - booked (projX q) ≤ 8 ∧ 1 ≤ badOf ts q)) ∧
        newCredH - sumListRat (wireCredit (seedLaw t pinned)) newWires ≤ 320 * expProd (coupledLaw t pinned) (badOf ts) ∧
        sumListRat (wireCredit (seedLaw t pinned)) oldWires ≤ expProd (coupledLaw t pinned) bookedH + newCredH) :
    sumListRat (wireCredit (seedLaw t pinned)) oldWires ≤
      expProd (seedLaw t pinned) booked + sumListRat (wireCredit (seedLaw t pinned)) newWires +
      (1992 * t + 150 * (pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2)) := by
  have hps := seedLaw_isProb ht0 (by grind) pinned
  have hpi_nn : ∀ s, 0 ≤ pinInd pinned s := fun s => by unfold pinInd; cases pinned s <;> decide
  have hpo_nn : ∀ o, 0 ≤ pinIndOpt pinned o := fun o => by cases o with | none => simp [pinIndOpt] | some s => exact hpi_nn s
  have hpin_nn : 0 ≤ pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2 := by
    have := hpi_nn idx; have := hpo_nn f1; have := hpo_nn f2; grind
  by_cases hp_any : pinned idx = true ∨ (∃ s, f1 = some s ∧ pinned s = true) ∨ (∃ s, f2 = some s ∧ pinned s = true)
  · have hpin_ge1 : 1 ≤ pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2 := by
      have h1 := hpi_nn idx; have h2 := hpo_nn f1; have h3 := hpo_nn f2
      rcases hp_any with h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · have : pinInd pinned idx = 1 := by simp [pinInd, h, indBool]
        grind
      · have : pinIndOpt pinned f1 = 1 := by simp [pinIndOpt, hs, h, indBool]
        grind
      · have : pinIndOpt pinned f2 = 1 := by simp [pinIndOpt, hs, h, indBool]
        grind
    have hold_le : sumListRat (wireCredit (seedLaw t pinned)) oldWires ≤ 140 := by
      have h1 := sumListRat_mono (wireCredit (seedLaw t pinned)) (fun _ => (35 : Rat)) oldWires (fun w _ => wireCredit_le_35 hps w)
      rw [sumListRat_const] at h1
      have hlen : (oldWires.length : Rat) ≤ 4 := Rat.natCast_le_natCast.mpr hold_len; grind
    have hnew_nn : 0 ≤ sumListRat (wireCredit (seedLaw t pinned)) newWires := by
      have h1 := sumListRat_mono (fun _ => (0 : Rat)) (wireCredit (seedLaw t pinned)) newWires (fun w _ => wireCredit_nonneg hps w)
      rw [sumListRat_const] at h1; grind
    have hbk_ge : -3 ≤ expProd (seedLaw t pinned) booked := by
      have h1 := expProd_mono (seedLaw t pinned) (fun j => (hps j).1) (fun _ => (-3 : Rat)) booked hbk_lo
      rwa [expProd_const _ hps (-3)] at h1
    grind
  · have hi : pinned idx = false := by cases h : pinned idx <;> simp_all
    have hf1 : ∀ s, f1 = some s → pinned s = false := fun s hs => by cases h : pinned s <;> simp_all
    have hf2 : ∀ s, f2 = some s → pinned s = false := fun s hs => by cases h : pinned s <;> simp_all
    obtain ⟨ts, bookedH, newCredH, hts_len, hts_ok, hbk_diff, hnew_diff, hhyb⟩ := hunpinned hi hf1 hf2
    have hbad_le : expProd (coupledLaw t pinned) (badOf ts) ≤ 6 * t := bad_sum_le ht0 ht1 pinned ts hts_len hts_ok
    have hbk_d := coupled_rat_diff_le ht0 ht1 pinned (badOf ts) 8 (by decide) (badOf_nonneg ts)
      (fun q => booked (projX q)) bookedH hbk_diff
    rw [expProd_projX t pinned booked] at hbk_d
    grind

/-! ### Part 3: Reflection Flip Helpers -/

def flipBool (refl : Bool) (b : Bool) : Bool := if refl then !b else b
def flipSeed (refl : Bool) (u : Fin 1000) : Fin 1000 := if refl then revSeed u else u
def flipThresh (refl : Bool) (a : Nat) : Nat := if refl then 1000 - a else a

theorem thresh_flipSeed {refl : Bool} {a : Nat} (ha : a ≤ 1000) (u : Fin 1000) :
    thresh a (flipSeed refl u) = flipBool refl (thresh (flipThresh refl a) u) := by
  cases refl
  · rfl
  · simp only [flipSeed, flipBool, flipThresh, ↓reduceIte]
    have h := thresh_rev ha u
    cases h1 : thresh a (revSeed u) <;> cases h2 : thresh (1000 - a) u <;> simp_all

theorem flipBool_invol (refl : Bool) (b : Bool) : flipBool refl (flipBool refl b) = b := by
  cases refl <;> cases b <;> rfl

theorem flipSeed_invol (refl : Bool) (u : Fin 1000) : flipSeed refl (flipSeed refl u) = u := by
  cases refl
  · rfl
  · exact revSeed_invol u

theorem unifE_flipSeed (refl : Bool) (φ : Fin 1000 → Rat) : unifE (fun u => φ (flipSeed refl u)) = unifE φ := by
  cases refl
  · rfl
  · exact unifE_revSeed φ

theorem monoObs_flip_compose {S : Nat} (refl : Bool)
    {b1 b2 : Obs S} (hb1 : MonoObs b1) (hb2 : MonoObs b2) (s : Fin S)
    (fn : Bool → Bool → Fin 1000 → Bool)
    (hfn : ∀ a1 a1' a2 a2' u u', (a1 = true → a1' = true) → (a2 = true → a2' = true) → u.val ≤ u'.val →
      fn a1 a2 u = true → fn a1' a2' u' = true) :
    MonoObs (fun ω => flipBool refl (fn (flipBool refl (b1 ω)) (flipBool refl (b2 ω)) (flipSeed refl (ω s)))) := by
  intro ω1 ω2 hle h1
  cases refl
  · exact hfn _ _ _ _ _ _ (hb1 ω1 ω2 hle) (hb2 ω1 ω2 hle) (hle s) h1
  · simp only [flipBool, flipSeed, ↓reduceIte, Bool.not_eq_true'] at h1 ⊢
    by_cases h2 : fn (!(b1 ω2)) (!(b2 ω2)) (revSeed (ω2 s)) = true
    · have h1' : fn (!(b1 ω1)) (!(b2 ω1)) (revSeed (ω1 s)) = true :=
        hfn _ _ _ _ _ _
          (fun h => by
            cases hb : b1 ω1
            · rfl
            · have := hb1 ω1 ω2 hle hb; simp_all)
          (fun h => by
            cases hb : b2 ω1
            · rfl
            · have := hb2 ω1 ω2 hle hb; simp_all)
          (by simp only [revSeed]; have := hle s; have := (ω1 s).isLt; have := (ω2 s).isLt; omega) h2
      rw [h1] at h1'; cases h1'
    · cases h3 : fn (!(b1 ω2)) (!(b2 ω2)) (revSeed (ω2 s)) <;> simp_all

end SplitPriceStepCore
