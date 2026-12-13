module

public import SplitPricePinningHelpers

/-!
# `SplitPricePinning`: Machine-Checked Pinning Lemma (Lemma 1 of `split_price.tex`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero reals/calculus).
Proves Lemma 1 uniformly over all coordinatewise increasing `f : (Fin S → Fin 1000) → Rat`
in `[0, 1]`: there exist `t ∈ [0, ε]` and `pinned : Fin S → Bool` with `countPins pinned ≤ m`
such that `Var_{seedLaw t pinned}(f) ≤ ((1 / rho^(2*d)) * β + 1 / d) * (2 / ε)` whenever
`2000 / m ≤ β * β`.
-/

@[expose] public section

namespace SplitPricePinning

open SplinePotential ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceHyper SplitPriceSpectral

private theorem hybrid_inf_sum_le {S : Nat} (f : (Fin S → Fin 1000) → Rat) (hf_mono : MonoFin f)
    {t δ ε : Rat} (ht0 : 0 ≤ t) (hδ0 : 0 < δ) (htd : t + δ ≤ ε) (hε1 : ε ≤ 1 / 2000)
    (hδS : 2000 * δ * (S : Rat) ≤ 1 / 2) (pinned : Fin S → Bool)
    (hdiff : expProd (seedLaw (t + δ) pinned) f - expProd (seedLaw t pinned) f ≤ δ / ε) :
    sumFinRat (fun i : Fin S => if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)) ≤ 2 / ε := by
  have hprob : ∀ j, IsProb (seedLaw t pinned j) := seedLaw_isProb ht0 (by grind) pinned
  let hybrid : Nat → Fin S → (Fin 1000 → Rat) := fun k j =>
    if j.val < k then seedLaw (t + δ) pinned j else seedLaw t pinned j
  have hhyb_prob : ∀ k j, IsProb (hybrid k j) := fun k j => by
    unfold hybrid; split
    · exact seedLaw_isProb (by grind) (by grind) pinned j
    · exact hprob j
  have hhyb_step : ∀ k (hk : k < S),
      expProd (hybrid (k + 1)) f - expProd (hybrid k) f =
      if pinned ⟨k, hk⟩ then 0 else δ * expProd (hybrid k) (rangeCoord ⟨k, hk⟩ f) := by
    intro k hk; let i : Fin S := ⟨k, hk⟩
    have hrew : hybrid (k + 1) = fun j => if j = i then seedLaw (t + δ) pinned i else hybrid k j := by
      funext j; unfold hybrid
      by_cases hji : j = i
      · subst hji; simp [i]
      · have hne : j.val ≠ k := fun h => hji (Fin.ext h)
        by_cases hlt : j.val < k <;> simp [hji, hlt, show j.val < k + 1 ↔ j.val < k by omega]
    rw [hrew, expProd_swap_law (hybrid k) (hhyb_prob k) i (seedLaw (t + δ) pinned i) f]
    have hhi : hybrid k i = seedLaw t pinned i := by unfold hybrid; simp [i]
    by_cases hpi : pinned ⟨k, hk⟩ = true
    · simp only [hpi, ↓reduceIte, hhi, seedLaw, i]
      have hz : (fun ω => sumFinRat (fun x => (pinLaw x - pinLaw x) * f (setCoord ω ⟨k, hk⟩ x))) = (fun _ => 0) := by
        funext ω; rw [sumFinRat_congr _ (fun _ => 0) (fun x => by grind), sumFinRat_const]; grind
      rw [hz, expProd_zero]
    · have hpF : pinned ⟨k, hk⟩ = false := by cases h : pinned ⟨k, hk⟩ <;> simp_all
      simp only [hpF, Bool.false_eq_true, ↓reduceIte, hhi, seedLaw, i, ← expProd_mul_left]
      apply expProd_congr; intro ω; rw [sumFinRat_eq_sumPrefix]
      have hfn : ∀ m, m < 1000 → (if hm : m < 1000 then (tiltLaw (t + δ) ⟨m, hm⟩ - tiltLaw t ⟨m, hm⟩) * f (setCoord ω ⟨k, hk⟩ ⟨m, hm⟩) else 0) =
          (if m = 999 then δ * f (setCoord ω ⟨k, hk⟩ ⟨999, by omega⟩) else 0) +
          (if m = 0 then (-δ) * f (setCoord ω ⟨k, hk⟩ ⟨0, by omega⟩) else 0) := fun m hm => by
        simp only [hm, ↓reduceDIte, tiltLaw]
        by_cases h0 : m = 0
        · subst h0; simp; grind
        · by_cases h9 : m = 999
          · subst h9; simp; grind
          · simp [h0, h9]; grind
      rw [sumPrefix_congr _ _ 1000 hfn, sumPrefix_add,
          sumPrefix_indicator 1000 999 _ (by omega), sumPrefix_indicator 1000 0 _ (by omega)]
      unfold rangeCoord; grind
  have hhyb_scale : ∀ k (i : Fin S), (1 / 2 : Rat) * expProd (seedLaw t pinned) (rangeCoord i f) ≤
      expProd (hybrid k) (rangeCoord i f) := fun k i => by
    have h2000 : 2000 * δ ≤ 1 := by grind
    have hbern : (1 / 2 : Rat) ≤ (1 - 2000 * δ) ^ S := by
      have := bernoulli_ge (show 0 ≤ 2000 * δ by grind) h2000 S; grind
    have hpt : ∀ j x, (1 - 2000 * δ) * seedLaw t pinned j x ≤ hybrid k j x := fun j x => by
      unfold hybrid; split
      · unfold seedLaw; cases pinned j
        · simp only [Bool.false_eq_true, ↓reduceIte, tiltLaw]
          by_cases h0 : x.val = 0
          · simp only [h0, ↓reduceIte]
            have := rat_mul_nonneg (show 0 ≤ 1 / 2000 - t by grind) (show 0 ≤ 2000 * δ by grind); grind
          · by_cases h9 : x.val = 999
            · simp only [h9, ↓reduceIte]
              have := rat_mul_nonneg (show 0 ≤ 2000 * δ by grind) (show 0 ≤ (1 / 1000 : Rat) + t by grind); grind
            · simp only [h0, h9, ↓reduceIte]; grind
        · simp only [↓reduceIte, pinLaw]
          by_cases h9 : x.val = 999 <;> simp [h9] <;> grind
      · have := rat_mul_nonneg (show 0 ≤ 2000 * δ by grind) ((hprob j).1 x); grind
    have hsc := expProd_scale_ge (seedLaw t pinned) (hybrid k) (1 - 2000 * δ) (by grind)
      (fun j => (hprob j).1) hpt (rangeCoord i f) (rangeCoord_nonneg hf_mono i)
    have hnn := expProd_nonneg _ (fun j => (hprob j).1) _ (rangeCoord_nonneg hf_mono i)
    have := rat_mul_nonneg (show 0 ≤ (1 - 2000 * δ) ^ S - 1 / 2 by grind) hnn; grind
  have htel : expProd (seedLaw (t + δ) pinned) f - expProd (seedLaw t pinned) f =
      sumFinRat (fun i : Fin S => expProd (hybrid (i.val + 1)) f - expProd (hybrid i.val) f) := by
    rw [sumFinRat_eq_sumPrefix]
    rw [sumPrefix_congr _ (fun k => expProd (hybrid (k + 1)) f - expProd (hybrid k) f) S (fun k hk => by simp [hk])]
    have hfold : ∀ n, sumPrefix (fun k => expProd (hybrid (k + 1)) f - expProd (hybrid k) f) n =
        expProd (hybrid n) f - expProd (hybrid 0) f := fun n => by
      induction n with | zero => simp [sumPrefix]; grind | succ k ih => simp only [sumPrefix, ih]; grind
    rw [hfold S, show hybrid 0 = seedLaw t pinned by funext j; unfold hybrid; simp,
        show hybrid S = seedLaw (t + δ) pinned by funext j; unfold hybrid; simp [j.isLt]]
  let I' : Fin S → Rat := fun i => if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)
  have hlb_sum : (δ / 2) * sumFinRat I' ≤ expProd (seedLaw (t + δ) pinned) f - expProd (seedLaw t pinned) f := by
    rw [htel, ← sumFinRat_mul_left]; apply sumFinRat_mono; intro i; rw [hhyb_step i.val i.isLt]
    simp only [I']; cases pinned i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hhyb_scale i.val i
      have := rat_mul_nonneg (show 0 ≤ δ by grind) (show 0 ≤ expProd (hybrid i.val) (rangeCoord i f) - (1 / 2) * expProd (seedLaw t pinned) (rangeCoord i f) by grind); grind
    · simp
  have hε0 : 0 < ε := by grind
  have h1 : (2 / ε) * (δ / 2) = δ / ε := by
    apply rat_mul_right_cancel (show ε ≠ 0 by grind)
    have hc1 : (2 / ε) * ε = 2 := Rat.div_mul_cancel (by grind)
    have hc2 : (δ / ε) * ε = δ := Rat.div_mul_cancel (by grind); grind
  by_cases h : sumFinRat I' ≤ 2 / ε; exact h
  · exfalso; have := Rat.mul_lt_mul_of_pos_right (show 2 / ε - sumFinRat I' < 0 by grind) (show 0 < δ / 2 by grind); grind

private theorem single_pin_inf_le {S : Nat} (f : (Fin S → Fin 1000) → Rat) (hf_mono : MonoFin f)
    {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2000) (pinned : Fin S → Bool) (i : Fin S) (hpF : pinned i = false)
    {c : Rat} (hstep : expProd (seedLaw t (setPin pinned i true)) f - expProd (seedLaw t pinned) f ≤ c) :
    expProd (seedLaw t pinned) (rangeCoord i f) ≤ 2000 * c := by
  have hprob : ∀ j, IsProb (seedLaw t pinned j) := seedLaw_isProb ht0 (by grind) pinned
  have hrew : seedLaw t (setPin pinned i true) = fun j => if j = i then pinLaw else seedLaw t pinned j := by
    funext j; unfold seedLaw setPin; by_cases hji : j = i <;> simp [hji]
  rw [hrew, expProd_swap_law (seedLaw t pinned) hprob i pinLaw f] at hstep
  have hlb : (1 / 2000 : Rat) * expProd (seedLaw t pinned) (rangeCoord i f) ≤
      expProd (seedLaw t pinned) (fun ω => sumFinRat (fun x => (pinLaw x - seedLaw t pinned i x) * f (setCoord ω i x))) := by
    rw [← expProd_mul_left]; apply expProd_mono _ (fun j => (hprob j).1); intro ω
    have h999 : sumFinRat (fun x => pinLaw x * f (setCoord ω i x)) = f (setCoord ω i ⟨999, by omega⟩) := by
      rw [sumFinRat_eq_sumPrefix]
      rw [sumPrefix_congr _ (fun k => if k = 999 then f (setCoord ω i ⟨999, by omega⟩) else 0) 1000
            (fun k hk => by
              by_cases h9 : k = 999
              · subst h9; simp [hk, pinLaw]
              · simp [hk, pinLaw, h9]),
          sumPrefix_indicator 1000 999 _ (by omega)]
    have hsum_eq : sumFinRat (fun x => (pinLaw x - seedLaw t pinned i x) * f (setCoord ω i x)) =
        sumFinRat (fun x => tiltLaw t x * (f (setCoord ω i ⟨999, by omega⟩) - f (setCoord ω i x))) := by
      have hsi : seedLaw t pinned i = tiltLaw t := by unfold seedLaw; simp [hpF]
      have hL : sumFinRat (fun x => (pinLaw x - seedLaw t pinned i x) * f (setCoord ω i x)) =
          f (setCoord ω i ⟨999, by omega⟩) - sumFinRat (fun x => tiltLaw t x * f (setCoord ω i x)) := by
        rw [hsi, sumFinRat_congr _ (fun x => pinLaw x * f (setCoord ω i x) - tiltLaw t x * f (setCoord ω i x)) (fun x => by grind),
            sumFinRat_sub, h999]
      have hR : sumFinRat (fun x => tiltLaw t x * (f (setCoord ω i ⟨999, by omega⟩) - f (setCoord ω i x))) =
          f (setCoord ω i ⟨999, by omega⟩) - sumFinRat (fun x => tiltLaw t x * f (setCoord ω i x)) := by
        rw [sumFinRat_congr _ (fun x => tiltLaw t x * f (setCoord ω i ⟨999, by omega⟩) - tiltLaw t x * f (setCoord ω i x)) (fun x => by grind),
            sumFinRat_sub, sumFinRat_mul_right, (tiltLaw_isProb ht0 (by grind)).2]; grind
      rw [hL, hR]
    rw [hsum_eq, sumFinRat_split_one ⟨0, by omega⟩]
    have hrest : 0 ≤ sumFinRat (fun x : Fin 1000 => if x = ⟨0, by omega⟩ then 0 else
        tiltLaw t x * (f (setCoord ω i ⟨999, by omega⟩) - f (setCoord ω i x))) :=
      sumFinRat_nonneg _ fun x => by
        by_cases hx : x = ⟨0, by omega⟩
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact rat_mul_nonneg ((tiltLaw_isProb ht0 (by grind)).1 x) (by
            have := hf_mono (setCoord ω i x) (setCoord ω i ⟨999, by omega⟩) (fun j => by
              unfold setCoord
              by_cases hj : j = i
              · simp only [hj, ↓reduceIte]; show x.val ≤ 999; omega
              · simp [hj])
            grind)
    have h0 := tiltLaw_lb ht0 ht1 ⟨0, by omega⟩
    have := rat_mul_nonneg (show 0 ≤ tiltLaw t ⟨0, by omega⟩ - 1 / 2000 by grind) (rangeCoord_nonneg hf_mono i ω)
    unfold rangeCoord at *; grind
  grind

private theorem spectral_var_from_inf {S d : Nat} (f : (Fin S → Fin 1000) → Rat)
    (hf_mono : MonoFin f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    {t ε β : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2000) (hβ0 : 0 < β) (hd : 1 ≤ d)
    (pinned : Fin S → Bool)
    (hsumI : sumFinRat (fun i : Fin S => if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)) ≤ 2 / ε)
    (hmaxI : ∀ i : Fin S, (if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)) ≤ β * β) :
    expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f) ≤
      ((1 / rho ^ (2 * d)) * β + 1 / (d : Rat)) * (2 / ε) := by
  let I' : Fin S → Rat := fun i => if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)
  have hprob : ∀ j, IsProb (seedLaw t pinned j) := seedLaw_isProb ht0 (by grind) pinned
  have hlb_atom : ∀ i x, seedLaw t pinned i x = 0 ∨ 1 / 2025 ≤ seedLaw t pinned i x := fun i x => by
    unfold seedLaw; cases pinned i
    · simp only [Bool.false_eq_true, ↓reduceIte]; right; have := tiltLaw_lb ht0 ht1 x; grind
    · simp only [↓reduceIte, pinLaw]
      by_cases h9 : x.val = 999
      · simp only [h9, ↓reduceIte]; right; grind
      · simp [h9]
  have hspec := var_le_spectral_split (seedLaw t pinned) hprob (r := rho) (by unfold rho; grind) (by unfold rho; grind) hd f
  have hT_bound : ∀ i : Fin S,
      expProd (seedLaw t pinned) (fun ω => sq (noiseOp (seedLaw t pinned) rho (diffCoord (seedLaw t pinned) i f) ω)) ≤ β * I' i := fun i => by
    have ⟨habs1, hEa_le⟩ := diffCoord_abs_le t ht0 ht1 pinned f hf_mono hf0 hf1 i
    have hdual := noiseOp_duality (seedLaw t pinned) hprob hlb_atom (diffCoord (seedLaw t pinned) i f) habs1
    have hI_nn : 0 ≤ I' i := by
      simp only [I']; by_cases hpi : pinned i = true
      · simp [hpi]
      · simp only [hpi]; exact expProd_nonneg _ (fun j => (hprob j).1) _ (rangeCoord_nonneg hf_mono i)
    let a := expProd (seedLaw t pinned) (fun ω => (diffCoord (seedLaw t pinned) i f ω).abs)
    have hEa_nn : 0 ≤ a := expProd_nonneg _ (fun j => (hprob j).1) _ fun ω => by unfold Rat.abs; grind
    have hsq : sq a ≤ sq (I' i) := by have := rat_mul_nonneg (show 0 ≤ I' i - a by grind) (show 0 ≤ I' i + a by grind); grind
    have h3 : a * sq a ≤ I' i * sq (I' i) := by
      have h1 := rat_mul_nonneg hEa_nn (show 0 ≤ sq (I' i) - sq a by grind)
      have h2 := rat_mul_nonneg (show 0 ≤ I' i - a by grind) (rat_sq_nonneg (I' i)); grind
    have h4 : I' i * sq (I' i) ≤ sq (β * I' i) := by
      have := rat_mul_nonneg (show 0 ≤ β * β - I' i by have := hmaxI i; grind) (rat_sq_nonneg (I' i)); grind
    exact le_of_sq_le_sq (expProd_nonneg _ (fun j => (hprob j).1) _ fun ω => rat_sq_nonneg _)
      (rat_mul_nonneg (by grind) hI_nn) (by grind)
  have hD_bound : ∀ i : Fin S, expProd (seedLaw t pinned) (fun ω => sq (diffCoord (seedLaw t pinned) i f ω)) ≤ I' i := fun i => by
    have ⟨habs1, hEa_le⟩ := diffCoord_abs_le t ht0 ht1 pinned f hf_mono hf0 hf1 i
    have hle : expProd (seedLaw t pinned) (fun ω => sq (diffCoord (seedLaw t pinned) i f ω)) ≤
        expProd (seedLaw t pinned) (fun ω => (diffCoord (seedLaw t pinned) i f ω).abs) :=
      expProd_mono _ (fun j => (hprob j).1) _ _ fun ω => by
        let v := diffCoord (seedLaw t pinned) i f ω
        have h1 : sq v = v.abs * v.abs := by unfold sq Rat.abs; grind
        have h2 := rat_mul_nonneg (show 0 ≤ v.abs by unfold Rat.abs; grind) (show 0 ≤ 1 - v.abs by have := habs1 ω; grind)
        grind
    exact Rat.le_trans hle hEa_le
  have hsumT : sumFinRat (fun i => expProd (seedLaw t pinned) (fun ω => sq (noiseOp (seedLaw t pinned) rho (diffCoord (seedLaw t pinned) i f) ω))) ≤ β * sumFinRat I' := by
    rw [← sumFinRat_mul_left]; exact sumFinRat_mono _ _ hT_bound
  have hsumD : sumFinRat (fun i => expProd (seedLaw t pinned) (fun ω => sq (diffCoord (seedLaw t pinned) i f ω))) ≤ sumFinRat I' :=
    sumFinRat_mono _ _ hD_bound
  have hr2d_pos : 0 < rho ^ (2 * d) := by
    have hρ : 0 < rho := by unfold rho; grind
    suffices ∀ n : Nat, 0 < rho ^ n from this (2 * d)
    intro n; induction n with | zero => rw [Rat.pow_zero]; decide | succ k ihk => rw [Rat.pow_succ]; have := Rat.mul_lt_mul_of_pos_left hρ ihk; simpa using this
  have hc1 : 0 ≤ 1 / rho ^ (2 * d) := rat_div_nonneg (by decide) hr2d_pos
  have hc2 : 0 ≤ 1 / (d : Rat) := rat_div_nonneg (by decide) (by have : ((0 : Nat) : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (by omega); simpa using this)
  have hcomb1 := rat_mul_nonneg hc1 (show 0 ≤ β * sumFinRat I' - sumFinRat (fun i => expProd (seedLaw t pinned) (fun ω => sq (noiseOp (seedLaw t pinned) rho (diffCoord (seedLaw t pinned) i f) ω))) by grind)
  have hcomb2 := rat_mul_nonneg hc2 (show 0 ≤ sumFinRat I' - sumFinRat (fun i => expProd (seedLaw t pinned) (fun ω => sq (diffCoord (seedLaw t pinned) i f ω))) by grind)
  have hcomb3 := rat_mul_nonneg (show 0 ≤ (1 / rho ^ (2 * d)) * β + 1 / (d : Rat) by have := rat_mul_nonneg hc1 (show 0 ≤ β by grind); grind) (show 0 ≤ 2 / ε - sumFinRat I' by grind)
  grind

/-- **Lemma 1 (The Pinning Lemma of `split_price.tex`, Pure Rational Form):**
    For any increasing `f : (Fin S → Fin 1000) → Rat` in `[0, 1]`, any `ε ∈ (0, 1/2000]`,
    any `d ≥ 1`, `m ≥ 1`, and `β > 0` with `2000 / m ≤ β * β`, there exist `t ∈ [0, ε]`
    and a pin mask `pinned : Fin S → Bool` with `countPins pinned ≤ m` such that
    `Var_{seedLaw t pinned}(f) ≤ ((1 / rho^(2*d)) * β + 1 / d) * (2 / ε)`. -/
theorem pinning_lemma {S : Nat} (f : (Fin S → Fin 1000) → Rat)
    (hf_mono : MonoFin f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    {ε : Rat} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2000)
    {d m : Nat} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {β : Rat} (hβ0 : 0 < β) (hβ : 2000 / (m : Rat) ≤ β * β) :
    ∃ (t : Rat) (pinned : Fin S → Bool),
      0 ≤ t ∧ t ≤ ε ∧ countPins pinned ≤ m ∧
      expProd (seedLaw t pinned) (fun ω => sq (f ω)) - sq (expProd (seedLaw t pinned) f) ≤
        ((1 / rho ^ (2 * d)) * β + 1 / (d : Rat)) * (2 / ε) := by
  let L : Nat := 4000 * (S + 1)
  have hL : 1 ≤ L := by omega
  have hL_pos : (0 : Rat) < (L : Rat) := by have : ((0 : Nat) : Rat) < (L : Rat) := Rat.natCast_lt_natCast.mpr (by omega); simpa using this
  have hm_pos : (0 : Rat) < (m : Rat) := by have : ((0 : Nat) : Rat) < (m : Rat) := Rat.natCast_lt_natCast.mpr (by omega); simpa using this
  let δ : Rat := ε / (L : Rat)
  have hδ0 : 0 < δ := by
    have hinv : 0 < (L : Rat)⁻¹ := by
      by_cases h : 0 < (L : Rat)⁻¹
      · exact h
      · exfalso; have hmul := Rat.mul_le_mul_of_nonneg_left (show (L : Rat)⁻¹ ≤ 0 by grind) (show (0 : Rat) ≤ (L : Rat) by grind)
        rw [Rat.mul_inv_cancel (L : Rat) (by grind), Rat.mul_zero] at hmul; grind
    change 0 < ε / (L : Rat)
    rw [Rat.div_def]; have := Rat.mul_lt_mul_of_pos_left hinv hε0; simpa using this
  let obj : Rat → (Fin S → Bool) → Rat := fun t A => expProd (seedLaw t A) f - (countPins A : Rat) / (m : Rat)
  let bestA : Rat → (Fin S → Bool) := fun t => Classical.choose (exists_max_pins (obj t))
  have hbest : ∀ t A, obj t A ≤ obj t (bestA t) := fun t => Classical.choose_spec (exists_max_pins (obj t))
  let F : Nat → Rat := fun r => obj ((r : Rat) * δ) (bestA ((r : Rat) * δ))
  have hF0 : 0 ≤ F 0 := by
    have h0 := hbest 0 (fun _ => false)
    have hE0 : 0 ≤ expProd (seedLaw 0 (fun _ => false)) f :=
      expProd_nonneg _ (fun j => (seedLaw_isProb (by decide) (by grind) _ j).1) _ hf0
    simp only [F, obj, countPins_false] at h0 ⊢; grind
  have hFL : F L ≤ 1 := by
    have htL : (L : Rat) * δ = ε := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
    have hE1 : expProd (seedLaw ε (bestA ε)) f ≤ 1 := by
      have h := expProd_mono (seedLaw ε (bestA ε)) (fun j => (seedLaw_isProb (by grind) (by grind) _ j).1) f (fun _ => 1) hf1
      rwa [expProd_const _ (seedLaw_isProb (by grind) (by grind) _) 1] at h
    have hcp : (0 : Rat) ≤ (countPins (bestA ε) : Rat) / (m : Rat) := rat_div_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hm_pos
    simp only [F, htL, obj]; grind
  obtain ⟨r, hrL, hstep⟩ := pigeonhole_step F hL (by grind)
  let t : Rat := (r : Rat) * δ
  let pinned : Fin S → Bool := bestA t
  have ht0 : 0 ≤ t := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le r)) (by grind)
  have htd : t + δ ≤ ε := by
    have hr1 : ((r + 1 : Nat) : Rat) ≤ (L : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have h1 := rat_mul_nonneg (show 0 ≤ (L : Rat) - ((r + 1 : Nat) : Rat) by grind) (show 0 ≤ δ by grind)
    have htL : (L : Rat) * δ = ε := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by grind)
    rw [Rat.natCast_add] at h1; grind
  have hprob : ∀ j, IsProb (seedLaw t pinned j) := seedLaw_isProb ht0 (by grind) pinned
  have hpins_le : countPins pinned ≤ m := by
    have h0 := hbest t (fun _ => false)
    have hE0 : 0 ≤ expProd (seedLaw t (fun _ => false)) f :=
      expProd_nonneg (seedLaw t (fun _ => false)) (fun j => (seedLaw_isProb ht0 (by grind) _ j).1) f hf0
    have hE1 : expProd (seedLaw t pinned) f ≤ 1 := by
      have h := expProd_mono (seedLaw t pinned) (fun j => (hprob j).1) f (fun _ => 1) hf1
      rwa [expProd_const _ hprob 1] at h
    simp only [obj, countPins_false] at h0
    have hmul := rat_mul_nonneg (show 0 ≤ 1 - (countPins pinned : Rat) / (m : Rat) by grind) (show 0 ≤ (m : Rat) by grind)
    have hcm : ((countPins pinned : Rat) / (m : Rat)) * (m : Rat) = (countPins pinned : Rat) := Rat.div_mul_cancel (by grind)
    exact Rat.natCast_le_natCast.mp (by grind)
  have hdiff_le : expProd (seedLaw (t + δ) pinned) f - expProd (seedLaw t pinned) f ≤ δ / ε := by
    have h1 : obj (t + δ) pinned ≤ F (r + 1) := by
      have heq : ((r + 1 : Nat) : Rat) * δ = t + δ := by rw [Rat.natCast_add]; grind
      simpa only [F, heq] using hbest (t + δ) pinned
    have hde : 1 / (L : Rat) = δ / ε := by
      apply rat_mul_right_cancel (show ε ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]
      apply rat_mul_right_cancel (show (L : Rat) ≠ 0 by grind)
      have h1' : (1 / (L : Rat)) * (L : Rat) = 1 := Rat.div_mul_cancel (by grind)
      have h2' : δ * (L : Rat) = ε := Rat.div_mul_cancel (by grind); grind
    simp only [F, obj] at hstep h1; grind
  have hδS : 2000 * δ * (S : Rat) ≤ 1 / 2 := by
    have hSL : (4000 * S : Rat) ≤ (L : Rat) := by
      have h' := Rat.natCast_le_natCast.mpr (show 4000 * S ≤ L by omega); simpa [Rat.natCast_mul] using h'
    have h1 := rat_div_nonneg (show 0 ≤ (L : Rat) - 4000 * (S : Rat) by grind) (show (0 : Rat) < 4000 * (L : Rat) by grind)
    have hid : ((L : Rat) - 4000 * (S : Rat)) / (4000 * (L : Rat)) = 1 / 4000 - (S : Rat) / (L : Rat) := by
      apply rat_mul_right_cancel (show 4000 * (L : Rat) ≠ 0 by grind); rw [Rat.div_mul_cancel (by grind)]
      have hc : ((S : Rat) / (L : Rat)) * (L : Rat) = (S : Rat) := Rat.div_mul_cancel (by grind); grind
    have h2 := rat_div_nonneg (show 0 ≤ 1 - 2000 * ε by grind) hL_pos
    have h2' : 2000 * δ ≤ 1 / (L : Rat) := by
      change 2000 * (ε / (L : Rat)) ≤ 1 / (L : Rat)
      rw [Rat.div_def] at h2; rw [Rat.div_def, Rat.div_def]; grind
    have h3 := rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le S)) (show 0 ≤ 1 / (L : Rat) - 2000 * δ by grind)
    rw [hid] at h1; rw [Rat.div_def] at h1 ⊢; grind
  have hsumI := hybrid_inf_sum_le f hf_mono ht0 hδ0 htd hε1 hδS pinned hdiff_le
  have hmaxI : ∀ i : Fin S, (if pinned i then 0 else expProd (seedLaw t pinned) (rangeCoord i f)) ≤ β * β := fun i => by
    by_cases hpi : pinned i = true
    · simp only [hpi, ↓reduceIte]; exact rat_sq_nonneg β
    · have hpF : pinned i = false := by cases h : pinned i <;> simp_all
      simp only [hpF, Bool.false_eq_true, ↓reduceIte]
      have hopt := hbest t (setPin pinned i true)
      simp only [obj, countPins_set_true pinned i hpF, Rat.natCast_add] at hopt
      have hstep_i : expProd (seedLaw t (setPin pinned i true)) f - expProd (seedLaw t pinned) f ≤ 1 / (m : Rat) := by
        rw [Rat.div_def, Rat.div_def] at hopt; rw [Rat.div_def]; grind
      have hle := single_pin_inf_le f hf_mono ht0 (by grind) pinned i hpF hstep_i
      rw [Rat.div_def] at hβ hle; grind
  exact ⟨t, pinned, ht0, by grind, hpins_le, spectral_var_from_inf f hf_mono hf0 hf1 ht0 (by grind) hβ0 hd pinned hsumI hmaxI⟩

end SplitPricePinning
