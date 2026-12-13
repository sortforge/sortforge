module

public import SplitPriceStepRoleL

/-!
# `SplitPriceStepHH`: Same-Polarity Fair-Guard Rules (`H_i + H_j` and `L_i + L_j`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements all 12 fair-same-side pairs (`H1/H1p/H2` vs `H1/H1p/H2` and reflected
`L1/L1p/L2` vs `L1/L1p/L2`), handling both shared (`s1 = s2`) and independent
(`s1 ≠ s2`) fair guards via `const_rules_all` (#15–17).
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

inductive FairKind (S : Nat) where
  | D1 (s : Fin S)
  | D1p (s : Fin S)
  | D2 (s : Fin S)

def fairWire {n S : Nat} (refl : Bool) : FairKind S → WireState n S
  | .D1 s => if refl then .L1 s else .H1 s
  | .D1p s => if refl then .L1p s else .H1p s
  | .D2 s => if refl then .L2 s else .H2 s

def fairSeed {S : Nat} : FairKind S → Fin S
  | .D1 s | .D1p s | .D2 s => s

def fairIsD2 {S : Nat} : FairKind S → Bool
  | .D2 _ => true
  | _ => false

def fairDeg {S : Nat} (k : FairKind S) : Rat := if fairIsD2 k then 2 else 1

private theorem hh_credit_ineq {S : Nat} (law : Fin S → Fin 1000 → Rat) (refl : Bool)
    (kLo kHi : FairKind S) (hord : fairIsD2 kLo = true → fairIsD2 kHi = true) :
    let qLo : Rat := if fairIsD2 kLo then 5 / 8 else 1 / 2
    let qHi : Rat := if fairIsD2 kHi then 832 / 1000 else 3 / 4
    wireCredit law (fairWire (n := 1) refl kLo) + wireCredit law (fairWire (n := 1) refl kHi) ≤
      (fairDeg kHi + 1) * qHi + (fairDeg kLo - 1) * qLo + h qLo + h qHi := by
  have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  have hsym58 : h (5 / 8) = h (3 / 8) := by
    have := h_symm (show (0 : Rat) ≤ 3 / 8 by grind) (show (3 / 8 : Rat) ≤ 1 by grind)
    rwa [show (1 : Rat) - 3 / 8 = 5 / 8 by grind] at this
  cases kLo <;> cases kHi <;> cases refl <;>
    simp only [fairWire, fairIsD2, fairDeg, wireCredit, Bool.false_eq_true, ↓reduceIte] at hord ⊢
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (3 / 4) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; generalize h (1 / 2) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
  · exact absurd (hord True.intro) (by decide)
  · exact absurd (hord True.intro) (by decide)
  · exact absurd (hord True.intro) (by decide)
  · exact absurd (hord True.intro) (by decide)
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hsym58]; generalize h (3 / 8) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
  · have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hsym58]; generalize h (3 / 8) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind

theorem hh_bk_le {n S : Nat} (refl : Bool) (kLo kHi : FairKind S) (bLo bHi : Bool)
    (hord : (refl = false → bLo = true → bHi = true) ∧ (refl = true → bHi = true → bLo = true)) :
    (fairDeg kHi + 1) * indBool (flipBool refl bHi) + (fairDeg kLo - 1) * indBool (flipBool refl bLo) ≤
      wireUnbooked (fairWire (n := n) refl kLo) bLo +
      wireUnbooked (fairWire (n := n) refl kHi) bHi + (if bLo ≠ bHi then 1 else 0) := by
  have hd : ∀ (k : FairKind S) (b : Bool),
      wireUnbooked (fairWire (n := n) refl k) b = fairDeg k * indBool (flipBool refl b) := fun k b => by
    cases k <;> cases refl <;> cases b <;> simp [fairWire, fairDeg, fairIsD2, wireUnbooked, flipBool, indBool] <;> grind
  rw [hd, hd]
  cases refl <;> cases bLo <;> cases bHi <;>
    simp only [flipBool, indBool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, ne_eq, not_false_eq_true, not_true_eq_false]
  · grind
  · grind
  · exact absurd (hord.1 rfl rfl) (by decide)
  · grind
  · grind
  · exact absurd (hord.2 rfl rfl) (by decide)
  · grind
  · grind

def stepHH {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (kLo kHi : FairKind S) (hord : fairIsD2 kLo = true → fairIsD2 kHi = true)
    (hmatch : (st c.lo = fairWire refl kLo ∧ st c.hi = fairWire refl kHi) ∨
              (st c.hi = fairWire refl kLo ∧ st c.lo = fairWire refl kHi)) :
    StepOut net1 c idx st := by
  let sLo := fairSeed kLo; let sHi := fairSeed kHi
  have hsLo_lt : sLo.val < idx.val := by
    rcases hmatch with ⟨h, _⟩ | ⟨h, _⟩
    · have hf := hval.fg_lt c.lo; rw [h] at hf; cases kLo <;> cases refl <;> exact hf
    · have hf := hval.fg_lt c.hi; rw [h] at hf; cases kLo <;> cases refl <;> exact hf
  have hsHi_lt : sHi.val < idx.val := by
    rcases hmatch with ⟨_, h⟩ | ⟨_, h⟩
    · have hf := hval.fg_lt c.hi; rw [h] at hf; cases kHi <;> cases refl <;> exact hf
    · have hf := hval.fg_lt c.lo; rw [h] at hf; cases kHi <;> cases refl <;> exact hf
  let shared : Bool := decide (sLo = sHi)
  let rLo : Nat := if fairIsD2 kLo then 250 else 0
  let rHi : Nat := if shared then (if fairIsD2 kHi then 664 else 500) else (if fairIsD2 kHi then 328 else 0)
  have hr_le : rLo ≤ rHi := by
    dsimp only [rLo, rHi]; cases h1 : fairIsD2 kLo <;> cases h2 : fairIsD2 kHi <;> cases hsh : shared <;> simp
    · exact absurd (hord h1) (by rw [h2]; decide)
  have hrHi_le : rHi ≤ 1000 := by dsimp only [rHi]; cases fairIsD2 kHi <;> cases hsh : shared <;> simp
  let aLo : Nat := if refl then 1000 - rLo else rLo
  let aHi : Nat := if refl then 1000 - rHi else rHi
  let yLo : Obs S := fun ω => if refl then fairBit sLo ω && thresh aLo (ω idx) else fairBit sLo ω || thresh aLo (ω idx)
  let yHi : Obs S := fun ω => if refl then fairBit sLo ω && fairBit sHi ω && thresh aHi (ω idx)
                              else fairBit sLo ω || fairBit sHi ω || thresh aHi (ω idx)
  let wLo : WireState n S := if refl then .Pool yHi else .Pool yLo
  let wHi : WireState n S := if refl then .Pool yLo else .Pool yHi
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    (fairDeg kHi + 1) * indBool (flipBool refl (yHi ω)) + (fairDeg kLo - 1) * indBool (flipBool refl (yLo ω))
  have hyvLo : MonoObs yLo ∧ DepsBelow (idx.val + 1) yLo := by
    cases refl with
    | false => exact ⟨monoObs_or (monoObs_fairBit sLo) (monoObs_thresh idx aLo),
        depsBelow_or (depsBelow_fairBit (Nat.lt_succ_of_lt hsLo_lt)) (depsBelow_thresh (Nat.lt_succ_self _) aLo)⟩
    | true => exact ⟨monoObs_and (monoObs_fairBit sLo) (monoObs_thresh idx aLo),
        depsBelow_and (depsBelow_fairBit (Nat.lt_succ_of_lt hsLo_lt)) (depsBelow_thresh (Nat.lt_succ_self _) aLo)⟩
  have hyvHi : MonoObs yHi ∧ DepsBelow (idx.val + 1) yHi := by
    cases refl with
    | false => exact ⟨monoObs_or (monoObs_or (monoObs_fairBit sLo) (monoObs_fairBit sHi)) (monoObs_thresh idx aHi),
        depsBelow_or (depsBelow_or (depsBelow_fairBit (Nat.lt_succ_of_lt hsLo_lt)) (depsBelow_fairBit (Nat.lt_succ_of_lt hsHi_lt))) (depsBelow_thresh (Nat.lt_succ_self _) aHi)⟩
    | true => exact ⟨monoObs_and (monoObs_and (monoObs_fairBit sLo) (monoObs_fairBit sHi)) (monoObs_thresh idx aHi),
        depsBelow_and (depsBelow_and (depsBelow_fairBit (Nat.lt_succ_of_lt hsLo_lt)) (depsBelow_fairBit (Nat.lt_succ_of_lt hsHi_lt))) (depsBelow_thresh (Nat.lt_succ_self _) aHi)⟩
  refine mkStep2 hne hval hext
    (by rcases hmatch with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [h] <;> (try cases kLo) <;> (try cases kHi) <;> cases refl <;> rfl)
    (by rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [h] <;> (try cases kLo) <;> (try cases kHi) <;> cases refl <;> rfl)
    wLo wHi
    (by cases refl with | false => exact ⟨rfl, trivial, hyvLo⟩ | true => exact ⟨rfl, trivial, hyvHi⟩)
    (by cases refl with | false => exact ⟨rfl, trivial, hyvHi⟩ | true => exact ⟨rfl, trivial, hyvLo⟩)
    (by cases refl <;> trivial) (by cases refl <;> trivial) bk true (some sLo) (some sHi) ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    have hy_ord : (refl = false → yLo ω = true → yHi ω = true) ∧ (refl = true → yHi ω = true → yLo ω = true) := by
      refine ⟨fun hf h => ?_, fun ht h => ?_⟩
      · simp only [yLo, yHi, aLo, aHi, hf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
        rcases h with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (thresh_le_mono hr_le _ h2)
      · simp only [yLo, yHi, aLo, aHi, ht, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1.1, thresh_le_mono (by omega) _ h.2⟩
    have hpair : (yLo ω && yHi ω) = y' c.lo ∧ (yLo ω || yHi ω) = y' c.hi := by
      cases refl with
      | false =>
        simp only [wLo, wHi, Bool.false_eq_true, ↓reduceIte] at hlo hhi
        exact ⟨by cases h1 : yLo ω <;> cases h2 : yHi ω <;> simp_all [hy_ord.1 rfl],
               by cases h1 : yLo ω <;> cases h2 : yHi ω <;> simp_all [hy_ord.1 rfl]⟩
      | true =>
        simp only [wLo, wHi, ↓reduceIte] at hlo hhi
        exact ⟨by cases h1 : yLo ω <;> cases h2 : yHi ω <;> simp_all [hy_ord.2 rfl],
               by cases h1 : yLo ω <;> cases h2 : yHi ω <;> simp_all [hy_ord.2 rfl]⟩
    have hbk_eq : bk ω ≤ wireUnbooked (fairWire (n := n) refl kLo) (yLo ω) +
        wireUnbooked (fairWire (n := n) refl kHi) (yHi ω) + (if yLo ω ≠ yHi ω then 1 else 0) :=
      hh_bk_le refl kLo kHi (yLo ω) (yHi ω) hy_ord
    have hrgLo : (refl = false → fairBit sLo ω = true → yLo ω = true) ∧ (refl = true → yLo ω = true → fairBit sLo ω = true) :=
      ⟨fun hf h => by simp [yLo, hf, h], fun ht h => by simp only [yLo, ht, ↓reduceIte, Bool.and_eq_true] at h; exact h.1⟩
    have hrgHi : (refl = false → fairBit sHi ω = true → yHi ω = true) ∧ (refl = true → yHi ω = true → fairBit sHi ω = true) :=
      ⟨fun hf h => by simp [yHi, hf, h], fun ht h => by simp only [yHi, ht, ↓reduceIte, Bool.and_eq_true] at h; exact h.1.2⟩
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨yLo ω, yHi ω, hpair.1, hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, ↓reduceIte]
        cases kLo <;> cases refl <;> simp only [fairWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hrgLo.1 rfl | exact hrgLo.2 rfl
      · unfold WireAdmissible; rw [h2]; simp only [upd, ↓reduceIte]
        cases kHi <;> cases refl <;> simp only [fairWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hrgHi.1 rfl | exact hrgHi.2 rfl
      · rw [h1, h2]; cases refl <;> simp only [wLo, wHi, wireUnbooked, Bool.false_eq_true, ↓reduceIte] at hbk_eq ⊢ <;> grind
    · refine ⟨yHi ω, yLo ω, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; simp only [upd, hne, ↓reduceIte]
        cases kHi <;> cases refl <;> simp only [fairWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hrgHi.1 rfl | exact hrgHi.2 rfl
      · unfold WireAdmissible; rw [h1]; simp only [upd, ↓reduceIte]
        cases kLo <;> cases refl <;> simp only [fairWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hrgLo.1 rfl | exact hrgLo.2 rfl
      · rw [h1, h2]; cases refl <;> simp only [wLo, wHi, wireUnbooked, Bool.false_eq_true, ↓reduceIte] at hbk_eq ⊢ <;> (try rw [ne_comm]) <;> grind
  · rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases kLo <;> cases kHi <;> cases refl <;> simp [h1, h2, fairWire, wLo, wHi, wireFuel]
  · intro s
    have hfg : ∀ (k : FairKind S), wireFgBudget s (fairWire (n := n) refl k) ≥ if fairSeed k = s then 1 else 0 := fun k => by
      cases k with | D1 s' | D1p s' | D2 s' =>
        cases refl <;> simp only [fairWire, fairSeed, wireFgBudget, Bool.false_eq_true, ↓reduceIte] <;>
          (by_cases h : s' = s <;> simp [h])
    have h12 := hfg kLo; have h34 := hfg kHi
    have h0 : ∀ y : Obs S, wireFgBudget s (.Pool y : WireState n S) = 0 := fun _ => rfl
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      cases refl <;> simp only [wLo, wHi, h0, Bool.false_eq_true, ↓reduceIte, sLo, sHi, Option.some.injEq] <;> omega
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (some sLo) (some sHi) [st c.lo, st c.hi] [wLo, wHi] (by simp) bk
      (fun ω => by have := indBool_01 (flipBool refl (yHi ω)); have := indBool_01 (flipBool refl (yLo ω)); cases kLo <;> cases kHi <;> simp only [bk, fairDeg, fairIsD2] <;> grind)
      (fun hpi hp1 hp2 => by
        have hpLo := hp1 sLo rfl; have hpHi := hp2 sHi rfl
        let ts : List (Fin S × Nat) := [(idx, aLo), (idx, aHi), (sLo, 500), (sHi, 500)]
        let yLoH : (Fin S → Fin 1999) → Bool := fun q =>
          if refl then thresh 500 (projU q sLo) && thresh aLo (projU q idx) else thresh 500 (projU q sLo) || thresh aLo (projU q idx)
        let yHiH : (Fin S → Fin 1999) → Bool := fun q =>
          if refl then thresh 500 (projU q sLo) && thresh 500 (projU q sHi) && thresh aHi (projU q idx)
          else thresh 500 (projU q sLo) || thresh 500 (projU q sHi) || thresh aHi (projU q idx)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          (fairDeg kHi + 1) * indBool (flipBool refl (yHiH q)) + (fairDeg kLo - 1) * indBool (flipBool refl (yLoH q))
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨hpi, by cases refl <;> simp [aLo] <;> omega⟩
          · exact ⟨hpi, by cases refl <;> simp [aHi] <;> omega⟩
          · exact ⟨hpLo, by omega⟩
          · exact ⟨hpHi, by omega⟩
        have hLo_bad : ∀ q, yLo (projX q) ≠ yLoH q → 1 ≤ badOf ts q := fun q h => by
          by_cases e1 : thresh aLo (projU q idx) = thresh aLo (projX q idx)
          · exact badOf_ge_one_of_mem (p := (sLo, 500)) (by simp [ts]) (fun e2 => h (by cases refl <;> simp_all [yLo, yLoH, fairBit]))
          · exact badOf_ge_one_of_mem (p := (idx, aLo)) (by simp [ts]) e1
        have hHi_bad : ∀ q, yHi (projX q) ≠ yHiH q → 1 ≤ badOf ts q := fun q h => by
          by_cases e1 : thresh aHi (projU q idx) = thresh aHi (projX q idx)
          · by_cases e2 : thresh 500 (projU q sLo) = thresh 500 (projX q sLo)
            · exact badOf_ge_one_of_mem (p := (sHi, 500)) (by simp [ts]) (fun e3 => h (by cases refl <;> simp_all [yHi, yHiH, fairBit]))
            · exact badOf_ge_one_of_mem (p := (sLo, 500)) (by simp [ts]) e2
          · exact badOf_ge_one_of_mem (p := (idx, aHi)) (by simp [ts]) e1
        let qLo : Rat := if fairIsD2 kLo then 5 / 8 else 1 / 2
        let qHi : Rat := if fairIsD2 kHi then 832 / 1000 else 3 / 4
        have hLo_exp : (if refl then 1 - expProd (coupledLaw t pinned) (fun q => indBool (yLoH q))
            else expProd (coupledLaw t pinned) (fun q => indBool (yLoH q))) = qLo := by
          have hind : ∀ q v, thresh 500 (projU (setCoord q idx v) sLo) = thresh 500 (projU q sLo) := fun q v => by
            simp [projU, setCoord, show sLo ≠ idx by intro h; subst h; exact Nat.lt_irrefl _ hsLo_lt]
          have h1 := coupled_split1 ht0 ht1 pinned hpi (fun q => thresh 500 (projU q sLo)) hind
            (fun x u => indBool (if refl then x && thresh aLo u else x || thresh aLo u))
          dsimp only at h1
          rw [coupled_fair_marginal ht0 ht1 pinned hpLo] at h1
          cases refl <;> simp only [yLoH, aLo, rLo, qLo, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] at h1 ⊢
          · rw [show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const], unifE_thresh (by cases fairIsD2 kLo <;> decide)] at h1
            rw [h1]; cases fairIsD2 kLo <;> simp <;> grind
          · rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const], unifE_thresh (by cases fairIsD2 kLo <;> decide)] at h1
            rw [h1]; cases fairIsD2 kLo <;> simp <;> grind
        have hHi_exp : (if refl then 1 - expProd (coupledLaw t pinned) (fun q => indBool (yHiH q))
            else expProd (coupledLaw t pinned) (fun q => indBool (yHiH q))) = qHi := by
          have hind1 : ∀ q v, thresh 500 (projU (setCoord q idx v) sLo) = thresh 500 (projU q sLo) := fun q v => by
            simp [projU, setCoord, show sLo ≠ idx by intro h; subst h; exact Nat.lt_irrefl _ hsLo_lt]
          have hind2 : ∀ q v, thresh 500 (projU (setCoord q idx v) sHi) = thresh 500 (projU q sHi) := fun q v => by
            simp [projU, setCoord, show sHi ≠ idx by intro h; subst h; exact Nat.lt_irrefl _ hsHi_lt]
          have h2 := coupled_split2 ht0 ht1 pinned hpi (fun q => thresh 500 (projU q sLo)) (fun q => thresh 500 (projU q sHi)) hind1 hind2
            (fun x z u => indBool (if refl then x && z && thresh aHi u else x || z || thresh aHi u))
          dsimp only at h2
          rw [coupled_fair_marginal ht0 ht1 pinned hpLo, coupled_fair_marginal ht0 ht1 pinned hpHi] at h2
          have hr12 : expProd (coupledLaw t pinned) (fun q => indBool (thresh 500 (projU q sLo) && thresh 500 (projU q sHi))) =
              if shared then 1 / 2 else 1 / 4 := by
            by_cases hsh : sLo = sHi
            · simp only [shared, hsh, decide_true, ↓reduceIte, Bool.and_self]; exact coupled_fair_marginal ht0 ht1 pinned hpHi
            · simp only [shared, hsh, decide_false, Bool.false_eq_true, ↓reduceIte]; exact coupled_two_fair_indep ht0 ht1 pinned hsh hpLo hpHi
          rw [hr12] at h2
          cases refl <;> simp only [yHiH, aHi, rHi, qHi, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] at h2 ⊢
          · rw [show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const],
                unifE_thresh (by cases hsh : shared <;> cases fairIsD2 kHi <;> simp)] at h2
            rw [h2]; cases hsh : shared <;> cases fairIsD2 kHi <;> simp <;> grind
          · rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const],
                unifE_thresh (by cases hsh : shared <;> cases fairIsD2 kHi <;> simp)] at h2
            rw [h2]; cases hsh : shared <;> cases fairIsD2 kHi <;> simp <;> grind
        have hhLo : h (expProd (coupledLaw t pinned) (fun q => indBool (yLoH q))) = h qLo := by
          cases refl
          · simp only [Bool.false_eq_true, ↓reduceIte] at hLo_exp; rw [hLo_exp]
          · simp only [↓reduceIte] at hLo_exp
            rw [show expProd (coupledLaw t pinned) (fun q => indBool (yLoH q)) = 1 - qLo by grind]
            exact h_symm (by cases fairIsD2 kLo <;> simp [qLo] <;> grind) (by cases fairIsD2 kLo <;> simp [qLo] <;> grind)
        have hhHi : h (expProd (coupledLaw t pinned) (fun q => indBool (yHiH q))) = h qHi := by
          cases refl
          · simp only [Bool.false_eq_true, ↓reduceIte] at hHi_exp; rw [hHi_exp]
          · simp only [↓reduceIte] at hHi_exp
            rw [show expProd (coupledLaw t pinned) (fun q => indBool (yHiH q)) = 1 - qHi by grind]
            exact h_symm (by cases fairIsD2 kHi <;> simp [qHi] <;> grind) (by cases fairIsD2 kHi <;> simp [qHi] <;> grind)
        refine ⟨ts, bkH, h qLo + h qHi, by simp [ts], hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : yLo (projX q) = yLoH q ∧ yHi (projX q) = yHiH q
          · left; simp [bk, bkH, heq.1, heq.2]
          · right; refine ⟨?_, ?_⟩
            · have := indBool_01 (flipBool refl (yLo (projX q))); have := indBool_01 (flipBool refl (yLoH q))
              have := indBool_01 (flipBool refl (yHi (projX q))); have := indBool_01 (flipBool refl (yHiH q))
              cases kLo <;> cases kHi <;> simp only [bk, bkH, fairDeg, fairIsD2] <;> grind
            · by_cases e1 : yLo (projX q) = yLoH q
              · exact hHi_bad q (fun e2 => heq ⟨e1, e2⟩)
              · exact hLo_bad q e1
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) yLo yLoH hLo_bad
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) yHi yHiH hHi_bad
          rw [hhLo] at d1; rw [hhHi] at d2
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp only [sumListRat, wLo, wHi, wireCredit, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have heb : expProd (coupledLaw t pinned) bkH = (fairDeg kHi + 1) * qHi + (fairDeg kLo - 1) * qLo := by
            simp only [bkH, expProd_add, expProd_mul_left, flip_exp_coupled ht0 ht1 pinned, hLo_exp, hHi_exp]
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi] =
              wireCredit (seedLaw t pinned) (fairWire (n := 1) refl kLo) + wireCredit (seedLaw t pinned) (fairWire (n := 1) refl kHi) := by
            have hcw : ∀ k, wireCredit (seedLaw t pinned) (fairWire (n := n) refl k) = wireCredit (seedLaw t pinned) (fairWire (n := 1) refl k) := fun k => by
              cases k <;> cases refl <;> rfl
            rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [sumListRat, h1, h2, hcw] <;> grind
          rw [heb, hold]; have hi := hh_credit_ineq (seedLaw t pinned) refl kLo kHi hord; grind)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch; grind

end SplitPriceStepRole
