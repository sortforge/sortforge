module

public import SplitPriceStepBuilders34

/-!
# `SplitPriceStepBasic`: Pair-Closed Helpers and Basic Rules (`SamePair`, `FF`, `FPool`, `PF`, `PPSame`, `PPOpp`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements `pairClosed1`, `pairClosed2`, and the six fresh/pair transitions
(`stepSamePair`, `stepFF`, `stepFPool`, `stepPF`, `stepPPSame`, `stepPPOpp`).
-/

@[expose] public section

namespace SplitPriceStepBasic

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

theorem pairClosed1 {n S : Nat} {k : Nat} {st : Fin n → WireState n S} (hval : StateValid k st)
    {u v p : Fin n} (hpu : (st u = .Pl p ∧ st p = .Pu u) ∨ (st u = .Pu p ∧ st p = .Pl u))
    (hnp : isPair (st v) = false)
    {w q : Fin n} (h1 : w ≠ u) (h2 : w ≠ v) (h3 : w ≠ p) (hw : st w = .Pl q ∨ st w = .Pu q) :
    q ≠ u ∧ q ≠ v ∧ q ≠ p := by
  have hqp : st q = .Pu w ∨ st q = .Pl w := by
    rcases hw with h | h
    · exact Or.inl (hval.pair_l w q h).2
    · exact Or.inr (hval.pair_u w q h).2
  refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
  · subst heq; rcases hpu with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hu] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h3 rfl
  · subst heq; rcases hqp with h | h <;> rw [h] at hnp <;> simp [isPair] at hnp
  · subst heq; rcases hpu with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h1 rfl

theorem pairClosed2 {n S : Nat} {k : Nat} {st : Fin n → WireState n S} (hval : StateValid k st)
    {u v p1 p2 : Fin n}
    (hp1 : (st u = .Pl p1 ∧ st p1 = .Pu u) ∨ (st u = .Pu p1 ∧ st p1 = .Pl u))
    (hp2 : (st v = .Pl p2 ∧ st p2 = .Pu v) ∨ (st v = .Pu p2 ∧ st p2 = .Pl v))
    {w q : Fin n} (h1 : w ≠ u) (h2 : w ≠ v) (h3 : w ≠ p1) (h4 : w ≠ p2) (hw : st w = .Pl q ∨ st w = .Pu q) :
    q ≠ u ∧ q ≠ v ∧ q ≠ p1 ∧ q ≠ p2 := by
  have hqp : st q = .Pu w ∨ st q = .Pl w := by
    rcases hw with h | h
    · exact Or.inl (hval.pair_l w q h).2
    · exact Or.inr (hval.pair_u w q h).2
  refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
  · subst heq; rcases hp1 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> rw [hu] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h3 rfl
  · subst heq; rcases hp2 with ⟨hv, _⟩ | ⟨hv, _⟩ <;> rw [hv] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h4 rfl
  · subst heq; rcases hp1 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h1 rfl
  · subst heq; rcases hp2 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> rw [hp] at hqp <;> rcases hqp with h | h <;> cases h <;> exact h2 rfl

/-! ### 1. Same-Pair Contact (`Pl c.hi, Pu c.lo` or `Pu c.hi, Pl c.lo`) -/

def stepSamePairFwd {n S : Nat} {net1 : Net n} {c : CE n} {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (h1 : st c.lo = .Pl c.hi) (h2 : st c.hi = .Pu c.lo) : StepOut net1 c idx st := by
  refine mkStepNoop hval hext ?_ ?_ fun ω y' hadm => ?_
  · unfold wireExtAt; rw [h1]; exact canCarryMin_step_lo (Or.inl (by have := hext c.lo; rwa [h1] at this))
  · unfold wireExtAt; rw [h2]; exact canCarryMax_step_hi (Or.inr (by have := hext c.hi; rwa [h2] at this))
  · have hle := hadm c.lo; unfold WireAdmissible at hle; rw [h1] at hle
    funext w; simp only [CE.applyBool]
    by_cases hw1 : w = c.lo
    · subst hw1; cases hlo : y' c.lo <;> simp; exact hle hlo
    · by_cases hw2 : w = c.hi
      · subst hw2; simp only [hw1, ↓reduceIte]; cases hlo : y' c.lo <;> simp; exact hle hlo
      · simp [hw1, hw2]

def stepSamePairRev {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (h1 : st c.lo = .Pu c.hi) (h2 : st c.hi = .Pl c.lo) : StepOut net1 c idx st := by
  let st' := upd (upd st c.lo (.Pl c.hi)) c.hi (.Pu c.lo)
  have hst_lo : st' c.lo = .Pl c.hi := by simp [st', upd, hne]
  have hst_hi : st' c.hi = .Pu c.lo := by simp [st', upd]
  have hst_o : ∀ w, w ≠ c.lo → w ≠ c.hi → st' w = st w := fun w a b => by simp [st', upd, a, b]
  have hno_ext : ∀ w q, w ≠ c.lo → w ≠ c.hi → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi := fun w q a b hw => by
    have hqp : st q = .Pu w ∨ st q = .Pl w := by
      rcases hw with h | h
      · exact Or.inl (hval.pair_l w q h).2
      · exact Or.inr (hval.pair_u w q h).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · subst heq; rw [h1] at hqp; rcases hqp with h | h <;> cases h; exact b rfl
    · subst heq; rw [h2] at hqp; rcases hqp with h | h <;> cases h; exact a rfl
  refine ⟨st', fun _ => 0, false, none, none, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun w q hw => ?_, fun w q hw => ?_, fun w => ?_, fun w => ?_⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo] at hw; cases hw; exact ⟨Ne.symm hne, hst_hi⟩
      · by_cases b : w = c.hi; · subst b; rw [hst_hi] at hw; cases hw
        · rw [hst_o w a b] at hw; have ⟨h1', h2'⟩ := hval.pair_l w q hw; have ⟨qa, qb⟩ := hno_ext w q a b (Or.inl hw); exact ⟨h1', by rw [hst_o q qa qb]; exact h2'⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo] at hw; cases hw
      · by_cases b : w = c.hi; · subst b; rw [hst_hi] at hw; cases hw; exact ⟨hne, hst_lo⟩
        · rw [hst_o w a b] at hw; have ⟨h1', h2'⟩ := hval.pair_u w q hw; have ⟨qa, qb⟩ := hno_ext w q a b (Or.inr hw); exact ⟨h1', by rw [hst_o q qa qb]; exact h2'⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo]; trivial
      · by_cases b : w = c.hi; · subst b; rw [hst_hi]; trivial
        · rw [hst_o w a b]; exact (valid_mono hval).fg_lt w
    · by_cases a : w = c.lo; · subst a; rw [hst_lo]; trivial
      · by_cases b : w = c.hi; · subst b; rw [hst_hi]; trivial
        · rw [hst_o w a b]; exact (valid_mono hval).obs_ok w
  · intro w
    by_cases a : w = c.lo; · subst a; rw [hst_lo]; exact canCarryMin_step_lo (Or.inr (by have := hext c.hi; rwa [h2] at this))
    · by_cases b : w = c.hi; · subst b; rw [hst_hi]; exact canCarryMax_step_hi (Or.inl (by have := hext c.lo; rwa [h1] at this))
      · rw [hst_o w a b]; have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) a b
        cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  · intro ω y' hadm
    have hle := hadm c.lo; unfold WireAdmissible at hle; rw [hst_lo] at hle
    let y := upd (upd y' c.lo (y' c.hi)) c.hi (y' c.lo)
    refine ⟨y, ?_, ?_, ?_⟩
    · intro w
      by_cases a : w = c.lo; · subst a; unfold WireAdmissible; rw [h1]; simp only [y, upd, hne, ↓reduceIte]; exact hle
      · by_cases b : w = c.hi; · subst b; unfold WireAdmissible; rw [h2]; simp only [y, upd, hne, ↓reduceIte]; exact hle
        · have hyw : y w = y' w := by simp [y, upd, a, b]
          have hwa := hadm w; unfold WireAdmissible at hwa ⊢; rw [hst_o w a b] at hwa
          cases hsw : st w with
          | Pl q =>
            rw [hsw] at hwa; dsimp only at hwa ⊢
            have ⟨qa, qb⟩ := hno_ext w q a b (Or.inl hsw)
            have hyq : y q = y' q := by simp [y, upd, qa, qb]
            rw [hyw, hyq]; exact hwa
          | Pu q =>
            rw [hsw] at hwa; dsimp only at hwa ⊢
            have ⟨qa, qb⟩ := hno_ext w q a b (Or.inr hsw)
            have hyq : y q = y' q := by simp [y, upd, qa, qb]
            rw [hyw, hyq]; exact hwa
          | _ => rw [hsw] at hwa; dsimp only at hwa ⊢; (try simp only [hyw]; exact hwa)
    · funext w; simp only [CE.applyBool]
      have hyl : y c.lo = y' c.hi := by simp [y, upd, hne]
      have hyh : y c.hi = y' c.lo := by simp [y, upd]
      by_cases a : w = c.lo; · subst a; rw [hyl, hyh]; cases hlo : y' c.lo <;> simp; exact hle hlo
      · by_cases b : w = c.hi; · subst b; simp only [a, ↓reduceIte, hyl, hyh]; cases hlo : y' c.lo <;> simp; exact hle hlo
        · simp [a, b, y, upd]
    · have hu1 := sumFinRat_upd2 (fun w => wireUnbooked (st w) (y' w)) hne (wireUnbooked (st c.lo) (y' c.hi)) (wireUnbooked (st c.hi) (y' c.lo))
      have hu2 := sumFinRat_upd2 (fun w => wireUnbooked (st w) (y' w)) hne (wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo)) (wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi))
      have heq1 : (fun w => wireUnbooked (st w) (y w)) = upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (st c.lo) (y' c.hi))) c.hi (wireUnbooked (st c.hi) (y' c.lo)) := by
        funext w; by_cases a : w = c.lo; · subst a; simp [y, upd, hne]
        · by_cases b : w = c.hi; · subst b; simp [y, upd]
          · simp [y, upd, a, b]
      have heq2 : (fun w => wireUnbooked (st' w) (y' w)) = upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo))) c.hi (wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi)) := by
        funext w; by_cases a : w = c.lo; · subst a; simp [st', upd, hne]
        · by_cases b : w = c.hi; · subst b; simp [st', upd]
          · simp [st', upd, a, b]
      have hu_eq : totalUnbooked st y = totalUnbooked st' y' := by
        unfold totalUnbooked; rw [heq1, heq2]
        have ha : wireUnbooked (st c.lo) (y' c.hi) = indBool (y' c.hi) := by rw [h1]; rfl
        have hb : wireUnbooked (st c.hi) (y' c.lo) = -indBool (y' c.lo) := by rw [h2]; rfl
        have hc : wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo) = -indBool (y' c.lo) := rfl
        have hd : wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi) = indBool (y' c.hi) := rfl
        rw [ha, hb] at hu1; rw [hc, hd] at hu2; grind
      rw [hu_eq]; split <;> grind
  · unfold totalFuel; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFuel (st w)) hne (wireFuel (.Pl c.hi : WireState n S)) (wireFuel (.Pu c.lo : WireState n S))
    rw [← comp_upd wireFuel, ← comp_upd wireFuel] at h
    have ha : wireFuel (st c.lo) = 4 := by rw [h1]; rfl
    have hb : wireFuel (st c.hi) = 4 := by rw [h2]; rfl
    have hc : wireFuel (.Pl c.hi : WireState n S) = 4 := rfl
    have hd : wireFuel (.Pu c.lo : WireState n S) = 4 := rfl
    rw [ha, hb, hc, hd] at h; dsimp only at h; simp; omega
  · intro s; unfold totalFgBudget; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFgBudget s (st w)) hne (wireFgBudget s (.Pl c.hi : WireState n S)) (wireFgBudget s (.Pu c.lo : WireState n S))
    rw [← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s)] at h
    have ha : wireFgBudget s (st c.lo) = 0 := by rw [h1]; rfl
    have hb : wireFgBudget s (st c.hi) = 0 := by rw [h2]; rfl
    have hc : wireFgBudget s (.Pl c.hi : WireState n S) = 0 := rfl
    have hd : wireFgBudget s (.Pu c.lo : WireState n S) = 0 := rfl
    rw [ha, hb, hc, hd] at h; dsimp only at h; simp; omega
  · intro t ht0 ht1 pinned; unfold totalCredit; simp only [expProd_zero, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
    have h := sumFinRat_upd2 (fun w => wireCredit (seedLaw t pinned) (st w)) hne
      (wireCredit (seedLaw t pinned) (.Pl c.hi)) (wireCredit (seedLaw t pinned) (.Pu c.lo))
    rw [← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned))] at h
    have ha : wireCredit (seedLaw t pinned) (st c.lo) = V := by rw [h1]; rfl
    have hb : wireCredit (seedLaw t pinned) (st c.hi) = V := by rw [h2]; rfl
    have hc : wireCredit (seedLaw t pinned) (.Pl c.hi : WireState n S) = V := rfl
    have hd : wireCredit (seedLaw t pinned) (.Pu c.lo : WireState n S) = V := rfl
    rw [ha, hb, hc, hd] at h; dsimp only [st'] at h ⊢; grind

/-! ### 2. `F + F → P` (`Pl c.hi, Pu c.lo`) -/

def stepFF {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (h1 : st c.lo = .F) (h2 : st c.hi = .F) : StepOut net1 c idx st := by
  let st' := upd (upd st c.lo (.Pl c.hi)) c.hi (.Pu c.lo)
  have hst_lo : st' c.lo = .Pl c.hi := by simp [st', upd, hne]
  have hst_hi : st' c.hi = .Pu c.lo := by simp [st', upd]
  have hst_o : ∀ w, w ≠ c.lo → w ≠ c.hi → st' w = st w := fun w a b => by simp [st', upd, a, b]
  have hno_ext : ∀ w q, w ≠ c.lo → w ≠ c.hi → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi := fun w q a b hw => by
    have hqp : st q = .Pu w ∨ st q = .Pl w := by
      rcases hw with h | h
      · exact Or.inl (hval.pair_l w q h).2
      · exact Or.inr (hval.pair_u w q h).2
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · subst heq; rw [h1] at hqp; rcases hqp with h | h <;> cases h
    · subst heq; rw [h2] at hqp; rcases hqp with h | h <;> cases h
  refine ⟨st', fun _ => 0, true, none, none, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun w q hw => ?_, fun w q hw => ?_, fun w => ?_, fun w => ?_⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo] at hw; cases hw; exact ⟨Ne.symm hne, hst_hi⟩
      · by_cases b : w = c.hi; · subst b; rw [hst_hi] at hw; cases hw
        · rw [hst_o w a b] at hw; have ⟨h1', h2'⟩ := hval.pair_l w q hw; have ⟨qa, qb⟩ := hno_ext w q a b (Or.inl hw); exact ⟨h1', by rw [hst_o q qa qb]; exact h2'⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo] at hw; cases hw
      · by_cases b : w = c.hi; · subst b; rw [hst_hi] at hw; cases hw; exact ⟨hne, hst_lo⟩
        · rw [hst_o w a b] at hw; have ⟨h1', h2'⟩ := hval.pair_u w q hw; have ⟨qa, qb⟩ := hno_ext w q a b (Or.inr hw); exact ⟨h1', by rw [hst_o q qa qb]; exact h2'⟩
    · by_cases a : w = c.lo; · subst a; rw [hst_lo]; trivial
      · by_cases b : w = c.hi; · subst b; rw [hst_hi]; trivial
        · rw [hst_o w a b]; exact (valid_mono hval).fg_lt w
    · by_cases a : w = c.lo; · subst a; rw [hst_lo]; trivial
      · by_cases b : w = c.hi; · subst b; rw [hst_hi]; trivial
        · rw [hst_o w a b]; exact (valid_mono hval).obs_ok w
  · intro w
    by_cases a : w = c.lo; · subst a; rw [hst_lo]; exact canCarryMin_step_lo (Or.inl (by have := hext c.lo; rw [h1] at this; exact this.2))
    · by_cases b : w = c.hi; · subst b; rw [hst_hi]; exact canCarryMax_step_hi (Or.inr (by have := hext c.hi; rw [h2] at this; exact this.1))
      · rw [hst_o w a b]; have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) a b
        cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  · intro ω y' hadm
    have hle := hadm c.lo; unfold WireAdmissible at hle; rw [hst_lo] at hle
    refine ⟨y', ?_, ?_, ?_⟩
    · intro w
      by_cases a : w = c.lo; · subst a; unfold WireAdmissible; rw [h1]; trivial
      · by_cases b : w = c.hi; · subst b; unfold WireAdmissible; rw [h2]; trivial
        · have hwa := hadm w; unfold WireAdmissible at hwa ⊢; rw [hst_o w a b] at hwa; exact hwa
    · funext w; simp only [CE.applyBool]
      by_cases a : w = c.lo; · subst a; cases hlo : y' c.lo <;> simp; exact hle hlo
      · by_cases b : w = c.hi; · subst b; simp only [a, ↓reduceIte]; cases hlo : y' c.lo <;> simp; exact hle hlo
        · simp [a, b]
    · have hu := sumFinRat_upd2 (fun w => wireUnbooked (st w) (y' w)) hne (wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo)) (wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi))
      have heq : (fun w => wireUnbooked (st' w) (y' w)) = upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo))) c.hi (wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi)) := by
        funext w; by_cases a : w = c.lo; · subst a; simp [st', upd, hne]
        · by_cases b : w = c.hi; · subst b; simp [st', upd]
          · simp [st', upd, a, b]
      unfold totalUnbooked; rw [heq]
      have ha : wireUnbooked (st c.lo) (y' c.lo) = 0 := by rw [h1]; rfl
      have hb : wireUnbooked (st c.hi) (y' c.hi) = 0 := by rw [h2]; rfl
      have hc : wireUnbooked (.Pl c.hi : WireState n S) (y' c.lo) = -indBool (y' c.lo) := rfl
      have hd : wireUnbooked (.Pu c.lo : WireState n S) (y' c.hi) = indBool (y' c.hi) := rfl
      rw [ha, hb, hc, hd] at hu
      cases hlo : y' c.lo <;> cases hhi : y' c.hi
      · simp_all [indBool]; grind
      · simp_all [indBool]; grind
      · exfalso; have := hle hlo; simp_all
      · simp_all [indBool]; grind
  · unfold totalFuel; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFuel (st w)) hne (wireFuel (.Pl c.hi : WireState n S)) (wireFuel (.Pu c.lo : WireState n S))
    rw [← comp_upd wireFuel, ← comp_upd wireFuel] at h
    have ha : wireFuel (st c.lo) = 10 := by rw [h1]; rfl
    have hb : wireFuel (st c.hi) = 10 := by rw [h2]; rfl
    have hc : wireFuel (.Pl c.hi : WireState n S) = 4 := rfl
    have hd : wireFuel (.Pu c.lo : WireState n S) = 4 := rfl
    rw [ha, hb, hc, hd] at h; dsimp only at h; simp; omega
  · intro s; unfold totalFgBudget; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFgBudget s (st w)) hne (wireFgBudget s (.Pl c.hi : WireState n S)) (wireFgBudget s (.Pu c.lo : WireState n S))
    rw [← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s)] at h
    have ha : wireFgBudget s (st c.lo) = 0 := by rw [h1]; rfl
    have hb : wireFgBudget s (st c.hi) = 0 := by rw [h2]; rfl
    have hc : wireFgBudget s (.Pl c.hi : WireState n S) = 0 := rfl
    have hd : wireFgBudget s (.Pu c.lo : WireState n S) = 0 := rfl
    rw [ha, hb, hc, hd] at h; dsimp only at h; simp; omega
  · intro t ht0 ht1 pinned; unfold totalCredit; simp only [expProd_zero, ↓reduceIte, pinIndOpt]
    have h := sumFinRat_upd2 (fun w => wireCredit (seedLaw t pinned) (st w)) hne
      (wireCredit (seedLaw t pinned) (.Pl c.hi)) (wireCredit (seedLaw t pinned) (.Pu c.lo))
    rw [← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned))] at h
    have ha : wireCredit (seedLaw t pinned) (st c.lo) = V := by rw [h1]; rfl
    have hb : wireCredit (seedLaw t pinned) (st c.hi) = V := by rw [h2]; rfl
    have hc : wireCredit (seedLaw t pinned) (.Pl c.hi : WireState n S) = V := rfl
    have hd : wireCredit (seedLaw t pinned) (.Pu c.lo : WireState n S) = V := rfl
    have hpi : 0 ≤ pinInd pinned idx := by unfold pinInd; cases pinned idx <;> decide
    rw [ha, hb, hc, hd] at h; dsimp only [st'] at h ⊢; grind

/-! ### 3. `F + Pool` (Either Order) → `Abar, A` (Exact `G_balance`) -/

def stepFPool {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    {b : Obs S} (hfp : (st c.lo = .F ∧ st c.hi = .Pool b) ∨ (st c.lo = .Pool b ∧ st c.hi = .F)) :
    StepOut net1 c idx st := by
  have hob : MonoObs b ∧ DepsBelow idx.val b := by
    rcases hfp with ⟨_, h⟩ | ⟨h, _⟩
    · have := hval.obs_ok c.hi; rwa [h] at this
    · have := hval.obs_ok c.lo; rwa [h] at this
  have hFext : (CanCarryMax net1 c.lo ∧ CanCarryMin net1 c.lo) ∨ (CanCarryMax net1 c.hi ∧ CanCarryMin net1 c.hi) := by
    rcases hfp with ⟨h, _⟩ | ⟨_, h⟩
    · left; have := hext c.lo; rwa [h] at this
    · right; have := hext c.hi; rwa [h] at this
  refine mkStep2 hne hval hext
    (by rcases hfp with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl)
    (by rcases hfp with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)
    (.Abar b) (.A b)
    ⟨rfl, trivial, hob.1, depsBelow_mono (Nat.le_succ _) hob.2⟩
    ⟨rfl, trivial, hob.1, depsBelow_mono (Nat.le_succ _) hob.2⟩
    (canCarryMin_step_lo (by
      rcases hFext with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2))
    (canCarryMax_step_hi (by
      rcases hFext with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1))
    (fun _ => -1) true none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    let fresh := if y' c.lo then true else if y' c.hi then !b ω else false
    rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fresh, b ω, ?_, ?_, ?_, ?_, ?_⟩
      · cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh]
      · cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh]
      · unfold WireAdmissible; rw [h1]; trivial
      · unfold WireAdmissible; rw [h2]; simp [upd]
      · simp only [h1, h2, wireUnbooked]
        cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh, indBool] <;> grind
    · refine ⟨b ω, fresh, ?_, ?_, ?_, ?_, ?_⟩
      · cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh]
      · cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh]
      · unfold WireAdmissible; rw [h1]; simp [upd, hne]
      · unfold WireAdmissible; rw [h2]; trivial
      · simp only [h1, h2, wireUnbooked]
        cases hl : y' c.lo <;> cases hh : y' c.hi <;> cases hb : b ω <;> simp_all [fresh, indBool] <;> grind
  · rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, wireFuel]
  · intro s; rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, wireFgBudget]
  · intro t ht0 ht1 pinned
    have hps := seedLaw_isProb ht0 (by grind) pinned
    have hb := expProd_indBool_bounds hps b
    have hbal := G_balance hb.1 hb.2
    have hpi : 0 ≤ pinInd pinned idx := by unfold pinInd; cases pinned idx <;> decide
    rw [expProd_const _ hps (-1)]
    rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, wireCredit, pinIndOpt, ↓reduceIte] <;> grind

end SplitPriceStepBasic
