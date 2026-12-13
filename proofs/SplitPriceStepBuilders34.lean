module

public import SplitPriceStepBuilders

/-!
# `SplitPriceStepBuilders34`: 3/4-Wire Step Builders & `SamePair`/`FF`/`FPool` Rules

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides `mkStep3` (consuming one pair + one wire), `mkStep4` (consuming two
distinct pairs), plus `stepSamePair`, `stepFF`, and `stepFPool`.
-/

@[expose] public section

namespace SplitPriceStepBuilders

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### Generic 3-Wire Step Builder (One Pair + One Non-Pair → 3 Non-Pair Wires) -/

def mkStep3 {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p →
      (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p)
    (wLo wHi wP : WireState n S)
    (hv1 : wireValidAt (idx.val + 1) wLo) (hv2 : wireValidAt (idx.val + 1) wHi) (hv3 : wireValidAt (idx.val + 1) wP)
    (he1 : wireExtAt (net1 ++ [c]) c.lo wLo) (he2 : wireExtAt (net1 ++ [c]) c.hi wHi) (he3 : wireExtAt (net1 ++ [c]) p wP)
    (booked : (Fin S → Fin 1000) → Rat) (active : Bool) (f1 f2 : Option (Fin S))
    (hback : ∀ ω y', Admissible (upd (upd (upd st c.lo wLo) c.hi wHi) p wP) ω y' →
      ∃ b1 b2 bP : Bool,
        (b1 && b2) = y' c.lo ∧ (b1 || b2) = y' c.hi ∧ bP = y' p ∧
        WireAdmissible st ω (upd (upd (upd y' c.lo b1) c.hi b2) p bP) c.lo ∧
        WireAdmissible st ω (upd (upd (upd y' c.lo b1) c.hi b2) p bP) c.hi ∧
        WireAdmissible st ω (upd (upd (upd y' c.lo b1) c.hi b2) p bP) p ∧
        booked ω ≤ wireUnbooked (st c.lo) b1 + wireUnbooked (st c.hi) b2 + wireUnbooked (st p) bP +
          (if b1 ≠ b2 then 1 else 0) - wireUnbooked wLo (y' c.lo) - wireUnbooked wHi (y' c.hi) - wireUnbooked wP (y' p))
    (hfuel : wireFuel wLo + wireFuel wHi + wireFuel wP + (if active then 1 else 0) ≤
      wireFuel (st c.lo) + wireFuel (st c.hi) + wireFuel (st p))
    (hfg : ∀ s : Fin S, wireFgBudget s wLo + wireFgBudget s wHi + wireFgBudget s wP +
      (if f1 = some s then 1 else 0) + (if f2 = some s then 1 else 0) ≤
      wireFgBudget s (st c.lo) + wireFgBudget s (st c.hi) + wireFgBudget s (st p) + (if s = idx then 7 else 0))
    (hcred : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ (pinned : Fin S → Bool),
      wireCredit (seedLaw t pinned) (st c.lo) + wireCredit (seedLaw t pinned) (st c.hi) + wireCredit (seedLaw t pinned) (st p) ≤
        expProd (seedLaw t pinned) booked +
        wireCredit (seedLaw t pinned) wLo + wireCredit (seedLaw t pinned) wHi + wireCredit (seedLaw t pinned) wP +
        (if active then 1992 * t + 150 * (pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2) else 0)) :
    StepOut net1 c idx st := by
  let st' := upd (upd (upd st c.lo wLo) c.hi wHi) p wP
  have hst_lo : st' c.lo = wLo := by simp [st', upd, hne, hp1]
  have hst_hi : st' c.hi = wHi := by simp [st', upd, hp2]
  have hst_p : st' p = wP := by simp [st', upd]
  have hst_other : ∀ w, w ≠ c.lo → w ≠ c.hi → w ≠ p → st' w = st w := fun w h1 h2 h3 => by simp [st', upd, h1, h2, h3]
  have hval' : StateValid (idx.val + 1) st' := {
    pair_l := fun w q hw => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo] at hw; have h := hv1.1; rw [hw] at h; simp [isPair] at h
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi] at hw; have h := hv2.1; rw [hw] at h; simp [isPair] at h
        · by_cases h3 : w = p
          · subst h3; rw [hst_p] at hw; have h := hv3.1; rw [hw] at h; simp [isPair] at h
          · rw [hst_other w h1 h2 h3] at hw
            have ⟨hqn, hpu⟩ := hval.pair_l w q hw
            have ⟨hq1, hq2, hq3⟩ := hclosed w q h1 h2 h3 (Or.inl hw)
            exact ⟨hqn, by rw [hst_other q hq1 hq2 hq3]; exact hpu⟩
    pair_u := fun w q hw => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo] at hw; have h := hv1.1; rw [hw] at h; simp [isPair] at h
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi] at hw; have h := hv2.1; rw [hw] at h; simp [isPair] at h
        · by_cases h3 : w = p
          · subst h3; rw [hst_p] at hw; have h := hv3.1; rw [hw] at h; simp [isPair] at h
          · rw [hst_other w h1 h2 h3] at hw
            have ⟨hqn, hpl⟩ := hval.pair_u w q hw
            have ⟨hq1, hq2, hq3⟩ := hclosed w q h1 h2 h3 (Or.inr hw)
            exact ⟨hqn, by rw [hst_other q hq1 hq2 hq3]; exact hpl⟩
    fg_lt := fun w => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact hv1.2.1
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact hv2.2.1
        · by_cases h3 : w = p; · subst h3; rw [hst_p]; exact hv3.2.1
          · rw [hst_other w h1 h2 h3]; exact (valid_mono hval).fg_lt w
    obs_ok := fun w => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact hv1.2.2
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact hv2.2.2
        · by_cases h3 : w = p; · subst h3; rw [hst_p]; exact hv3.2.2
          · rw [hst_other w h1 h2 h3]; exact (valid_mono hval).obs_ok w
  }
  refine ⟨st', booked, active, f1, f2, hval', ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact he1
    · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact he2
      · by_cases h3 : w = p; · subst h3; rw [hst_p]; exact he3
        · rw [hst_other w h1 h2 h3]; have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) h1 h2
          cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  · intro ω y' hadm
    obtain ⟨b1, b2, bP, hlo, hhi, hbp, ha1, ha2, ha3, hbk⟩ := hback ω y' hadm
    let y := upd (upd (upd y' c.lo b1) c.hi b2) p bP
    refine ⟨y, ?_, ?_, ?_⟩
    · intro w
      by_cases h1 : w = c.lo; · subst h1; exact ha1
      · by_cases h2 : w = c.hi; · subst h2; exact ha2
        · by_cases h3 : w = p; · subst h3; exact ha3
          · have hyw : y w = y' w := by simp [y, upd, h1, h2, h3]
            have hwa := hadm w; unfold WireAdmissible at hwa ⊢; rw [hst_other w h1 h2 h3] at hwa
            cases hsw : st w with
            | Pl q =>
              rw [hsw] at hwa; dsimp only at hwa ⊢
              have ⟨hq1, hq2, hq3⟩ := hclosed w q h1 h2 h3 (Or.inl hsw)
              have hyq : y q = y' q := by simp [y, upd, hq1, hq2, hq3]
              rw [hyw, hyq]; exact hwa
            | Pu q =>
              rw [hsw] at hwa; dsimp only at hwa ⊢
              have ⟨hq1, hq2, hq3⟩ := hclosed w q h1 h2 h3 (Or.inr hsw)
              have hyq : y q = y' q := by simp [y, upd, hq1, hq2, hq3]
              rw [hyw, hyq]; exact hwa
            | _ => rw [hsw] at hwa; dsimp only at hwa ⊢; (try simp only [hyw]; exact hwa)
    · funext w; simp only [CE.applyBool]
      have hyl : y c.lo = b1 := by simp [y, upd, hne, hp1]
      have hyh : y c.hi = b2 := by simp [y, upd, hp2]
      by_cases h1 : w = c.lo; · subst h1; simp [hyl, hyh, hlo]
      · by_cases h2 : w = c.hi; · subst h2; simp [h1, hyl, hyh, hhi]
        · by_cases h3 : w = p; · subst h3; simp [h1, h2, y, upd, hbp]
          · simp [h1, h2, h3, y, upd]
    · have hyl : y c.lo = b1 := by simp [y, upd, hne, hp1]
      have hyh : y c.hi = b2 := by simp [y, upd, hp2]
      have hu1 := sumFinRat_upd3 (fun w => wireUnbooked (st w) (y' w)) hne hp1 hp2
        (wireUnbooked (st c.lo) b1) (wireUnbooked (st c.hi) b2) (wireUnbooked (st p) bP)
      have heq1 : (fun w => wireUnbooked (st w) (y w)) = upd (upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (st c.lo) b1)) c.hi (wireUnbooked (st c.hi) b2)) p (wireUnbooked (st p) bP) := by
        funext w; by_cases h1 : w = c.lo; · subst h1; simp [y, upd, hne, hp1]
        · by_cases h2 : w = c.hi; · subst h2; simp [y, upd, hp2]
          · by_cases h3 : w = p; · subst h3; simp [y, upd]
            · simp [y, upd, h1, h2, h3]
      have hu2 := sumFinRat_upd3 (fun w => wireUnbooked (st w) (y' w)) hne hp1 hp2
        (wireUnbooked wLo (y' c.lo)) (wireUnbooked wHi (y' c.hi)) (wireUnbooked wP (y' p))
      have heq2 : (fun w => wireUnbooked (st' w) (y' w)) = upd (upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked wLo (y' c.lo))) c.hi (wireUnbooked wHi (y' c.hi))) p (wireUnbooked wP (y' p)) := by
        funext w; by_cases h1 : w = c.lo; · subst h1; simp [st', upd, hne, hp1]
        · by_cases h2 : w = c.hi; · subst h2; simp [st', upd, hp2]
          · by_cases h3 : w = p; · subst h3; simp [st', upd]
            · simp [st', upd, h1, h2, h3]
      unfold totalUnbooked; rw [heq1, heq2, hyl, hyh]; grind
  · unfold totalFuel; dsimp only [st']
    have h := foldr_upd3_nat (fun w => wireFuel (st w)) hne hp1 hp2 (wireFuel wLo) (wireFuel wHi) (wireFuel wP)
    rw [← comp_upd wireFuel, ← comp_upd wireFuel, ← comp_upd wireFuel] at h; dsimp only at h; omega
  · intro s; unfold totalFgBudget; dsimp only [st']
    have h := foldr_upd3_nat (fun w => wireFgBudget s (st w)) hne hp1 hp2 (wireFgBudget s wLo) (wireFgBudget s wHi) (wireFgBudget s wP)
    rw [← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s)] at h; dsimp only at h; have := hfg s; omega
  · intro t ht0 ht1 pinned; unfold totalCredit
    have h := sumFinRat_upd3 (fun w => wireCredit (seedLaw t pinned) (st w)) hne hp1 hp2
      (wireCredit (seedLaw t pinned) wLo) (wireCredit (seedLaw t pinned) wHi) (wireCredit (seedLaw t pinned) wP)
    rw [← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned))] at h
    have hc := hcred ht0 ht1 pinned; grind

/-! ### Generic 4-Wire Step Builder (Two Distinct Pairs → 4 Non-Pair Wires) -/

def mkStep4 {n S : Nat} {net1 : Net n} {c : CE n} {p1 p2 : Fin n}
    (h12 : c.lo ≠ c.hi) (h13 : c.lo ≠ p1) (h14 : c.lo ≠ p2)
    (h23 : c.hi ≠ p1) (h24 : c.hi ≠ p2) (h34 : p1 ≠ p2) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p1 → w ≠ p2 →
      (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p1 ∧ q ≠ p2)
    (wLo wHi wP1 wP2 : WireState n S)
    (hv1 : wireValidAt (idx.val + 1) wLo) (hv2 : wireValidAt (idx.val + 1) wHi)
    (hv3 : wireValidAt (idx.val + 1) wP1) (hv4 : wireValidAt (idx.val + 1) wP2)
    (he1 : wireExtAt (net1 ++ [c]) c.lo wLo) (he2 : wireExtAt (net1 ++ [c]) c.hi wHi)
    (he3 : wireExtAt (net1 ++ [c]) p1 wP1) (he4 : wireExtAt (net1 ++ [c]) p2 wP2)
    (booked : (Fin S → Fin 1000) → Rat) (active : Bool) (f1 f2 : Option (Fin S))
    (hback : ∀ ω y', Admissible (upd (upd (upd (upd st c.lo wLo) c.hi wHi) p1 wP1) p2 wP2) ω y' →
      ∃ b1 b2 bP1 bP2 : Bool,
        (b1 && b2) = y' c.lo ∧ (b1 || b2) = y' c.hi ∧ bP1 = y' p1 ∧ bP2 = y' p2 ∧
        WireAdmissible st ω (upd (upd (upd (upd y' c.lo b1) c.hi b2) p1 bP1) p2 bP2) c.lo ∧
        WireAdmissible st ω (upd (upd (upd (upd y' c.lo b1) c.hi b2) p1 bP1) p2 bP2) c.hi ∧
        WireAdmissible st ω (upd (upd (upd (upd y' c.lo b1) c.hi b2) p1 bP1) p2 bP2) p1 ∧
        WireAdmissible st ω (upd (upd (upd (upd y' c.lo b1) c.hi b2) p1 bP1) p2 bP2) p2 ∧
        booked ω ≤ wireUnbooked (st c.lo) b1 + wireUnbooked (st c.hi) b2 + wireUnbooked (st p1) bP1 + wireUnbooked (st p2) bP2 +
          (if b1 ≠ b2 then 1 else 0) - wireUnbooked wLo (y' c.lo) - wireUnbooked wHi (y' c.hi) - wireUnbooked wP1 (y' p1) - wireUnbooked wP2 (y' p2))
    (hfuel : wireFuel wLo + wireFuel wHi + wireFuel wP1 + wireFuel wP2 + (if active then 1 else 0) ≤
      wireFuel (st c.lo) + wireFuel (st c.hi) + wireFuel (st p1) + wireFuel (st p2))
    (hfg : ∀ s : Fin S, wireFgBudget s wLo + wireFgBudget s wHi + wireFgBudget s wP1 + wireFgBudget s wP2 +
      (if f1 = some s then 1 else 0) + (if f2 = some s then 1 else 0) ≤
      wireFgBudget s (st c.lo) + wireFgBudget s (st c.hi) + wireFgBudget s (st p1) + wireFgBudget s (st p2) + (if s = idx then 7 else 0))
    (hcred : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ (pinned : Fin S → Bool),
      wireCredit (seedLaw t pinned) (st c.lo) + wireCredit (seedLaw t pinned) (st c.hi) +
        wireCredit (seedLaw t pinned) (st p1) + wireCredit (seedLaw t pinned) (st p2) ≤
        expProd (seedLaw t pinned) booked +
        wireCredit (seedLaw t pinned) wLo + wireCredit (seedLaw t pinned) wHi +
        wireCredit (seedLaw t pinned) wP1 + wireCredit (seedLaw t pinned) wP2 +
        (if active then 1992 * t + 150 * (pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2) else 0)) :
    StepOut net1 c idx st := by
  let st' := upd (upd (upd (upd st c.lo wLo) c.hi wHi) p1 wP1) p2 wP2
  have hst_lo : st' c.lo = wLo := by simp [st', upd, h12, h13, h14]
  have hst_hi : st' c.hi = wHi := by simp [st', upd, h23, h24]
  have hst_p1 : st' p1 = wP1 := by simp [st', upd, h34]
  have hst_p2 : st' p2 = wP2 := by simp [st', upd]
  have hst_other : ∀ w, w ≠ c.lo → w ≠ c.hi → w ≠ p1 → w ≠ p2 → st' w = st w := fun w a b d e => by simp [st', upd, a, b, d, e]
  have hval' : StateValid (idx.val + 1) st' := {
    pair_l := fun w q hw => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo] at hw; have h := hv1.1; rw [hw] at h; simp [isPair] at h
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi] at hw; have h := hv2.1; rw [hw] at h; simp [isPair] at h
        · by_cases h3 : w = p1; · subst h3; rw [hst_p1] at hw; have h := hv3.1; rw [hw] at h; simp [isPair] at h
          · by_cases h4 : w = p2; · subst h4; rw [hst_p2] at hw; have h := hv4.1; rw [hw] at h; simp [isPair] at h
            · rw [hst_other w h1 h2 h3 h4] at hw
              have ⟨hqn, hpu⟩ := hval.pair_l w q hw
              have ⟨hq1, hq2, hq3, hq4⟩ := hclosed w q h1 h2 h3 h4 (Or.inl hw)
              exact ⟨hqn, by rw [hst_other q hq1 hq2 hq3 hq4]; exact hpu⟩
    pair_u := fun w q hw => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo] at hw; have h := hv1.1; rw [hw] at h; simp [isPair] at h
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi] at hw; have h := hv2.1; rw [hw] at h; simp [isPair] at h
        · by_cases h3 : w = p1; · subst h3; rw [hst_p1] at hw; have h := hv3.1; rw [hw] at h; simp [isPair] at h
          · by_cases h4 : w = p2; · subst h4; rw [hst_p2] at hw; have h := hv4.1; rw [hw] at h; simp [isPair] at h
            · rw [hst_other w h1 h2 h3 h4] at hw
              have ⟨hqn, hpl⟩ := hval.pair_u w q hw
              have ⟨hq1, hq2, hq3, hq4⟩ := hclosed w q h1 h2 h3 h4 (Or.inr hw)
              exact ⟨hqn, by rw [hst_other q hq1 hq2 hq3 hq4]; exact hpl⟩
    fg_lt := fun w => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact hv1.2.1
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact hv2.2.1
        · by_cases h3 : w = p1; · subst h3; rw [hst_p1]; exact hv3.2.1
          · by_cases h4 : w = p2; · subst h4; rw [hst_p2]; exact hv4.2.1
            · rw [hst_other w h1 h2 h3 h4]; exact (valid_mono hval).fg_lt w
    obs_ok := fun w => by
      by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact hv1.2.2
      · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact hv2.2.2
        · by_cases h3 : w = p1; · subst h3; rw [hst_p1]; exact hv3.2.2
          · by_cases h4 : w = p2; · subst h4; rw [hst_p2]; exact hv4.2.2
            · rw [hst_other w h1 h2 h3 h4]; exact (valid_mono hval).obs_ok w
  }
  refine ⟨st', booked, active, f1, f2, hval', ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases h1 : w = c.lo; · subst h1; rw [hst_lo]; exact he1
    · by_cases h2 : w = c.hi; · subst h2; rw [hst_hi]; exact he2
      · by_cases h3 : w = p1; · subst h3; rw [hst_p1]; exact he3
        · by_cases h4 : w = p2; · subst h4; rw [hst_p2]; exact he4
          · rw [hst_other w h1 h2 h3 h4]; have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) h1 h2
            cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  · intro ω y' hadm
    obtain ⟨b1, b2, bP1, bP2, hlo, hhi, hbp1, hbp2, ha1, ha2, ha3, ha4, hbk⟩ := hback ω y' hadm
    let y := upd (upd (upd (upd y' c.lo b1) c.hi b2) p1 bP1) p2 bP2
    refine ⟨y, ?_, ?_, ?_⟩
    · intro w
      by_cases h1 : w = c.lo; · subst h1; exact ha1
      · by_cases h2 : w = c.hi; · subst h2; exact ha2
        · by_cases h3 : w = p1; · subst h3; exact ha3
          · by_cases h4 : w = p2; · subst h4; exact ha4
            · have hyw : y w = y' w := by simp [y, upd, h1, h2, h3, h4]
              have hwa := hadm w; unfold WireAdmissible at hwa ⊢; rw [hst_other w h1 h2 h3 h4] at hwa
              cases hsw : st w with
              | Pl q =>
                rw [hsw] at hwa; dsimp only at hwa ⊢
                have ⟨hq1, hq2, hq3, hq4⟩ := hclosed w q h1 h2 h3 h4 (Or.inl hsw)
                have hyq : y q = y' q := by simp [y, upd, hq1, hq2, hq3, hq4]
                rw [hyw, hyq]; exact hwa
              | Pu q =>
                rw [hsw] at hwa; dsimp only at hwa ⊢
                have ⟨hq1, hq2, hq3, hq4⟩ := hclosed w q h1 h2 h3 h4 (Or.inr hsw)
                have hyq : y q = y' q := by simp [y, upd, hq1, hq2, hq3, hq4]
                rw [hyw, hyq]; exact hwa
              | _ => rw [hsw] at hwa; dsimp only at hwa ⊢; (try simp only [hyw]; exact hwa)
    · funext w; simp only [CE.applyBool]
      have hyl : y c.lo = b1 := by simp [y, upd, h12, h13, h14]
      have hyh : y c.hi = b2 := by simp [y, upd, h23, h24]
      by_cases h1 : w = c.lo; · subst h1; simp [hyl, hyh, hlo]
      · by_cases h2 : w = c.hi; · subst h2; simp [h1, hyl, hyh, hhi]
        · by_cases h3 : w = p1; · subst h3; simp [h1, h2, h34, y, upd, hbp1]
          · by_cases h4 : w = p2; · subst h4; simp [h1, h2, y, upd, hbp2]
            · simp [h1, h2, h3, h4, y, upd]
    · have hyl : y c.lo = b1 := by simp [y, upd, h12, h13, h14]
      have hyh : y c.hi = b2 := by simp [y, upd, h23, h24]
      have hu1 := sumFinRat_upd4 (fun w => wireUnbooked (st w) (y' w)) h12 h13 h14 h23 h24 h34
        (wireUnbooked (st c.lo) b1) (wireUnbooked (st c.hi) b2) (wireUnbooked (st p1) bP1) (wireUnbooked (st p2) bP2)
      have heq1 : (fun w => wireUnbooked (st w) (y w)) = upd (upd (upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (st c.lo) b1)) c.hi (wireUnbooked (st c.hi) b2)) p1 (wireUnbooked (st p1) bP1)) p2 (wireUnbooked (st p2) bP2) := by
        funext w; by_cases h1 : w = c.lo; · subst h1; simp [y, upd, h12, h13, h14]
        · by_cases h2 : w = c.hi; · subst h2; simp [y, upd, h23, h24]
          · by_cases h3 : w = p1; · subst h3; simp [y, upd, h34]
            · by_cases h4 : w = p2; · subst h4; simp [y, upd]
              · simp [y, upd, h1, h2, h3, h4]
      have hu2 := sumFinRat_upd4 (fun w => wireUnbooked (st w) (y' w)) h12 h13 h14 h23 h24 h34
        (wireUnbooked wLo (y' c.lo)) (wireUnbooked wHi (y' c.hi)) (wireUnbooked wP1 (y' p1)) (wireUnbooked wP2 (y' p2))
      have heq2 : (fun w => wireUnbooked (st' w) (y' w)) = upd (upd (upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked wLo (y' c.lo))) c.hi (wireUnbooked wHi (y' c.hi))) p1 (wireUnbooked wP1 (y' p1))) p2 (wireUnbooked wP2 (y' p2)) := by
        funext w; by_cases h1 : w = c.lo; · subst h1; simp [st', upd, h12, h13, h14]
        · by_cases h2 : w = c.hi; · subst h2; simp [st', upd, h23, h24]
          · by_cases h3 : w = p1; · subst h3; simp [st', upd, h34]
            · by_cases h4 : w = p2; · subst h4; simp [st', upd]
              · simp [st', upd, h1, h2, h3, h4]
      unfold totalUnbooked; rw [heq1, heq2, hyl, hyh]; grind
  · unfold totalFuel; dsimp only [st']
    have h := foldr_upd4_nat (fun w => wireFuel (st w)) h12 h13 h14 h23 h24 h34 (wireFuel wLo) (wireFuel wHi) (wireFuel wP1) (wireFuel wP2)
    rw [← comp_upd wireFuel, ← comp_upd wireFuel, ← comp_upd wireFuel, ← comp_upd wireFuel] at h; dsimp only at h; omega
  · intro s; unfold totalFgBudget; dsimp only [st']
    have h := foldr_upd4_nat (fun w => wireFgBudget s (st w)) h12 h13 h14 h23 h24 h34 (wireFgBudget s wLo) (wireFgBudget s wHi) (wireFgBudget s wP1) (wireFgBudget s wP2)
    rw [← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s)] at h; dsimp only at h; have := hfg s; omega
  · intro t ht0 ht1 pinned; unfold totalCredit
    have h := sumFinRat_upd4 (fun w => wireCredit (seedLaw t pinned) (st w)) h12 h13 h14 h23 h24 h34
      (wireCredit (seedLaw t pinned) wLo) (wireCredit (seedLaw t pinned) wHi) (wireCredit (seedLaw t pinned) wP1) (wireCredit (seedLaw t pinned) wP2)
    rw [← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned))] at h
    have hc := hcred ht0 ht1 pinned; grind

end SplitPriceStepBuilders
