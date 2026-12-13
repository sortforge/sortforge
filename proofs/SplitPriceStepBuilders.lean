module

public import SplitPriceStepCore

/-!
# `SplitPriceStepBuilders`: Generic 2/3/4-Wire Step Builders & Self-Dual Rules

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides `mkStepNoop`, `mkStep2`, `mkStep3`, `mkStep4` (eliminating all state-update
boilerplate across all 78 wire-state pairs), plus the self-dual / no-op rules:
`stepSelf`, `stepSamePair`, `stepFF`, `stepFPool`, and `stepPoolPool`.
-/

@[expose] public section

namespace SplitPriceStepBuilders

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

def isPair {n S : Nat} : WireState n S → Bool
  | .Pl _ | .Pu _ => true
  | _ => false

def wireValidAt {n S : Nat} (k : Nat) (ws : WireState n S) : Prop :=
  isPair ws = false ∧
  (match ws with | .H1 s | .H1p s | .H2 s | .L1 s | .L1p s | .L2 s => s.val < k | _ => True) ∧
  (match ws with | .A g | .Abar g | .Pool g => MonoObs g ∧ DepsBelow k g | _ => True)

def wireExtAt {n S : Nat} (net : Net n) (w : Fin n) (ws : WireState n S) : Prop :=
  match ws with
  | .F => CanCarryMax net w ∧ CanCarryMin net w
  | .Pu _ | .H1 _ | .H1p _ | .H2 _ | .A _ => CanCarryMax net w
  | .Pl _ | .L1 _ | .L1p _ | .L2 _ | .Abar _ => CanCarryMin net w
  | .Pool _ => True

theorem valid_mono {n S : Nat} {k : Nat} {st : Fin n → WireState n S}
    (hv : StateValid k st) : StateValid (k + 1) st where
  pair_l := hv.pair_l
  pair_u := hv.pair_u
  fg_lt w := by
    have h := hv.fg_lt w; cases hw : st w <;> rw [hw] at h <;> dsimp only at h ⊢ <;> (try exact Nat.lt_succ_of_lt h) <;> trivial
  obs_ok w := by
    have h := hv.obs_ok w; cases hw : st w <;> rw [hw] at h <;> dsimp only at h ⊢ <;>
      (try exact ⟨h.1, depsBelow_mono (Nat.le_succ k) h.2⟩) <;> trivial

def mkStepNoop {n S : Nat} {net1 : Net n} {c : CE n} {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (hext_lo : wireExtAt (net1 ++ [c]) c.lo (st c.lo))
    (hext_hi : wireExtAt (net1 ++ [c]) c.hi (st c.hi))
    (hfix : ∀ ω y', Admissible st ω y' → c.applyBool y' = y') :
    StepOut net1 c idx st where
  st' := st
  booked := fun _ => 0
  active := false
  f1 := none
  f2 := none
  valid' := valid_mono hval
  ext' w := by
    by_cases h1 : w = c.lo
    · subst h1; exact hext_lo
    · by_cases h2 : w = c.hi
      · subst h2; exact hext_hi
      · have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) h1 h2
        cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  backward ω y' hadm := ⟨y', hadm, hfix ω y' hadm, by split <;> grind⟩
  fuel_drop := Nat.le_refl _
  fg_drop s := by simp
  credit_step ht0 ht1 pinned := by simp only [expProd_zero]; grind

/-! ### Generic 2-Wire Step Builder (Non-Pair Inputs → Non-Pair Outputs) -/

def mkStep2 {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (hnp1 : isPair (st c.lo) = false) (hnp2 : isPair (st c.hi) = false)
    (wLo wHi : WireState n S) (hv1 : wireValidAt (idx.val + 1) wLo) (hv2 : wireValidAt (idx.val + 1) wHi)
    (he1 : wireExtAt (net1 ++ [c]) c.lo wLo) (he2 : wireExtAt (net1 ++ [c]) c.hi wHi)
    (booked : (Fin S → Fin 1000) → Rat) (active : Bool) (f1 f2 : Option (Fin S))
    (hback : ∀ ω y', Admissible (upd (upd st c.lo wLo) c.hi wHi) ω y' →
      ∃ b1 b2 : Bool,
        (b1 && b2) = y' c.lo ∧ (b1 || b2) = y' c.hi ∧
        WireAdmissible st ω (upd (upd y' c.lo b1) c.hi b2) c.lo ∧
        WireAdmissible st ω (upd (upd y' c.lo b1) c.hi b2) c.hi ∧
        booked ω ≤ wireUnbooked (st c.lo) b1 + wireUnbooked (st c.hi) b2 +
          (if b1 ≠ b2 then 1 else 0) - wireUnbooked wLo (y' c.lo) - wireUnbooked wHi (y' c.hi))
    (hfuel : wireFuel wLo + wireFuel wHi + (if active then 1 else 0) ≤ wireFuel (st c.lo) + wireFuel (st c.hi))
    (hfg : ∀ s : Fin S, wireFgBudget s wLo + wireFgBudget s wHi +
      (if f1 = some s then 1 else 0) + (if f2 = some s then 1 else 0) ≤
      wireFgBudget s (st c.lo) + wireFgBudget s (st c.hi) + (if s = idx then 7 else 0))
    (hcred : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ (pinned : Fin S → Bool),
      wireCredit (seedLaw t pinned) (st c.lo) + wireCredit (seedLaw t pinned) (st c.hi) ≤
        expProd (seedLaw t pinned) booked +
        wireCredit (seedLaw t pinned) wLo + wireCredit (seedLaw t pinned) wHi +
        (if active then 1992 * t + 150 * (pinInd pinned idx + pinIndOpt pinned f1 + pinIndOpt pinned f2) else 0)) :
    StepOut net1 c idx st := by
  let st' := upd (upd st c.lo wLo) c.hi wHi
  have hst_lo : st' c.lo = wLo := by simp [st', upd, hne]
  have hst_hi : st' c.hi = wHi := by simp [st', upd]
  have hst_other : ∀ w, w ≠ c.lo → w ≠ c.hi → st' w = st w := fun w h1 h2 => by simp [st', upd, h1, h2]
  have hval' : StateValid (idx.val + 1) st' := {
    pair_l := fun w p hw => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo] at hw; have hp := hv1.1; rw [hw] at hp; simp [isPair] at hp
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi] at hw; have hp := hv2.1; rw [hw] at hp; simp [isPair] at hp
        · rw [hst_other w h1 h2] at hw
          have ⟨hpn, hpu⟩ := hval.pair_l w p hw
          have hp1 : p ≠ c.lo := fun h => by subst h; rw [hpu] at hnp1; simp [isPair] at hnp1
          have hp2 : p ≠ c.hi := fun h => by subst h; rw [hpu] at hnp2; simp [isPair] at hnp2
          exact ⟨hpn, by rw [hst_other p hp1 hp2]; exact hpu⟩
    pair_u := fun w p hw => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo] at hw; have hp := hv1.1; rw [hw] at hp; simp [isPair] at hp
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi] at hw; have hp := hv2.1; rw [hw] at hp; simp [isPair] at hp
        · rw [hst_other w h1 h2] at hw
          have ⟨hpn, hpl⟩ := hval.pair_u w p hw
          have hp1 : p ≠ c.lo := fun h => by subst h; rw [hpl] at hnp1; simp [isPair] at hnp1
          have hp2 : p ≠ c.hi := fun h => by subst h; rw [hpl] at hnp2; simp [isPair] at hnp2
          exact ⟨hpn, by rw [hst_other p hp1 hp2]; exact hpl⟩
    fg_lt := fun w => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo]; exact hv1.2.1
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi]; exact hv2.2.1
        · rw [hst_other w h1 h2]; exact (valid_mono hval).fg_lt w
    obs_ok := fun w => by
      by_cases h1 : w = c.lo
      · subst h1; rw [hst_lo]; exact hv1.2.2
      · by_cases h2 : w = c.hi
        · subst h2; rw [hst_hi]; exact hv2.2.2
        · rw [hst_other w h1 h2]; exact (valid_mono hval).obs_ok w
  }
  refine ⟨st', booked, active, f1, f2, hval', ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases h1 : w = c.lo
    · subst h1; rw [hst_lo]; exact he1
    · by_cases h2 : w = c.hi
      · subst h2; rw [hst_hi]; exact he2
      · rw [hst_other w h1 h2]; have hw := hext w; have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) h1 h2
        cases hsw : st w <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hm hw) <;> (try exact hn hw) <;> (try exact ⟨hm hw.1, hn hw.2⟩) <;> trivial
  · intro ω y' hadm
    obtain ⟨b1, b2, hlo, hhi, ha1, ha2, hbk⟩ := hback ω y' hadm
    let y := upd (upd y' c.lo b1) c.hi b2
    refine ⟨y, ?_, ?_, ?_⟩
    · intro w
      by_cases h1 : w = c.lo
      · subst h1; exact ha1
      · by_cases h2 : w = c.hi
        · subst h2; exact ha2
        · have hyw : y w = y' w := by simp [y, upd, h1, h2]
          have hwa := hadm w; unfold WireAdmissible at hwa ⊢; rw [hst_other w h1 h2] at hwa
          cases hsw : st w with
          | Pl p =>
            rw [hsw] at hwa; dsimp only at hwa ⊢
            have ⟨_, hpu⟩ := hval.pair_l w p hsw
            have hp1 : p ≠ c.lo := fun h => by subst h; rw [hpu] at hnp1; simp [isPair] at hnp1
            have hp2 : p ≠ c.hi := fun h => by subst h; rw [hpu] at hnp2; simp [isPair] at hnp2
            have hyp : y p = y' p := by simp [y, upd, hp1, hp2]
            rw [hyw, hyp]; exact hwa
          | Pu p =>
            rw [hsw] at hwa; dsimp only at hwa ⊢
            have ⟨_, hpl⟩ := hval.pair_u w p hsw
            have hp1 : p ≠ c.lo := fun h => by subst h; rw [hpl] at hnp1; simp [isPair] at hnp1
            have hp2 : p ≠ c.hi := fun h => by subst h; rw [hpl] at hnp2; simp [isPair] at hnp2
            have hyp : y p = y' p := by simp [y, upd, hp1, hp2]
            rw [hyw, hyp]; exact hwa
          | _ => rw [hsw] at hwa; dsimp only at hwa ⊢; (try simp only [hyw]; exact hwa)
    · funext w; simp only [CE.applyBool]
      have hyl : y c.lo = b1 := by simp [y, upd, hne]
      have hyh : y c.hi = b2 := by simp [y, upd]
      by_cases h1 : w = c.lo
      · subst h1; simp [hyl, hyh, hlo]
      · by_cases h2 : w = c.hi
        · subst h2; simp [h1, hyl, hyh, hhi]
        · simp [h1, h2, y, upd]
    · have hyl : y c.lo = b1 := by simp [y, upd, hne]
      have hyh : y c.hi = b2 := by simp [y, upd]
      have hu1 : totalUnbooked st y + wireUnbooked (st c.lo) (y' c.lo) + wireUnbooked (st c.hi) (y' c.hi) =
          totalUnbooked st y' + wireUnbooked (st c.lo) b1 + wireUnbooked (st c.hi) b2 := by
        unfold totalUnbooked
        have h := sumFinRat_upd2 (fun w => wireUnbooked (st w) (y' w)) hne (wireUnbooked (st c.lo) b1) (wireUnbooked (st c.hi) b2)
        have heq : (fun w => wireUnbooked (st w) (y w)) = upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked (st c.lo) b1)) c.hi (wireUnbooked (st c.hi) b2) := by
          funext w; by_cases h1 : w = c.lo
          · subst h1; simp [y, upd, hne]
          · by_cases h2 : w = c.hi
            · subst h2; simp [y, upd]
            · simp [y, upd, h1, h2]
        rw [heq]; exact h
      have hu2 : totalUnbooked st' y' + wireUnbooked (st c.lo) (y' c.lo) + wireUnbooked (st c.hi) (y' c.hi) =
          totalUnbooked st y' + wireUnbooked wLo (y' c.lo) + wireUnbooked wHi (y' c.hi) := by
        unfold totalUnbooked
        have h := sumFinRat_upd2 (fun w => wireUnbooked (st w) (y' w)) hne (wireUnbooked wLo (y' c.lo)) (wireUnbooked wHi (y' c.hi))
        have heq : (fun w => wireUnbooked (st' w) (y' w)) = upd (upd (fun w => wireUnbooked (st w) (y' w)) c.lo (wireUnbooked wLo (y' c.lo))) c.hi (wireUnbooked wHi (y' c.hi)) := by
          funext w; by_cases h1 : w = c.lo
          · subst h1; simp [st', upd, hne]
          · by_cases h2 : w = c.hi
            · subst h2; simp [st', upd]
            · simp [st', upd, h1, h2]
        rw [heq]; exact h
      rw [hyl, hyh]; grind
  · unfold totalFuel; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFuel (st w)) hne (wireFuel wLo) (wireFuel wHi)
    rw [← comp_upd wireFuel, ← comp_upd wireFuel] at h; dsimp only at h; omega
  · intro s; unfold totalFgBudget; dsimp only [st']
    have h := foldr_upd2_nat (fun w => wireFgBudget s (st w)) hne (wireFgBudget s wLo) (wireFgBudget s wHi)
    rw [← comp_upd (wireFgBudget s), ← comp_upd (wireFgBudget s)] at h; dsimp only at h; have := hfg s; omega
  · intro t ht0 ht1 pinned; unfold totalCredit
    have h := sumFinRat_upd2 (fun w => wireCredit (seedLaw t pinned) (st w)) hne
      (wireCredit (seedLaw t pinned) wLo) (wireCredit (seedLaw t pinned) wHi)
    rw [← comp_upd (wireCredit (seedLaw t pinned)), ← comp_upd (wireCredit (seedLaw t pinned))] at h
    have hc := hcred ht0 ht1 pinned; grind

/-! ### Self-Dual & No-Op Rules (`stepSelf`, `stepSamePair`, `stepFF`, `stepFPool`, `stepPoolPool`) -/

def stepSelf {n S : Nat} {net1 : Net n} {c : CE n} (heq : c.lo = c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st) :
    StepOut net1 c idx st := by
  have hfix : ∀ v : Fin n → Bool, c.applyBool v = v := fun v => by
    funext w; simp only [CE.applyBool]; by_cases h : w = c.lo
    · subst h; rw [← heq]; simp
    · have h2 : w ≠ c.hi := by rw [← heq]; exact h
      simp [h, h2]
  refine mkStepNoop hval hext ?_ ?_ (fun _ y' _ => hfix y')
  · have hw := hext c.lo
    have hmax : CanCarryMax net1 c.lo → CanCarryMax (net1 ++ [c]) c.lo := fun ⟨x, h1, h2⟩ =>
      ⟨x, h1, by rw [applyNet_append]; simp [applyNet, hfix, h2]⟩
    have hmin : CanCarryMin net1 c.lo → CanCarryMin (net1 ++ [c]) c.lo := fun ⟨x, h1, h2⟩ =>
      ⟨x, h1, by rw [applyNet_append]; simp [applyNet, hfix, h2]⟩
    unfold wireExtAt; cases hsw : st c.lo <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hmax hw) <;> (try exact hmin hw) <;> (try exact ⟨hmax hw.1, hmin hw.2⟩) <;> trivial
  · rw [← heq]; have hw := hext c.lo
    have hmax : CanCarryMax net1 c.lo → CanCarryMax (net1 ++ [c]) c.lo := fun ⟨x, h1, h2⟩ =>
      ⟨x, h1, by rw [applyNet_append]; simp [applyNet, hfix, h2]⟩
    have hmin : CanCarryMin net1 c.lo → CanCarryMin (net1 ++ [c]) c.lo := fun ⟨x, h1, h2⟩ =>
      ⟨x, h1, by rw [applyNet_append]; simp [applyNet, hfix, h2]⟩
    unfold wireExtAt; cases hsw : st c.lo <;> rw [hsw] at hw <;> dsimp only at hw ⊢ <;> (try exact hmax hw) <;> (try exact hmin hw) <;> (try exact ⟨hmax hw.1, hmin hw.2⟩) <;> trivial

def stepPoolPool {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    {b1 b2 : Obs S} (h1 : st c.lo = .Pool b1) (h2 : st c.hi = .Pool b2) :
    StepOut net1 c idx st := by
  have ho1 := hval.obs_ok c.lo; rw [h1] at ho1
  have ho2 := hval.obs_ok c.hi; rw [h2] at ho2
  let bLo : Obs S := fun ω => b1 ω && b2 ω
  let bHi : Obs S := fun ω => b1 ω || b2 ω
  refine mkStep2 hne hval hext (by rw [h1]; rfl) (by rw [h2]; rfl) (.Pool bLo) (.Pool bHi)
    ⟨rfl, trivial, monoObs_and ho1.1 ho2.1, depsBelow_and (depsBelow_mono (Nat.le_succ _) ho1.2) (depsBelow_mono (Nat.le_succ _) ho2.2)⟩
    ⟨rfl, trivial, monoObs_or ho1.1 ho2.1, depsBelow_or (depsBelow_mono (Nat.le_succ _) ho1.2) (depsBelow_mono (Nat.le_succ _) ho2.2)⟩
    trivial trivial (fun ω => if b1 ω ≠ b2 ω then 1 else 0) false none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    refine ⟨b1 ω, b2 ω, hlo.symm, hhi.symm, ?_, ?_, ?_⟩
    · unfold WireAdmissible; rw [h1]; simp [upd, hne]
    · unfold WireAdmissible; rw [h2]; simp [upd]
    · simp only [h1, h2, wireUnbooked]; grind
  · simp [h1, h2, wireFuel]
  · intro s; simp [h1, h2, wireFgBudget]
  · intro t ht0 ht1 pinned
    have hps := seedLaw_isProb ht0 (by grind) pinned
    have hb1 := expProd_indBool_bounds hps b1
    have hb2 := expProd_indBool_bounds hps b2
    have hfkg := expProd_fkg (seedLaw t pinned) hps _ _ (monoObs_to_monoFin ho1.1) (monoObs_to_monoFin ho2.1)
    have hprod : (fun ω => indBool (b1 ω) * indBool (b2 ω)) = (fun ω => indBool (bLo ω)) := by
      funext ω; dsimp only [bLo]; cases b1 ω <;> cases b2 ω <;> simp [indBool]
    rw [hprod] at hfkg
    have hr_le1 : expProd (seedLaw t pinned) (fun ω => indBool (bLo ω)) ≤ expProd (seedLaw t pinned) (fun ω => indBool (b1 ω)) :=
      expProd_mono _ (fun j => (hps j).1) _ _ (fun ω => by dsimp only [bLo]; cases b1 ω <;> cases b2 ω <;> decide)
    have hr_le2 : expProd (seedLaw t pinned) (fun ω => indBool (bLo ω)) ≤ expProd (seedLaw t pinned) (fun ω => indBool (b2 ω)) :=
      expProd_mono _ (fun j => (hps j).1) _ _ (fun ω => by dsimp only [bLo]; cases b1 ω <;> cases b2 ω <;> decide)
    have hor : expProd (seedLaw t pinned) (fun ω => indBool (bHi ω)) =
        expProd (seedLaw t pinned) (fun ω => indBool (b1 ω)) + expProd (seedLaw t pinned) (fun ω => indBool (b2 ω)) -
        expProd (seedLaw t pinned) (fun ω => indBool (bLo ω)) := by
      rw [← expProd_add, ← expProd_sub]
      exact expProd_congr _ _ _ (fun ω => by dsimp only [bHi, bLo]; cases b1 ω <;> cases b2 ω <;> simp [indBool] <;> grind)
    have hdiff : expProd (seedLaw t pinned) (fun ω => if b1 ω ≠ b2 ω then (1 : Rat) else 0) =
        expProd (seedLaw t pinned) (fun ω => indBool (b1 ω)) + expProd (seedLaw t pinned) (fun ω => indBool (b2 ω)) -
        2 * expProd (seedLaw t pinned) (fun ω => indBool (bLo ω)) := by
      rw [← expProd_add, ← expProd_mul_left, ← expProd_sub]
      exact expProd_congr _ _ _ (fun ω => by dsimp only [bLo]; cases b1 ω <;> cases b2 ω <;> simp [indBool] <;> grind)
    have hineq := ineq_pool_pool hb1.1 hb1.2 hb2.1 hb2.2 hfkg hr_le1 hr_le2
    simp only [h1, h2, wireCredit, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
    rw [hor, hdiff]; grind

end SplitPriceStepBuilders
