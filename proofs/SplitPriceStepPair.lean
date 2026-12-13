module

public import SplitPriceStepBasic

/-!
# `SplitPriceStepPair`: Pair-Consuming Rules (`PF`, `PPSame`, `PPOpp`, `PPool`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements both canonical and reflected orientations of `PF`, `PPSame`, `PPOpp`,
and `PPool` using `mkStep3`, `mkStep4`, and `active_credit_step`.
-/

@[expose] public section

namespace SplitPriceStepPair

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### 1. `P + F` (`Pl + F` when `refl = false`, `Pu + F` when `refl = true`) -/

def stepPF {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool)
    (hmatch : let Pst := if refl then WireState.Pu p else WireState.Pl p
      let Qst := if refl then WireState.Pl else WireState.Pu
      (st c.lo = Pst ∧ st p = Qst c.lo ∧ st c.hi = .F) ∨
      (st c.hi = Pst ∧ st p = Qst c.hi ∧ st c.lo = .F)) : StepOut net1 c idx st := by
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p := by
    intro w q h1 h2 h3 hw
    rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · refine pairClosed1 hval (u := c.lo) (v := c.hi) (p := p) (by cases refl <;> simp_all) (by rw [hc]; rfl) h1 h2 h3 hw
    · have := pairClosed1 hval (u := c.hi) (v := c.lo) (p := p) (by cases refl <;> simp_all) (by rw [hc]; rfl) h2 h1 h3 hw
      exact ⟨this.2.1, this.1, this.2.2⟩
  let wLo : WireState n S := if refl then .Pool (fairBit idx) else .L2 idx
  let wHi : WireState n S := if refl then .H2 idx else .Pool (fairBit idx)
  let wP : WireState n S := if refl then .L1 idx else .H1 idx
  let bk : (Fin S → Fin 1000) → Rat := fun ω => if refl then -1 - indBool (fairBit idx ω) else indBool (fairBit idx ω) - 2
  have hvF : wireValidAt (idx.val + 1) (.Pool (fairBit idx) : WireState n S) :=
    ⟨rfl, trivial, monoObs_fairBit idx, depsBelow_fairBit (Nat.lt_succ_self _)⟩
  have hFext : CanCarryMax net1 c.lo ∧ CanCarryMin net1 c.lo ∨ CanCarryMax net1 c.hi ∧ CanCarryMin net1 c.hi := by
    rcases hmatch with ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · right; have := hext c.hi; rwa [hc] at this
    · left; have := hext c.lo; rwa [hc] at this
  have hpext : (if refl then CanCarryMin net1 p else CanCarryMax net1 p) := by
    rcases hmatch with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> (have := hext p; cases refl <;> simp_all)
  refine mkStep3 hne hp1 hp2 hval hext hclosed wLo wHi wP
    (by cases refl with | false => exact ⟨rfl, Nat.lt_succ_self _, trivial⟩ | true => exact hvF)
    (by cases refl with | false => exact hvF | true => exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl <;> exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl with
        | false => exact canCarryMin_step_lo (by rcases hFext with h | h; exact Or.inl h.2; exact Or.inr h.2)
        | true => trivial)
    (by cases refl with
        | false => trivial
        | true => exact canCarryMax_step_hi (by rcases hFext with h | h; exact Or.inl h.1; exact Or.inr h.1))
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm hp1) (Ne.symm hp2)
        cases refl with | false => exact hm hpext | true => exact hn hpext)
    bk true none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, hp1, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, hp2, ↓reduceIte] at hhi
    have hp' := hadm p; unfold WireAdmissible at hp'; simp only [upd, ↓reduceIte] at hp'
    cases refl <;> simp only [wLo, wHi, wP, bk, Bool.false_eq_true, ↓reduceIte] at hmatch hlo hhi hp' ⊢
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨y' c.lo, fairBit idx ω, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
        · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; intro hl; exact hp' (hlo hl)
        · unfold WireAdmissible; rw [hc]; trivial
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; intro hl; exact hp' (hlo hl)
        · simp only [ha, hb, hc, wireUnbooked]; cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
      · refine ⟨fairBit idx ω, y' c.lo, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
        · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
        · unfold WireAdmissible; rw [hc]; trivial
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; intro hl; exact hp' (hlo hl)
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; intro hl; exact hp' (hlo hl)
        · simp only [ha, hb, hc, wireUnbooked]; cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨y' c.hi, fairBit idx ω, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
        · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; intro hpv; exact hhi (hp' hpv)
        · unfold WireAdmissible; rw [hc]; trivial
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; intro hpv; exact hhi (hp' hpv)
        · simp only [ha, hb, hc, wireUnbooked]; cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
      · refine ⟨fairBit idx ω, y' c.hi, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
        · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
        · unfold WireAdmissible; rw [hc]; trivial
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; intro hpv; exact hhi (hp' hpv)
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; intro hpv; exact hhi (hp' hpv)
        · simp only [ha, hb, hc, wireUnbooked]; cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
  · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wLo, wHi, wP, wireFuel]
  · intro s; rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wLo, wHi, wP, wireFgBudget] <;> (by_cases h : idx = s <;> simp [h, Ne.symm] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx none none [st c.lo, st c.hi, st p] [wLo, wHi, wP] (by simp) bk
      (fun ω => by cases refl <;> cases fairBit idx ω <;> simp [bk, indBool] <;> grind) (fun hpi _ _ => by
        let ts : List (Fin S × Nat) := [(idx, 500)]
        let bkH : (Fin S → Fin 1999) → Rat := fun q => if refl then -1 - indBool (thresh 500 (projU q idx)) else indBool (thresh 500 (projU q idx)) - 2
        refine ⟨ts, bkH, B + C + h (1 / 2), by simp [ts], fun x hx => by simp [ts] at hx; subst hx; exact ⟨hpi, by omega⟩, ?_, ?_, ?_⟩
        · intro q; by_cases heq : thresh 500 (projU q idx) = thresh 500 (projX q idx)
          · left; simp [bk, bkH, fairBit, heq]
          · right; refine ⟨?_, badOf_ge_one_of_mem (List.mem_cons_self ..) heq⟩
            cases refl <;> cases thresh 500 (projU q idx) <;> cases thresh 500 (projX q idx) <;> simp [bk, bkH, fairBit, indBool] <;> grind
        · have hd := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) (fairBit idx) (fun q => thresh 500 (projU q idx))
            (fun q hne => badOf_ge_one_of_mem (List.mem_cons_self ..) (Ne.symm hne))
          rw [coupled_fair_marginal ht0 ht1 pinned hpi] at hd
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp [sumListRat, wLo, wHi, wP, wireCredit] <;> grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have heb : expProd (coupledLaw t pinned) bkH = 1 / 2 - 2 := by
            cases refl <;> simp only [bkH, Bool.false_eq_true, ↓reduceIte, expProd_sub, expProd_const _ hp, coupled_fair_marginal ht0 ht1 pinned hpi] <;> grind
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p] = 3 * V := by
            rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [sumListRat, ha, hb, hc, wireCredit] <;> grind
          rw [heb, hold]; have hc1 := const_rules_all.1; grind)
    simp only [sumListRat] at hact; simp only [↓reduceIte]; grind

/-! ### 2. `PP Same` (`Pl + Pl` when `refl = false`, `Pu + Pu` when `refl = true`) -/

def stepPPSame {n S : Nat} {net1 : Net n} {c : CE n} {p1 p2 : Fin n}
    (h12 : c.lo ≠ c.hi) (h13 : c.lo ≠ p1) (h14 : c.lo ≠ p2)
    (h23 : c.hi ≠ p1) (h24 : c.hi ≠ p2) (h34 : p1 ≠ p2) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool)
    (h1 : st c.lo = if refl then .Pu p1 else .Pl p1) (hp1 : st p1 = if refl then .Pl c.lo else .Pu c.lo)
    (h2 : st c.hi = if refl then .Pu p2 else .Pl p2) (hp2 : st p2 = if refl then .Pl c.hi else .Pu c.hi) :
    StepOut net1 c idx st := by
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p1 → w ≠ p2 → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p1 ∧ q ≠ p2 :=
    fun w q a b d e hw => pairClosed2 hval (by cases refl <;> simp_all) (by cases refl <;> simp_all) a b d e hw
  let wLo : WireState n S := if refl then .Pool (fairBit idx) else .L2 idx
  let wHi : WireState n S := if refl then .H2 idx else .Pool (fairBit idx)
  let wP : WireState n S := if refl then .L1 idx else .H1 idx
  have hvF : wireValidAt (idx.val + 1) (.Pool (fairBit idx) : WireState n S) :=
    ⟨rfl, trivial, monoObs_fairBit idx, depsBelow_fairBit (Nat.lt_succ_self _)⟩
  have he_lo := hext c.lo; have he_hi := hext c.hi; have he_p1 := hext p1; have he_p2 := hext p2
  refine mkStep4 h12 h13 h14 h23 h24 h34 hval hext hclosed wLo wHi wP wP
    (by cases refl with | false => exact ⟨rfl, Nat.lt_succ_self _, trivial⟩ | true => exact hvF)
    (by cases refl with | false => exact hvF | true => exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl <;> exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl <;> exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl with | false => exact canCarryMin_step_lo (Or.inl (by simp [h1] at he_lo; exact he_lo)) | true => trivial)
    (by cases refl with | false => trivial | true => exact canCarryMax_step_hi (Or.inl (by simp [h1] at he_lo; exact he_lo)))
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm h13) (Ne.symm h23)
        cases refl with | false => exact hm (by simp [hp1] at he_p1; exact he_p1) | true => exact hn (by simp [hp1] at he_p1; exact he_p1))
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm h14) (Ne.symm h24)
        cases refl with | false => exact hm (by simp [hp2] at he_p2; exact he_p2) | true => exact hn (by simp [hp2] at he_p2; exact he_p2))
    (fun _ => -2) true none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, h12, h13, h14, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, h23, h24, ↓reduceIte] at hhi
    have hq1 := hadm p1; unfold WireAdmissible at hq1; simp only [upd, h34, ↓reduceIte] at hq1
    have hq2 := hadm p2; unfold WireAdmissible at hq2; simp only [upd, ↓reduceIte] at hq2
    cases refl <;> simp only [wLo, wHi, wP, Bool.false_eq_true, ↓reduceIte] at h1 hp1 h2 hp2 hlo hhi hq1 hq2 ⊢
    · refine ⟨y' c.lo, fairBit idx ω, y' p1, y' p2, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
      · cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all
      · unfold WireAdmissible; rw [h1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; intro hl; exact hq1 (hlo hl)
      · unfold WireAdmissible; rw [h2]; simp only [upd, h23, h24, ↓reduceIte]; exact hq2
      · unfold WireAdmissible; rw [hp1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; intro hl; exact hq1 (hlo hl)
      · unfold WireAdmissible; rw [hp2]; simp only [upd, h23, h24, ↓reduceIte]; exact hq2
      · simp only [h1, h2, hp1, hp2, wireUnbooked]; cases hl : y' c.lo <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
    · refine ⟨y' c.hi, fairBit idx ω, y' p1, y' p2, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
      · cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all
      · unfold WireAdmissible; rw [h1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; intro ha; exact hhi (hq1 ha)
      · unfold WireAdmissible; rw [h2]; simp only [upd, h23, h24, ↓reduceIte]; exact hq2
      · unfold WireAdmissible; rw [hp1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; intro ha; exact hhi (hq1 ha)
      · unfold WireAdmissible; rw [hp2]; simp only [upd, h23, h24, ↓reduceIte]; exact hq2
      · simp only [h1, h2, hp1, hp2, wireUnbooked]; cases hh : y' c.hi <;> cases hf : fairBit idx ω <;> simp_all [indBool] <;> grind
  · cases refl <;> simp [h1, h2, hp1, hp2, wLo, wHi, wP, wireFuel]
  · intro s; cases refl <;> simp [h1, h2, hp1, hp2, wLo, wHi, wP, wireFgBudget] <;> (by_cases h : idx = s <;> simp [h, Ne.symm] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx none none [st c.lo, st c.hi, st p1, st p2] [wLo, wHi, wP, wP] (by simp) (fun _ => -2)
      (fun _ => by grind) (fun hpi _ _ => by
        let ts : List (Fin S × Nat) := [(idx, 500)]
        refine ⟨ts, fun _ => -2, 2 * B + C + h (1 / 2), by simp [ts], fun x hx => by simp [ts] at hx; subst hx; exact ⟨hpi, by omega⟩,
          fun _ => Or.inl rfl, ?_, ?_⟩
        · have hd := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) (fairBit idx) (fun q => thresh 500 (projU q idx))
            (fun q hne => badOf_ge_one_of_mem (List.mem_cons_self ..) (Ne.symm hne))
          rw [coupled_fair_marginal ht0 ht1 pinned hpi] at hd
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp [sumListRat, wLo, wHi, wP, wireCredit] <;> grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          rw [expProd_const _ hp (-2)]
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p1, st p2] = 4 * V := by
            cases refl <;> simp [sumListRat, h1, h2, hp1, hp2, wireCredit] <;> grind
          rw [hold]; have hc2 := const_rules_all.2.1; grind)
    simp only [sumListRat] at hact; simp only [↓reduceIte]; grind

/-! ### 3. `PP Opposite` (`Pl p1 + Pu p2` or `Pu p1 + Pl p2`, Distinct Pairs) -/

def stepPPOpp {n S : Nat} {net1 : Net n} {c : CE n} {p1 p2 : Fin n}
    (h12 : c.lo ≠ c.hi) (h13 : c.lo ≠ p1) (h14 : c.lo ≠ p2)
    (h23 : c.hi ≠ p1) (h24 : c.hi ≠ p2) (h34 : p1 ≠ p2) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (swapped : Bool)
    (h1 : st c.lo = if swapped then .Pu p1 else .Pl p1) (hp1 : st p1 = if swapped then .Pl c.lo else .Pu c.lo)
    (h2 : st c.hi = if swapped then .Pl p2 else .Pu p2) (hp2 : st p2 = if swapped then .Pu c.hi else .Pl c.hi) :
    StepOut net1 c idx st := by
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p1 → w ≠ p2 → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p1 ∧ q ≠ p2 :=
    fun w q a b d e hw => pairClosed2 hval (by cases swapped <;> simp_all) (by cases swapped <;> simp_all) a b d e hw
  let fa : Obs S := fun ω => thresh 250 (ω idx)
  let fb : Obs S := fun ω => thresh 625 (ω idx)
  let fc : Obs S := fun ω => thresh 375 (ω idx)
  let fd : Obs S := fun ω => thresh 750 (ω idx)
  let wP1 : WireState n S := if swapped then .Pool fc else .Pool fb
  let wP2 : WireState n S := if swapped then .Pool fb else .Pool fc
  let bk : (Fin S → Fin 1000) → Rat := fun ω => indBool (fb ω) - indBool (fc ω) + 2 * (indBool (fd ω) - indBool (fa ω))
  have mkV : ∀ a : Nat, wireValidAt (idx.val + 1) (.Pool (fun ω => thresh a (ω idx)) : WireState n S) := fun a =>
    ⟨rfl, trivial, monoObs_thresh idx a, depsBelow_thresh (Nat.lt_succ_self _) a⟩
  refine mkStep4 h12 h13 h14 h23 h24 h34 hval hext hclosed (.Pool fa) (.Pool fd) wP1 wP2
    (mkV 250) (mkV 750) (by cases swapped with | false => exact mkV 625 | true => exact mkV 375) (by cases swapped with | false => exact mkV 375 | true => exact mkV 625)
    trivial trivial (by cases swapped <;> trivial) (by cases swapped <;> trivial) bk true none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, h12, h13, h14, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, h23, h24, ↓reduceIte] at hhi
    have hq1 := hadm p1; unfold WireAdmissible at hq1; simp only [upd, h34, ↓reduceIte] at hq1
    have hq2 := hadm p2; unfold WireAdmissible at hq2; simp only [upd, ↓reduceIte] at hq2
    have hab : fa ω = true → fb ω = true := thresh_le_mono (by decide) (ω idx)
    have hcd : fc ω = true → fd ω = true := thresh_le_mono (by decide) (ω idx)
    have had : fa ω = true → fd ω = true := thresh_le_mono (by decide) (ω idx)
    cases swapped <;> simp only [wP1, wP2, Bool.false_eq_true, ↓reduceIte] at h1 hp1 h2 hp2 hq1 hq2 ⊢
    · refine ⟨fa ω, fd ω, fb ω, fc ω, ?_, ?_, hq1.symm, hq2.symm, ?_, ?_, ?_, ?_, ?_⟩
      · cases ha : fa ω <;> cases hd : fd ω <;> simp_all
      · cases ha : fa ω <;> cases hd : fd ω <;> simp_all
      · unfold WireAdmissible; rw [h1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; exact hab
      · unfold WireAdmissible; rw [h2]; simp only [upd, h23, h24, ↓reduceIte]; exact hcd
      · unfold WireAdmissible; rw [hp1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; exact hab
      · unfold WireAdmissible; rw [hp2]; simp only [upd, h23, h24, ↓reduceIte]; exact hcd
      · simp only [h1, h2, hp1, hp2, wireUnbooked, bk]; cases ha : fa ω <;> cases hd : fd ω <;> cases hb : fb ω <;> cases hc : fc ω <;> simp_all [indBool] <;> grind
    · refine ⟨fd ω, fa ω, fc ω, fb ω, ?_, ?_, hq1.symm, hq2.symm, ?_, ?_, ?_, ?_, ?_⟩
      · cases ha : fa ω <;> cases hd : fd ω <;> simp_all
      · cases ha : fa ω <;> cases hd : fd ω <;> simp_all
      · unfold WireAdmissible; rw [h1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; exact hcd
      · unfold WireAdmissible; rw [h2]; simp only [upd, h23, h24, ↓reduceIte]; exact hab
      · unfold WireAdmissible; rw [hp1]; simp only [upd, h12, h13, h14, h34, ↓reduceIte]; exact hcd
      · unfold WireAdmissible; rw [hp2]; simp only [upd, h23, h24, ↓reduceIte]; exact hab
      · simp only [h1, h2, hp1, hp2, wireUnbooked, bk]; cases ha : fa ω <;> cases hd : fd ω <;> cases hb : fb ω <;> cases hc : fc ω <;> simp_all [indBool] <;> grind
  · cases swapped <;> simp [h1, h2, hp1, hp2, wP1, wP2, wireFuel]
  · intro s; cases swapped <;> simp [h1, h2, hp1, hp2, wP1, wP2, wireFgBudget]
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx none none [st c.lo, st c.hi, st p1, st p2] [.Pool fa, .Pool fd, wP1, wP2] (by simp) bk
      (fun ω => by
        have h01 : ∀ b, 0 ≤ indBool b ∧ indBool b ≤ 1 := fun b => by cases b <;> decide
        have := h01 (fa ω); have := h01 (fb ω); have := h01 (fc ω); have := h01 (fd ω); dsimp only [bk]; grind) (fun hpi _ _ => by
        let ts : List (Fin S × Nat) := [(idx, 250), (idx, 375), (idx, 625), (idx, 750)]
        let bkH : (Fin S → Fin 1999) → Rat := fun q => indBool (thresh 625 (projU q idx)) - indBool (thresh 375 (projU q idx)) +
          2 * (indBool (thresh 750 (projU q idx)) - indBool (thresh 250 (projU q idx)))
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨hpi, by omega⟩
        have hmarg : ∀ a, a ≤ 1000 → expProd (coupledLaw t pinned) (fun q => indBool (thresh a (projU q idx))) = (a : Rat) / 1000 := fun a ha => by
          have hp := coupledLaw_isProb ht0 ht1 pinned
          have h := coupled_unpinned_indep ht0 ht1 pinned hpi (fun u => indBool (thresh a u)) (fun _ => 1) (fun _ _ => rfl)
          simp only [Rat.mul_one, expProd_const _ hp 1] at h; rw [h, unifE_thresh ha]
        refine ⟨ts, bkH, 2 * h (1 / 4) + 2 * h (3 / 8), by simp [ts], hts_ok, ?_, ?_, ?_⟩
        · intro q
          by_cases hq : thresh 250 (projU q idx) = thresh 250 (projX q idx) ∧ thresh 375 (projU q idx) = thresh 375 (projX q idx) ∧
              thresh 625 (projU q idx) = thresh 625 (projX q idx) ∧ thresh 750 (projU q idx) = thresh 750 (projX q idx)
          · left; simp [bk, bkH, fa, fb, fc, fd, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
          · right; refine ⟨?_, ?_⟩
            · have h01 : ∀ b, 0 ≤ indBool b ∧ indBool b ≤ 1 := fun b => by cases b <;> decide
              have := h01 (fa (projX q)); have := h01 (fb (projX q)); have := h01 (fc (projX q)); have := h01 (fd (projX q))
              have := h01 (thresh 250 (projU q idx)); have := h01 (thresh 375 (projU q idx))
              have := h01 (thresh 625 (projU q idx)); have := h01 (thresh 750 (projU q idx))
              dsimp only [bk, bkH]; grind
            · by_cases e1 : thresh 250 (projU q idx) = thresh 250 (projX q idx)
              · by_cases e2 : thresh 375 (projU q idx) = thresh 375 (projX q idx)
                · by_cases e3 : thresh 625 (projU q idx) = thresh 625 (projX q idx)
                  · exact badOf_ge_one_of_mem (p := (idx, 750)) (by simp [ts]) (fun e4 => hq ⟨e1, e2, e3, e4⟩)
                  · exact badOf_ge_one_of_mem (p := (idx, 625)) (by simp [ts]) e3
                · exact badOf_ge_one_of_mem (p := (idx, 375)) (by simp [ts]) e2
              · exact badOf_ge_one_of_mem (p := (idx, 250)) (by simp [ts]) e1
        · have da := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fa (fun q => thresh 250 (projU q idx)) (fun q h => badOf_ge_one_of_mem (p := (idx, 250)) (by simp [ts]) (Ne.symm h))
          have dc := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fc (fun q => thresh 375 (projU q idx)) (fun q h => badOf_ge_one_of_mem (p := (idx, 375)) (by simp [ts]) (Ne.symm h))
          have db := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fb (fun q => thresh 625 (projU q idx)) (fun q h => badOf_ge_one_of_mem (p := (idx, 625)) (by simp [ts]) (Ne.symm h))
          have dd := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fd (fun q => thresh 750 (projU q idx)) (fun q h => badOf_ge_one_of_mem (p := (idx, 750)) (by simp [ts]) (Ne.symm h))
          rw [hmarg 250 (by decide), show ((250 : Nat) : Rat) / 1000 = 1 / 4 by grind] at da
          rw [hmarg 375 (by decide), show ((375 : Nat) : Rat) / 1000 = 3 / 8 by grind] at dc
          rw [hmarg 625 (by decide), show ((625 : Nat) : Rat) / 1000 = 1 - 3 / 8 by grind, h_symm (by grind) (by grind)] at db
          rw [hmarg 750 (by decide), show ((750 : Nat) : Rat) / 1000 = 1 - 1 / 4 by grind, h_symm (by grind) (by grind)] at dd
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases swapped <;> simp only [sumListRat, wP1, wP2, wireCredit, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have heb : expProd (coupledLaw t pinned) bkH = 5 / 4 := by
            simp only [bkH, expProd_add, expProd_sub, expProd_mul_left, hmarg 625 (by decide), hmarg 375 (by decide), hmarg 750 (by decide), hmarg 250 (by decide)]; grind
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p1, st p2] = 4 * V := by
            cases swapped <;> simp [sumListRat, h1, h2, hp1, hp2, wireCredit] <;> grind
          rw [heb, hold]
          have hc3 := const_rules_all.2.2.1
          generalize h (1 / 4) = x1 at hc3 ⊢; generalize h (3 / 8) = x2 at hc3 ⊢; generalize V = v0 at hc3 ⊢; grind)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear h1 hp1 h2 hp2 hclosed mkV; grind

end SplitPriceStepPair
