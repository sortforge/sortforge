module

public import SplitPriceStepRolePLow

/-! # `SplitPriceStepRoleP`: `Role + P.high` (Reset) Rules -/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private theorem rolePHigh_credit_ineq {S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (refl : Bool) (r : GuardRole S) (hnotH1 : ∀ s, r ≠ .H1 s) :
    wireCredit law (roleWire (n := 1) refl r) + 2 * V ≤
      (roleDeg r + 1) * roleQ law refl r - 1 + (h (roleQ law refl r) + h (1 / 2) + B) := by
  cases r with
  | H1 s => exact absurd rfl (hnotH1 s)
  | H1p _ =>
    have hc9 := const_rules_all.2.2.2.2.2.2.2.2.1
    have hsym := h_symm (show (0 : Rat) ≤ 1 / 4 by grind) (show (1 / 4 : Rat) ≤ 1 by grind)
    rw [show (1 : Rat) - 1 / 4 = 3 / 4 by grind] at hsym
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] <;>
      (rw [hsym]; generalize h (1 / 4) = x1 at hc9 ⊢; generalize h (1 / 2) = x2 at hc9 ⊢; grind)
  | H2 _ =>
    have hc10 := const_rules_all.2.2.2.2.2.2.2.2.2.1
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] <;>
      (generalize h (832 / 1000) = x1 at hc10 ⊢; generalize h (1 / 2) = x2 at hc10 ⊢; grind)
  | A g =>
    have hb := expProd_indBool_bounds hprob g
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
    · have hi := ineq_AP_high hb.1 hb.2; grind
    · have hi := ineq_AP_high (show 0 ≤ 1 - expProd law (fun ω => indBool (g ω)) by grind)
        (show 1 - expProd law (fun ω => indBool (g ω)) ≤ 1 by grind); grind


/-! ### 2. `Role + P.high` Reset (`H1p, H2, A` with `Pu`, or `L1p, L2, Abar` with `Pl`) -/

def stepRolePHigh {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r : GuardRole S) (hnotH1 : ∀ s, r ≠ .H1 s)
    (hmatch : let Pst := if refl then WireState.Pl p else WireState.Pu p
      let Qst := if refl then WireState.Pu else WireState.Pl
      (st c.lo = roleWire refl r ∧ st c.hi = Pst ∧ st p = Qst c.hi) ∨
      (st c.hi = roleWire refl r ∧ st c.lo = Pst ∧ st p = Qst c.lo)) : StepOut net1 c idx st := by
  have hnpR : isPair (roleWire (n := n) refl r) = false := by cases r <;> cases refl <;> rfl
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p := by
    intro w q h1 h2 h3 hw
    rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have := pairClosed1 hval (u := c.hi) (v := c.lo) (p := p) (by cases refl <;> simp_all) (by rw [ha]; exact hnpR) h2 h1 h3 hw
      exact ⟨this.2.1, this.1, this.2.2⟩
    · exact pairClosed1 hval (u := c.lo) (v := c.hi) (p := p) (by cases refl <;> simp_all) (by rw [ha]; exact hnpR) h1 h2 h3 hw
  have hr : roleValid idx.val r := by
    rcases hmatch with ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · exact roleValid_of_state hval ha
    · exact roleValid_of_state hval ha
  have hpext : if refl then CanCarryMax net1 p else CanCarryMin net1 p := by
    rcases hmatch with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> (have := hext p; rw [hc] at this; cases refl <;> exact this)
  let y := roleY refl r idx
  let fb : Obs S := fairBit idx
  let wLo : WireState n S := if refl then .Pool y else .Pool fb
  let wHi : WireState n S := if refl then .Pool fb else .Pool y
  let wP : WireState n S := if refl then .H1 idx else .L1 idx
  let bk : (Fin S → Fin 1000) → Rat := fun ω => (roleDeg r + 1) * indBool (flipBool refl (y ω)) - 1
  have hyv := roleY_valid refl hr rfl
  have hfv : MonoObs fb ∧ DepsBelow (idx.val + 1) fb := ⟨monoObs_fairBit idx, depsBelow_fairBit (Nat.lt_succ_self _)⟩
  refine mkStep3 hne hp1 hp2 hval hext hclosed wLo wHi wP
    (by cases refl with | false => exact ⟨rfl, trivial, hfv⟩ | true => exact ⟨rfl, trivial, hyv⟩)
    (by cases refl with | false => exact ⟨rfl, trivial, hyv⟩ | true => exact ⟨rfl, trivial, hfv⟩)
    (by cases refl <;> exact ⟨rfl, Nat.lt_succ_self _, trivial⟩)
    (by cases refl <;> trivial) (by cases refl <;> trivial)
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm hp1) (Ne.symm hp2)
        cases refl with | false => exact hn hpext | true => exact hm hpext)
    bk true (roleFair r) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, hp1, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, hp2, ↓reduceIte] at hhi
    have hp' := hadm p; unfold WireAdmissible at hp'; simp only [upd, ↓reduceIte] at hp'
    have hord := roleY_vs_thresh refl r idx ω (a := 500) (by decide)
    have hrg := roleY_respects_guard refl r idx ω
    have hpair : (y ω && fb ω) = y' c.lo ∧ (y ω || fb ω) = y' c.hi := by
      cases refl with
      | false =>
        simp only [wLo, wHi, Bool.false_eq_true, ↓reduceIte] at hlo hhi
        have ho := hord.1 rfl
        exact ⟨by dsimp only [y, fb, fairBit] at hlo hhi ⊢; cases hf' : thresh 500 (ω idx) <;> cases hy' : roleY false r idx ω <;> simp_all,
               by dsimp only [y, fb, fairBit] at hlo hhi ⊢; cases hf' : thresh 500 (ω idx) <;> cases hy' : roleY false r idx ω <;> simp_all⟩
      | true =>
        simp only [wLo, wHi, ↓reduceIte] at hlo hhi
        have ho := hord.2 rfl
        exact ⟨by dsimp only [y, fb, fairBit] at hlo hhi ⊢; cases hf' : thresh 500 (ω idx) <;> cases hy' : roleY true r idx ω <;> simp_all,
               by dsimp only [y, fb, fairBit] at hlo hhi ⊢; cases hf' : thresh 500 (ω idx) <;> cases hy' : roleY true r idx ω <;> simp_all⟩
    have hbk_eq : bk ω ≤ wireUnbooked (roleWire (n := n) refl r) (y ω) +
        wireUnbooked (if refl then .Pl p else .Pu p : WireState n S) (fb ω) +
        wireUnbooked (if refl then .Pu c.lo else .Pl c.lo : WireState n S) (y' p) +
        (if y ω ≠ fb ω then 1 else 0) - wireUnbooked wP (y' p) := by
      cases r <;> cases refl <;> simp only [bk, roleDeg, roleWire, wP, wireUnbooked, flipBool, Bool.false_eq_true, ↓reduceIte] <;>
        (cases hy' : y ω <;> cases hf' : fb ω <;> simp_all [indBool] <;> grind)
    rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨y ω, fb ω, y' p, hpair.1, hpair.2, rfl, ?_, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, hp1, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h2]; cases refl <;> simp only [upd, hp2, wP, Bool.false_eq_true, ↓reduceIte] at hp' ⊢ <;> exact hp'
      · unfold WireAdmissible; rw [h3]; cases refl <;> simp only [upd, hp2, wP, Bool.false_eq_true, ↓reduceIte] at hp' ⊢ <;> exact hp'
      · rw [h1, h2, h3]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> grind
    · refine ⟨fb ω, y ω, y' p, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, rfl, ?_, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; cases refl <;> simp only [upd, hne, hp1, wP, Bool.false_eq_true, ↓reduceIte] at hp' ⊢ <;> exact hp'
      · unfold WireAdmissible; rw [h1]; simp only [upd, hp2, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h3]; cases refl <;> simp only [upd, hne, hp1, wP, Bool.false_eq_true, ↓reduceIte] at hp' ⊢ <;> exact hp'
      · rw [h1, h2, h3]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> (try rw [ne_comm]) <;> grind
  · rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases r <;> cases refl <;> simp [h1, h2, h3, roleWire, wLo, wHi, wP, wireFuel]
  · intro s
    rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases r with
    | A _ => cases refl <;> simp [h1, h2, h3, roleWire, roleFair, wLo, wHi, wP, wireFgBudget] <;> (by_cases h : idx = s <;> simp [h, Ne.symm] <;> omega)
    | H1 s' | H1p s' | H2 s' =>
      cases refl <;> simp [h1, h2, h3, roleWire, roleFair, wLo, wHi, wP, wireFgBudget] <;>
        (by_cases h1' : idx = s <;> by_cases h2' : s' = s <;> simp [h1', h2', Ne.symm] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r) none [st c.lo, st c.hi, st p] [wLo, wHi, wP] (by simp) bk
      (fun ω => by have := indBool_01 (flipBool refl (y ω)); cases r <;> simp only [bk, roleDeg] <;> grind)
      (fun hpi hpf _ => by
        let rTh : Nat := if refl then 1000 - roleRate r else roleRate r
        let ts : List (Fin S × Nat) := match roleFair r with
          | none => [(idx, 500), (idx, rTh)]
          | some s => [(idx, 500), (idx, rTh), (s, 500)]
        let yH := roleYH refl r idx
        let fbH : (Fin S → Fin 1999) → Bool := fun q => thresh 500 (projU q idx)
        let bkH : (Fin S → Fin 1999) → Rat := fun q => (roleDeg r + 1) * indBool (flipBool refl (yH q)) - 1
        have hts_len : ts.length ≤ 6 := by cases r <;> simp [ts, roleFair]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          cases r with
          | A g => simp [ts, roleFair] at hx; rcases hx with rfl | rfl <;> exact ⟨hpi, by cases refl <;> simp [rTh, roleRate]⟩
          | H1 s | H1p s | H2 s =>
            simp [ts, roleFair] at hx; rcases hx with rfl | rfl | rfl
            · exact ⟨hpi, by omega⟩
            · exact ⟨hpi, by cases refl <;> simp [rTh, roleRate]⟩
            · exact ⟨hpf s rfl, by omega⟩
        have hmem_5 : (idx, 500) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_r : (idx, rTh) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_f : ∀ s, roleFair r = some s → (s, 500) ∈ ts := fun s hs => by
          cases r <;> simp [roleFair] at hs <;> (subst hs; simp [ts, roleFair])
        have hy_bad : ∀ q, y (projX q) ≠ yH q → 1 ≤ badOf ts q := fun q h => roleYH_diff_bad refl r idx ts hmem_r hmem_f q h
        refine ⟨ts, bkH, h (roleQ (seedLaw t pinned) refl r) + h (1 / 2) + B, hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : y (projX q) = yH q
          · left; simp [bk, bkH, heq]
          · right; refine ⟨?_, hy_bad q heq⟩
            have := indBool_01 (flipBool refl (y (projX q))); have := indBool_01 (flipBool refl (yH q))
            cases r <;> simp only [bk, bkH, roleDeg] <;> grind
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) y yH hy_bad
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fb fbH (fun q h => badOf_ge_one_of_mem hmem_5 (Ne.symm h))
          rw [h_roleYH_eq ht0 ht1 pinned refl r idx hr hpi hpf] at d1; rw [coupled_fair_marginal ht0 ht1 pinned hpi] at d2
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp only [sumListRat, wLo, wHi, wP, wireCredit, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have heb : expProd (coupledLaw t pinned) bkH = (roleDeg r + 1) * roleQ (seedLaw t pinned) refl r - 1 := by
            have hy_e := roleYH_exp ht0 ht1 pinned refl r idx hr hpi hpf
            simp only [bkH, expProd_sub, expProd_mul_left, expProd_const _ hp 1, flip_exp_coupled ht0 ht1 pinned]; dsimp only [yH]; rw [hy_e]
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p] =
              wireCredit (seedLaw t pinned) (roleWire (n := 1) refl r) + 2 * V := by
            have hcw : wireCredit (seedLaw t pinned) (roleWire (n := n) refl r) = wireCredit (seedLaw t pinned) (roleWire (n := 1) refl r) := by
              cases refl <;> cases r <;> rfl
            have hPl : ∀ x, wireCredit (seedLaw t pinned) (.Pl x : WireState n S) = V := fun _ => rfl
            have hPu : ∀ x, wireCredit (seedLaw t pinned) (.Pu x : WireState n S) = V := fun _ => rfl
            rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases refl <;>
              simp only [sumListRat, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hcw, hPl, hPu] <;> grind
          rw [heb, hold]; exact rolePHigh_credit_ineq (seedLaw_isProb ht0 (by grind) pinned) refl r hnotH1)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch hclosed; grind

end SplitPriceStepRole
