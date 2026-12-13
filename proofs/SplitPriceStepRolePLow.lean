module

public import SplitPriceStepRole1

/-! # `SplitPriceStepRoleP`: `Role + P.low` and `Role + P.high` (Reset) Rules -/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

theorem indBool_01 (b : Bool) : 0 ≤ indBool b ∧ indBool b ≤ 1 := by cases b <;> decide

theorem flip_exp_coupled {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (refl : Bool) (f : (Fin S → Fin 1999) → Bool) :
    expProd (coupledLaw t pinned) (fun q => indBool (flipBool refl (f q))) =
      if refl then 1 - expProd (coupledLaw t pinned) (fun q => indBool (f q))
      else expProd (coupledLaw t pinned) (fun q => indBool (f q)) := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  cases refl
  · rfl
  · simp only [flipBool, ↓reduceIte]
    rw [show (fun q => indBool (!(f q))) = (fun q => 1 - indBool (f q)) by funext q; cases f q <;> simp [indBool] <;> grind]
    rw [expProd_sub, expProd_const _ hp 1]

theorem unpinned_thresh_exp {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    {idx : Fin S} (hpi : pinned idx = false) {a : Nat} (ha : a ≤ 1000) :
    expProd (coupledLaw t pinned) (fun q => indBool (thresh a (projU q idx))) = (a : Rat) / 1000 := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have h := coupled_unpinned_indep ht0 ht1 pinned hpi (fun u => indBool (thresh a u)) (fun _ => 1) (fun _ _ => rfl)
  simp only [Rat.mul_one, expProd_const _ hp 1] at h; rw [h, unifE_thresh ha]

private theorem rolePLow_credit_ineq {S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (refl : Bool) (r : GuardRole S) :
    wireCredit law (roleWire (n := 1) refl r) + 2 * V ≤
      (roleDeg r + 1) * roleQ law refl r + 5 / 8 - 1 / 2 + (h (roleQ law refl r) + h (1 / 4) + h (3 / 8)) := by
  have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  cases r with
  | H1 _ | H1p _ =>
    have hc6 := const_rules_all.2.2.2.2.2.1
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] <;>
      (generalize h (3 / 4) = x1 at hc6 ⊢; generalize h (3 / 8) = x2 at hc6 ⊢; generalize h (1 / 4) = x3 at hc6 ⊢; grind)
  | H2 _ =>
    have hc7 := const_rules_all.2.2.2.2.2.2.1
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] <;>
      (generalize h (832 / 1000) = x1 at hc7 ⊢; generalize h (3 / 8) = x2 at hc7 ⊢; generalize h (1 / 4) = x3 at hc7 ⊢; grind)
  | A g =>
    have hb := expProd_indBool_bounds hprob g
    cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
    · have hi := ineq_AP_low hb.1 hb.2; grind
    · have hi := ineq_AP_low (show 0 ≤ 1 - expProd law (fun ω => indBool (g ω)) by grind)
        (show 1 - expProd law (fun ω => indBool (g ω)) ≤ 1 by grind); grind


/-! ### 1. `Role + P.low` (`Pl` when `refl = false`, `Pu` when `refl = true`) -/

def stepRolePLow {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r : GuardRole S)
    (hmatch : let Pst := if refl then WireState.Pu p else WireState.Pl p
      let Qst := if refl then WireState.Pl else WireState.Pu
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
  let y := roleY refl r idx
  let aa : Nat := if refl then 750 else 250
  let ab : Nat := if refl then 375 else 625
  let fa : Obs S := fun ω => thresh aa (ω idx)
  let fb : Obs S := fun ω => thresh ab (ω idx)
  let wLo : WireState n S := if refl then .Pool y else .Pool fa
  let wHi : WireState n S := if refl then .Pool fa else .Pool y
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    (roleDeg r + 1) * indBool (flipBool refl (y ω)) + indBool (flipBool refl (fb ω)) - 2 * indBool (flipBool refl (fa ω))
  have hyv := roleY_valid refl hr rfl
  have hav : MonoObs fa ∧ DepsBelow (idx.val + 1) fa := ⟨monoObs_thresh idx aa, depsBelow_thresh (Nat.lt_succ_self _) aa⟩
  have hbv : MonoObs fb ∧ DepsBelow (idx.val + 1) fb := ⟨monoObs_thresh idx ab, depsBelow_thresh (Nat.lt_succ_self _) ab⟩
  refine mkStep3 hne hp1 hp2 hval hext hclosed wLo wHi (.Pool fb)
    (by cases refl with | false => exact ⟨rfl, trivial, hav⟩ | true => exact ⟨rfl, trivial, hyv⟩)
    (by cases refl with | false => exact ⟨rfl, trivial, hyv⟩ | true => exact ⟨rfl, trivial, hav⟩)
    ⟨rfl, trivial, hbv⟩
    (by cases refl <;> trivial) (by cases refl <;> trivial) trivial bk true (roleFair r) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, hp1, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, hp2, ↓reduceIte] at hhi
    have hp' := hadm p; unfold WireAdmissible at hp'; simp only [upd, ↓reduceIte] at hp'
    have hord := roleY_vs_thresh refl r idx ω (a := 250) (by decide)
    have hrg := roleY_respects_guard refl r idx ω
    have ha_ord : (refl = false → fa ω = true → y ω = true) ∧ (refl = true → y ω = true → fa ω = true) :=
      ⟨fun hf h => hord.1 hf (by simpa [fa, aa, hf] using h), fun ht h => by simpa [fa, aa, ht] using hord.2 ht h⟩
    have hab_ord : (refl = false → fa ω = true → fb ω = true) ∧ (refl = true → fb ω = true → fa ω = true) :=
      ⟨fun hf h => by simp only [fa, fb, aa, ab, hf, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact thresh_le_mono (by decide) _ h,
       fun ht h => by simp only [fa, fb, aa, ab, ht, ↓reduceIte] at h ⊢; exact thresh_le_mono (by decide) _ h⟩
    have hpair : (y ω && fa ω) = y' c.lo ∧ (y ω || fa ω) = y' c.hi := by
      cases refl with
      | false =>
        simp only [wLo, wHi, Bool.false_eq_true, ↓reduceIte] at hlo hhi
        exact ⟨by cases ha' : fa ω <;> cases hy' : y ω <;> simp_all [ha_ord.1 rfl],
               by cases ha' : fa ω <;> cases hy' : y ω <;> simp_all [ha_ord.1 rfl]⟩
      | true =>
        simp only [wLo, wHi, ↓reduceIte] at hlo hhi
        exact ⟨by cases ha' : fa ω <;> cases hy' : y ω <;> simp_all [ha_ord.2 rfl],
               by cases ha' : fa ω <;> cases hy' : y ω <;> simp_all [ha_ord.2 rfl]⟩
    have hbk_eq : bk ω ≤ wireUnbooked (roleWire (n := n) refl r) (y ω) +
        wireUnbooked (if refl then .Pu p else .Pl p : WireState n S) (fa ω) +
        wireUnbooked (if refl then .Pl c.lo else .Pu c.lo : WireState n S) (fb ω) +
        (if y ω ≠ fa ω then 1 else 0) := by
      cases r <;> cases refl <;> simp only [bk, roleDeg, roleWire, wireUnbooked, flipBool, Bool.false_eq_true, ↓reduceIte] <;>
        (cases hy' : y ω <;> cases ha' : fa ω <;> simp_all [indBool] <;> grind)
    rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨y ω, fa ω, fb ω, hpair.1, hpair.2, hp'.symm, ?_, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, hp1, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h2]; cases refl <;> simp only [upd, hp2, Bool.false_eq_true, ↓reduceIte] <;> first | exact hab_ord.1 rfl | exact hab_ord.2 rfl
      · unfold WireAdmissible; rw [h3]; cases refl <;> simp only [upd, hp2, Bool.false_eq_true, ↓reduceIte] <;> first | exact hab_ord.1 rfl | exact hab_ord.2 rfl
      · rw [h1, h2, h3]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> grind
    · refine ⟨fa ω, y ω, fb ω, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, hp'.symm, ?_, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; cases refl <;> simp only [upd, hne, hp1, Bool.false_eq_true, ↓reduceIte] <;> first | exact hab_ord.1 rfl | exact hab_ord.2 rfl
      · unfold WireAdmissible; rw [h1]; simp only [upd, hp2, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h3]; cases refl <;> simp only [upd, hne, hp1, Bool.false_eq_true, ↓reduceIte] <;> first | exact hab_ord.1 rfl | exact hab_ord.2 rfl
      · rw [h1, h2, h3]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> (try rw [ne_comm]) <;> grind
  · rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases r <;> cases refl <;> simp [h1, h2, h3, roleWire, wLo, wHi, wireFuel]
  · intro s
    rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases r with
    | A _ => cases refl <;> simp [h1, h2, h3, roleWire, roleFair, wLo, wHi, wireFgBudget]
    | H1 s' | H1p s' | H2 s' =>
      cases refl <;> simp [h1, h2, h3, roleWire, roleFair, wLo, wHi, wireFgBudget] <;> (by_cases h : s' = s <;> simp [h] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r) none [st c.lo, st c.hi, st p] [wLo, wHi, .Pool fb] (by simp) bk
      (fun ω => by
        have := indBool_01 (flipBool refl (y ω)); have := indBool_01 (flipBool refl (fb ω)); have := indBool_01 (flipBool refl (fa ω))
        cases r <;> simp only [bk, roleDeg] <;> grind)
      (fun hpi hpf _ => by
        let rTh : Nat := if refl then 1000 - roleRate r else roleRate r
        let ts : List (Fin S × Nat) := match roleFair r with
          | none => [(idx, aa), (idx, ab), (idx, rTh)]
          | some s => [(idx, aa), (idx, ab), (idx, rTh), (s, 500)]
        let yH := roleYH refl r idx
        let faH : (Fin S → Fin 1999) → Bool := fun q => thresh aa (projU q idx)
        let fbH : (Fin S → Fin 1999) → Bool := fun q => thresh ab (projU q idx)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          (roleDeg r + 1) * indBool (flipBool refl (yH q)) + indBool (flipBool refl (fbH q)) - 2 * indBool (flipBool refl (faH q))
        have hts_len : ts.length ≤ 6 := by cases r <;> simp [ts, roleFair]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          cases r with
          | A g => simp [ts, roleFair] at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨hpi, by cases refl <;> simp [aa, ab, rTh, roleRate]⟩
          | H1 s | H1p s | H2 s =>
            simp [ts, roleFair] at hx; rcases hx with rfl | rfl | rfl | rfl
            · exact ⟨hpi, by cases refl <;> simp [aa]⟩
            · exact ⟨hpi, by cases refl <;> simp [ab]⟩
            · exact ⟨hpi, by cases refl <;> simp [rTh, roleRate]⟩
            · exact ⟨hpf s rfl, by omega⟩
        have hmem_a : (idx, aa) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_b : (idx, ab) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_r : (idx, rTh) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_f : ∀ s, roleFair r = some s → (s, 500) ∈ ts := fun s hs => by
          cases r <;> simp [roleFair] at hs <;> (subst hs; simp [ts, roleFair])
        have hfa_bad : ∀ q, fa (projX q) ≠ faH q → 1 ≤ badOf ts q := fun q h => badOf_ge_one_of_mem hmem_a (Ne.symm h)
        have hfb_bad : ∀ q, fb (projX q) ≠ fbH q → 1 ≤ badOf ts q := fun q h => badOf_ge_one_of_mem hmem_b (Ne.symm h)
        have hy_bad : ∀ q, y (projX q) ≠ yH q → 1 ≤ badOf ts q := fun q h => roleYH_diff_bad refl r idx ts hmem_r hmem_f q h
        have hfa_exp : expProd (coupledLaw t pinned) (fun q => indBool (faH q)) = if refl then 3 / 4 else 1 / 4 := by
          rw [unpinned_thresh_exp ht0 ht1 pinned hpi (by cases refl <;> decide)]; cases refl <;> simp [aa] <;> grind
        have hfb_exp : expProd (coupledLaw t pinned) (fun q => indBool (fbH q)) = if refl then 3 / 8 else 5 / 8 := by
          rw [unpinned_thresh_exp ht0 ht1 pinned hpi (by cases refl <;> decide)]; cases refl <;> simp [ab] <;> grind
        have hh_a : h (expProd (coupledLaw t pinned) (fun q => indBool (faH q))) = h (1 / 4) := by
          rw [hfa_exp]; cases refl with
          | false => rfl
          | true => rw [show (3 / 4 : Rat) = 1 - 1 / 4 by grind]; exact h_symm (by grind) (by grind)
        have hh_b : h (expProd (coupledLaw t pinned) (fun q => indBool (fbH q))) = h (3 / 8) := by
          rw [hfb_exp]; cases refl with
          | false => rw [show (5 / 8 : Rat) = 1 - 3 / 8 by grind]; exact h_symm (by grind) (by grind)
          | true => rfl
        refine ⟨ts, bkH, h (roleQ (seedLaw t pinned) refl r) + h (1 / 4) + h (3 / 8), hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : y (projX q) = yH q ∧ fa (projX q) = faH q ∧ fb (projX q) = fbH q
          · left; simp [bk, bkH, heq.1, heq.2.1, heq.2.2]
          · right; refine ⟨?_, ?_⟩
            · have := indBool_01 (flipBool refl (y (projX q))); have := indBool_01 (flipBool refl (yH q))
              have := indBool_01 (flipBool refl (fa (projX q))); have := indBool_01 (flipBool refl (faH q))
              have := indBool_01 (flipBool refl (fb (projX q))); have := indBool_01 (flipBool refl (fbH q))
              cases r <;> simp only [bk, bkH, roleDeg] <;> grind
            · by_cases e1 : y (projX q) = yH q
              · by_cases e2 : fa (projX q) = faH q
                · exact hfb_bad q (fun e3 => heq ⟨e1, e2, e3⟩)
                · exact hfa_bad q e2
              · exact hy_bad q e1
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) y yH hy_bad
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fa faH hfa_bad
          have d3 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) fb fbH hfb_bad
          rw [h_roleYH_eq ht0 ht1 pinned refl r idx hr hpi hpf] at d1; rw [hh_a] at d2; rw [hh_b] at d3
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp only [sumListRat, wLo, wHi, wireCredit, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have heb : expProd (coupledLaw t pinned) bkH = (roleDeg r + 1) * roleQ (seedLaw t pinned) refl r + 5 / 8 - 1 / 2 := by
            have hy_e := roleYH_exp ht0 ht1 pinned refl r idx hr hpi hpf
            simp only [bkH, expProd_add, expProd_sub, expProd_mul_left, flip_exp_coupled ht0 ht1 pinned, hfa_exp, hfb_exp]
            dsimp only [yH]; rw [hy_e]; cases refl <;> grind
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p] =
              wireCredit (seedLaw t pinned) (roleWire (n := 1) refl r) + 2 * V := by
            have hcw : wireCredit (seedLaw t pinned) (roleWire (n := n) refl r) = wireCredit (seedLaw t pinned) (roleWire (n := 1) refl r) := by
              cases refl <;> cases r <;> rfl
            have hPl : ∀ x, wireCredit (seedLaw t pinned) (.Pl x : WireState n S) = V := fun _ => rfl
            have hPu : ∀ x, wireCredit (seedLaw t pinned) (.Pu x : WireState n S) = V := fun _ => rfl
            rcases hmatch with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> cases refl <;>
              simp only [sumListRat, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hcw, hPl, hPu] <;> grind
          rw [heb, hold]; exact rolePLow_credit_ineq (seedLaw_isProb ht0 (by grind) pinned) refl r)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch hclosed; grind


end SplitPriceStepRole
