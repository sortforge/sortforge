module

public import SplitPriceStepRolePool

/-!
# `SplitPriceStepRoleL`: All 16 High-vs-Low Guard Rules (`H1/H1p/H2/A` vs `L1/L1p/L2/Abar`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements all 16 opposite-polarity guard pairs in one single `stepRoleL` function
using `roleY`, `roleYH_exp`, `h_roleYH_eq`, `const_rules_all` (#11–14), `ineq_AL1`,
`ineq_AL2`, and `ineq_A_opp`.
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private theorem roleL_credit_ineq {S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (r1 r2 : GuardRole S) :
    wireCredit law (roleWire (n := 1) false r1) + wireCredit law (roleWire (n := 1) true r2) ≤
      (roleDeg r1 + 1) * roleQ law false r1 + (roleDeg r2 + 1) * roleQ law true r2 - 1 +
      h (roleQ law false r1) + h (roleQ law true r2) := by
  have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  have hsym14 : h (3 / 4) = h (1 / 4) := by
    have := h_symm (show (0 : Rat) ≤ 1 / 4 by grind) (show (1 / 4 : Rat) ≤ 1 by grind)
    rwa [show (1 : Rat) - 1 / 4 = 3 / 4 by grind] at this
  have hA1 : ∀ g : Obs S,
      G (expProd law (fun ω => indBool (g ω))) + B ≤
        2 * roleQ law false (.A g) + 3 / 2 - 1 + h (roleQ law false (.A g)) + h (3 / 4) := fun g => by
    have hb := expProd_indBool_bounds hprob g
    have hi := ineq_AL1 hb.1 hb.2; simp only [roleQ, Bool.false_eq_true, ↓reduceIte] at *; rw [hsym14]; grind
  have hA1' : ∀ g : Obs S,
      G (1 - expProd law (fun ω => indBool (g ω))) + B ≤
        2 * roleQ law true (.A g) + 3 / 2 - 1 + h (roleQ law true (.A g)) + h (3 / 4) := fun g => by
    have hb := expProd_indBool_bounds hprob g
    have hi := ineq_AL1 (show 0 ≤ 1 - expProd law (fun ω => indBool (g ω)) by grind)
      (show 1 - expProd law (fun ω => indBool (g ω)) ≤ 1 by grind)
    simp only [roleQ, ↓reduceIte] at *; rw [hsym14]; grind
  have hA2 : ∀ g : Obs S,
      G (expProd law (fun ω => indBool (g ω))) + C ≤
        2 * roleQ law false (.A g) + 3 * (832 / 1000) - 1 + h (roleQ law false (.A g)) + h (832 / 1000) := fun g => by
    have hb := expProd_indBool_bounds hprob g
    have hi := ineq_AL2 hb.1 hb.2; simp only [roleQ, Bool.false_eq_true, ↓reduceIte] at *; grind
  have hA2' : ∀ g : Obs S,
      G (1 - expProd law (fun ω => indBool (g ω))) + C ≤
        2 * roleQ law true (.A g) + 3 * (832 / 1000) - 1 + h (roleQ law true (.A g)) + h (832 / 1000) := fun g => by
    have hb := expProd_indBool_bounds hprob g
    have hi := ineq_AL2 (show 0 ≤ 1 - expProd law (fun ω => indBool (g ω)) by grind)
      (show 1 - expProd law (fun ω => indBool (g ω)) ≤ 1 by grind)
    simp only [roleQ, ↓reduceIte] at *; grind
  cases r1 with
  | H1 _ | H1p _ =>
    cases r2 with
    | H1 _ | H1p _ =>
      have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.1
      simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
      generalize h (3 / 4) = x1 at hc ⊢; grind
    | H2 _ =>
      have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
      generalize h (3 / 4) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
    | A g2 =>
      have h' := hA1' g2; simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] at h' ⊢; grind
  | H2 _ =>
    cases r2 with
    | H1 _ | H1p _ =>
      have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
      generalize h (3 / 4) = x1 at hc ⊢; generalize h (832 / 1000) = x2 at hc ⊢; grind
    | H2 _ =>
      have hc := const_rules_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
      generalize h (832 / 1000) = x2 at hc ⊢; grind
    | A g2 =>
      have h' := hA2' g2; simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] at h' ⊢; grind
  | A g1 =>
    cases r2 with
    | H1 _ | H1p _ =>
      have h' := hA1 g1; simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] at h' ⊢; grind
    | H2 _ =>
      have h' := hA2 g1; simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte] at h' ⊢; grind
    | A g2 =>
      have hb1 := expProd_indBool_bounds hprob g1; have hb2 := expProd_indBool_bounds hprob g2
      have hi := ineq_A_opp hb1.1 hb1.2 hb2.1 hb2.2
      simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
      have hsym := h_symm (show 0 ≤ (405 / 1000 : Rat) * expProd law (fun ω => indBool (g2 ω)) by grind)
        (show (405 / 1000 : Rat) * expProd law (fun ω => indBool (g2 ω)) ≤ 1 by grind)
      have e2 : 1 - expProd law (fun ω => indBool (g2 ω)) + (595 / 1000 : Rat) * (1 - (1 - expProd law (fun ω => indBool (g2 ω)))) =
          1 - (405 / 1000 : Rat) * expProd law (fun ω => indBool (g2 ω)) := by grind
      rw [e2, hsym]; grind

def stepRoleL {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (r1 r2 : GuardRole S)
    (hmatch : (st c.lo = roleWire false r1 ∧ st c.hi = roleWire true r2) ∨
              (st c.hi = roleWire false r1 ∧ st c.lo = roleWire true r2)) :
    StepOut net1 c idx st := by
  have hr1 : roleValid idx.val r1 := by
    rcases hmatch with ⟨h, _⟩ | ⟨h, _⟩
    · exact roleValid_of_state hval h
    · exact roleValid_of_state hval h
  have hr2 : roleValid idx.val r2 := by
    rcases hmatch with ⟨_, h⟩ | ⟨_, h⟩
    · exact roleValid_of_state hval h
    · exact roleValid_of_state hval h
  let y1 := roleY false r1 idx
  let y2 := roleY true r2 idx
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    (roleDeg r1 + 1) * indBool (y1 ω) + roleDeg r2 - (roleDeg r2 + 1) * indBool (y2 ω)
  refine mkStep2 hne hval hext
    (by rcases hmatch with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [h] <;> (try cases r1) <;> (try cases r2) <;> rfl)
    (by rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [h] <;> (try cases r1) <;> (try cases r2) <;> rfl)
    (.Pool y2) (.Pool y1)
    ⟨rfl, trivial, roleY_valid true hr2 rfl⟩ ⟨rfl, trivial, roleY_valid false hr1 rfl⟩
    trivial trivial bk true (roleFair r1) (roleFair r2) ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    have hord : y2 ω = true → y1 ω = true := fun h =>
      (roleY_vs_thresh false r1 idx ω (a := 500) (by decide)).1 rfl
        ((roleY_vs_thresh true r2 idx ω (a := 500) (by decide)).2 rfl h)
    have hrg1 := (roleY_respects_guard false r1 idx ω).1 rfl
    have hrg2 := (roleY_respects_guard true r2 idx ω).2 rfl
    have hpair : (y1 ω && y2 ω) = y' c.lo ∧ (y1 ω || y2 ω) = y' c.hi :=
      ⟨by cases h2' : y2 ω <;> cases h1' : y1 ω <;> simp_all,
       by cases h2' : y2 ω <;> cases h1' : y1 ω <;> simp_all⟩
    have hbk_eq : bk ω ≤ wireUnbooked (roleWire (n := n) false r1) (y1 ω) +
        wireUnbooked (roleWire (n := n) true r2) (y2 ω) + (if y1 ω ≠ y2 ω then 1 else 0) := by
      cases r1 <;> cases r2 <;> simp only [bk, roleDeg, roleWire, wireUnbooked, Bool.false_eq_true, ↓reduceIte] <;>
        (cases h2' : y2 ω <;> cases h1' : y1 ω <;> simp_all [indBool] <;> grind)
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨y1 ω, y2 ω, hpair.1, hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, ↓reduceIte]; cases r1 <;> exact hrg1
      · unfold WireAdmissible; rw [h2]; simp only [upd, ↓reduceIte]; cases r2 <;> exact hrg2
      · rw [h1, h2]; simp only [wireUnbooked] at hbk_eq ⊢; grind
    · refine ⟨y2 ω, y1 ω, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; simp only [upd, hne, ↓reduceIte]; cases r2 <;> exact hrg2
      · unfold WireAdmissible; rw [h1]; simp only [upd, ↓reduceIte]; cases r1 <;> exact hrg1
      · rw [h1, h2]; simp only [wireUnbooked] at hbk_eq ⊢; (try rw [ne_comm]); grind
  · rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r1 <;> cases r2 <;> simp [h1, h2, roleWire, wireFuel]
  · intro s
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r1 <;> cases r2 <;>
      (simp only [h1, h2, roleWire, roleFair, wireFgBudget, Bool.false_eq_true, ↓reduceIte]; grind)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r1) (roleFair r2) [st c.lo, st c.hi] [.Pool y2, .Pool y1] (by simp) bk
      (fun ω => by have := indBool_01 (y1 ω); have := indBool_01 (y2 ω); cases r1 <;> cases r2 <;> simp only [bk, roleDeg] <;> grind)
      (fun hpi hpf1 hpf2 => by
        let ts0 : List (Fin S × Nat) := [(idx, roleRate r1), (idx, 1000 - roleRate r2)]
        let ts1 : List (Fin S × Nat) := match roleFair r1 with | none => ts0 | some s => (s, 500) :: ts0
        let ts : List (Fin S × Nat) := match roleFair r2 with | none => ts1 | some s => (s, 500) :: ts1
        let y1H := roleYH false r1 idx; let y2H := roleYH true r2 idx
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          (roleDeg r1 + 1) * indBool (y1H q) + roleDeg r2 - (roleDeg r2 + 1) * indBool (y2H q)
        have hts_len : ts.length ≤ 6 := by cases r1 <;> cases r2 <;> simp [ts, ts1, ts0, roleFair]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          have hr1_le : roleRate r1 ≤ 1000 := by cases r1 <;> simp [roleRate]
          have hr2_le : 1000 - roleRate r2 ≤ 1000 := by omega
          cases r2 with
          | A _ =>
            cases r1 with
            | A _ => simp [ts, ts1, ts0, roleFair] at hx; rcases hx with rfl | rfl <;> exact ⟨hpi, by omega⟩
            | H1 s1 | H1p s1 | H2 s1 =>
              simp [ts, ts1, ts0, roleFair] at hx; rcases hx with rfl | rfl | rfl
              · exact ⟨hpf1 s1 rfl, by omega⟩
              · exact ⟨hpi, hr1_le⟩
              · exact ⟨hpi, hr2_le⟩
          | H1 s2 | H1p s2 | H2 s2 =>
            cases r1 with
            | A _ =>
              simp [ts, ts1, ts0, roleFair] at hx; rcases hx with rfl | rfl | rfl
              · exact ⟨hpf2 s2 rfl, by omega⟩
              · exact ⟨hpi, hr1_le⟩
              · exact ⟨hpi, hr2_le⟩
            | H1 s1 | H1p s1 | H2 s1 =>
              simp [ts, ts1, ts0, roleFair] at hx; rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨hpf2 s2 rfl, by omega⟩
              · exact ⟨hpf1 s1 rfl, by omega⟩
              · exact ⟨hpi, hr1_le⟩
              · exact ⟨hpi, hr2_le⟩
        have hmem_r1 : (idx, roleRate r1) ∈ ts := by cases r1 <;> cases r2 <;> simp [ts, ts1, ts0, roleFair]
        have hmem_r2 : (idx, 1000 - roleRate r2) ∈ ts := by cases r1 <;> cases r2 <;> simp [ts, ts1, ts0, roleFair]
        have hmem_f1 : ∀ s, roleFair r1 = some s → (s, 500) ∈ ts := fun s hs => by
          cases r1 <;> simp [roleFair] at hs <;> (subst hs; cases r2 <;> simp [ts, ts1, ts0, roleFair])
        have hmem_f2 : ∀ s, roleFair r2 = some s → (s, 500) ∈ ts := fun s hs => by
          cases r2 <;> simp [roleFair] at hs <;> (subst hs; cases r1 <;> simp [ts, ts1, ts0, roleFair])
        have hy1_bad : ∀ q, y1 (projX q) ≠ y1H q → 1 ≤ badOf ts q := fun q h => roleYH_diff_bad false r1 idx ts hmem_r1 hmem_f1 q h
        have hy2_bad : ∀ q, y2 (projX q) ≠ y2H q → 1 ≤ badOf ts q := fun q h => roleYH_diff_bad true r2 idx ts hmem_r2 hmem_f2 q h
        refine ⟨ts, bkH, h (roleQ (seedLaw t pinned) true r2) + h (roleQ (seedLaw t pinned) false r1), hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : y1 (projX q) = y1H q ∧ y2 (projX q) = y2H q
          · left; simp [bk, bkH, heq.1, heq.2]
          · right; refine ⟨?_, ?_⟩
            · have := indBool_01 (y1 (projX q)); have := indBool_01 (y1H q)
              have := indBool_01 (y2 (projX q)); have := indBool_01 (y2H q)
              cases r1 <;> cases r2 <;> simp only [bk, bkH, roleDeg] <;> grind
            · by_cases e1 : y1 (projX q) = y1H q
              · exact hy2_bad q (fun e2 => heq ⟨e1, e2⟩)
              · exact hy1_bad q e1
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) y1 y1H hy1_bad
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) y2 y2H hy2_bad
          rw [h_roleYH_eq ht0 ht1 pinned false r1 idx hr1 hpi hpf1] at d1
          rw [h_roleYH_eq ht0 ht1 pinned true r2 idx hr2 hpi hpf2] at d2
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          simp only [sumListRat, wireCredit]; grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have e1 := roleYH_exp ht0 ht1 pinned false r1 idx hr1 hpi hpf1
          have e2 := roleYH_exp ht0 ht1 pinned true r2 idx hr2 hpi hpf2
          simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
          have heb : expProd (coupledLaw t pinned) bkH =
              (roleDeg r1 + 1) * roleQ (seedLaw t pinned) false r1 + (roleDeg r2 + 1) * roleQ (seedLaw t pinned) true r2 - 1 := by
            simp only [bkH, expProd_add, expProd_sub, expProd_mul_left, expProd_const _ hp]; dsimp only [y1H, y2H]; grind
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi] =
              wireCredit (seedLaw t pinned) (roleWire (n := 1) false r1) + wireCredit (seedLaw t pinned) (roleWire (n := 1) true r2) := by
            have hcw : ∀ b r, wireCredit (seedLaw t pinned) (roleWire (n := n) b r) = wireCredit (seedLaw t pinned) (roleWire (n := 1) b r) := fun b r => by
              cases b <;> cases r <;> rfl
            rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [sumListRat, h1, h2, hcw] <;> grind
          rw [heb, hold]
          have hineq := roleL_credit_ineq (seedLaw_isProb ht0 (by grind) pinned) r1 r2
          grind)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch; grind

end SplitPriceStepRole
