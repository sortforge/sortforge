module

public import SplitPriceStepPair

/-!
# `SplitPriceStepPPool`: `P + Pool` and `H1 + Pu` / `L1 + Pl` Rules

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements both canonical and reflected orientations of `stepPPool` (`Pl/Pu + Pool`)
and `stepH1Pu` (`H1 + Pu` / `L1 + Pl` discounted guard-retention rule).
-/

@[expose] public section

namespace SplitPriceStepPair

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### 1. `P + Pool` (`Pl + Pool` when `refl = false`, `Pu + Pool` when `refl = true`) -/

def stepPPool {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) {Y : Obs S}
    (hmatch : let Pst := if refl then WireState.Pu p else WireState.Pl p
      let Qst := if refl then WireState.Pl else WireState.Pu
      (st c.lo = Pst ∧ st p = Qst c.lo ∧ st c.hi = .Pool Y) ∨
      (st c.hi = Pst ∧ st p = Qst c.hi ∧ st c.lo = .Pool Y)) : StepOut net1 c idx st := by
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p := by
    intro w q h1 h2 h3 hw
    rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · refine pairClosed1 hval (u := c.lo) (v := c.hi) (p := p) (by cases refl <;> simp_all) (by rw [hc]; rfl) h1 h2 h3 hw
    · have := pairClosed1 hval (u := c.hi) (v := c.lo) (p := p) (by cases refl <;> simp_all) (by rw [hc]; rfl) h2 h1 h3 hw
      exact ⟨this.2.1, this.1, this.2.2⟩
  have hYo : MonoObs Y ∧ DepsBelow idx.val Y := by
    rcases hmatch with ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · have := hval.obs_ok c.hi; rwa [hc] at this
    · have := hval.obs_ok c.lo; rwa [hc] at this
  have hpext : if refl then CanCarryMin net1 p else CanCarryMax net1 p := by
    rcases hmatch with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> (have := hext p; cases refl <;> simp_all)
  let a0 : Nat := if refl then 419 else 265
  let a1 : Nat := if refl then 735 else 581
  let g : Obs S := fun ω => if Y ω then thresh a1 (ω idx) else thresh a0 (ω idx)
  have hg_mono : MonoObs g := by
    intro ω1 ω2 hle h1; dsimp only [g] at h1 ⊢
    cases hy1 : Y ω1 <;> rw [hy1] at h1
    · cases hy2 : Y ω2
      · exact monoObs_thresh idx a0 ω1 ω2 hle h1
      · exact thresh_le_mono (by cases refl <;> decide) (ω2 idx) (monoObs_thresh idx a0 ω1 ω2 hle h1)
    · rw [hYo.1 ω1 ω2 hle hy1]; exact monoObs_thresh idx a1 ω1 ω2 hle h1
  have hg_deps : DepsBelow (idx.val + 1) g := fun ω1 ω2 heq => by
    dsimp only [g]; rw [hYo.2 ω1 ω2 (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq idx (Nat.lt_succ_self _)]
  let bLo : Obs S := fun ω => g ω && Y ω
  let bHi : Obs S := fun ω => g ω || Y ω
  let wP : WireState n S := if refl then .Abar g else .A g
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    if refl then (1 - indBool (Y ω)) - 2 * indBool (!(g ω) && !(Y ω))
    else indBool (Y ω) - 2 * indBool (g ω && Y ω)
  refine mkStep3 hne hp1 hp2 hval hext hclosed (.Pool bLo) (.Pool bHi) wP
    ⟨rfl, trivial, monoObs_and hg_mono hYo.1, depsBelow_and hg_deps (depsBelow_mono (Nat.le_succ _) hYo.2)⟩
    ⟨rfl, trivial, monoObs_or hg_mono hYo.1, depsBelow_or hg_deps (depsBelow_mono (Nat.le_succ _) hYo.2)⟩
    (by cases refl <;> exact ⟨rfl, trivial, hg_mono, hg_deps⟩)
    trivial trivial
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm hp1) (Ne.symm hp2)
        cases refl with | false => exact hm hpext | true => exact hn hpext)
    bk true none none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, hp1, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, hp2, ↓reduceIte] at hhi
    have hp' := hadm p; unfold WireAdmissible at hp'; simp only [upd, ↓reduceIte] at hp'
    cases refl <;> simp only [wP, bk, Bool.false_eq_true, ↓reduceIte] at hmatch hp' ⊢
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨g ω, Y ω, y' p, hlo.symm, hhi.symm, rfl, ?_, ?_, ?_, ?_⟩
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hc]; simp [upd, hp2]
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases g ω <;> cases Y ω <;> simp [indBool] <;> grind
      · refine ⟨Y ω, g ω, y' p, by rw [Bool.and_comm]; exact hlo.symm, by rw [Bool.or_comm]; exact hhi.symm, rfl, ?_, ?_, ?_, ?_⟩
        · unfold WireAdmissible; rw [hc]; simp [upd, hne, hp1]
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases g ω <;> cases Y ω <;> simp [indBool] <;> grind
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨g ω, Y ω, y' p, hlo.symm, hhi.symm, rfl, ?_, ?_, ?_, ?_⟩
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hc]; simp [upd, hp2]
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases g ω <;> cases Y ω <;> simp [indBool] <;> grind
      · refine ⟨Y ω, g ω, y' p, by rw [Bool.and_comm]; exact hlo.symm, by rw [Bool.or_comm]; exact hhi.symm, rfl, ?_, ?_, ?_, ?_⟩
        · unfold WireAdmissible; rw [hc]; simp [upd, hne, hp1]
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases g ω <;> cases Y ω <;> simp [indBool] <;> grind
  · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wP, wireFuel]
  · intro s; rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wP, wireFgBudget]
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx none none [st c.lo, st c.hi, st p] [.Pool bLo, .Pool bHi, wP] (by simp) bk
      (fun ω => by cases refl <;> cases g ω <;> cases Y ω <;> simp [bk, indBool] <;> grind) (fun hpi _ _ => by
        let ts : List (Fin S × Nat) := [(idx, a0), (idx, a1)]
        let gH : (Fin S → Fin 1999) → Bool := fun q => if Y (projX q) then thresh a1 (projU q idx) else thresh a0 (projU q idx)
        let bLoH : (Fin S → Fin 1999) → Bool := fun q => gH q && Y (projX q)
        let bHiH : (Fin S → Fin 1999) → Bool := fun q => gH q || Y (projX q)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          if refl then (1 - indBool (Y (projX q))) - 2 * indBool (!(gH q) && !(Y (projX q)))
          else indBool (Y (projX q)) - 2 * indBool (gH q && Y (projX q))
        let pY := expProd (seedLaw t pinned) (fun ω => indBool (Y ω))
        have hYind : ∀ q v, Y (projX (setCoord q idx v)) = Y (projX q) := fun q v =>
          hYo.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
        have hYp : expProd (coupledLaw t pinned) (fun q => indBool (Y (projX q))) = pY := expProd_projX t pinned (fun ω => indBool (Y ω))
        have hpY01 := expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) Y
        have hg_eq : ∀ q, g (projX q) ≠ gH q → 1 ≤ badOf ts q := fun q hne => by
          dsimp only [g, gH] at hne
          cases hy : Y (projX q) <;> rw [hy] at hne
          · exact badOf_ge_one_of_mem (p := (idx, a0)) (by simp [ts]) (Ne.symm hne)
          · exact badOf_ge_one_of_mem (p := (idx, a1)) (by simp [ts]) (Ne.symm hne)
        have heLo : expProd (coupledLaw t pinned) (fun q => indBool (bLoH q)) = ((a1 : Rat) / 1000) * pY := by
          have h1 := coupled_split1 ht0 ht1 pinned hpi (fun q => Y (projX q)) hYind
            (fun y u => indBool ((if y then thresh a1 u else thresh a0 u) && y))
          simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hYp] at h1
          have hz : unifE (fun _ => indBool false) = 0 := by simp [indBool, unifE_const]
          rw [hz, unifE_thresh (by cases refl <;> decide)] at h1; dsimp only [bLoH, gH]; grind
        have heHi : expProd (coupledLaw t pinned) (fun q => indBool (bHiH q)) = pY + ((a0 : Rat) / 1000) * (1 - pY) := by
          have h1 := coupled_split1 ht0 ht1 pinned hpi (fun q => Y (projX q)) hYind
            (fun y u => indBool ((if y then thresh a1 u else thresh a0 u) || y))
          simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, hYp] at h1
          have ho : unifE (fun _ => indBool true) = 1 := by simp [indBool, unifE_const]
          rw [ho, unifE_thresh (by cases refl <;> decide)] at h1; dsimp only [bHiH, gH]; grind
        have heg : expProd (coupledLaw t pinned) (fun q => indBool (gH q)) = ((a0 : Rat) / 1000) * (1 - pY) + ((a1 : Rat) / 1000) * pY := by
          have h1 := coupled_split1 ht0 ht1 pinned hpi (fun q => Y (projX q)) hYind
            (fun y u => indBool (if y then thresh a1 u else thresh a0 u))
          simp only [Bool.false_eq_true, ↓reduceIte, hYp] at h1
          rw [unifE_thresh (by cases refl <;> decide), unifE_thresh (by cases refl <;> decide)] at h1; exact h1
        let newH : Rat := h (expProd (coupledLaw t pinned) (fun q => indBool (bLoH q))) +
          h (expProd (coupledLaw t pinned) (fun q => indBool (bHiH q))) +
          (if refl then G (1 - expProd (coupledLaw t pinned) (fun q => indBool (gH q)))
           else G (expProd (coupledLaw t pinned) (fun q => indBool (gH q))))
        refine ⟨ts, bkH, newH, by simp [ts], fun x hx => by
            simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨hpi, by cases refl <;> simp [a0, a1]⟩, ?_, ?_, ?_⟩
        · intro q; by_cases heq : g (projX q) = gH q
          · left; simp [bk, bkH, heq]
          · right; refine ⟨?_, hg_eq q heq⟩
            cases refl <;> cases g (projX q) <;> cases gH q <;> cases Y (projX q) <;> simp [bk, bkH, indBool] <;> grind
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bLo bLoH
            (fun q h => hg_eq q (fun he => h (by simp [bLo, bLoH, he])))
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bHi bHiH
            (fun q h => hg_eq q (fun he => h (by simp [bHi, bHiH, he])))
          have d3 := G_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) g gH hg_eq
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp only [sumListRat, wP, wireCredit, newH, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p] = 2 * V + h pY := by
            rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [sumListRat, ha, hb, hc, wireCredit, pY] <;> grind
          rw [hold]; dsimp only [newH]; rw [heLo, heHi, heg]
          cases refl <;> simp only [a0, a1, bkH, Bool.false_eq_true, ↓reduceIte]
          · have heb : expProd (coupledLaw t pinned) (fun q => indBool (Y (projX q)) - 2 * indBool (gH q && Y (projX q))) =
                pY - 2 * ((581 / 1000 : Rat) * pY) := by
              rw [expProd_sub, expProd_mul_left, hYp]; change pY - 2 * expProd _ (fun q => indBool (bLoH q)) = _; rw [heLo]; simp only [a1, Bool.false_eq_true, ↓reduceIte]; grind
            rw [heb]; have hineq := ineq_P_pool hpY01.1 hpY01.2
            have e3 : ((265 : Nat) : Rat) / 1000 * (1 - pY) + ((581 : Nat) : Rat) / 1000 * pY =
                (581 / 1000 : Rat) * pY + (735 / 1000 * pY + 265 / 1000) - pY := by grind
            have e1 : ((581 : Nat) : Rat) / 1000 * pY = (581 / 1000 : Rat) * pY := by grind
            have e2 : pY + ((265 : Nat) : Rat) / 1000 * (1 - pY) = (735 / 1000 : Rat) * pY + 265 / 1000 := by grind
            rw [e3, e1, e2]; grind
          · have hp := coupledLaw_isProb ht0 ht1 pinned
            have hnot : (fun q => indBool (!(gH q) && !(Y (projX q)))) = (fun q => 1 - indBool (bHiH q)) := by
              funext q; dsimp only [bHiH]; cases gH q <;> cases Y (projX q) <;> simp [indBool] <;> grind
            have heb : expProd (coupledLaw t pinned) (fun q => 1 - indBool (Y (projX q)) - 2 * indBool (!(gH q) && !(Y (projX q)))) =
                (1 - pY) - 2 * ((581 / 1000 : Rat) * (1 - pY)) := by
              rw [expProd_sub, expProd_sub, expProd_const _ hp 1, hYp, expProd_mul_left, hnot, expProd_sub, expProd_const _ hp 1, heHi]; simp only [a0, ↓reduceIte]; grind
            rw [heb]
            let q' := 1 - pY
            have hineq := ineq_P_pool (show 0 ≤ q' by grind) (show q' ≤ 1 by grind)
            have hsymY := h_symm hpY01.1 hpY01.2
            have e3 : 1 - (((419 : Nat) : Rat) / 1000 * (1 - pY) + ((735 : Nat) : Rat) / 1000 * pY) =
                (581 / 1000 : Rat) * q' + (735 / 1000 * q' + 265 / 1000) - q' := by grind
            have e1 : ((735 : Nat) : Rat) / 1000 * pY = 1 - ((735 / 1000 : Rat) * q' + 265 / 1000) := by grind
            have e2 : pY + ((419 : Nat) : Rat) / 1000 * (1 - pY) = 1 - (581 / 1000 : Rat) * q' := by grind
            rw [e3, e1, e2]
            rw [h_symm (show 0 ≤ (735 / 1000 : Rat) * q' + 265 / 1000 by grind) (show (735 / 1000 : Rat) * q' + 265 / 1000 ≤ 1 by grind)]
            rw [h_symm (show 0 ≤ (581 / 1000 : Rat) * q' by grind) (show (581 / 1000 : Rat) * q' ≤ 1 by grind)]
            rw [← hsymY]; grind)
    simp only [sumListRat] at hact; simp only [↓reduceIte]; grind

/-! ### 2. `H1 + Pu` / `L1 + Pl` Discounted Guard-Retention Rule -/

def stepH1Pu {n S : Nat} {net1 : Net n} {c : CE n} {p : Fin n}
    (hne : c.lo ≠ c.hi) (hp1 : c.lo ≠ p) (hp2 : c.hi ≠ p) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) {s : Fin S}
    (hmatch : let Hst := if refl then WireState.L1 s else WireState.H1 s
      let Pst := if refl then WireState.Pl p else WireState.Pu p
      let Qst := if refl then WireState.Pu else WireState.Pl
      (st c.lo = Hst ∧ st c.hi = Pst ∧ st p = Qst c.hi) ∨
      (st c.hi = Hst ∧ st c.lo = Pst ∧ st p = Qst c.lo)) : StepOut net1 c idx st := by
  have hclosed : ∀ w q, w ≠ c.lo → w ≠ c.hi → w ≠ p → (st w = .Pl q ∨ st w = .Pu q) → q ≠ c.lo ∧ q ≠ c.hi ∧ q ≠ p := by
    intro w q h1 h2 h3 hw
    rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · have := pairClosed1 hval (u := c.hi) (v := c.lo) (p := p) (by cases refl <;> simp_all) (by rw [ha]; cases refl <;> rfl) h2 h1 h3 hw
      exact ⟨this.2.1, this.1, this.2.2⟩
    · exact pairClosed1 hval (u := c.lo) (v := c.hi) (p := p) (by cases refl <;> simp_all) (by rw [ha]; cases refl <;> rfl) h1 h2 h3 hw
  have hs_lt : s.val < idx.val := by
    rcases hmatch with ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have := hval.fg_lt c.lo; rw [ha] at this; cases refl <;> exact this
    · have := hval.fg_lt c.hi; rw [ha] at this; cases refl <;> exact this
  have hHext : if refl then CanCarryMin net1 c.lo ∨ CanCarryMin net1 c.hi else CanCarryMax net1 c.lo ∨ CanCarryMax net1 c.hi := by
    rcases hmatch with ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    · have := hext c.lo; rw [ha] at this; cases refl <;> exact Or.inl this
    · have := hext c.hi; rw [ha] at this; cases refl <;> exact Or.inr this
  have hpext : if refl then CanCarryMax net1 p else CanCarryMin net1 p := by
    rcases hmatch with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> (have := hext p; rw [hc] at this; cases refl <;> exact this)
  let wLo : WireState n S := if refl then .L2 s else .Pool (fairBit s)
  let wHi : WireState n S := if refl then .Pool (fairBit s) else .H2 s
  let wP : WireState n S := if refl then .H1p s else .L1p s
  have hvP : wireValidAt (idx.val + 1) (.Pool (fairBit s) : WireState n S) :=
    ⟨rfl, trivial, monoObs_fairBit s, depsBelow_fairBit (Nat.lt_succ_of_lt hs_lt)⟩
  refine mkStep3 hne hp1 hp2 hval hext hclosed wLo wHi wP
    (by cases refl with | false => exact hvP | true => exact ⟨rfl, Nat.lt_succ_of_lt hs_lt, trivial⟩)
    (by cases refl with | false => exact ⟨rfl, Nat.lt_succ_of_lt hs_lt, trivial⟩ | true => exact hvP)
    (by cases refl <;> exact ⟨rfl, Nat.lt_succ_of_lt hs_lt, trivial⟩)
    (by cases refl with | false => trivial | true => exact canCarryMin_step_lo hHext)
    (by cases refl with | false => exact canCarryMax_step_hi hHext | true => trivial)
    (by have ⟨hm, hn⟩ := canCarry_step_other (net := net1) (c := c) (Ne.symm hp1) (Ne.symm hp2)
        cases refl with | false => exact hn hpext | true => exact hm hpext)
    (fun _ => -1) true (some s) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, hp1, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, hp2, ↓reduceIte] at hhi
    have hp' := hadm p; unfold WireAdmissible at hp'; simp only [upd, ↓reduceIte] at hp'
    cases refl <;> simp only [wLo, wHi, wP, Bool.false_eq_true, ↓reduceIte] at hmatch hlo hhi hp' ⊢
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨y' c.hi, fairBit s ω, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all
        · cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; exact hhi
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hc]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all [indBool] <;> grind
      · refine ⟨fairBit s ω, y' c.hi, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all
        · cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; exact hhi
        · unfold WireAdmissible; rw [hc]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases hh : y' c.hi <;> cases hf : fairBit s ω <;> simp_all [indBool] <;> grind
    · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · refine ⟨y' c.lo, fairBit s ω, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all
        · cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all
        · unfold WireAdmissible; rw [ha]; simp only [upd, hne, hp1, ↓reduceIte]; exact hlo
        · unfold WireAdmissible; rw [hb]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [hc]; simp only [upd, hp2, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all [indBool] <;> grind
      · refine ⟨fairBit s ω, y' c.lo, y' p, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all
        · cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all
        · unfold WireAdmissible; rw [hb]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · unfold WireAdmissible; rw [ha]; simp only [upd, hp2, ↓reduceIte]; exact hlo
        · unfold WireAdmissible; rw [hc]; simp only [upd, hne, hp1, ↓reduceIte]; exact hp'
        · simp only [ha, hb, hc, wireUnbooked]; cases hl : y' c.lo <;> cases hf : fairBit s ω <;> simp_all [indBool] <;> grind
  · rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wLo, wHi, wP, wireFuel]
  · intro s'; rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [ha, hb, hc, wLo, wHi, wP, wireFgBudget] <;> (by_cases h : s = s' <;> simp [h] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (some s) none [st c.lo, st c.hi, st p] [wLo, wHi, wP] (by simp) (fun _ => -1)
      (fun _ => by grind) (fun _ hps _ => by
        have hps' := hps s rfl
        let ts : List (Fin S × Nat) := [(s, 500)]
        refine ⟨ts, fun _ => -1, C + (B - Ddisc) + h (1 / 2), by simp [ts], fun x hx => by simp [ts] at hx; subst hx; exact ⟨hps', by omega⟩,
          fun _ => Or.inl rfl, ?_, ?_⟩
        · have hd := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) (fairBit s) (fun q => thresh 500 (projU q s))
            (fun q hne => badOf_ge_one_of_mem (p := (s, 500)) (by simp [ts]) (Ne.symm hne))
          rw [coupled_fair_marginal ht0 ht1 pinned hps'] at hd
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp [sumListRat, wLo, wHi, wP, wireCredit] <;> grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          rw [expProd_const _ hp (-1)]
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi, st p] = B + 2 * V := by
            rcases hmatch with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> cases refl <;> simp [sumListRat, ha, hb, hc, wireCredit] <;> grind
          rw [hold]; have hc8 := const_rules_all.2.2.2.2.2.2.2.1; grind)
    simp only [sumListRat] at hact; simp only [↓reduceIte]; grind

end SplitPriceStepPair
