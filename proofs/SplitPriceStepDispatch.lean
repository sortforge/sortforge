module

public import SplitPriceStepAAH

/-!
# `SplitPriceStepDispatch`: Complete `12 × 12 = 144` Gate Step Dispatcher

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Classifies every wire state into `{F, Pool, Pair, Guard(refl, r)}` and dispatches
every comparator `c : CE n` (including degenerate `c.lo = c.hi` and all 144 ordered
state pairs) to its verified `StepOut` rule.
-/

@[expose] public section

namespace SplitPriceStepDispatch

open ButterflyBarrierLB SplitPriceRules SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair SplitPriceStepRole

inductive WireClass (n S : Nat) where
  | F
  | Pool (b : Obs S)
  | Pair (isU : Bool) (p : Fin n)
  | Guard (refl : Bool) (r : GuardRole S)

def wireOfClass {n S : Nat} : WireClass n S → WireState n S
  | .F => .F
  | .Pool b => .Pool b
  | .Pair false p => .Pl p
  | .Pair true p => .Pu p
  | .Guard refl r => roleWire refl r

def classifyWire {n S : Nat} : WireState n S → WireClass n S
  | .F => .F
  | .Pool b => .Pool b
  | .Pl p => .Pair false p
  | .Pu p => .Pair true p
  | .H1 s => .Guard false (.H1 s)
  | .H1p s => .Guard false (.H1p s)
  | .H2 s => .Guard false (.H2 s)
  | .A g => .Guard false (.A g)
  | .L1 s => .Guard true (.H1 s)
  | .L1p s => .Guard true (.H1p s)
  | .L2 s => .Guard true (.H2 s)
  | .Abar g => .Guard true (.A g)

theorem wireOfClass_classify {n S : Nat} (w : WireState n S) :
    wireOfClass (classifyWire w) = w := by
  cases w <;> rfl

theorem pair_partner_distinct {n S : Nat} {k : Nat} {st : Fin n → WireState n S}
    (hval : StateValid k st) {u v p : Fin n} (isU : Bool)
    (hu : st u = if isU then .Pu p else .Pl p) (hv : isPair (st v) = false) :
    u ≠ p ∧ v ≠ p ∧ st p = (if isU then WireState.Pl else WireState.Pu) u := by
  cases isU with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
    have hpu := hval.pair_l u p hu
    refine ⟨hpu.1.symm, ?_, hpu.2⟩
    intro h; subst h; rw [hpu.2] at hv; cases hv
  | true =>
    simp only [↓reduceIte] at hu ⊢
    have hpu := hval.pair_u u p hu
    refine ⟨hpu.1.symm, ?_, hpu.2⟩
    intro h; subst h; rw [hpu.2] at hv; cases hv

def dispatchRoleP {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r : GuardRole S) (isU : Bool) (p : Fin n)
    (hmatch : (st c.lo = roleWire refl r ∧ st c.hi = (if isU then .Pu p else .Pl p)) ∨
              (st c.hi = roleWire refl r ∧ st c.lo = (if isU then .Pu p else .Pl p))) :
    StepOut net1 c idx st := by
  have hnp : isPair (roleWire (n := n) refl r) = false := by cases r <;> cases refl <;> rfl
  have hp : c.lo ≠ p ∧ c.hi ≠ p ∧
      ((st c.lo = roleWire refl r ∧ st c.hi = (if isU then .Pu p else .Pl p) ∧ st p = (if isU then WireState.Pl else WireState.Pu) c.hi) ∨
       (st c.hi = roleWire refl r ∧ st c.lo = (if isU then .Pu p else .Pl p) ∧ st p = (if isU then WireState.Pl else WireState.Pu) c.lo)) := by
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd := pair_partner_distinct hval (v := c.lo) isU h2 (by rw [h1]; exact hnp)
      exact ⟨hd.2.1, hd.1, Or.inl ⟨h1, h2, hd.2.2⟩⟩
    · have hd := pair_partner_distinct hval (v := c.hi) isU h2 (by rw [h1]; exact hnp)
      exact ⟨hd.1, hd.2.1, Or.inr ⟨h1, h2, hd.2.2⟩⟩
  cases hpol : (isU == refl) with
  | true =>
    have heq : isU = refl := beq_iff_eq.mp hpol; subst heq
    exact stepRolePLow hne hp.1 hp.2.1 hval hext isU r hp.2.2
  | false =>
    have hne' : isU = !refl := by cases isU <;> cases refl <;> simp_all
    subst hne'
    have hm' : let Pst := if refl then WireState.Pl p else WireState.Pu p
        let Qst := if refl then WireState.Pu else WireState.Pl
        (st c.lo = roleWire refl r ∧ st c.hi = Pst ∧ st p = Qst c.hi) ∨
        (st c.hi = roleWire refl r ∧ st c.lo = Pst ∧ st p = Qst c.lo) := by
      cases refl <;> simpa using hp.2.2
    cases r with
    | H1 s =>
      have hmH1 : let Hst := if refl then WireState.L1 s else WireState.H1 s
          let Pst := if refl then WireState.Pl p else WireState.Pu p
          let Qst := if refl then WireState.Pu else WireState.Pl
          (st c.lo = Hst ∧ st c.hi = Pst ∧ st p = Qst c.hi) ∨
          (st c.hi = Hst ∧ st c.lo = Pst ∧ st p = Qst c.lo) := by
        cases refl <;> simpa [roleWire] using hm'
      exact stepH1Pu hne hp.1 hp.2.1 hval hext refl hmH1
    | H1p s => exact stepRolePHigh hne hp.1 hp.2.1 hval hext refl (.H1p s) (fun _ h => by cases h) hm'
    | H2 s => exact stepRolePHigh hne hp.1 hp.2.1 hval hext refl (.H2 s) (fun _ h => by cases h) hm'
    | A g => exact stepRolePHigh hne hp.1 hp.2.1 hval hext refl (.A g) (fun _ h => by cases h) hm'

def dispatchPairPair {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (u1 u2 : Bool) (p1 p2 : Fin n)
    (h1 : st c.lo = if u1 then .Pu p1 else .Pl p1) (h2 : st c.hi = if u2 then .Pu p2 else .Pl p2) :
    StepOut net1 c idx st := by
  cases u1 <;> cases u2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have d1 := hval.pair_l c.lo p1 h1; have d2 := hval.pair_l c.hi p2 h2
    have h23 : c.hi ≠ p1 := fun e => by subst e; rw [h2] at d1; cases d1.2
    have h14 : c.lo ≠ p2 := fun e => by subst e; rw [h1] at d2; cases d2.2
    have h34 : p1 ≠ p2 := fun e => by subst e; rw [d1.2] at d2; exact hne (WireState.Pu.inj d2.2)
    exact stepPPSame hne d1.1.symm h14 h23 d2.1.symm h34 hval hext false h1 d1.2 h2 d2.2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have d1 := hval.pair_l c.lo p1 h1; have d2 := hval.pair_u c.hi p2 h2
    by_cases hsame : p1 = c.hi
    · subst hsame; exact stepSamePairFwd hval hext h1 d1.2
    · have h23 : c.hi ≠ p1 := Ne.symm hsame
      have h14 : c.lo ≠ p2 := fun e => by subst e; rw [d2.2] at h1; exact hsame (WireState.Pl.inj h1).symm
      have h34 : p1 ≠ p2 := fun e => by subst e; rw [d1.2] at d2; cases d2.2
      exact stepPPOpp hne d1.1.symm h14 h23 d2.1.symm h34 hval hext false h1 d1.2 h2 d2.2
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have d1 := hval.pair_u c.lo p1 h1; have d2 := hval.pair_l c.hi p2 h2
    by_cases hsame : p1 = c.hi
    · subst hsame; exact stepSamePairRev hne hval hext h1 d1.2
    · have h23 : c.hi ≠ p1 := Ne.symm hsame
      have h14 : c.lo ≠ p2 := fun e => by subst e; rw [d2.2] at h1; exact hsame (WireState.Pu.inj h1).symm
      have h34 : p1 ≠ p2 := fun e => by subst e; rw [d1.2] at d2; cases d2.2
      exact stepPPOpp hne d1.1.symm h14 h23 d2.1.symm h34 hval hext true h1 d1.2 h2 d2.2
  · simp only [↓reduceIte] at h1 h2
    have d1 := hval.pair_u c.lo p1 h1; have d2 := hval.pair_u c.hi p2 h2
    have h23 : c.hi ≠ p1 := fun e => by subst e; rw [h2] at d1; cases d1.2
    have h14 : c.lo ≠ p2 := fun e => by subst e; rw [h1] at d2; cases d2.2
    have h34 : p1 ≠ p2 := fun e => by subst e; rw [d1.2] at d2; exact hne (WireState.Pl.inj d2.2)
    exact stepPPSame hne d1.1.symm h14 h23 d2.1.symm h34 hval hext true h1 d1.2 h2 d2.2

def dispatchSameGuards {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r1 r2 : GuardRole S)
    (h1 : st c.lo = roleWire refl r1) (h2 : st c.hi = roleWire refl r2) :
    StepOut net1 c idx st := by
  cases r1 with
  | A g => exact stepAAH hne hval hext refl g r2 (Or.inl ⟨by cases refl <;> exact h1, h2⟩)
  | H1 s1 =>
    cases r2 with
    | A g => exact stepAAH hne hval hext refl g (.H1 s1) (Or.inr ⟨by cases refl <;> exact h2, h1⟩)
    | H1 s2 => exact stepHH hne hval hext refl (.D1 s1) (.D1 s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
    | H1p s2 => exact stepHH hne hval hext refl (.D1 s1) (.D1p s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
    | H2 s2 => exact stepHH hne hval hext refl (.D1 s1) (.D2 s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
  | H1p s1 =>
    cases r2 with
    | A g => exact stepAAH hne hval hext refl g (.H1p s1) (Or.inr ⟨by cases refl <;> exact h2, h1⟩)
    | H1 s2 => exact stepHH hne hval hext refl (.D1p s1) (.D1 s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
    | H1p s2 => exact stepHH hne hval hext refl (.D1p s1) (.D1p s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
    | H2 s2 => exact stepHH hne hval hext refl (.D1p s1) (.D2 s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)
  | H2 s1 =>
    cases r2 with
    | A g => exact stepAAH hne hval hext refl g (.H2 s1) (Or.inr ⟨by cases refl <;> exact h2, h1⟩)
    | H1 s2 => exact stepHH hne hval hext refl (.D1 s2) (.D2 s1) (by simp [fairIsD2]) (Or.inr ⟨by cases refl <;> exact h2, by cases refl <;> exact h1⟩)
    | H1p s2 => exact stepHH hne hval hext refl (.D1p s2) (.D2 s1) (by simp [fairIsD2]) (Or.inr ⟨by cases refl <;> exact h2, by cases refl <;> exact h1⟩)
    | H2 s2 => exact stepHH hne hval hext refl (.D2 s1) (.D2 s2) (by simp [fairIsD2]) (Or.inl ⟨by cases refl <;> exact h1, by cases refl <;> exact h2⟩)

/-- Master comparator step dispatcher covering every possible wire-state pair. -/
def stepGate {n S : Nat} (net1 : Net n) (c : CE n) (idx : Fin S)
    (st : Fin n → WireState n S) (hval : StateValid idx.val st) (hext : ExtremeInv net1 st) :
    StepOut net1 c idx st :=
  if heq : c.lo = c.hi then
    stepSelf heq hval hext
  else
    let c1 := classifyWire (st c.lo)
    let c2 := classifyWire (st c.hi)
    have h1 : st c.lo = wireOfClass c1 := (wireOfClass_classify _).symm
    have h2 : st c.hi = wireOfClass c2 := (wireOfClass_classify _).symm
    match c1, c2, h1, h2 with
    | .F, .F, h1, h2 => stepFF heq hval hext h1 h2
    | .F, .Pool _, h1, h2 => stepFPool heq hval hext (Or.inl ⟨h1, h2⟩)
    | .Pool _, .F, h1, h2 => stepFPool heq hval hext (Or.inr ⟨h1, h2⟩)
    | .F, .Pair u p, h1, h2 =>
      have hd := pair_partner_distinct hval (v := c.lo) u (by cases u <;> exact h2) (by rw [h1]; rfl)
      stepPF (p := p) heq hd.2.1 hd.1 hval hext u (Or.inr ⟨by cases u <;> exact h2, hd.2.2, h1⟩)
    | .Pair u p, .F, h1, h2 =>
      have hd := pair_partner_distinct hval (v := c.hi) u (by cases u <;> exact h1) (by rw [h2]; rfl)
      stepPF (p := p) heq hd.1 hd.2.1 hval hext u (Or.inl ⟨by cases u <;> exact h1, hd.2.2, h2⟩)
    | .F, .Guard refl r, h1, h2 => stepRoleF heq hval hext refl r (Or.inr ⟨h2, h1⟩)
    | .Guard refl r, .F, h1, h2 => stepRoleF heq hval hext refl r (Or.inl ⟨h1, h2⟩)
    | .Pool _, .Pool _, h1, h2 => stepPoolPool heq hval hext h1 h2
    | .Pool _, .Pair u p, h1, h2 =>
      have hd := pair_partner_distinct hval (v := c.lo) u (by cases u <;> exact h2) (by rw [h1]; rfl)
      stepPPool (p := p) heq hd.2.1 hd.1 hval hext u (Or.inr ⟨by cases u <;> exact h2, hd.2.2, h1⟩)
    | .Pair u p, .Pool _, h1, h2 =>
      have hd := pair_partner_distinct hval (v := c.hi) u (by cases u <;> exact h1) (by rw [h2]; rfl)
      stepPPool (p := p) heq hd.1 hd.2.1 hval hext u (Or.inl ⟨by cases u <;> exact h1, hd.2.2, h2⟩)
    | .Pool _, .Guard refl r, h1, h2 => stepRolePool heq hval hext refl r (Or.inr ⟨h2, h1⟩)
    | .Guard refl r, .Pool _, h1, h2 => stepRolePool heq hval hext refl r (Or.inl ⟨h1, h2⟩)
    | .Pair u1 p1, .Pair u2 p2, h1, h2 =>
      dispatchPairPair heq hval hext u1 u2 p1 p2 (by cases u1 <;> exact h1) (by cases u2 <;> exact h2)
    | .Pair u p, .Guard refl r, h1, h2 =>
      dispatchRoleP heq hval hext refl r u p (Or.inr ⟨h2, by cases u <;> exact h1⟩)
    | .Guard refl r, .Pair u p, h1, h2 =>
      dispatchRoleP heq hval hext refl r u p (Or.inl ⟨h1, by cases u <;> exact h2⟩)
    | .Guard false r1, .Guard true r2, h1, h2 => stepRoleL heq hval hext r1 r2 (Or.inl ⟨h1, h2⟩)
    | .Guard true r2, .Guard false r1, h1, h2 => stepRoleL heq hval hext r1 r2 (Or.inr ⟨h2, h1⟩)
    | .Guard false r1, .Guard false r2, h1, h2 => dispatchSameGuards heq hval hext false r1 r2 h1 h2
    | .Guard true r1, .Guard true r2, h1, h2 => dispatchSameGuards heq hval hext true r1 r2 h1 h2

end SplitPriceStepDispatch
