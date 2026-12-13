module

public import SplitPriceStepPPool

/-!
# `SplitPriceStepRole1`: Parametrized `GuardRole` Infrastructure + `Role+F`, `Role+Pl`, `Role+Pu`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines `GuardRole S` (`H1`, `H1p`, `H2`, `A`), proves the shared `roleY`
monotone/hybrid/expectation lemmas, and implements `stepRoleF`, `stepRolePLow`,
and `stepRolePHigh` for all 4 roles and both reflected orientations (22 wire-state pairs).
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

inductive GuardRole (S : Nat) where
  | H1 (s : Fin S)
  | H1p (s : Fin S)
  | H2 (s : Fin S)
  | A (g : Obs S)

def roleWire {n S : Nat} (refl : Bool) : GuardRole S → WireState n S
  | .H1 s => if refl then .L1 s else .H1 s
  | .H1p s => if refl then .L1p s else .H1p s
  | .H2 s => if refl then .L2 s else .H2 s
  | .A g => if refl then .Abar g else .A g

def roleGuard {S : Nat} : GuardRole S → Obs S
  | .H1 s | .H1p s | .H2 s => fairBit s
  | .A g => g

def roleRate {S : Nat} : GuardRole S → Nat
  | .H1 _ | .H1p _ => 500
  | .H2 _ => 664
  | .A _ => 595

def roleDeg {S : Nat} : GuardRole S → Rat
  | .H2 _ => 2
  | _ => 1

def roleFair {S : Nat} : GuardRole S → Option (Fin S)
  | .H1 s | .H1p s | .H2 s => some s
  | .A _ => none

def roleValid {S : Nat} (k : Nat) : GuardRole S → Prop
  | .H1 s | .H1p s | .H2 s => s.val < k
  | .A g => MonoObs g ∧ DepsBelow k g

theorem roleValid_of_state {n S : Nat} {k : Nat} {st : Fin n → WireState n S} (hval : StateValid k st)
    {w : Fin n} {refl : Bool} {r : GuardRole S} (hw : st w = roleWire refl r) : roleValid k r := by
  have hf := hval.fg_lt w; have ho := hval.obs_ok w
  cases r <;> cases refl <;> simp [roleWire] at hw <;> rw [hw] at hf ho <;> exact (by first | exact hf | exact ho)

def roleY {S : Nat} (refl : Bool) (r : GuardRole S) (idx : Fin S) : Obs S :=
  fun ω => if refl then roleGuard r ω && thresh (1000 - roleRate r) (ω idx)
           else roleGuard r ω || thresh (roleRate r) (ω idx)

def roleGuardH {S : Nat} (r : GuardRole S) (q : Fin S → Fin 1999) : Bool :=
  match r with
  | .H1 s | .H1p s | .H2 s => thresh 500 (projU q s)
  | .A g => g (projX q)

def roleYH {S : Nat} (refl : Bool) (r : GuardRole S) (idx : Fin S) (q : Fin S → Fin 1999) : Bool :=
  if refl then roleGuardH r q && thresh (1000 - roleRate r) (projU q idx)
  else roleGuardH r q || thresh (roleRate r) (projU q idx)

theorem roleY_valid {S : Nat} (refl : Bool) {k : Nat} {r : GuardRole S} {idx : Fin S}
    (hr : roleValid idx.val r) (hk : idx.val + 1 = k) :
    MonoObs (roleY refl r idx) ∧ DepsBelow k (roleY refl r idx) := by
  subst hk
  have hg : MonoObs (roleGuard r) ∧ DepsBelow (idx.val + 1) (roleGuard r) := by
    cases r with
    | H1 s | H1p s | H2 s => exact ⟨monoObs_fairBit s, depsBelow_fairBit (Nat.lt_succ_of_lt hr)⟩
    | A g => exact ⟨hr.1, depsBelow_mono (Nat.le_succ _) hr.2⟩
  cases refl
  · exact ⟨monoObs_or hg.1 (monoObs_thresh idx _), depsBelow_or hg.2 (depsBelow_thresh (Nat.lt_succ_self _) _)⟩
  · exact ⟨monoObs_and hg.1 (monoObs_thresh idx _), depsBelow_and hg.2 (depsBelow_thresh (Nat.lt_succ_self _) _)⟩

theorem roleY_respects_guard {S : Nat} (refl : Bool) (r : GuardRole S) (idx : Fin S) (ω : Fin S → Fin 1000) :
    (refl = false → roleGuard r ω = true → roleY refl r idx ω = true) ∧
    (refl = true → roleY refl r idx ω = true → roleGuard r ω = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h; simp [roleY]; intro hg; simp [hg]
  · subst h; intro hy; simp only [roleY, ↓reduceIte, Bool.and_eq_true] at hy; exact hy.1

theorem roleY_vs_thresh {S : Nat} (refl : Bool) (r : GuardRole S) (idx : Fin S) (ω : Fin S → Fin 1000)
    {a : Nat} (ha : a ≤ 500) :
    (refl = false → thresh a (ω idx) = true → roleY refl r idx ω = true) ∧
    (refl = true → roleY refl r idx ω = true → thresh (1000 - a) (ω idx) = true) := by
  have hr : 500 ≤ roleRate r := by cases r <;> simp [roleRate]
  refine ⟨fun h ht => ?_, fun h hy => ?_⟩
  · subst h; simp only [roleY, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    exact Or.inr (thresh_le_mono (by omega) _ ht)
  · subst h; simp only [roleY, ↓reduceIte, Bool.and_eq_true] at hy
    exact thresh_le_mono (by omega) _ hy.2

def roleQ {S : Nat} (law : Fin S → Fin 1000 → Rat) (refl : Bool) : GuardRole S → Rat
  | .H1 _ | .H1p _ => 3 / 4
  | .H2 _ => 832 / 1000
  | .A g =>
    let p := expProd law (fun ω => indBool (g ω))
    let p' := if refl then 1 - p else p
    p' + (595 / 1000 : Rat) * (1 - p')

theorem roleQ_bounds {S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (refl : Bool) (r : GuardRole S) : 0 ≤ roleQ law refl r ∧ roleQ law refl r ≤ 1 := by
  cases r with
  | H1 _ | H1p _ | H2 _ => simp [roleQ]; grind
  | A g => have hb := expProd_indBool_bounds hprob g; cases refl <;> simp [roleQ] <;> grind

theorem roleYH_exp {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (refl : Bool) (r : GuardRole S) (idx : Fin S) (hr : roleValid idx.val r)
    (hpi : pinned idx = false) (hpf : ∀ s, roleFair r = some s → pinned s = false) :
    let e := expProd (coupledLaw t pinned) (fun q => indBool (roleYH refl r idx q))
    (if refl then 1 - e else e) = roleQ (seedLaw t pinned) refl r := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have hgInd : ∀ q v, roleGuardH r (setCoord q idx v) = roleGuardH r q := fun q v => by
    cases r with
    | H1 s | H1p s | H2 s =>
      have hne : s ≠ idx := fun h => by subst h; exact Nat.lt_irrefl _ hr
      simp [roleGuardH, projU, setCoord, hne]
    | A g =>
      exact hr.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
  have hgExp : expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r q)) =
      match r with
      | .H1 _ | .H1p _ | .H2 _ => 1 / 2
      | .A g => expProd (seedLaw t pinned) (fun ω => indBool (g ω)) := by
    cases r with
    | H1 s | H1p s | H2 s => exact coupled_fair_marginal ht0 ht1 pinned (hpf s rfl)
    | A g => exact expProd_projX t pinned (fun ω => indBool (g ω))
  have h1 := coupled_split1 ht0 ht1 pinned hpi (roleGuardH r) hgInd
    (fun g u => indBool (if refl then g && thresh (1000 - roleRate r) u else g || thresh (roleRate r) u))
  have hrate : roleRate r ≤ 1000 := by cases r <;> simp [roleRate]
  have hrate' : 1000 - roleRate r ≤ 1000 := by omega
  cases refl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.true_or] at h1 ⊢
    rw [unifE_thresh hrate, show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const]] at h1
    change expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r q || thresh (roleRate r) (projU q idx))) = _
    rw [h1, hgExp]; cases r <;> simp [roleRate, roleQ] <;> grind
  · simp only [↓reduceIte, Bool.false_and, Bool.true_and] at h1 ⊢
    rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const], unifE_thresh hrate'] at h1
    change 1 - expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r q && thresh (1000 - roleRate r) (projU q idx))) = _
    rw [h1, hgExp]; cases r <;> simp [roleRate, roleQ] <;> grind

theorem roleYH_diff_bad {S : Nat} (refl : Bool) (r : GuardRole S) (idx : Fin S)
    (ts : List (Fin S × Nat))
    (h1 : (idx, if refl then 1000 - roleRate r else roleRate r) ∈ ts)
    (h2 : ∀ s, roleFair r = some s → (s, 500) ∈ ts)
    (q : Fin S → Fin 1999) (hne : roleY refl r idx (projX q) ≠ roleYH refl r idx q) :
    1 ≤ badOf ts q := by
  by_cases ht : thresh (if refl then 1000 - roleRate r else roleRate r) (projU q idx) =
      thresh (if refl then 1000 - roleRate r else roleRate r) (projX q idx)
  · cases r with
    | A g => exfalso; apply hne; cases refl <;> simp_all [roleY, roleYH, roleGuard, roleGuardH]
    | H1 s | H1p s | H2 s =>
      have hne_s : thresh 500 (projU q s) ≠ thresh 500 (projX q s) := fun hs =>
        hne (by cases refl <;> simp_all [roleY, roleYH, roleGuard, roleGuardH, fairBit])
      exact badOf_ge_one_of_mem (h2 s rfl) hne_s
  · exact badOf_ge_one_of_mem h1 ht

theorem h_roleYH_eq {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (refl : Bool) (r : GuardRole S) (idx : Fin S) (hr : roleValid idx.val r)
    (hpi : pinned idx = false) (hpf : ∀ s, roleFair r = some s → pinned s = false) :
    h (expProd (coupledLaw t pinned) (fun q => indBool (roleYH refl r idx q))) =
      h (roleQ (seedLaw t pinned) refl r) := by
  have he := roleYH_exp ht0 ht1 pinned refl r idx hr hpi hpf
  have hq := roleQ_bounds (seedLaw_isProb ht0 (by grind) pinned) refl r
  cases refl
  · simp only [Bool.false_eq_true, ↓reduceIte] at he; rw [he]
  · simp only [↓reduceIte] at he
    rw [show expProd (coupledLaw t pinned) (fun q => indBool (roleYH true r idx q)) = 1 - roleQ (seedLaw t pinned) true r by grind]
    exact h_symm hq.1 hq.2

/-! ### 1. `Role + F` (All 4 Roles × Both Orientations = 8 Pairs) -/

def stepRoleF {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r : GuardRole S)
    (hmatch : (st c.lo = roleWire refl r ∧ st c.hi = .F) ∨ (st c.hi = roleWire refl r ∧ st c.lo = .F)) :
    StepOut net1 c idx st := by
  have hr : roleValid idx.val r := by
    rcases hmatch with ⟨h, _⟩ | ⟨h, _⟩
    · exact roleValid_of_state hval h
    · exact roleValid_of_state hval h
  let y := roleY refl r idx
  let ca : Nat := if refl then 625 else 375
  let cb : Obs S := fun ω => thresh ca (ω idx)
  let wLo : WireState n S := if refl then .Pool y else .Pool cb
  let wHi : WireState n S := if refl then .Pool cb else .Pool y
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    (roleDeg r + 1) * indBool (flipBool refl (y ω)) - indBool (flipBool refl (cb ω))
  have hyv := roleY_valid refl hr rfl
  have hcv : MonoObs cb ∧ DepsBelow (idx.val + 1) cb := ⟨monoObs_thresh idx ca, depsBelow_thresh (Nat.lt_succ_self _) ca⟩
  refine mkStep2 hne hval hext
    (by rcases hmatch with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [h] <;> (try cases r) <;> (try cases refl) <;> rfl)
    (by rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [h] <;> (try cases r) <;> (try cases refl) <;> rfl)
    wLo wHi
    (by cases refl with | false => exact ⟨rfl, trivial, hcv⟩ | true => exact ⟨rfl, trivial, hyv⟩)
    (by cases refl with | false => exact ⟨rfl, trivial, hyv⟩ | true => exact ⟨rfl, trivial, hcv⟩)
    (by cases refl <;> trivial) (by cases refl <;> trivial) bk true (roleFair r) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    have hord := roleY_vs_thresh refl r idx ω (a := 375) (by decide)
    have hrg := roleY_respects_guard refl r idx ω
    have hc_ord : (refl = false → cb ω = true → y ω = true) ∧ (refl = true → y ω = true → cb ω = true) :=
      ⟨fun hf h => hord.1 hf (by simpa [cb, ca, hf] using h), fun ht h => by simpa [cb, ca, ht] using hord.2 ht h⟩
    have hpair : (y ω && cb ω) = y' c.lo ∧ (y ω || cb ω) = y' c.hi := by
      cases refl with
      | false =>
        simp only [wLo, wHi, Bool.false_eq_true, ↓reduceIte] at hlo hhi
        exact ⟨by cases hc' : cb ω <;> cases hy' : y ω <;> simp_all [hc_ord.1 rfl],
               by cases hc' : cb ω <;> cases hy' : y ω <;> simp_all [hc_ord.1 rfl]⟩
      | true =>
        simp only [wLo, wHi, ↓reduceIte] at hlo hhi
        exact ⟨by cases hc' : cb ω <;> cases hy' : y ω <;> simp_all [hc_ord.2 rfl],
               by cases hc' : cb ω <;> cases hy' : y ω <;> simp_all [hc_ord.2 rfl]⟩
    have hbk_eq : bk ω ≤ wireUnbooked (roleWire (n := n) refl r) (y ω) + (if y ω ≠ cb ω then 1 else 0) := by
      cases r <;> cases refl <;> simp only [bk, roleDeg, roleWire, wireUnbooked, flipBool, Bool.false_eq_true, ↓reduceIte] <;>
        (cases hy' : y ω <;> cases hc' : cb ω <;> simp_all [indBool] <;> grind)
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨y ω, cb ω, hpair.1, hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h2]; trivial
      · rw [h1, h2]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> grind
    · refine ⟨cb ω, y ω, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; trivial
      · unfold WireAdmissible; rw [h1]; simp only [upd, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · rw [h1, h2]; cases refl <;> simp [wLo, wHi, wireUnbooked] at hbk_eq ⊢ <;> (try rw [ne_comm]) <;> grind
  · rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r <;> cases refl <;> simp [h1, h2, roleWire, wLo, wHi, wireFuel]
  · intro s
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r with
    | A _ => cases refl <;> simp [h1, h2, roleWire, roleFair, wLo, wHi, wireFgBudget]
    | H1 s' | H1p s' | H2 s' =>
      cases refl <;> simp [h1, h2, roleWire, roleFair, wLo, wHi, wireFgBudget] <;> (by_cases h : s' = s <;> simp [h] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r) none [st c.lo, st c.hi] [wLo, wHi] (by simp) bk
      (fun ω => by
        have h01 : ∀ b, 0 ≤ indBool b ∧ indBool b ≤ 1 := fun b => by cases b <;> decide
        have := h01 (flipBool refl (y ω)); have := h01 (flipBool refl (cb ω))
        cases r <;> simp only [bk, roleDeg] <;> grind)
      (fun hpi hpf _ => by
        let rTh : Nat := if refl then 1000 - roleRate r else roleRate r
        let ts : List (Fin S × Nat) := match roleFair r with
          | none => [(idx, ca), (idx, rTh)]
          | some s => [(idx, ca), (idx, rTh), (s, 500)]
        let yH := roleYH refl r idx
        let cbH : (Fin S → Fin 1999) → Bool := fun q => thresh ca (projU q idx)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          (roleDeg r + 1) * indBool (flipBool refl (yH q)) - indBool (flipBool refl (cbH q))
        have hts_len : ts.length ≤ 6 := by cases r <;> simp [ts, roleFair]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          cases r with
          | A g => simp [ts, roleFair] at hx; rcases hx with rfl | rfl <;> exact ⟨hpi, by cases refl <;> simp [ca, rTh, roleRate]⟩
          | H1 s | H1p s | H2 s =>
            simp [ts, roleFair] at hx; rcases hx with rfl | rfl | rfl
            · exact ⟨hpi, by cases refl <;> simp [ca]⟩
            · exact ⟨hpi, by cases refl <;> simp [rTh, roleRate]⟩
            · exact ⟨hpf s rfl, by omega⟩
        have hmem_c : (idx, ca) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_r : (idx, rTh) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_f : ∀ s, roleFair r = some s → (s, 500) ∈ ts := fun s hs => by
          cases r <;> simp [roleFair] at hs <;> (subst hs; simp [ts, roleFair])
        have hcb_bad : ∀ q, cb (projX q) ≠ cbH q → 1 ≤ badOf ts q := fun q h => badOf_ge_one_of_mem hmem_c (Ne.symm h)
        have hy_bad : ∀ q, y (projX q) ≠ yH q → 1 ≤ badOf ts q := fun q h => roleYH_diff_bad refl r idx ts hmem_r hmem_f q h
        have hcb_exp : expProd (coupledLaw t pinned) (fun q => indBool (cbH q)) = if refl then 5 / 8 else 3 / 8 := by
          have hp := coupledLaw_isProb ht0 ht1 pinned
          have h := coupled_unpinned_indep ht0 ht1 pinned hpi (fun u => indBool (thresh ca u)) (fun _ => 1) (fun _ _ => rfl)
          simp only [Rat.mul_one, expProd_const _ hp 1] at h; rw [h, unifE_thresh (by cases refl <;> decide)]; cases refl <;> simp [ca] <;> grind
        have hh_cb : h (expProd (coupledLaw t pinned) (fun q => indBool (cbH q))) = h (3 / 8) := by
          rw [hcb_exp]; cases refl
          · rfl
          · rw [show (5 / 8 : Rat) = 1 - 3 / 8 by grind]; exact h_symm (by grind) (by grind)
        refine ⟨ts, bkH, h (roleQ (seedLaw t pinned) refl r) + h (3 / 8), hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : y (projX q) = yH q ∧ cb (projX q) = cbH q
          · left; simp [bk, bkH, heq.1, heq.2]
          · right; refine ⟨?_, ?_⟩
            · have h01 : ∀ b, 0 ≤ indBool b ∧ indBool b ≤ 1 := fun b => by cases b <;> decide
              have := h01 (flipBool refl (y (projX q))); have := h01 (flipBool refl (yH q))
              have := h01 (flipBool refl (cb (projX q))); have := h01 (flipBool refl (cbH q))
              cases r <;> simp only [bk, bkH, roleDeg] <;> grind
            · by_cases e1 : y (projX q) = yH q
              · exact hcb_bad q (fun e2 => heq ⟨e1, e2⟩)
              · exact hy_bad q e1
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) y yH hy_bad
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) cb cbH hcb_bad
          rw [h_roleYH_eq ht0 ht1 pinned refl r idx hr hpi hpf] at d1; rw [hh_cb] at d2
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          cases refl <;> simp [sumListRat, wLo, wHi, wireCredit] <;> grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have heb : expProd (coupledLaw t pinned) bkH = (roleDeg r + 1) * roleQ (seedLaw t pinned) refl r - 3 / 8 := by
            have hy_e := roleYH_exp ht0 ht1 pinned refl r idx hr hpi hpf
            have hflip_e : ∀ f : (Fin S → Fin 1999) → Bool,
                expProd (coupledLaw t pinned) (fun q => indBool (flipBool refl (f q))) =
                if refl then 1 - expProd (coupledLaw t pinned) (fun q => indBool (f q)) else expProd (coupledLaw t pinned) (fun q => indBool (f q)) := fun f => by
              cases refl
              · rfl
              · simp only [flipBool, ↓reduceIte]
                rw [show (fun q => indBool (!(f q))) = (fun q => 1 - indBool (f q)) by funext q; cases f q <;> simp [indBool] <;> grind]
                rw [expProd_sub, expProd_const _ hp 1]
            simp only [bkH, expProd_sub, expProd_mul_left, hflip_e, hcb_exp]; dsimp only [yH]; rw [hy_e]; cases refl <;> grind
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi] = wireCredit (seedLaw t pinned) (roleWire (n := n) refl r) + V := by
            rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [sumListRat, h1, h2, wireCredit] <;> grind
          rw [heb, hold]
          cases r with
          | H1 s =>
            have hc4 := const_rules_all.2.2.2.1; cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
            · generalize h (3 / 4) = x1 at hc4 ⊢; generalize h (3 / 8) = x2 at hc4 ⊢; grind
            · generalize h (3 / 4) = x1 at hc4 ⊢; generalize h (3 / 8) = x2 at hc4 ⊢; grind
          | H1p s =>
            have hc4 := const_rules_all.2.2.2.1
            have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
            cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
            · generalize h (3 / 4) = x1 at hc4 ⊢; generalize h (3 / 8) = x2 at hc4 ⊢; grind
            · generalize h (3 / 4) = x1 at hc4 ⊢; generalize h (3 / 8) = x2 at hc4 ⊢; grind
          | H2 s =>
            have hc5 := const_rules_all.2.2.2.2.1; cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
            · generalize h (832 / 1000) = x1 at hc5 ⊢; generalize h (3 / 8) = x2 at hc5 ⊢; grind
            · generalize h (832 / 1000) = x1 at hc5 ⊢; generalize h (3 / 8) = x2 at hc5 ⊢; grind
          | A g =>
            have hb := expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) g
            cases refl <;> simp only [roleWire, roleDeg, roleQ, wireCredit, Bool.false_eq_true, ↓reduceIte]
            · have hi := ineq_AF hb.1 hb.2; grind
            · have hi := ineq_AF (show 0 ≤ 1 - expProd (seedLaw t pinned) (fun ω => indBool (g ω)) by grind)
                (show 1 - expProd (seedLaw t pinned) (fun ω => indBool (g ω)) ≤ 1 by grind); grind)
    simp only [sumListRat] at hact; simp only [↓reduceIte]; grind

end SplitPriceStepRole
