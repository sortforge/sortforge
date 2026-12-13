module

public import SplitPriceStepRoleP
public import SplitPriceSplineHPool

/-!
# `SplitPriceStepRolePool`: `Role + Pool` Rule (`H1/H1p/H2/A` and `L1/L1p/L2/Abar` vs `Pool`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements all 8 guard-vs-pool pairs in one parametrized `stepRolePool` using
`coupled_split2`, `coupled_fkg_bool`, `ineq_H_pool_1`, `ineq_H_pool_2`, and `ineq_A_pool`.
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

def poolRateA {S : Nat} : GuardRole S → Nat
  | .H1 _ | .H1p _ => 134
  | .H2 _ => 243
  | .A _ => 260

def poolRateB {S : Nat} : GuardRole S → Nat
  | .H1 _ | .H1p _ => 413
  | .H2 _ => 575
  | .A _ => 470

def stepRolePool {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (r : GuardRole S) {Y : Obs S}
    (hmatch : (st c.lo = roleWire refl r ∧ st c.hi = .Pool Y) ∨ (st c.hi = roleWire refl r ∧ st c.lo = .Pool Y)) :
    StepOut net1 c idx st := by
  have hr : roleValid idx.val r := by
    rcases hmatch with ⟨h, _⟩ | ⟨h, _⟩
    · exact roleValid_of_state hval h
    · exact roleValid_of_state hval h
  have hYo : MonoObs Y ∧ DepsBelow idx.val Y := by
    rcases hmatch with ⟨_, h⟩ | ⟨_, h⟩
    · have := hval.obs_ok c.hi; rwa [h] at this
    · have := hval.obs_ok c.lo; rwa [h] at this
  have hga : MonoObs (roleGuard r) ∧ DepsBelow idx.val (roleGuard r) := by
    cases r with
    | H1 s | H1p s | H2 s => exact ⟨monoObs_fairBit s, depsBelow_fairBit hr⟩
    | A g => exact hr
  let a0 : Nat := if refl then 1000 - poolRateB r else poolRateA r
  let a1 : Nat := if refl then 1000 - poolRateA r else poolRateB r
  have ha_le : a0 ≤ a1 := by cases r <;> cases refl <;> simp [a0, a1, poolRateA, poolRateB]
  have ha1_le : a1 ≤ 1000 := by cases r <;> cases refl <;> simp [a1, poolRateA, poolRateB]
  let tbit : Obs S := fun ω => if Y ω then thresh a1 (ω idx) else thresh a0 (ω idx)
  have ht_mono : MonoObs tbit := by
    intro ω1 ω2 hle h1; dsimp only [tbit] at h1 ⊢
    cases hy1 : Y ω1 <;> rw [hy1] at h1
    · cases hy2 : Y ω2
      · exact monoObs_thresh idx a0 ω1 ω2 hle h1
      · exact thresh_le_mono ha_le (ω2 idx) (monoObs_thresh idx a0 ω1 ω2 hle h1)
    · rw [hYo.1 ω1 ω2 hle hy1]; exact monoObs_thresh idx a1 ω1 ω2 hle h1
  have ht_deps : DepsBelow (idx.val + 1) tbit := fun ω1 ω2 heq => by
    dsimp only [tbit]; rw [hYo.2 ω1 ω2 (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq idx (Nat.lt_succ_self _)]
  let y : Obs S := fun ω => if refl then roleGuard r ω && tbit ω else roleGuard r ω || tbit ω
  have hyv : MonoObs y ∧ DepsBelow (idx.val + 1) y := by
    cases refl with
    | false => exact ⟨monoObs_or hga.1 ht_mono, depsBelow_or (depsBelow_mono (Nat.le_succ _) hga.2) ht_deps⟩
    | true => exact ⟨monoObs_and hga.1 ht_mono, depsBelow_and (depsBelow_mono (Nat.le_succ _) hga.2) ht_deps⟩
  let bLo : Obs S := fun ω => y ω && Y ω
  let bHi : Obs S := fun ω => y ω || Y ω
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    if refl then (roleDeg r + 1) * (1 - indBool (bLo ω)) + (roleDeg r - 1) * (1 - indBool (bHi ω)) - roleDeg r * (1 - indBool (Y ω))
    else (roleDeg r + 1) * indBool (bHi ω) + (roleDeg r - 1) * indBool (bLo ω) - roleDeg r * indBool (Y ω)
  refine mkStep2 hne hval hext
    (by rcases hmatch with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [h] <;> (try cases r) <;> (try cases refl) <;> rfl)
    (by rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [h] <;> (try cases r) <;> (try cases refl) <;> rfl)
    (.Pool bLo) (.Pool bHi)
    ⟨rfl, trivial, monoObs_and hyv.1 hYo.1, depsBelow_and hyv.2 (depsBelow_mono (Nat.le_succ _) hYo.2)⟩
    ⟨rfl, trivial, monoObs_or hyv.1 hYo.1, depsBelow_or hyv.2 (depsBelow_mono (Nat.le_succ _) hYo.2)⟩
    trivial trivial bk true (roleFair r) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    have hrg : (refl = false → roleGuard r ω = true → y ω = true) ∧ (refl = true → y ω = true → roleGuard r ω = true) :=
      ⟨fun hf hg => by simp [y, hf, hg], fun ht hy => by simp only [y, ht, ↓reduceIte, Bool.and_eq_true] at hy; exact hy.1⟩
    have hbk_eq : bk ω ≤ wireUnbooked (roleWire (n := n) refl r) (y ω) + (if y ω ≠ Y ω then 1 else 0) := by
      cases r <;> cases refl <;> simp only [bk, bLo, bHi, roleDeg, roleWire, wireUnbooked, Bool.false_eq_true, ↓reduceIte] <;>
        (cases y ω <;> cases Y ω <;> simp [indBool] <;> grind)
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨y ω, Y ω, hlo.symm, hhi.symm, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; simp only [upd, hne, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · unfold WireAdmissible; rw [h2]; simp [upd]
      · rw [h1, h2]; simp [wireUnbooked] at hbk_eq ⊢; grind
    · refine ⟨Y ω, y ω, by rw [Bool.and_comm]; exact hlo.symm, by rw [Bool.or_comm]; exact hhi.symm, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; simp [upd, hne]
      · unfold WireAdmissible; rw [h1]; simp only [upd, ↓reduceIte]
        cases r <;> cases refl <;> simp [roleWire] <;> first | exact hrg.1 rfl | exact hrg.2 rfl
      · rw [h1, h2]; simp [wireUnbooked] at hbk_eq ⊢; (try rw [ne_comm]); grind
  · rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r <;> cases refl <;> simp [h1, h2, roleWire, wireFuel]
  · intro s; rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r with
    | A _ => cases refl <;> simp [h1, h2, roleWire, roleFair, wireFgBudget]
    | H1 s' | H1p s' | H2 s' => cases refl <;> simp [h1, h2, roleWire, roleFair, wireFgBudget] <;> (by_cases h : s' = s <;> simp [h] <;> omega)
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r) none [st c.lo, st c.hi] [.Pool bLo, .Pool bHi] (by simp) bk
      (fun ω => by
        have := indBool_01 (bLo ω); have := indBool_01 (bHi ω); have := indBool_01 (Y ω)
        cases r <;> cases refl <;> simp only [bk, roleDeg, Bool.false_eq_true, ↓reduceIte] <;> grind)
      (fun hpi hpf _ => by
        let ts : List (Fin S × Nat) := match roleFair r with
          | none => [(idx, a0), (idx, a1)]
          | some s => [(idx, a0), (idx, a1), (s, 500)]
        let tbitH : (Fin S → Fin 1999) → Bool := fun q => if Y (projX q) then thresh a1 (projU q idx) else thresh a0 (projU q idx)
        let yH : (Fin S → Fin 1999) → Bool := fun q => if refl then roleGuardH r q && tbitH q else roleGuardH r q || tbitH q
        let bLoH : (Fin S → Fin 1999) → Bool := fun q => yH q && Y (projX q)
        let bHiH : (Fin S → Fin 1999) → Bool := fun q => yH q || Y (projX q)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          if refl then (roleDeg r + 1) * (1 - indBool (bLoH q)) + (roleDeg r - 1) * (1 - indBool (bHiH q)) - roleDeg r * (1 - indBool (Y (projX q)))
          else (roleDeg r + 1) * indBool (bHiH q) + (roleDeg r - 1) * indBool (bLoH q) - roleDeg r * indBool (Y (projX q))
        have hts_len : ts.length ≤ 6 := by cases r <;> simp [ts, roleFair]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          cases r with
          | A g => simp [ts, roleFair] at hx; rcases hx with rfl | rfl <;> exact ⟨hpi, by omega⟩
          | H1 s | H1p s | H2 s =>
            simp [ts, roleFair] at hx; rcases hx with rfl | rfl | rfl
            · exact ⟨hpi, by omega⟩
            · exact ⟨hpi, by omega⟩
            · exact ⟨hpf s rfl, by omega⟩
        have hmem0 : (idx, a0) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem1 : (idx, a1) ∈ ts := by cases r <;> simp [ts, roleFair]
        have hmem_f : ∀ s, roleFair r = some s → (s, 500) ∈ ts := fun s hs => by
          cases r <;> simp [roleFair] at hs <;> (subst hs; simp [ts, roleFair])
        have hy_bad : ∀ q, y (projX q) ≠ yH q → 1 ≤ badOf ts q := fun q hne => by
          by_cases ht : tbit (projX q) = tbitH q
          · cases r with
            | A g => exfalso; apply hne; cases refl <;> simp_all [y, yH, roleGuard, roleGuardH]
            | H1 s | H1p s | H2 s =>
              have hs : thresh 500 (projU q s) ≠ thresh 500 (projX q s) := fun heq =>
                hne (by cases refl <;> simp_all [y, yH, roleGuard, roleGuardH, fairBit])
              exact badOf_ge_one_of_mem (hmem_f s rfl) hs
          · dsimp only [tbit, tbitH] at ht; cases hy' : Y (projX q) <;> rw [hy'] at ht
            · exact badOf_ge_one_of_mem hmem0 (Ne.symm ht)
            · exact badOf_ge_one_of_mem hmem1 (Ne.symm ht)
        let eLo := expProd (coupledLaw t pinned) (fun q => indBool (bLoH q))
        let eHi := expProd (coupledLaw t pinned) (fun q => indBool (bHiH q))
        refine ⟨ts, bkH, h eLo + h eHi, hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : y (projX q) = yH q
          · left; simp [bk, bkH, bLo, bHi, bLoH, bHiH, heq]
          · right; refine ⟨?_, hy_bad q heq⟩
            have := indBool_01 (bLo (projX q)); have := indBool_01 (bHi (projX q)); have := indBool_01 (Y (projX q))
            have := indBool_01 (bLoH q); have := indBool_01 (bHiH q)
            cases r <;> cases refl <;> simp only [bk, bkH, roleDeg, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bLo bLoH (fun q h => hy_bad q (fun e => h (by simp [bLo, bLoH, e])))
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bHi bHiH (fun q h => hy_bad q (fun e => h (by simp [bHi, bHiH, e])))
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          simp only [sumListRat, wireCredit, eLo, eHi]; grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have hXind : ∀ q v, roleGuardH r (setCoord q idx v) = roleGuardH r q := fun q v => by
            cases r with
            | H1 s | H1p s | H2 s =>
              have hne' : s ≠ idx := fun h => by subst h; exact Nat.lt_irrefl _ hr
              simp [roleGuardH, projU, setCoord, hne']
            | A g => exact hr.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
          have hYind : ∀ q v, Y (projX (setCoord q idx v)) = Y (projX q) := fun q v =>
            hYo.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
          have hXm : MonoFin (fun q => indBool (roleGuardH r q)) := by
            cases r with
            | H1 s | H1p s | H2 s => exact monoFin_projU_thresh s 500
            | A g => exact monoFin_projX_obs hr.1
          have hYm : MonoFin (fun q => indBool (Y (projX q))) := monoFin_projX_obs hYo.1
          have hfkg := coupled_fkg_bool ht0 ht1 pinned hXm hYm
          let pX := expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r q))
          let pY := expProd (coupledLaw t pinned) (fun q => indBool (Y (projX q)))
          let rXY := expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r q && Y (projX q)))
          have hpY_eq : pY = expProd (seedLaw t pinned) (fun ω => indBool (Y ω)) := expProd_projX t pinned (fun ω => indBool (Y ω))
          have hpY01 := expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) Y
          have hpX_eq : pX = match r with | .H1 _ | .H1p _ | .H2 _ => 1 / 2 | .A g => expProd (seedLaw t pinned) (fun ω => indBool (g ω)) := by
            cases r with
            | H1 s | H1p s | H2 s => exact coupled_fair_marginal ht0 ht1 pinned (hpf s rfl)
            | A g => exact expProd_projX t pinned (fun ω => indBool (g ω))
          have hpX01 : 0 ≤ pX ∧ pX ≤ 1 := by
            cases r with
            | H1 _ | H1p _ | H2 _ => rw [hpX_eq]; grind
            | A g => rw [hpX_eq]; exact expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) g
          have hfkg1 : pX * pY ≤ rXY := hfkg.1
          have hfkg2 : rXY ≤ pX := hfkg.2.1
          have hfkg3 : rXY ≤ pY := hfkg.2.2
          have heLo_eq : eLo = if refl then ((a1 : Rat) / 1000) * rXY else rXY + ((a1 : Rat) / 1000) * (pY - rXY) := by
            have h2 := coupled_split2 ht0 ht1 pinned hpi (roleGuardH r) (fun q => Y (projX q)) hXind hYind
              (fun x y' u => indBool ((if refl then x && (if y' then thresh a1 u else thresh a0 u) else x || (if y' then thresh a1 u else thresh a0 u)) && y'))
            cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] at h2 ⊢
            · rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const],
                  show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const], unifE_thresh ha1_le] at h2
              dsimp only [eLo, bLoH, yH, tbitH, pX, pY, rXY] at h2 ⊢; grind
            · rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const], unifE_thresh ha1_le] at h2
              dsimp only [eLo, bLoH, yH, tbitH, pX, pY, rXY] at h2 ⊢; grind
          have heHi_eq : eHi = if refl then pY + ((a0 : Rat) / 1000) * (pX - rXY) else pX + pY - rXY + ((a0 : Rat) / 1000) * (1 - pX - pY + rXY) := by
            have h2 := coupled_split2 ht0 ht1 pinned hpi (roleGuardH r) (fun q => Y (projX q)) hXind hYind
              (fun x y' u => indBool ((if refl then x && (if y' then thresh a1 u else thresh a0 u) else x || (if y' then thresh a1 u else thresh a0 u)) || y'))
            cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or] at h2 ⊢
            · rw [show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const], unifE_thresh (Nat.le_trans ha_le ha1_le)] at h2
              dsimp only [eHi, bHiH, yH, tbitH, pX, pY, rXY] at h2 ⊢; grind
            · rw [show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const],
                  show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const], unifE_thresh (Nat.le_trans ha_le ha1_le)] at h2
              dsimp only [eHi, bHiH, yH, tbitH, pX, pY, rXY] at h2 ⊢; grind
          have heb : expProd (coupledLaw t pinned) bkH =
              if refl then (roleDeg r + 1) * (1 - eLo) + (roleDeg r - 1) * (1 - eHi) - roleDeg r * (1 - pY)
              else (roleDeg r + 1) * eHi + (roleDeg r - 1) * eLo - roleDeg r * pY := by
            cases refl <;> simp only [bkH, Bool.false_eq_true, ↓reduceIte, expProd_add, expProd_sub, expProd_mul_left, expProd_const _ hp 1] <;> rfl
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi] = wireCredit (seedLaw t pinned) (roleWire (n := n) refl r) + h pY := by
            have hPool : wireCredit (seedLaw t pinned) (.Pool Y : WireState n S) = h pY := by simp [wireCredit, hpY_eq]
            rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [sumListRat, h1, h2, hPool] <;> grind
          rw [heb, hold]
          have hDnn : 0 ≤ Ddisc := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
          have hpY0 : 0 ≤ pY := by rw [hpY_eq]; exact hpY01.1
          have hpY1 : pY ≤ 1 := by rw [hpY_eq]; exact hpY01.2
          cases refl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at heLo_eq heHi_eq ⊢
            rw [heLo_eq, heHi_eq]
            cases r with
            | H1 s | H1p s =>
              rw [hpX_eq] at hfkg1 hfkg2 ⊢
              have hi := ineq_H_pool_1 (p := pY) (r := rXY) hpY0 hpY1 (by grind) hfkg3 hfkg2
              have ea : ((a0 : Rat) / 1000) = 134 / 1000 := by simp [a0, poolRateA]
              have eb : ((a1 : Rat) / 1000) = 413 / 1000 := by simp [a1, poolRateB]
              simp only [roleWire, roleDeg, wireCredit, Bool.false_eq_true, ↓reduceIte]
              rw [ea, eb]; grind
            | H2 s =>
              rw [hpX_eq] at hfkg1 hfkg2 ⊢
              have hi := ineq_H_pool_2 (p := pY) (r := rXY) hpY0 hpY1 (by grind) hfkg3 hfkg2
              have ea : ((a0 : Rat) / 1000) = 243 / 1000 := by simp [a0, poolRateA]
              have eb : ((a1 : Rat) / 1000) = 575 / 1000 := by simp [a1, poolRateB]
              simp only [roleWire, roleDeg, wireCredit, Bool.false_eq_true, ↓reduceIte]
              rw [ea, eb]; grind
            | A g =>
              have hi := ineq_A_pool (p := pX) (z := pY) (r := rXY) hpX01.1 hpX01.2 hpY0 hpY1 hfkg1 hfkg2 hfkg3
              have ea : ((a0 : Rat) / 1000) = 260 / 1000 := by simp [a0, poolRateA]
              have eb : ((a1 : Rat) / 1000) = 470 / 1000 := by simp [a1, poolRateB]
              have hpX_g : pX = expProd (seedLaw t pinned) (fun ω => indBool (g ω)) :=
                expProd_projX t pinned (fun ω => indBool (g ω))
              simp only [roleWire, roleDeg, wireCredit, Bool.false_eq_true, ↓reduceIte]
              rw [← hpX_g, ea, eb]; grind
          | true =>
            simp only [↓reduceIte] at heLo_eq heHi_eq ⊢
            let p' := 1 - pX; let z' := 1 - pY; let r' := 1 - pX - pY + rXY
            have hr'1 : p' * z' ≤ r' := by dsimp only [p', z', r']; grind
            have hr'2 : r' ≤ p' := by dsimp only [p', r']; grind
            have hr'3 : r' ≤ z' := by dsimp only [z', r']; grind
            have hsymY : h pY = h z' := (h_symm hpY0 hpY1).symm
            have h1Lo : 1 - eLo = p' + z' - r' + ((poolRateA r : Rat) / 1000) * (1 - p' - z' + r') := by
              rw [heLo_eq]; simp only [a1, ↓reduceIte, rat_natCast_sub (show poolRateA r ≤ 1000 by cases r <;> simp [poolRateA])]
              dsimp only [p', z', r']; grind
            have h1Hi : 1 - eHi = r' + ((poolRateB r : Rat) / 1000) * (z' - r') := by
              rw [heHi_eq]; simp only [a0, ↓reduceIte, rat_natCast_sub (show poolRateB r ≤ 1000 by cases r <;> simp [poolRateB])]
              dsimp only [p', z', r']; grind
            have heLo01 : 0 ≤ 1 - eLo ∧ 1 - eLo ≤ 1 := by
              have h1 := expProd_nonneg (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bLoH q)) (fun q => (indBool_01 _).1)
              have h2 := expProd_mono (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bLoH q)) (fun _ => 1) (fun q => (indBool_01 _).2)
              rw [expProd_const _ hp 1] at h2; grind
            have heHi01 : 0 ≤ 1 - eHi ∧ 1 - eHi ≤ 1 := by
              have h1 := expProd_nonneg (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bHiH q)) (fun q => (indBool_01 _).1)
              have h2 := expProd_mono (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bHiH q)) (fun _ => 1) (fun q => (indBool_01 _).2)
              rw [expProd_const _ hp 1] at h2; grind
            have hsymLo : h eLo = h (1 - eLo) := by
              have := h_symm heLo01.1 heLo01.2; rw [show 1 - (1 - eLo) = eLo by grind] at this; exact this
            have hsymHi : h eHi = h (1 - eHi) := by
              have := h_symm heHi01.1 heHi01.2; rw [show 1 - (1 - eHi) = eHi by grind] at this; exact this
            rw [hsymY, hsymLo, hsymHi, h1Lo, h1Hi]
            cases r with
            | H1 s | H1p s =>
              have hp' : p' = 1 / 2 := by dsimp only [p']; rw [hpX_eq]; grind
              have hi := ineq_H_pool_1 (p := z') (r := r') (by dsimp only [z']; grind) (by dsimp only [z']; grind) (by rw [hp'] at hr'1; grind) hr'3 (by rw [hp'] at hr'2; exact hr'2)
              simp only [roleWire, roleDeg, wireCredit, ↓reduceIte, poolRateA, poolRateB]
              rw [hp', show ((134 : Nat) : Rat) / 1000 = 134 / 1000 by grind, show ((413 : Nat) : Rat) / 1000 = 413 / 1000 by grind]; grind
            | H2 s =>
              have hp' : p' = 1 / 2 := by dsimp only [p']; rw [hpX_eq]; grind
              have hi := ineq_H_pool_2 (p := z') (r := r') (by dsimp only [z']; grind) (by dsimp only [z']; grind) (by rw [hp'] at hr'1; grind) hr'3 (by rw [hp'] at hr'2; exact hr'2)
              simp only [roleWire, roleDeg, wireCredit, ↓reduceIte, poolRateA, poolRateB]
              rw [hp', show ((243 : Nat) : Rat) / 1000 = 243 / 1000 by grind, show ((575 : Nat) : Rat) / 1000 = 575 / 1000 by grind]; grind
            | A g =>
              have hi := ineq_A_pool (p := p') (z := z') (r := r') (by dsimp only [p']; grind) (by dsimp only [p']; grind) (by dsimp only [z']; grind) (by dsimp only [z']; grind) hr'1 hr'2 hr'3
              have hpX_g : pX = expProd (seedLaw t pinned) (fun ω => indBool (g ω)) :=
                expProd_projX t pinned (fun ω => indBool (g ω))
              simp only [roleWire, roleDeg, wireCredit, ↓reduceIte, poolRateA, poolRateB]
              rw [← hpX_g, show ((260 : Nat) : Rat) / 1000 = 260 / 1000 by grind, show ((470 : Nat) : Rat) / 1000 = 470 / 1000 by grind]; grind)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch; grind

end SplitPriceStepRole
