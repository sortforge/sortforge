module

public import SplitPriceStepAAHHelper

/-!
# `SplitPriceStepAAH`: `A + A`, `A + H1/H1p/H2` and Reflected `Abar + Abar/L1/L1p/L2`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Implements all 8 same-polarity general-guard pairs (`AA`, `AH1`, `AH1p`, `AH2` and
reflected `AbarAbar`, `AbarL1`, `AbarL1p`, `AbarL2`) in one `stepAAH` function.
-/

@[expose] public section

namespace SplitPriceStepRole

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepBuilders SplitPriceStepBasic SplitPriceStepPair
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

def stepAAH {n S : Nat} {net1 : Net n} {c : CE n} (hne : c.lo ≠ c.hi) {idx : Fin S}
    {st : Fin n → WireState n S} (hval : StateValid idx.val st) (hext : ExtremeInv net1 st)
    (refl : Bool) (g : Obs S) (r2 : GuardRole S)
    (hmatch : (st c.lo = (if refl then .Abar g else .A g) ∧ st c.hi = roleWire refl r2) ∨
              (st c.hi = (if refl then .Abar g else .A g) ∧ st c.lo = roleWire refl r2)) :
    StepOut net1 c idx st := by
  have hg_ok : MonoObs g ∧ DepsBelow idx.val g := by
    rcases hmatch with ⟨h, _⟩ | ⟨h, _⟩
    · have := hval.obs_ok c.lo; rw [h] at this; cases refl <;> exact this
    · have := hval.obs_ok c.hi; rw [h] at this; cases refl <;> exact this
  have hr2 : roleValid idx.val r2 := by
    rcases hmatch with ⟨_, h⟩ | ⟨_, h⟩
    · exact roleValid_of_state hval h
    · exact roleValid_of_state hval h
  have hz_ok : MonoObs (roleGuard r2) ∧ DepsBelow idx.val (roleGuard r2) := by
    cases r2 with
    | H1 s | H1p s | H2 s => exact ⟨monoObs_fairBit s, depsBelow_fairBit hr2⟩
    | A g2 => exact hr2
  let bLo : Obs S := fun ω => aahLoFn refl r2 (g ω) (roleGuard r2 ω) (ω idx)
  let bHi : Obs S := fun ω => aahHiFn refl r2 (g ω) (roleGuard r2 ω) (ω idx)
  let secBit : Obs S := fun ω =>
    if refl then (if !(g ω) && roleGuard r2 ω then bHi ω else bLo ω)
    else (if g ω && !(roleGuard r2 ω) then bLo ω else bHi ω)
  let bk : (Fin S → Fin 1000) → Rat := fun ω =>
    if refl then 2 * (1 - indBool (bLo ω)) + (roleDeg r2 - 1) * (1 - indBool (secBit ω))
    else 2 * indBool (bHi ω) + (roleDeg r2 - 1) * indBool (secBit ω)
  have hmo := aah_mono_ord refl r2
  have hbLo_v : MonoObs bLo ∧ DepsBelow (idx.val + 1) bLo :=
    ⟨fun ω1 ω2 hle h1 => (hmo.2 _ _ _ _ _ _ (hg_ok.1 ω1 ω2 hle) (hz_ok.1 ω1 ω2 hle) (hle idx)).1 h1,
     fun ω1 ω2 heq => by dsimp only [bLo]; rw [hg_ok.2 _ _ (fun i hi => heq i (Nat.lt_succ_of_lt hi)), hz_ok.2 _ _ (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq idx (Nat.lt_succ_self _)]⟩
  have hbHi_v : MonoObs bHi ∧ DepsBelow (idx.val + 1) bHi :=
    ⟨fun ω1 ω2 hle h1 => (hmo.2 _ _ _ _ _ _ (hg_ok.1 ω1 ω2 hle) (hz_ok.1 ω1 ω2 hle) (hle idx)).2 h1,
     fun ω1 ω2 heq => by dsimp only [bHi]; rw [hg_ok.2 _ _ (fun i hi => heq i (Nat.lt_succ_of_lt hi)), hz_ok.2 _ _ (fun i hi => heq i (Nat.lt_succ_of_lt hi)), heq idx (Nat.lt_succ_self _)]⟩
  refine mkStep2 hne hval hext
    (by rcases hmatch with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [h] <;> (try cases r2) <;> cases refl <;> rfl)
    (by rcases hmatch with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [h] <;> (try cases r2) <;> cases refl <;> rfl)
    (.Pool bLo) (.Pool bHi) ⟨rfl, trivial, hbLo_v⟩ ⟨rfl, trivial, hbHi_v⟩
    trivial trivial bk true (roleFair r2) none ?_ ?_ ?_ ?_
  · intro ω y' hadm
    have hlo := hadm c.lo; unfold WireAdmissible at hlo; simp only [upd, hne, ↓reduceIte] at hlo
    have hhi := hadm c.hi; unfold WireAdmissible at hhi; simp only [upd, ↓reduceIte] at hhi
    let fst := if refl then (if !(g ω) && roleGuard r2 ω then bLo ω else bHi ω)
               else (if g ω && !(roleGuard r2 ω) then bHi ω else bLo ω)
    let snd := secBit ω
    have hord : bLo ω = true → bHi ω = true := hmo.1 (g ω) (roleGuard r2 ω) (ω idx)
    have hpair : (fst && snd) = y' c.lo ∧ (fst || snd) = y' c.hi := by
      rw [hlo, hhi]; dsimp only [fst, snd, secBit]
      cases refl <;> cases g ω <;> cases roleGuard r2 ω <;>
        cases h1 : bLo ω <;> cases h2 : bHi ω <;>
        first | exact absurd (hord h1) (by rw [h2]; decide) | simp
    have hf_ok : (refl = false → g ω = true → fst = true) ∧ (refl = true → fst = true → g ω = true) := by
      refine ⟨fun hf hg => ?_, fun ht hf => ?_⟩
      · dsimp only [fst, bLo, bHi]; cases roleGuard r2 ω <;> simp [hf, hg, aahLoFn, aahHiFn]
      · dsimp only [fst, bLo, bHi] at hf; cases hg : g ω <;> cases hz : roleGuard r2 ω <;> simp [ht, hg, hz, aahLoFn, aahHiFn] at hf ⊢
    have hs_ok : (refl = false → roleGuard r2 ω = true → snd = true) ∧ (refl = true → snd = true → roleGuard r2 ω = true) := by
      refine ⟨fun hf hz => ?_, fun ht hs => ?_⟩
      · dsimp only [snd, secBit, bLo, bHi]; cases g ω <;> simp [hf, hz, aahHiFn]
      · dsimp only [snd, secBit, bLo, bHi] at hs; cases hg : g ω <;> cases hz : roleGuard r2 ω <;> simp [ht, hg, hz, aahLoFn, aahHiFn] at hs ⊢
    have hbk_eq : bk ω ≤ wireUnbooked (if refl then .Abar g else .A g : WireState n S) fst +
        wireUnbooked (roleWire (n := n) refl r2) snd + (if fst ≠ snd then 1 else 0) :=
      aah_bk_le refl g r2 (g ω) (roleGuard r2 ω) (bLo ω) (bHi ω) hord
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fst, snd, hpair.1, hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h1]; cases refl <;> simp only [upd, hne, Bool.false_eq_true, ↓reduceIte] <;> first | exact hf_ok.1 rfl | exact hf_ok.2 rfl
      · unfold WireAdmissible; rw [h2]; cases r2 <;> cases refl <;> simp only [upd, roleWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hs_ok.1 rfl | exact hs_ok.2 rfl
      · rw [h1, h2]; simp only [wireUnbooked] at hbk_eq ⊢; grind
    · refine ⟨snd, fst, by rw [Bool.and_comm]; exact hpair.1, by rw [Bool.or_comm]; exact hpair.2, ?_, ?_, ?_⟩
      · unfold WireAdmissible; rw [h2]; cases r2 <;> cases refl <;> simp only [upd, hne, roleWire, Bool.false_eq_true, ↓reduceIte] <;> first | exact hs_ok.1 rfl | exact hs_ok.2 rfl
      · unfold WireAdmissible; rw [h1]; cases refl <;> simp only [upd, Bool.false_eq_true, ↓reduceIte] <;> first | exact hf_ok.1 rfl | exact hf_ok.2 rfl
      · rw [h1, h2]; simp only [wireUnbooked] at hbk_eq ⊢; (try rw [ne_comm]); grind
  · rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases r2 <;> cases refl <;> simp [h1, h2, roleWire, wireFuel]
  · intro s
    have h0 : ∀ y : Obs S, wireFgBudget s (.Pool y : WireState n S) = 0 := fun _ => rfl
    have hfg : wireFgBudget s (roleWire (n := n) refl r2) ≥ if roleFair r2 = some s then 1 else 0 := by
      cases r2 with
      | A _ => cases refl <;> simp [roleWire, roleFair, wireFgBudget]
      | H1 s' | H1p s' | H2 s' =>
        cases refl <;> simp only [roleWire, roleFair, wireFgBudget, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] <;>
          (by_cases h : s' = s <;> simp [h])
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [h0, reduceCtorEq, ↓reduceIte] <;> omega
  · intro t ht0 ht1 pinned
    have hact := active_credit_step ht0 ht1 pinned idx (roleFair r2) none [st c.lo, st c.hi] [.Pool bLo, .Pool bHi] (by simp) bk
      (fun ω => by have := indBool_01 (bLo ω); have := indBool_01 (bHi ω); have := indBool_01 (secBit ω); cases r2 <;> cases refl <;> simp only [bk, roleDeg, Bool.false_eq_true, ↓reduceIte] <;> grind)
      (fun hpi hpf _ => by
        let ta := if refl then 1000 - aahA r2 else aahA r2
        let tb := if refl then 1000 - aahB r2 else aahB r2
        let tl := if refl then 1000 - aahL r2 else aahL r2
        let tj := if refl then 1000 - aahJ r2 else aahJ r2
        let ts0 : List (Fin S × Nat) := [(idx, ta), (idx, tb), (idx, tl), (idx, tj)]
        let ts : List (Fin S × Nat) := match roleFair r2 with | none => ts0 | some s => (s, 500) :: ts0
        let bLoH : (Fin S → Fin 1999) → Bool := fun q => aahLoFn refl r2 (g (projX q)) (roleGuardH r2 q) (projU q idx)
        let bHiH : (Fin S → Fin 1999) → Bool := fun q => aahHiFn refl r2 (g (projX q)) (roleGuardH r2 q) (projU q idx)
        let secH : (Fin S → Fin 1999) → Bool := fun q =>
          if refl then (if !(g (projX q)) && roleGuardH r2 q then bHiH q else bLoH q)
          else (if g (projX q) && !(roleGuardH r2 q) then bLoH q else bHiH q)
        let bkH : (Fin S → Fin 1999) → Rat := fun q =>
          if refl then 2 * (1 - indBool (bLoH q)) + (roleDeg r2 - 1) * (1 - indBool (secH q))
          else 2 * indBool (bHiH q) + (roleDeg r2 - 1) * indBool (secH q)
        have hts_len : ts.length ≤ 6 := by cases r2 <;> simp [ts, ts0, roleFair]
        have hle1000 : ta ≤ 1000 ∧ tb ≤ 1000 ∧ tl ≤ 1000 ∧ tj ≤ 1000 := by
          cases r2 <;> cases refl <;> simp [ta, tb, tl, tj, aahA, aahB, aahL, aahJ]
        have hts_ok : ∀ x ∈ ts, pinned x.1 = false ∧ x.2 ≤ 1000 := fun x hx => by
          cases r2 with
          | A _ => simp [ts, ts0, roleFair] at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨hpi, by omega⟩
          | H1 s | H1p s | H2 s =>
            simp [ts, ts0, roleFair] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hpf s rfl, by omega⟩
            · exact ⟨hpi, hle1000.1⟩
            · exact ⟨hpi, hle1000.2.1⟩
            · exact ⟨hpi, hle1000.2.2.1⟩
            · exact ⟨hpi, hle1000.2.2.2⟩
        have hdiff_bad : ∀ q, (bLo (projX q) ≠ bLoH q ∨ bHi (projX q) ≠ bHiH q ∨ secBit (projX q) ≠ secH q) → 1 ≤ badOf ts q := fun q hne => by
          by_cases e_all : thresh ta (projU q idx) = thresh ta (projX q idx) ∧ thresh tb (projU q idx) = thresh tb (projX q idx) ∧
              thresh tl (projU q idx) = thresh tl (projX q idx) ∧ thresh tj (projU q idx) = thresh tj (projX q idx)
          · have hc := aahFn_congr refl r2 (g (projX q)) (roleGuard r2 (projX q)) (projX q idx) (projU q idx)
              e_all.1.symm e_all.2.1.symm e_all.2.2.1.symm e_all.2.2.2.symm
            cases r2 with
            | A g2 =>
              exfalso
              have eLo' : bLo (projX q) = bLoH q := hc.1
              have eHi' : bHi (projX q) = bHiH q := hc.2
              have eSec' : secBit (projX q) = secH q := by simp only [secBit, secH, roleGuard, roleGuardH, eLo', eHi']; rfl
              rcases hne with h | h | h
              · exact h eLo'
              · exact h eHi'
              · exact h eSec'
            | H1 s | H1p s | H2 s =>
              have hs : thresh 500 (projU q s) ≠ thresh 500 (projX q s) := fun heq => by
                have eLo' : bLo (projX q) = bLoH q := by dsimp only [bLo, bLoH, roleGuard, roleGuardH, fairBit]; rw [heq]; exact hc.1
                have eHi' : bHi (projX q) = bHiH q := by dsimp only [bHi, bHiH, roleGuard, roleGuardH, fairBit]; rw [heq]; exact hc.2
                have eSec' : secBit (projX q) = secH q := by simp only [secBit, secH, roleGuard, roleGuardH, fairBit, eLo', eHi', heq]
                rcases hne with h | h | h
                · exact h eLo'
                · exact h eHi'
                · exact h eSec'
              exact badOf_ge_one_of_mem (p := (s, 500)) (by simp [ts, roleFair]) hs
          · have hmem : (idx, ta) ∈ ts ∧ (idx, tb) ∈ ts ∧ (idx, tl) ∈ ts ∧ (idx, tj) ∈ ts := by cases r2 <;> simp [ts, ts0, roleFair]
            by_cases e1 : thresh ta (projU q idx) = thresh ta (projX q idx)
            · by_cases e2 : thresh tb (projU q idx) = thresh tb (projX q idx)
              · by_cases e3 : thresh tl (projU q idx) = thresh tl (projX q idx)
                · exact badOf_ge_one_of_mem hmem.2.2.2 (fun e4 => e_all ⟨e1, e2, e3, e4⟩)
                · exact badOf_ge_one_of_mem hmem.2.2.1 e3
              · exact badOf_ge_one_of_mem hmem.2.1 e2
            · exact badOf_ge_one_of_mem hmem.1 e1
        let eLo := expProd (coupledLaw t pinned) (fun q => indBool (bLoH q))
        let eHi := expProd (coupledLaw t pinned) (fun q => indBool (bHiH q))
        refine ⟨ts, bkH, h eLo + h eHi, hts_len, hts_ok, ?_, ?_, ?_⟩
        · intro q; by_cases heq : bLo (projX q) = bLoH q ∧ bHi (projX q) = bHiH q ∧ secBit (projX q) = secH q
          · left; simp [bk, bkH, heq.1, heq.2.1, heq.2.2]
          · right; refine ⟨?_, hdiff_bad q (if a : bLo (projX q) = bLoH q then if b : bHi (projX q) = bHiH q then Or.inr (Or.inr fun c => heq ⟨a, b, c⟩) else Or.inr (Or.inl b) else Or.inl a)⟩
            have := indBool_01 (bLo (projX q)); have := indBool_01 (bLoH q); have := indBool_01 (bHi (projX q)); have := indBool_01 (bHiH q)
            have := indBool_01 (secBit (projX q)); have := indBool_01 (secH q)
            cases r2 <;> cases refl <;> simp only [bk, bkH, roleDeg, Bool.false_eq_true, ↓reduceIte] <;> grind
        · have d1 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bLo bLoH (fun q h => hdiff_bad q (Or.inl h))
          have d2 := h_coupled_diff ht0 ht1 pinned (badOf ts) (badOf_nonneg ts) bHi bHiH (fun q h => hdiff_bad q (Or.inr (Or.inl h)))
          have hnn := expProd_nonneg (coupledLaw t pinned) (fun j => (coupledLaw_isProb ht0 ht1 pinned j).1) (badOf ts) (badOf_nonneg ts)
          simp only [sumListRat, wireCredit, eLo, eHi]; grind
        · have hp := coupledLaw_isProb ht0 ht1 pinned
          have hXind : ∀ q v, g (projX (setCoord q idx v)) = g (projX q) := fun q v =>
            hg_ok.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
          have hZind : ∀ q v, roleGuardH r2 (setCoord q idx v) = roleGuardH r2 q := fun q v => by
            cases r2 with
            | H1 s | H1p s | H2 s =>
              have hne' : s ≠ idx := fun h => by subst h; exact Nat.lt_irrefl _ hr2
              simp [roleGuardH, projU, setCoord, hne']
            | A g2 => exact hr2.2 _ _ (fun i hi => by simp [projX, setCoord, show i ≠ idx by intro h; subst h; omega])
          have hXm : MonoFin (fun q => indBool (g (projX q))) := monoFin_projX_obs hg_ok.1
          have hZm : MonoFin (fun q => indBool (roleGuardH r2 q)) := by
            cases r2 with
            | H1 s | H1p s | H2 s => exact monoFin_projU_thresh s 500
            | A g2 => exact monoFin_projX_obs hr2.1
          have hfkg := coupled_fkg_bool ht0 ht1 pinned hXm hZm
          let pX := expProd (coupledLaw t pinned) (fun q => indBool (g (projX q)))
          let pZ := expProd (coupledLaw t pinned) (fun q => indBool (roleGuardH r2 q))
          let rXZ := expProd (coupledLaw t pinned) (fun q => indBool (g (projX q) && roleGuardH r2 q))
          have hfkg1 : pX * pZ ≤ rXZ := hfkg.1; have hfkg2 : rXZ ≤ pX := hfkg.2.1; have hfkg3 : rXZ ≤ pZ := hfkg.2.2
          have hpX_eq : pX = expProd (seedLaw t pinned) (fun ω => indBool (g ω)) := expProd_projX t pinned (fun ω => indBool (g ω))
          have hpX01 := expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) g
          have hpZ_eq : pZ = match r2 with | .H1 _ | .H1p _ | .H2 _ => 1 / 2 | .A g2 => expProd (seedLaw t pinned) (fun ω => indBool (g2 ω)) := by
            cases r2 with
            | H1 s | H1p s | H2 s => exact coupled_fair_marginal ht0 ht1 pinned (hpf s rfl)
            | A g2 => exact expProd_projX t pinned (fun ω => indBool (g2 ω))
          have hpZ01 : 0 ≤ pZ ∧ pZ ≤ 1 := by
            cases r2 with | H1 _ | H1p _ | H2 _ => rw [hpZ_eq]; grind | A g2 => rw [hpZ_eq]; exact expProd_indBool_bounds (seedLaw_isProb ht0 (by grind) pinned) g2
          have heLo_eq := coupled_split2 ht0 ht1 pinned hpi (fun q => g (projX q)) (roleGuardH r2) hXind hZind (fun x z u => indBool (aahLoFn refl r2 x z u))
          have heHi_eq := coupled_split2 ht0 ht1 pinned hpi (fun q => g (projX q)) (roleGuardH r2) hXind hZind (fun x z u => indBool (aahHiFn refl r2 x z u))
          have heSec_eq := coupled_split2 ht0 ht1 pinned hpi (fun q => g (projX q)) (roleGuardH r2) hXind hZind
            (fun x z u => indBool (if refl then (if !x && z then aahHiFn refl r2 x z u else aahLoFn refl r2 x z u)
                                   else (if x && !z then aahLoFn refl r2 x z u else aahHiFn refl r2 x z u)))
          dsimp only at heLo_eq heHi_eq heSec_eq
          have hold : sumListRat (wireCredit (seedLaw t pinned)) [st c.lo, st c.hi] =
              G (if refl then 1 - pX else pX) + aahR2Credit r2 (if refl then 1 - pZ else pZ) := by
            have h1w : wireCredit (seedLaw t pinned) (if refl then .Abar g else .A g : WireState n S) = G (if refl then 1 - pX else pX) := by
              cases refl <;> simp [wireCredit, hpX_eq]
            have h2w : wireCredit (seedLaw t pinned) (roleWire (n := n) refl r2) =
                aahR2Credit r2 (if refl then 1 - pZ else pZ) := by
              cases r2 <;> cases refl <;> simp [roleWire, wireCredit, aahR2Credit, hpZ_eq]
            rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [sumListRat, h1, h2, h1w, h2w] <;> grind
          have hz0 := show unifE (fun _ => indBool false) = 0 by simp [indBool, unifE_const]
          have ho1 := show unifE (fun _ => indBool true) = 1 by simp [indBool, unifE_const]
          have ha10 : aahA r2 ≤ 1000 := by cases r2 <;> simp [aahA]
          have hb10 : aahB r2 ≤ 1000 := by cases r2 <;> simp [aahB]
          have hl10 : aahL r2 ≤ 1000 := by cases r2 <;> simp [aahL]
          have hj10 : aahJ r2 ≤ 1000 := by cases r2 <;> simp [aahJ]
          cases refl with
          | false =>
            have ha := aah_credit_ineq r2 (p := pX) (z := pZ) (r := rXZ) (by rw [hpX_eq]; exact hpX01.1) (by rw [hpX_eq]; exact hpX01.2) hpZ01.1 hpZ01.2 hfkg1 hfkg2 hfkg3
              (fun s hs => by cases r2 <;> simp [roleFair] at hs <;> exact hpZ_eq)
            have hLo' : eLo = rXZ + ((aahB r2 : Rat) / 1000) * (1 - pX - pZ + rXZ) + ((aahL r2 : Rat) / 1000) * (pX - rXZ) + ((aahJ r2 : Rat) / 1000) * (pZ - rXZ) := by
              dsimp only [eLo, bLoH, pX, pZ, rXZ]; rw [heLo_eq]
              simp only [aahLoFn, ho1, unifE_thresh hb10, unifE_thresh hl10, unifE_thresh hj10]; grind
            have hHi' : eHi = 1 - (1 - pX - pZ + rXZ) + ((aahA r2 : Rat) / 1000) * (1 - pX - pZ + rXZ) := by
              dsimp only [eHi, bHiH, pX, pZ, rXZ]; rw [heHi_eq]
              simp only [aahHiFn, ho1, unifE_thresh ha10]; grind
            have hSec' : expProd (coupledLaw t pinned) (fun q => indBool (secH q)) = eHi - (1 - (aahL r2 : Rat) / 1000) * (pX - rXZ) := by
              rw [hHi']; dsimp only [secH, bLoH, bHiH, pX, pZ, rXZ]; rw [heSec_eq]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, aahLoFn, aahHiFn, ho1, unifE_thresh ha10, unifE_thresh hl10]; grind
            have heb : expProd (coupledLaw t pinned) bkH = 2 * eHi + (roleDeg r2 - 1) * expProd (coupledLaw t pinned) (fun q => indBool (secH q)) := by
              simp only [bkH, Bool.false_eq_true, ↓reduceIte, expProd_add, expProd_mul_left]; rfl
            rw [hold, heb, hSec', hLo', hHi']; simp only [Bool.false_eq_true, ↓reduceIte] at *; grind
          | true =>
            let p' := 1 - pX; let z' := 1 - pZ; let r' := 1 - pX - pZ + rXZ
            have hpX0 : 0 ≤ pX := by rw [hpX_eq]; exact hpX01.1
            have hpX1 : pX ≤ 1 := by rw [hpX_eq]; exact hpX01.2
            have ha := aah_credit_ineq r2 (p := p') (z := z') (r := r')
              (by dsimp only [p']; grind) (by dsimp only [p']; grind)
              (by dsimp only [z']; grind) (by dsimp only [z']; grind)
              (by dsimp only [p', z', r']; grind) (by dsimp only [p', r']; grind) (by dsimp only [z', r']; grind)
              (fun s hs => by cases r2 <;> simp [roleFair] at hs <;> (dsimp only [z']; rw [hpZ_eq]; grind))
            have h1Lo : 1 - eLo = 1 - (1 - p' - z' + r') + ((aahA r2 : Rat) / 1000) * (1 - p' - z' + r') := by
              dsimp only [eLo, bLoH, p', z', r', pX, pZ, rXZ]; rw [heLo_eq]
              simp only [aahLoFn, hz0, unifE_thresh (Nat.sub_le 1000 (aahA r2)), rat_natCast_sub ha10]; grind
            have h1Hi : 1 - eHi = r' + ((aahB r2 : Rat) / 1000) * (1 - p' - z' + r') + ((aahL r2 : Rat) / 1000) * (p' - r') + ((aahJ r2 : Rat) / 1000) * (z' - r') := by
              dsimp only [eHi, bHiH, p', z', r', pX, pZ, rXZ]; rw [heHi_eq]
              simp only [aahHiFn, hz0, unifE_thresh (Nat.sub_le 1000 (aahB r2)), unifE_thresh (Nat.sub_le 1000 (aahL r2)),
                unifE_thresh (Nat.sub_le 1000 (aahJ r2)), rat_natCast_sub hb10, rat_natCast_sub hl10, rat_natCast_sub hj10]; grind
            have h1Sec : 1 - expProd (coupledLaw t pinned) (fun q => indBool (secH q)) = (1 - eLo) - (1 - (aahL r2 : Rat) / 1000) * (p' - r') := by
              rw [h1Lo]; dsimp only [secH, bLoH, bHiH, p', z', r', pX, pZ, rXZ]; rw [heSec_eq]
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, aahLoFn, aahHiFn, hz0,
                unifE_thresh (Nat.sub_le 1000 (aahA r2)), unifE_thresh (Nat.sub_le 1000 (aahL r2)), rat_natCast_sub ha10, rat_natCast_sub hl10]; grind
            have heLo01 : 0 ≤ 1 - eLo ∧ 1 - eLo ≤ 1 := by
              have h1 := expProd_nonneg (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bLoH q)) (fun q => (indBool_01 _).1)
              have h2 := expProd_mono (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bLoH q)) (fun _ => 1) (fun q => (indBool_01 _).2)
              rw [expProd_const _ hp 1] at h2; grind
            have heHi01 : 0 ≤ 1 - eHi ∧ 1 - eHi ≤ 1 := by
              have h1 := expProd_nonneg (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bHiH q)) (fun q => (indBool_01 _).1)
              have h2 := expProd_mono (coupledLaw t pinned) (fun j => (hp j).1) (fun q => indBool (bHiH q)) (fun _ => 1) (fun q => (indBool_01 _).2)
              rw [expProd_const _ hp 1] at h2; grind
            have hsymLo : h eLo = h (1 - eLo) := by have := h_symm heLo01.1 heLo01.2; rwa [show 1 - (1 - eLo) = eLo by grind] at this
            have hsymHi : h eHi = h (1 - eHi) := by have := h_symm heHi01.1 heHi01.2; rwa [show 1 - (1 - eHi) = eHi by grind] at this
            have heb : expProd (coupledLaw t pinned) bkH = 2 * (1 - eLo) + (roleDeg r2 - 1) * (1 - expProd (coupledLaw t pinned) (fun q => indBool (secH q))) := by
              simp only [bkH, ↓reduceIte, expProd_add, expProd_sub, expProd_mul_left, expProd_const _ hp 1]; rfl
            rw [hold, heb, h1Sec, hsymLo, hsymHi, h1Lo, h1Hi]; simp only [↓reduceIte] at *; grind)
    simp only [sumListRat, Rat.add_zero] at hact; simp only [↓reduceIte]; clear hmatch; grind

end SplitPriceStepRole
