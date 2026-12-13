module

public import SplitPriceTerminal

/-!
# `SplitPriceCoupledEval`: Coupled Evaluation, Uniform Split & Universal Local Stability

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides the uniform expectation identities (`unifE_thresh`, `unifE_revSeed`),
coupled FKG association on `Fin S → Fin 1999`, the 1- and 2-bit conditional
expectation split formulas (`expProd_coupled_split1`, `expProd_coupled_split2`),
and the universal perturbation lemma `local_step_stability` covering every active
transition rule (both pinned and unpinned cases) in one theorem.
-/

@[expose] public section

namespace SplitPriceCoupledEval

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceRules
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### Part 1: Nonnegativity of `G` and `wireCredit` -/

theorem G_nonneg {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G p := by
  have hh := h_nonneg hp0 hp1
  have hV : V = 1400002 / 1000000 := by unfold V SplitPriceCert.Vn SplitPriceCert.Vd; grind
  have hsym := s_symm (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide)
  rw [show (1 : Rat) - 0 = 1 by grind] at hsym
  have hs1 := s_lipschitz (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide) (show (0 : Rat) ≤ 1 by decide) (show (1 : Rat) ≤ 1 by decide)
  have hs3 := s_lipschitz (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide) hp0 hp1
  have habs : ∀ a b : Rat, a.abs ≤ b → -b ≤ a ∧ a ≤ b := fun a b h => by unfold Rat.abs at h; split at h <;> grind
  have h1 := habs _ _ hs1; have h3 := habs _ _ hs3
  have ha1 : (0 - 1 : Rat).abs = 1 := by unfold Rat.abs; split <;> grind
  have ha3 : (0 - p).abs = p := by unfold Rat.abs; split <;> grind
  rw [ha1] at h1; rw [ha3] at h3
  have hs0_bound : -1 / 2 ≤ s 0 ∧ s 0 ≤ 1 / 2 := by generalize s 0 = s0 at hsym h1; generalize s 1 = s1 at hsym h1; grind
  have hsp_ge : -(1 : Rat) ≤ s p := by
    have hs_half := s_symm (show (0 : Rat) ≤ 1 / 2 by grind) (show (1 / 2 : Rat) ≤ 1 by grind)
    rw [show (1 : Rat) - 1 / 2 = 1 / 2 by grind] at hs_half
    have hs_mid : s (1 / 2) = 0 := by generalize s (1 / 2) = sm at hs_half; grind
    have hsl := s_lipschitz (show (0 : Rat) ≤ 1 / 2 by grind) (show (1 / 2 : Rat) ≤ 1 by grind) hp0 hp1
    have h4 := habs _ _ hsl
    have ha4 : (1 / 2 - p).abs ≤ 1 / 2 := by unfold Rat.abs; split <;> grind
    generalize s (1 / 2) = sm at hs_mid h4; generalize s p = sp at h4 ⊢; grind
  change 0 ≤ (V + 1 + h p) / 2 + s p
  generalize h p = hp at hh ⊢; generalize s p = sp at hsp_ge ⊢; grind

theorem wireCredit_nonneg {n S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (ws : WireState n S) : 0 ≤ wireCredit law ws := by
  have hV : V = 1400002 / 1000000 := by unfold V SplitPriceCert.Vn SplitPriceCert.Vd; grind
  have hB : B = 1882990 / 1000000 := by unfold B SplitPriceCert.Bn SplitPriceCert.Vd; grind
  have hC : C = 2567980 / 1000000 := by unfold C SplitPriceCert.Cn SplitPriceCert.Vd; grind
  have hD : Ddisc = 25000 / 1000000 := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  cases ws with
  | F | Pl _ | Pu _ => simp only [wireCredit, hV]; grind
  | H1 _ | L1 _ => simp only [wireCredit, hB]; grind
  | H1p _ | L1p _ => simp only [wireCredit, hB, hD]; grind
  | H2 _ | L2 _ => simp only [wireCredit, hC]; grind
  | A g => have hb := expProd_indBool_bounds hprob g; exact G_nonneg hb.1 hb.2
  | Abar g => have hb := expProd_indBool_bounds hprob g; exact G_nonneg (by grind) (by grind)
  | Pool b => have hb := expProd_indBool_bounds hprob b; exact h_nonneg hb.1 hb.2

/-! ### Part 2: Uniform Expectations on `Fin 1000` -/

def unifE (φ : Fin 1000 → Rat) : Rat := sumFinRat (fun u : Fin 1000 => unifLaw u * φ u)

theorem unifE_const (c : Rat) : unifE (fun _ => c) = c := by
  unfold unifE; rw [sumFinRat_congr _ (fun u => c * unifLaw u) (fun u => by grind)]
  rw [sumFinRat_mul_left, unifLaw_isProb.2]; grind

theorem unifE_add (f g : Fin 1000 → Rat) : unifE (fun u => f u + g u) = unifE f + unifE g := by
  unfold unifE
  rw [sumFinRat_congr _ (fun u => unifLaw u * f u + unifLaw u * g u) (fun u => by grind), sumFinRat_add]

theorem unifE_sub (f g : Fin 1000 → Rat) : unifE (fun u => f u - g u) = unifE f - unifE g := by
  unfold unifE
  rw [sumFinRat_congr _ (fun u => unifLaw u * f u - unifLaw u * g u) (fun u => by grind), sumFinRat_sub]

theorem unifE_mul_left (c : Rat) (f : Fin 1000 → Rat) : unifE (fun u => c * f u) = c * unifE f := by
  unfold unifE
  rw [sumFinRat_congr _ (fun u => c * (unifLaw u * f u)) (fun u => by grind), sumFinRat_mul_left]

theorem unifE_thresh {a : Nat} (ha : a ≤ 1000) :
    unifE (fun u => indBool (thresh a u)) = (a : Rat) / 1000 := by
  unfold unifE; rw [sumFinRat_eq_sumPrefix]
  have hsp : ∀ k, k ≤ 1000 →
      sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * indBool (thresh a ⟨m, h⟩) else 0) k =
      (((if 1000 - a ≤ k then k - (1000 - a) else 0 : Nat) : Rat)) / 1000 := by
    intro k; induction k with
    | zero => intro _; simp [sumPrefix]; grind
    | succ m ih =>
      intro hm; simp only [sumPrefix]; rw [ih (by omega)]
      simp only [show m < 1000 by omega, ↓reduceDIte, unifLaw, thresh, indBool]
      by_cases h1 : 1000 - a ≤ m
      · have h2 : 1000 - a ≤ m + 1 := by omega
        have heq : m + 1 - (1000 - a) = (m - (1000 - a)) + 1 := by omega
        simp only [h1, h2, ↓reduceIte, decide_true, heq, Rat.natCast_add]; grind
      · by_cases h2 : 1000 - a ≤ m + 1
        · have heq : m + 1 - (1000 - a) = 0 := by omega
          simp only [h1, h2, ↓reduceIte, decide_false, heq]; grind
        · simp only [h1, h2, ↓reduceIte, decide_false]; grind
  rw [hsp 1000 (Nat.le_refl _)]
  have h1 : 1000 - a ≤ 1000 := by omega
  have h2 : 1000 - (1000 - a) = a := by omega
  simp [h1, h2]

theorem unifE_revSeed (φ : Fin 1000 → Rat) : unifE (fun u => φ (revSeed u)) = unifE φ := by
  unfold unifE; rw [sumFinRat_eq_sumPrefix, sumFinRat_eq_sumPrefix]
  have hrev : ∀ k, k ≤ 1000 →
      sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ (revSeed ⟨m, h⟩) else 0) k +
      sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ ⟨m, h⟩ else 0) (1000 - k) =
      sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ ⟨m, h⟩ else 0) 1000 := by
    intro k; induction k with
    | zero => intro _; rw [show sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ (revSeed ⟨m, h⟩) else 0) 0 = 0 from rfl]; simp only [Nat.sub_zero]; grind
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have heq : 1000 - m = (1000 - (m + 1)) + 1 := by omega
      rw [heq] at hprev
      have hstep2 : sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ ⟨m, h⟩ else 0) (1000 - (m + 1) + 1) =
          sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ ⟨m, h⟩ else 0) (1000 - (m + 1)) +
          (if h : 1000 - (m + 1) < 1000 then unifLaw ⟨1000 - (m + 1), h⟩ * φ ⟨1000 - (m + 1), h⟩ else 0) := rfl
      rw [hstep2] at hprev
      have hstep : sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ (revSeed ⟨m, h⟩) else 0) (m + 1) =
          sumPrefix (fun m => if h : m < 1000 then unifLaw ⟨m, h⟩ * φ (revSeed ⟨m, h⟩) else 0) m +
          (if h : m < 1000 then unifLaw ⟨m, h⟩ * φ (revSeed ⟨m, h⟩) else 0) := rfl
      rw [hstep]
      have hm1 : m < 1000 := by omega
      have hm2 : 1000 - (m + 1) < 1000 := by omega
      have hfin : revSeed ⟨m, hm1⟩ = ⟨1000 - (m + 1), hm2⟩ := Fin.ext (by simp only [revSeed]; omega)
      simp only [hm1, hm2, ↓reduceDIte, unifLaw, hfin] at hprev ⊢; grind
  have h := hrev 1000 (Nat.le_refl _)
  rw [Nat.sub_self] at h
  change _ + 0 = _ at h; grind

/-! ### Part 3: Coupled Monotonicity, FKG Association, and Conditional Split Formulas -/

theorem monoFin_projX_obs {S : Nat} {b : Obs S} (hb : MonoObs b) :
    MonoFin (fun q : Fin S → Fin 1999 => indBool (b (projX q))) := by
  intro q1 q2 hle
  exact monoObs_to_monoFin hb (projX q1) (projX q2) (fun i => qX_mono (hle i))

theorem monoFin_projU_thresh {S : Nat} (s : Fin S) (a : Nat) :
    MonoFin (fun q : Fin S → Fin 1999 => indBool (thresh a (projU q s))) := by
  intro q1 q2 hle; exact thresh_mono a (qU_mono (hle s))

theorem coupled_fkg_bool {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    {A B : (Fin S → Fin 1999) → Bool}
    (hA : MonoFin (fun q => indBool (A q))) (hB : MonoFin (fun q => indBool (B q))) :
    let μ := coupledLaw t pinned
    expProd μ (fun q => indBool (A q)) * expProd μ (fun q => indBool (B q)) ≤
      expProd μ (fun q => indBool (A q && B q)) ∧
    expProd μ (fun q => indBool (A q && B q)) ≤ expProd μ (fun q => indBool (A q)) ∧
    expProd μ (fun q => indBool (A q && B q)) ≤ expProd μ (fun q => indBool (B q)) := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have hprod : (fun q => indBool (A q) * indBool (B q)) = (fun q => indBool (A q && B q)) := by
    funext q; cases A q <;> cases B q <;> simp [indBool]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hprod]; exact expProd_fkg _ hp _ _ hA hB
  · exact expProd_mono _ (fun j => (hp j).1) _ _ (fun q => by cases A q <;> cases B q <;> decide)
  · exact expProd_mono _ (fun j => (hp j).1) _ _ (fun q => by cases A q <;> cases B q <;> decide)

theorem coupled_unpinned_indep {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {s : Fin S} (hs : pinned s = false)
    (φ : Fin 1000 → Rat) (g : (Fin S → Fin 1999) → Rat) (hg : ∀ q v, g (setCoord q s v) = g q) :
    expProd (coupledLaw t pinned) (fun q => φ (projU q s) * g q) =
      unifE φ * expProd (coupledLaw t pinned) g := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have h := expProd_coord_indep (coupledLaw t pinned) hp s (fun x => φ (qU x)) g hg
  simp only [projU] at *; rw [h]; unfold coupledLaw; rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [qU_marginal t φ]; rfl

theorem coupled_split1 {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {s : Fin S} (hs : pinned s = false)
    (A : (Fin S → Fin 1999) → Bool) (hA : ∀ q v, A (setCoord q s v) = A q)
    (F : Bool → Fin 1000 → Rat) :
    let μ := coupledLaw t pinned
    let p := expProd μ (fun q => indBool (A q))
    expProd μ (fun q => F (A q) (projU q s)) = unifE (F false) * (1 - p) + unifE (F true) * p := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have hdec : (fun q => F (A q) (projU q s)) =
      (fun q => F false (projU q s) * (1 - indBool (A q)) + F true (projU q s) * indBool (A q)) := by
    funext q; cases A q <;> simp [indBool] <;> grind
  dsimp only; rw [hdec, expProd_add]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F false) (fun q => 1 - indBool (A q)) (fun q v => by rw [hA])]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F true) (fun q => indBool (A q)) (fun q v => by rw [hA])]
  rw [expProd_sub, expProd_const _ hp 1]

theorem coupled_split2 {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {s : Fin S} (hs : pinned s = false)
    (A B : (Fin S → Fin 1999) → Bool)
    (hA : ∀ q v, A (setCoord q s v) = A q) (hB : ∀ q v, B (setCoord q s v) = B q)
    (F : Bool → Bool → Fin 1000 → Rat) :
    let μ := coupledLaw t pinned
    let p := expProd μ (fun q => indBool (A q))
    let z := expProd μ (fun q => indBool (B q))
    let r := expProd μ (fun q => indBool (A q && B q))
    expProd μ (fun q => F (A q) (B q) (projU q s)) =
      unifE (F false false) * (1 - p - z + r) + unifE (F true false) * (p - r) +
      unifE (F false true) * (z - r) + unifE (F true true) * r := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  let i00 : (Fin S → Fin 1999) → Rat := fun q => 1 - indBool (A q) - indBool (B q) + indBool (A q && B q)
  let i10 : (Fin S → Fin 1999) → Rat := fun q => indBool (A q) - indBool (A q && B q)
  let i01 : (Fin S → Fin 1999) → Rat := fun q => indBool (B q) - indBool (A q && B q)
  let i11 : (Fin S → Fin 1999) → Rat := fun q => indBool (A q && B q)
  have hdec : (fun q => F (A q) (B q) (projU q s)) =
      (fun q => F false false (projU q s) * i00 q + F true false (projU q s) * i10 q +
                F false true (projU q s) * i01 q + F true true (projU q s) * i11 q) := by
    funext q; dsimp only [i00, i10, i01, i11]; cases A q <;> cases B q <;> simp [indBool] <;> grind
  dsimp only; rw [hdec, expProd_add, expProd_add, expProd_add]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F false false) i00 (fun q v => by simp [i00, hA, hB])]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F true false) i10 (fun q v => by simp [i10, hA, hB])]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F false true) i01 (fun q v => by simp [i01, hA, hB])]
  rw [coupled_unpinned_indep ht0 ht1 pinned hs (F true true) i11 (fun q v => by simp [i11, hA, hB])]
  have e00 : expProd (coupledLaw t pinned) i00 = 1 - expProd (coupledLaw t pinned) (fun q => indBool (A q)) -
      expProd (coupledLaw t pinned) (fun q => indBool (B q)) + expProd (coupledLaw t pinned) (fun q => indBool (A q && B q)) := by
    simp only [i00, expProd_add, expProd_sub, expProd_const _ hp 1]
  have e10 : expProd (coupledLaw t pinned) i10 = expProd (coupledLaw t pinned) (fun q => indBool (A q)) -
      expProd (coupledLaw t pinned) (fun q => indBool (A q && B q)) := by simp only [i10, expProd_sub]
  have e01 : expProd (coupledLaw t pinned) i01 = expProd (coupledLaw t pinned) (fun q => indBool (B q)) -
      expProd (coupledLaw t pinned) (fun q => indBool (A q && B q)) := by simp only [i01, expProd_sub]
  rw [e00, e10, e01]

theorem coupled_fair_marginal {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {s : Fin S} (hs : pinned s = false) :
    expProd (coupledLaw t pinned) (fun q => indBool (thresh 500 (projU q s))) = 1 / 2 := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have h := coupled_unpinned_indep ht0 ht1 pinned hs (fun u => indBool (thresh 500 u)) (fun _ => 1) (fun _ _ => rfl)
  simp only [Rat.mul_one, expProd_const _ hp 1] at h; rw [h, unifE_thresh (by decide)]; grind

theorem coupled_two_fair_indep {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {s1 s2 : Fin S} (hne : s1 ≠ s2) (h1 : pinned s1 = false) (h2 : pinned s2 = false) :
    expProd (coupledLaw t pinned) (fun q => indBool (thresh 500 (projU q s1) && thresh 500 (projU q s2))) = 1 / 4 := by
  have hprod : (fun q : Fin S → Fin 1999 => indBool (thresh 500 (projU q s1) && thresh 500 (projU q s2))) =
      (fun q => indBool (thresh 500 (projU q s1)) * indBool (thresh 500 (projU q s2))) := by
    funext q; cases thresh 500 (projU q s1) <;> cases thresh 500 (projU q s2) <;> simp [indBool]
  rw [hprod]
  rw [coupled_unpinned_indep ht0 ht1 pinned h1 (fun u => indBool (thresh 500 u))
      (fun q => indBool (thresh 500 (projU q s2))) (fun q v => by simp [projU, setCoord, Ne.symm hne])]
  rw [unifE_thresh (by decide), coupled_fair_marginal ht0 ht1 pinned h2]; grind

theorem coupled_thresh_diff_le {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) {j : Fin S} (hj : pinned j = false) {a : Nat} (ha : a ≤ 1000) :
    expProd (coupledLaw t pinned) (fun q => indBool (thresh a (projU q j) != thresh a (projX q j))) ≤ t := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  simp only [projU, projX]
  rw [expProd_marginal_coord (coupledLaw t pinned) hp j (fun x => indBool (thresh a (qU x) != thresh a (qX x)))]
  unfold coupledLaw; rw [hj]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact qThresh_diff_le ht0 ht1 ha

/-! ### Part 4: Universal Local Stability Bound for Active Transitions -/

def pinInd {S : Nat} (pinned : Fin S → Bool) (s : Fin S) : Rat := indBool (pinned s)
def pinIndOpt {S : Nat} (pinned : Fin S → Bool) : Option (Fin S) → Rat
  | none => 0
  | some s => indBool (pinned s)

theorem coupled_bool_diff_le {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) (bad : (Fin S → Fin 1999) → Rat)
    (hbad_nn : ∀ q, 0 ≤ bad q)
    (f g : (Fin S → Fin 1999) → Bool)
    (hfg : ∀ q, f q ≠ g q → 1 ≤ bad q) :
    (expProd (coupledLaw t pinned) (fun q => indBool (f q)) -
     expProd (coupledLaw t pinned) (fun q => indBool (g q))).abs ≤
      expProd (coupledLaw t pinned) bad := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  have h1 : expProd (coupledLaw t pinned) (fun q => indBool (f q)) -
      expProd (coupledLaw t pinned) (fun q => indBool (g q)) ≤ expProd (coupledLaw t pinned) bad := by
    rw [← expProd_sub]
    refine expProd_mono _ (fun j => (hp j).1) _ _ fun q => ?_
    by_cases heq : f q = g q
    · rw [heq]; have := hbad_nn q; grind
    · have := hfg q heq; cases f q <;> cases g q <;> simp [indBool] <;> grind
  have h2 : expProd (coupledLaw t pinned) (fun q => indBool (g q)) -
      expProd (coupledLaw t pinned) (fun q => indBool (f q)) ≤ expProd (coupledLaw t pinned) bad := by
    rw [← expProd_sub]
    refine expProd_mono _ (fun j => (hp j).1) _ _ fun q => ?_
    by_cases heq : f q = g q
    · rw [heq]; have := hbad_nn q; grind
    · have := hfg q heq; cases f q <;> cases g q <;> simp [indBool] <;> grind
  unfold Rat.abs; split <;> grind

theorem coupled_rat_diff_le {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000)
    (pinned : Fin S → Bool) (bad : (Fin S → Fin 1999) → Rat) (M : Rat) (hM : 0 ≤ M)
    (hbad_nn : ∀ q, 0 ≤ bad q)
    (f g : (Fin S → Fin 1999) → Rat)
    (hfg : ∀ q, f q = g q ∨ (g q - f q ≤ M ∧ 1 ≤ bad q)) :
    expProd (coupledLaw t pinned) g - expProd (coupledLaw t pinned) f ≤
      M * expProd (coupledLaw t pinned) bad := by
  have hp := coupledLaw_isProb ht0 ht1 pinned
  rw [← expProd_sub, ← expProd_mul_left]
  refine expProd_mono _ (fun j => (hp j).1) _ _ fun q => ?_
  rcases hfg q with heq | ⟨hbd, hb1⟩
  · rw [heq]; have := rat_mul_nonneg hM (hbad_nn q); grind
  · have := rat_mul_nonneg hM (show 0 ≤ bad q - 1 by grind); grind

theorem bad_sum_le {S : Nat} {t : Rat} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) (pinned : Fin S → Bool)
    (ts : List (Fin S × Nat)) (hlen : ts.length ≤ 6)
    (hok : ∀ p ∈ ts, pinned p.1 = false ∧ p.2 ≤ 1000) :
    expProd (coupledLaw t pinned)
      (fun q => sumListRat (fun p => indBool (thresh p.2 (projU q p.1) != thresh p.2 (projX q p.1))) ts) ≤
      6 * t := by
  have hgo : ∀ l : List (Fin S × Nat), (∀ p ∈ l, pinned p.1 = false ∧ p.2 ≤ 1000) →
      expProd (coupledLaw t pinned)
        (fun q => sumListRat (fun p => indBool (thresh p.2 (projU q p.1) != thresh p.2 (projX q p.1))) l) ≤
      (l.length : Rat) * t := by
    intro l; induction l with
    | nil => intro _; simp [sumListRat, expProd_zero]
    | cons a as ih =>
      intro hok'
      have ha := hok' a (List.mem_cons_self ..)
      have has := ih (fun p hp => hok' p (List.mem_cons_of_mem _ hp))
      have h1 := coupled_thresh_diff_le ht0 ht1 pinned ha.1 ha.2
      simp only [sumListRat, expProd_add, List.length_cons, Rat.natCast_add]; grind
  have h1 := hgo ts hok
  have h2 : (ts.length : Rat) ≤ 6 := Rat.natCast_le_natCast.mpr hlen
  have := rat_mul_nonneg (show 0 ≤ 6 - (ts.length : Rat) by grind) ht0; grind

end SplitPriceCoupledEval
