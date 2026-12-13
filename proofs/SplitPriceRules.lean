module

public import SplitPriceSplineAA
public import SplitPricePinning

/-!
# `SplitPriceRules`: Wire States, Admissibility, and Additive Fuel/Budget Potentials

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines the 12 deferred wire states, monotone/prefix-dependent observables,
additive per-wire credit/unbooked/fuel/fair-guard budget functions, and
pointwise admissibility.
-/

@[expose] public section

namespace SplitPriceRules

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPriceSplineCore SplitPriceSpline1D SplitPriceSpline2D
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

abbrev Obs (S : Nat) := (Fin S → Fin 1000) → Bool

def MonoObs {S : Nat} (b : Obs S) : Prop :=
  ∀ ω1 ω2 : Fin S → Fin 1000, (∀ i, (ω1 i).val ≤ (ω2 i).val) → b ω1 = true → b ω2 = true

def DepsBelow {S : Nat} (k : Nat) (b : Obs S) : Prop :=
  ∀ ω1 ω2 : Fin S → Fin 1000, (∀ i : Fin S, i.val < k → ω1 i = ω2 i) → b ω1 = b ω2

def fairBit {S : Nat} (s : Fin S) : Obs S := fun ω => thresh 500 (ω s)

theorem monoObs_to_monoFin {S : Nat} {b : Obs S} (hb : MonoObs b) :
    MonoFin (fun ω => indBool (b ω)) := by
  intro ω1 ω2 hle; simp only [indBool]
  cases h1 : b ω1
  · cases b ω2 <;> decide
  · rw [hb ω1 ω2 hle h1]; exact Rat.le_refl

theorem monoObs_fairBit {S : Nat} (s : Fin S) : MonoObs (fairBit s) := by
  intro ω1 ω2 hle h1; simp only [fairBit, thresh, decide_eq_true_eq] at h1 ⊢
  exact Nat.le_trans h1 (hle s)

theorem depsBelow_fairBit {S : Nat} {k : Nat} {s : Fin S} (hs : s.val < k) :
    DepsBelow k (fairBit s) :=
  fun ω1 ω2 heq => by simp only [fairBit, heq s hs]

theorem depsBelow_mono {S : Nat} {k1 k2 : Nat} (h : k1 ≤ k2) {b : Obs S} (hb : DepsBelow k1 b) :
    DepsBelow k2 b :=
  fun ω1 ω2 heq => hb ω1 ω2 (fun i hi => heq i (Nat.lt_of_lt_of_le hi h))

theorem monoObs_const {S : Nat} (c : Bool) : MonoObs (S := S) (fun _ => c) := fun _ _ _ h => h
theorem depsBelow_const {S : Nat} (k : Nat) (c : Bool) : DepsBelow (S := S) k (fun _ => c) := fun _ _ _ => rfl

theorem monoObs_and {S : Nat} {a b : Obs S} (ha : MonoObs a) (hb : MonoObs b) :
    MonoObs (fun ω => a ω && b ω) := by
  intro ω1 ω2 hle h; simp only [Bool.and_eq_true] at h ⊢; exact ⟨ha ω1 ω2 hle h.1, hb ω1 ω2 hle h.2⟩

theorem monoObs_or {S : Nat} {a b : Obs S} (ha : MonoObs a) (hb : MonoObs b) :
    MonoObs (fun ω => a ω || b ω) := by
  intro ω1 ω2 hle h; simp only [Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (ha ω1 ω2 hle h1)
  · exact Or.inr (hb ω1 ω2 hle h2)

theorem depsBelow_and {S : Nat} {k : Nat} {a b : Obs S} (ha : DepsBelow k a) (hb : DepsBelow k b) :
    DepsBelow k (fun ω => a ω && b ω) := fun ω1 ω2 heq => by
  dsimp only; rw [ha ω1 ω2 heq, hb ω1 ω2 heq]

theorem depsBelow_or {S : Nat} {k : Nat} {a b : Obs S} (ha : DepsBelow k a) (hb : DepsBelow k b) :
    DepsBelow k (fun ω => a ω || b ω) := fun ω1 ω2 heq => by
  dsimp only; rw [ha ω1 ω2 heq, hb ω1 ω2 heq]

theorem monoObs_thresh {S : Nat} (s : Fin S) (a : Nat) : MonoObs (fun ω => thresh a (ω s)) := by
  intro ω1 ω2 hle h1; simp only [thresh, decide_eq_true_eq] at h1 ⊢; exact Nat.le_trans h1 (hle s)

theorem depsBelow_thresh {S : Nat} {k : Nat} {s : Fin S} (hs : s.val < k) (a : Nat) :
    DepsBelow k (fun ω => thresh a (ω s)) := fun ω1 ω2 heq => by dsimp only; rw [heq s hs]

/-! ### Part 1: The 12 Deferred Wire States and Per-Wire Quantities -/

inductive WireState (n S : Nat) where
  | F
  | Pl (partner : Fin n)
  | Pu (partner : Fin n)
  | H1 (s : Fin S)
  | H1p (s : Fin S)
  | H2 (s : Fin S)
  | L1 (s : Fin S)
  | L1p (s : Fin S)
  | L2 (s : Fin S)
  | A (g : Obs S)
  | Abar (g : Obs S)
  | Pool (b : Obs S)

def WireState.isPool {n S : Nat} : WireState n S → Bool
  | .Pool _ => true
  | _ => false

def wireCredit {n S : Nat} (law : Fin S → Fin 1000 → Rat) : WireState n S → Rat
  | .F => V
  | .Pl _ | .Pu _ => V
  | .H1 _ | .L1 _ => B
  | .H1p _ | .L1p _ => B - Ddisc
  | .H2 _ | .L2 _ => C
  | .A g => G (expProd law (fun ω => indBool (g ω)))
  | .Abar g => G (1 - expProd law (fun ω => indBool (g ω)))
  | .Pool b => h (expProd law (fun ω => indBool (b ω)))

def wireUnbooked {n S : Nat} : WireState n S → Bool → Rat
  | .F, _ => 0
  | .Pl _, b => -(indBool b)
  | .Pu _, b => indBool b
  | .H1 _, b | .H1p _, b => indBool b
  | .H2 _, b => 2 * indBool b
  | .L1 _, b | .L1p _, b => 1 - indBool b
  | .L2 _, b => 2 * (1 - indBool b)
  | .A _, b => indBool b
  | .Abar _, b => 1 - indBool b
  | .Pool _, _ => 0

def wireFuel {n S : Nat} : WireState n S → Nat
  | .F => 10
  | .Pl _ | .Pu _ => 4
  | .H1 _ | .L1 _ => 2
  | .H1p _ | .L1p _ | .H2 _ | .L2 _ | .A _ | .Abar _ => 1
  | .Pool _ => 0

def wireFgBudget {n S : Nat} (s : Fin S) : WireState n S → Nat
  | .H1 s' | .L1 s' => if s' = s then 3 else 0
  | .H1p s' | .L1p s' | .H2 s' | .L2 s' => if s' = s then 1 else 0
  | _ => 0

def WireAdmissible {n S : Nat} (st : Fin n → WireState n S) (ω : Fin S → Fin 1000)
    (y : Fin n → Bool) (w : Fin n) : Prop :=
  match st w with
  | .F => True
  | .Pl p => y w = true → y p = true
  | .Pu p => y p = true → y w = true
  | .H1 s | .H1p s | .H2 s => fairBit s ω = true → y w = true
  | .L1 s | .L1p s | .L2 s => y w = true → fairBit s ω = true
  | .A g => g ω = true → y w = true
  | .Abar g => y w = true → g ω = true
  | .Pool b => y w = b ω

def Admissible {n S : Nat} (st : Fin n → WireState n S) (ω : Fin S → Fin 1000) (y : Fin n → Bool) : Prop :=
  ∀ w : Fin n, WireAdmissible st ω y w

def totalCredit {n S : Nat} (law : Fin S → Fin 1000 → Rat) (st : Fin n → WireState n S) : Rat :=
  sumFinRat (fun w => wireCredit law (st w))

def totalUnbooked {n S : Nat} (st : Fin n → WireState n S) (y : Fin n → Bool) : Rat :=
  sumFinRat (fun w => wireUnbooked (st w) (y w))

def totalFuel {n S : Nat} (st : Fin n → WireState n S) : Nat :=
  (List.finRange n).foldr (fun w acc => wireFuel (st w) + acc) 0

def totalFgBudget {n S : Nat} (st : Fin n → WireState n S) (s : Fin S) : Nat :=
  (List.finRange n).foldr (fun w acc => wireFgBudget s (st w) + acc) 0

/-! ### Part 2: Structural Validity and Uniform Bounds -/

structure StateValid {n S : Nat} (k : Nat) (st : Fin n → WireState n S) : Prop where
  pair_l : ∀ w p, st w = .Pl p → p ≠ w ∧ st p = .Pu w
  pair_u : ∀ w p, st w = .Pu p → p ≠ w ∧ st p = .Pl w
  fg_lt : ∀ w, match st w with
    | .H1 s | .H1p s | .H2 s | .L1 s | .L1p s | .L2 s => s.val < k
    | _ => True
  obs_ok : ∀ w, match st w with
    | .A g | .Abar g | .Pool g => MonoObs g ∧ DepsBelow k g
    | _ => True

theorem expProd_indBool_bounds {S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (b : Obs S) : 0 ≤ expProd law (fun ω => indBool (b ω)) ∧ expProd law (fun ω => indBool (b ω)) ≤ 1 := by
  have hnn := fun j => (hprob j).1
  refine ⟨expProd_nonneg law hnn _ (fun ω => by cases b ω <;> decide), ?_⟩
  have h := expProd_mono law hnn (fun ω => indBool (b ω)) (fun _ => 1) (fun ω => by cases b ω <;> decide)
  rwa [expProd_const law hprob 1] at h

theorem h_le_32 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : h p ≤ 32 := by
  have he := h_env hp0 hp1
  have hpq : p * (1 - p) ≤ 1 / 4 := by
    by_cases hle : p ≤ 1 / 2
    · have := rat_mul_nonneg (show 0 ≤ 1 / 2 - p by grind) (show 0 ≤ 1 / 2 - p by grind); grind
    · have := rat_mul_nonneg (show 0 ≤ p - 1 / 2 by grind) (show 0 ≤ p - 1 / 2 by grind); grind
  grind

theorem G_le_35 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : G p ≤ 35 := by
  have hh := h_le_32 hp0 hp1
  have hV : V = 1400002 / 1000000 := by unfold V SplitPriceCert.Vn SplitPriceCert.Vd; grind
  have hsym := s_symm (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide)
  rw [show (1 : Rat) - 0 = 1 by grind] at hsym
  have hs1 := s_lipschitz (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide) (show (0 : Rat) ≤ 1 by decide) (show (1 : Rat) ≤ 1 by decide)
  have hs3 := s_lipschitz (show (0 : Rat) ≤ 0 by decide) (show (0 : Rat) ≤ 1 by decide) hp0 hp1
  have habs : ∀ a b : Rat, a.abs ≤ b → -b ≤ a ∧ a ≤ b := fun a b h => by
    unfold Rat.abs at h; split at h <;> grind
  have h1 := habs _ _ hs1; have h3 := habs _ _ hs3
  have ha1 : (0 - 1 : Rat).abs = 1 := by unfold Rat.abs; split <;> grind
  have ha3 : (0 - p).abs = p := by unfold Rat.abs; split <;> grind
  rw [ha1] at h1; rw [ha3] at h3
  change (V + 1 + h p) / 2 + s p ≤ 35
  generalize s 0 = s0 at hsym h1 h3; generalize s 1 = s1 at hsym h1
  generalize s p = sp at h3 ⊢; generalize h p = hp at hh ⊢; grind

theorem wireCredit_le_35 {n S : Nat} {law : Fin S → Fin 1000 → Rat} (hprob : ∀ j, IsProb (law j))
    (ws : WireState n S) : wireCredit law ws ≤ 35 := by
  have hV : V = 1400002 / 1000000 := by unfold V SplitPriceCert.Vn SplitPriceCert.Vd; grind
  have hB : B = 1882990 / 1000000 := by unfold B SplitPriceCert.Bn SplitPriceCert.Vd; grind
  have hC : C = 2567980 / 1000000 := by unfold C SplitPriceCert.Cn SplitPriceCert.Vd; grind
  have hD : Ddisc = 25000 / 1000000 := by unfold Ddisc SplitPriceCert.Dn SplitPriceCert.Vd; grind
  cases ws with
  | F | Pl _ | Pu _ => simp only [wireCredit, hV]; grind
  | H1 _ | L1 _ => simp only [wireCredit, hB]; grind
  | H1p _ | L1p _ => simp only [wireCredit, hB, hD]; grind
  | H2 _ | L2 _ => simp only [wireCredit, hC]; grind
  | A g => have hb := expProd_indBool_bounds hprob g; exact G_le_35 hb.1 hb.2
  | Abar g => have hb := expProd_indBool_bounds hprob g; exact G_le_35 (by grind) (by grind)
  | Pool b =>
    have hb := expProd_indBool_bounds hprob b
    have hh := h_le_32 hb.1 hb.2
    simp only [wireCredit]; grind

theorem wireUnbooked_bounds {n S : Nat} (ws : WireState n S) (b : Bool) :
    -1 ≤ wireUnbooked ws b ∧ wireUnbooked ws b ≤ 2 := by
  cases ws <;> cases b <;> simp [wireUnbooked, indBool] <;> grind

end SplitPriceRules
