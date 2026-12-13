module

public import SplitPriceProb

/-!
# `SplitPriceHyper`: Pure-Rational Hypercontractivity and `L^{4/3} → L^2` Duality

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero square roots).
Proves on any finite product space `Fin S → Fin M` with per-coordinate probability laws `μ`
whose nonzero atoms have mass `≥ 1 / 2025` (covering both `tiltLaw t` for `t ≤ 1/2000` and `pinLaw`):
1. `noiseOp_self_adjoint`: `E[f * T g] = E[(T f) * g]`
2. `noiseOp_hyper`: `E[(T u)^4] ≤ (E[u^2])^2` for `ρ = 1 / 180`
3. `noiseOp_duality`: `(E[(T u)^2])^2 ≤ (E[|u|])^3` for any `u` with `|u| ≤ 1`
-/

@[expose] public section

namespace SplitPriceHyper

open SplinePotential ButterflyBarrierLB SplitPriceProb

def rho : Rat := 1 / 180
abbrev sq (x : Rat) : Rat := x * x
abbrev q4 (x : Rat) : Rat := sq (sq x)

/-- Noise operator `T = ∏_i (E_i + ρ D_i)` on `Fin S → Fin M`. -/
def noiseOp {M : Nat} : {S : Nat} → (Fin S → (Fin M → Rat)) → Rat →
    ((Fin S → Fin M) → Rat) → ((Fin S → Fin M) → Rat)
  | 0, _, _, f => f
  | _ + 1, μ, r, f => fun ω =>
      let g : Fin M → Rat := fun x => noiseOp (tailFin μ) r (fun y => f (consFin x y)) (tailFin ω)
      let avg := sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * g x)
      avg + r * (g (ω ⟨0, Nat.succ_pos _⟩) - avg)

private theorem tailFin_consFin {M k : Nat} (x : Fin M) (y : Fin k → Fin M) :
    tailFin (consFin x y) = y := by funext i; simp [tailFin, consFin]

private theorem consFin_zero {M k : Nat} (x : Fin M) (y : Fin k → Fin M) :
    consFin x y ⟨0, Nat.succ_pos _⟩ = x := by simp [consFin]

theorem expProd_succ_swap {M k : Nat} (μ : Fin (k + 1) → (Fin M → Rat))
    (hμ : ∀ i, IsProb (μ i)) (f : (Fin (k + 1) → Fin M) → Rat) :
    expProd μ f = expProd (tailFin μ) (fun y => sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * f (consFin x y))) := by
  have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
  rw [expProd_sumFin (tailFin μ) htail]
  simp only [expProd]
  apply sumFinRat_congr; intro x; exact (expProd_mul_left _ _ _).symm

private theorem prod_bilinear_exp {M k : Nat} (μ : Fin k → (Fin M → Rat)) (hμ : ∀ j, IsProb (μ j))
    (p : Fin M → Rat) (A B : Fin M → (Fin k → Fin M) → Rat) :
    expProd μ (fun y => sumFinRat (fun x => p x * A x y) * sumFinRat (fun z => p z * B z y)) =
    sumFinRat (fun x => sumFinRat (fun z => (p x * p z) * expProd μ (fun y => A x y * B z y))) := by
  have hrew : ∀ y, sumFinRat (fun x => p x * A x y) * sumFinRat (fun z => p z * B z y) =
      sumFinRat (fun x => sumFinRat (fun z => (p x * p z) * (A x y * B z y))) := fun y => by
    rw [← sumFinRat_mul_right]; apply sumFinRat_congr; intro x
    rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro z; grind
  rw [expProd_congr _ _ _ hrew, expProd_sumFin _ hμ]
  apply sumFinRat_congr; intro x
  rw [expProd_sumFin _ hμ]; apply sumFinRat_congr; intro z; exact expProd_mul_left _ _ _

theorem noiseOp_self_adjoint {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (r : Rat) (f g : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => f ω * noiseOp μ r g ω) =
    expProd μ (fun ω => noiseOp μ r f ω * g ω) := by
  induction S with
  | zero => simp [expProd, noiseOp]
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    let p := μ ⟨0, Nat.succ_pos _⟩
    let Tf : Fin M → (Fin k → Fin M) → Rat := fun x => noiseOp (tailFin μ) r (fun y => f (consFin x y))
    let Tg : Fin M → (Fin k → Fin M) → Rat := fun x => noiseOp (tailFin μ) r (fun y => g (consFin x y))
    have h1 : ∀ (a b : Fin M → Rat),
        sumFinRat (fun x => p x * (a x * (sumFinRat (fun z => p z * b z) + r * (b x - sumFinRat (fun z => p z * b z))))) =
        (1 - r) * (sumFinRat (fun x => p x * a x) * sumFinRat (fun z => p z * b z)) +
        r * sumFinRat (fun x => p x * (a x * b x)) := fun a b => by
      let B := sumFinRat (fun z => p z * b z)
      rw [sumFinRat_congr _ (fun x => ((1 - r) * B) * (p x * a x) + r * (p x * (a x * b x))) (fun x => by grind),
          sumFinRat_add, sumFinRat_mul_left, sumFinRat_mul_left]; grind
    have hL : expProd μ (fun ω => f ω * noiseOp μ r g ω) =
        (1 - r) * expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * f (consFin x y)) * sumFinRat (fun z => p z * Tg z y)) +
        r * expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * (f (consFin x y) * Tg x y))) := by
      rw [expProd_succ_swap μ hμ, ← expProd_mul_left, ← expProd_mul_left, ← expProd_add]
      apply expProd_congr; intro y
      rw [sumFinRat_congr _ (fun x => p x * (f (consFin x y) *
            (sumFinRat (fun z => p z * Tg z y) + r * (Tg x y - sumFinRat (fun z => p z * Tg z y)))))
            (fun x => by simp only [noiseOp, tailFin_consFin, consFin_zero, p, Tg])]
      exact h1 (fun x => f (consFin x y)) (fun z => Tg z y)
    have hR : expProd μ (fun ω => noiseOp μ r f ω * g ω) =
        (1 - r) * expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * g (consFin x y)) * sumFinRat (fun z => p z * Tf z y)) +
        r * expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * (g (consFin x y) * Tf x y))) := by
      rw [expProd_succ_swap μ hμ, ← expProd_mul_left, ← expProd_mul_left, ← expProd_add]
      apply expProd_congr; intro y
      rw [sumFinRat_congr _ (fun x => p x * (g (consFin x y) *
            (sumFinRat (fun z => p z * Tf z y) + r * (Tf x y - sumFinRat (fun z => p z * Tf z y)))))
            (fun x => by simp only [noiseOp, tailFin_consFin, consFin_zero, p, Tf]; grind)]
      exact h1 (fun x => g (consFin x y)) (fun z => Tf z y)
    rw [hL, hR, prod_bilinear_exp _ htail, prod_bilinear_exp _ htail]
    have ht1 : sumFinRat (fun x => sumFinRat (fun z => (p x * p z) * expProd (tailFin μ) (fun y => f (consFin x y) * Tg z y))) =
        sumFinRat (fun x => sumFinRat (fun z => (p x * p z) * expProd (tailFin μ) (fun y => g (consFin x y) * Tf z y))) := by
      rw [sumFinRat_swap (fun x z => (p x * p z) * expProd (tailFin μ) (fun y => g (consFin x y) * Tf z y))]
      apply sumFinRat_congr; intro x; apply sumFinRat_congr; intro z
      have hih := ih (tailFin μ) htail (fun y => f (consFin x y)) (fun y => g (consFin z y))
      have hc : expProd (tailFin μ) (fun y => g (consFin z y) * Tf x y) = expProd (tailFin μ) (fun y => Tf x y * g (consFin z y)) :=
        expProd_congr _ _ _ fun y => by grind
      rw [hc, ← hih]; grind
    have ht2 : expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * (f (consFin x y) * Tg x y))) =
        expProd (tailFin μ) (fun y => sumFinRat (fun x => p x * (g (consFin x y) * Tf x y))) := by
      rw [expProd_sumFin _ htail, expProd_sumFin _ htail]
      apply sumFinRat_congr; intro x; rw [expProd_mul_left, expProd_mul_left]; congr 1
      rw [ih (tailFin μ) htail (fun y => f (consFin x y)) (fun y => g (consFin x y))]
      exact expProd_congr _ _ _ fun y => by grind
    rw [ht1, ht2]

/-- Pure-rational 1-coordinate hypercontractivity:
    for `IsProb p` with all nonzero atoms `≥ 1 / 2025` and `ρ = 1 / 180`,
    `E_p[(E_p h + ρ (h - E_p h))^4] ≤ (E_p[h^2])^2`. -/
theorem hyper_one_coord {M : Nat} (p : Fin M → Rat) (hp : IsProb p)
    (hlb : ∀ x, p x = 0 ∨ 1 / 2025 ≤ p x) (h : Fin M → Rat) :
    let a := sumFinRat (fun x => p x * h x)
    sumFinRat (fun x => p x * q4 (a + rho * (h x - a))) ≤
    sq (sumFinRat (fun x => p x * sq (h x))) := by
  intro a
  let b : Fin M → Rat := fun x => h x - a
  let z2 : Rat := sumFinRat (fun x => p x * sq (b x))
  have hb0 : sumFinRat (fun x => p x * b x) = 0 := by
    rw [sumFinRat_congr _ (fun x => p x * h x - a * p x) (fun x => by simp only [b]; grind),
        sumFinRat_sub, sumFinRat_mul_left, hp.2]; grind
  have hz2_nn : 0 ≤ z2 := sumFinRat_nonneg _ fun x => rat_mul_nonneg (hp.1 x) (rat_sq_nonneg _)
  have hvar : sumFinRat (fun x => p x * sq (h x)) = sq a + z2 := by
    rw [sumFinRat_congr _ (fun x => sq a * p x + (2 * a) * (p x * b x) + p x * sq (b x))
          (fun x => by simp only [b, sq]; grind),
        sumFinRat_add, sumFinRat_add, sumFinRat_mul_left, sumFinRat_mul_left, hp.2, hb0]; grind
  have hb4_le : sumFinRat (fun x => p x * q4 (b x)) ≤ 2025 * sq z2 := by
    have hpt : ∀ x, p x * q4 (b x) ≤ (2025 * z2) * (p x * sq (b x)) := fun x => by
      rcases hlb x with h0 | hpos
      · rw [h0]; grind
      · have hle : p x * sq (b x) ≤ z2 := by
          change p x * sq (b x) ≤ sumFinRat (fun y => p y * sq (b y))
          rw [sumFinRat_split_one x (fun y => p y * sq (b y))]
          have hrest : 0 ≤ sumFinRat (fun y => if y = x then 0 else p y * sq (b y)) :=
            sumFinRat_nonneg _ fun y => by
              by_cases hy : y = x
              · simp [hy]
              · simp only [hy, ↓reduceIte]; exact rat_mul_nonneg (hp.1 y) (rat_sq_nonneg _)
          grind
        have hb2 : sq (b x) ≤ 2025 * z2 := by
          have := rat_mul_nonneg (show 0 ≤ p x - 1 / 2025 by grind) (rat_sq_nonneg (b x)); grind
        have hmul := rat_mul_nonneg (rat_mul_nonneg (hp.1 x) (rat_sq_nonneg (b x))) (show 0 ≤ 2025 * z2 - sq (b x) by grind)
        grind
    have hsum := sumFinRat_mono _ _ hpt; rw [sumFinRat_mul_left] at hsum; grind
  have hcubic : ∀ x, q4 (a + rho * b x) ≤
      q4 a + (4 * a * sq a * rho) * b x + (6 * sq rho + 1) * sq a * sq (b x) +
      (q4 rho + 4 * sq (rho * sq rho)) * q4 (b x) := fun x => by
    have hsq := rat_sq_nonneg (a * b x - 2 * (rho * sq rho) * sq (b x))
    grind
  have hsum := sumFinRat_mono (fun x => p x * q4 (a + rho * b x))
    (fun x => q4 a * p x + (4 * a * sq a * rho) * (p x * b x) +
              ((6 * sq rho + 1) * sq a) * (p x * sq (b x)) +
              (q4 rho + 4 * sq (rho * sq rho)) * (p x * q4 (b x)))
    (fun x => by
      have hc := hcubic x
      have := rat_mul_nonneg (hp.1 x) (show 0 ≤ (q4 a + (4 * a * sq a * rho) * b x + (6 * sq rho + 1) * sq a * sq (b x) +
          (q4 rho + 4 * sq (rho * sq rho)) * q4 (b x)) - q4 (a + rho * b x) by grind)
      grind)
  rw [sumFinRat_add, sumFinRat_add, sumFinRat_add, sumFinRat_mul_left, sumFinRat_mul_left,
      sumFinRat_mul_left, sumFinRat_mul_left, hp.2, hb0] at hsum
  have hc1 : 6 * sq rho + 1 ≤ 2 := by unfold rho; grind
  have hc2 : (q4 rho + 4 * sq (rho * sq rho)) * 2025 ≤ 1 := by unfold rho; grind
  have hr_nn : 0 ≤ q4 rho + 4 * sq (rho * sq rho) := by unfold rho; grind
  have ht1 : (6 * sq rho + 1) * sq a * z2 ≤ 2 * sq a * z2 := by
    have := rat_mul_nonneg (show 0 ≤ 2 - (6 * sq rho + 1) by grind) (rat_mul_nonneg (rat_sq_nonneg a) hz2_nn); grind
  have ht2 : (q4 rho + 4 * sq (rho * sq rho)) * sumFinRat (fun x => p x * q4 (b x)) ≤ sq z2 := by
    have h1 := rat_mul_nonneg hr_nn (show 0 ≤ 2025 * sq z2 - sumFinRat (fun x => p x * q4 (b x)) by grind)
    have h2 := rat_mul_nonneg (show 0 ≤ 1 - (q4 rho + 4 * sq (rho * sq rho)) * 2025 by grind) (rat_sq_nonneg z2); grind
  rw [hvar]; grind

theorem le_of_sq_le_sq {x y : Rat} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · exfalso
    have := Rat.mul_lt_mul_of_pos_left (show 0 < x + y by grind) (show 0 < x - y by grind)
    grind

/-- **Multi-Coordinate Hypercontractivity:**
    `E[(T u)^4] ≤ (E[u^2])^2` for `ρ = 1 / 180` on any product space with nonzero atoms `≥ 1/2025`. -/
theorem noiseOp_hyper {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (hlb : ∀ i x, μ i x = 0 ∨ 1 / 2025 ≤ μ i x) (u : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => q4 (noiseOp μ rho u ω)) ≤ sq (expProd μ (fun ω => sq (u ω))) := by
  induction S with
  | zero => simp [expProd, noiseOp, q4, sq]
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    have htlb : ∀ j x, tailFin μ j x = 0 ∨ 1 / 2025 ≤ tailFin μ j x := fun j x => hlb ⟨j.val + 1, by omega⟩ x
    let p := μ ⟨0, Nat.succ_pos _⟩
    let Tu : Fin M → (Fin k → Fin M) → Rat := fun x => noiseOp (tailFin μ) rho (fun y => u (consFin x y))
    let A : Fin M → Rat := fun x => expProd (tailFin μ) (fun y => sq (u (consFin x y)))
    have hA_nn : ∀ x, 0 ≤ A x := fun x => expProd_nonneg _ (fun j => (htail j).1) _ fun y => rat_sq_nonneg _
    have h1 : expProd μ (fun ω => q4 (noiseOp μ rho u ω)) ≤
        expProd (tailFin μ) (fun y => sq (sumFinRat (fun x => p x * sq (Tu x y)))) := by
      rw [expProd_succ_swap μ hμ]
      apply expProd_mono _ (fun j => (htail j).1); intro y
      rw [sumFinRat_congr _ (fun x => p x * q4 (sumFinRat (fun z => p z * Tu z y) +
            rho * (Tu x y - sumFinRat (fun z => p z * Tu z y))))
            (fun x => by simp only [noiseOp, tailFin_consFin, consFin_zero, p, Tu])]
      exact hyper_one_coord p (hμ ⟨0, Nat.succ_pos _⟩) (hlb ⟨0, Nat.succ_pos _⟩) (fun x => Tu x y)
    have h2 : expProd (tailFin μ) (fun y => sq (sumFinRat (fun x => p x * sq (Tu x y)))) ≤
        sq (sumFinRat (fun x => p x * A x)) := by
      rw [show (fun y => sq (sumFinRat (fun x => p x * sq (Tu x y)))) =
            (fun y => sumFinRat (fun x => p x * sq (Tu x y)) * sumFinRat (fun z => p z * sq (Tu z y))) from rfl,
          prod_bilinear_exp _ htail]
      have hrhs : sq (sumFinRat (fun x => p x * A x)) =
          sumFinRat (fun x₁ => sumFinRat (fun x₂ => (p x₁ * p x₂) * (A x₁ * A x₂))) := by
        unfold sq; rw [← sumFinRat_mul_right]; apply sumFinRat_congr; intro x₁
        rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro x₂; grind
      rw [hrhs]; apply sumFinRat_mono; intro x₁; apply sumFinRat_mono; intro x₂
      have hpair : expProd (tailFin μ) (fun y => sq (Tu x₁ y) * sq (Tu x₂ y)) ≤ A x₁ * A x₂ := by
        apply le_of_sq_le_sq
        · exact expProd_nonneg _ (fun j => (htail j).1) _ fun y => rat_mul_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)
        · exact rat_mul_nonneg (hA_nn x₁) (hA_nn x₂)
        · have hcs := expProd_cauchy_schwarz (tailFin μ) (fun j => (htail j).1)
            (fun y => sq (Tu x₁ y)) (fun y => sq (Tu x₂ y))
          have hih1 := ih (tailFin μ) htail htlb (fun y => u (consFin x₁ y))
          have hih2 := ih (tailFin μ) htail htlb (fun y => u (consFin x₂ y))
          have hm1 : 0 ≤ expProd (tailFin μ) (fun y => q4 (Tu x₁ y)) :=
            expProd_nonneg _ (fun j => (htail j).1) _ fun y => rat_sq_nonneg _
          have hprod1 := rat_mul_nonneg hm1 (show 0 ≤ sq (A x₂) - expProd (tailFin μ) (fun y => q4 (Tu x₂ y)) by grind)
          have hprod2 := rat_mul_nonneg (rat_sq_nonneg (A x₂)) (show 0 ≤ sq (A x₁) - expProd (tailFin μ) (fun y => q4 (Tu x₁ y)) by grind)
          unfold q4 sq at *; grind
      have := rat_mul_nonneg (rat_mul_nonneg ((hμ ⟨0, Nat.succ_pos _⟩).1 x₁) ((hμ ⟨0, Nat.succ_pos _⟩).1 x₂))
        (show 0 ≤ A x₁ * A x₂ - expProd (tailFin μ) (fun y => sq (Tu x₁ y) * sq (Tu x₂ y)) by grind)
      grind
    exact Rat.le_trans h1 h2

/-- **Pure-Rational `L^{4/3} → L^2` Duality:** For `|u| ≤ 1`, `(E[(T u)^2])^2 ≤ (E[|u|])^3`. -/
theorem noiseOp_duality {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (hlb : ∀ i x, μ i x = 0 ∨ 1 / 2025 ≤ μ i x)
    (u : (Fin S → Fin M) → Rat) (hu : ∀ ω, (u ω).abs ≤ 1) :
    sq (expProd μ (fun ω => sq (noiseOp μ rho u ω))) ≤
    expProd μ (fun ω => (u ω).abs) * sq (expProd μ (fun ω => (u ω).abs)) := by
  let hnn : ∀ i x, 0 ≤ μ i x := fun i => (hμ i).1
  let Tu := noiseOp μ rho u
  let T2u := noiseOp μ rho Tu
  let E2 := expProd μ (fun ω => sq (Tu ω))
  let Ea := expProd μ (fun ω => (u ω).abs)
  have hE2_nn : 0 ≤ E2 := expProd_nonneg μ hnn _ fun ω => rat_sq_nonneg _
  have hEa_nn : 0 ≤ Ea := expProd_nonneg μ hnn _ fun ω => by unfold Rat.abs; grind
  have hE2_le : E2 ≤ expProd μ (fun ω => (u ω).abs * (T2u ω).abs) := by
    have heq : E2 = expProd μ (fun ω => u ω * T2u ω) := (noiseOp_self_adjoint μ hμ rho u Tu).symm
    rw [heq]; apply expProd_mono μ hnn; intro ω
    have h1 : 0 ≤ ((u ω).abs - u ω) * ((T2u ω).abs + T2u ω) :=
      rat_mul_nonneg (by unfold Rat.abs; grind) (by unfold Rat.abs; grind)
    have h2 : 0 ≤ ((u ω).abs + u ω) * ((T2u ω).abs - T2u ω) :=
      rat_mul_nonneg (by unfold Rat.abs; grind) (by unfold Rat.abs; grind)
    grind
  let M := expProd μ (fun ω => (u ω).abs * (T2u ω).abs)
  let Q := expProd μ (fun ω => (u ω).abs * sq (T2u ω))
  have hcs1 : sq M ≤ Ea * Q := by
    have h := expProd_weighted_cs μ hnn (fun ω => (u ω).abs) (fun _ => 1) (fun ω => (T2u ω).abs)
      (fun ω => by unfold Rat.abs; grind)
    have hsq : ∀ ω, (u ω).abs * (T2u ω).abs * (T2u ω).abs = (u ω).abs * sq (T2u ω) := fun ω => by
      have hab : (T2u ω).abs * (T2u ω).abs = T2u ω * T2u ω := by unfold Rat.abs; grind
      rw [Rat.mul_assoc, hab]
    have hrew1 : expProd μ (fun ω => (u ω).abs * 1 * (T2u ω).abs) = M := expProd_congr _ _ _ fun ω => by grind
    have hrew2 : expProd μ (fun ω => (u ω).abs * 1 * 1) = Ea := expProd_congr _ _ _ fun ω => by grind
    have hrew3 : expProd μ (fun ω => (u ω).abs * (T2u ω).abs * (T2u ω).abs) = Q := expProd_congr _ _ _ hsq
    rw [hrew1, hrew2, hrew3] at h; exact h
  have hcs2 : sq Q ≤ Ea * expProd μ (fun ω => q4 (T2u ω)) := by
    have h := expProd_cauchy_schwarz μ hnn (fun ω => (u ω).abs) (fun ω => sq (T2u ω))
    have hu2 : expProd μ (fun ω => (u ω).abs * (u ω).abs) ≤ Ea :=
      expProd_mono μ hnn _ _ fun ω => by
        have := rat_mul_nonneg (show 0 ≤ (u ω).abs by unfold Rat.abs; grind) (show 0 ≤ 1 - (u ω).abs by have := hu ω; grind); grind
    have h4nn : 0 ≤ expProd μ (fun ω => q4 (T2u ω)) := expProd_nonneg μ hnn _ fun ω => rat_sq_nonneg _
    have := rat_mul_nonneg (show 0 ≤ Ea - expProd μ (fun ω => (u ω).abs * (u ω).abs) by grind) h4nn
    grind
  have hhyp : expProd μ (fun ω => q4 (T2u ω)) ≤ sq E2 := noiseOp_hyper μ hμ hlb Tu
  by_cases hE2_0 : E2 = 0
  · change sq E2 ≤ Ea * sq Ea; rw [hE2_0]; unfold sq
    have := rat_mul_nonneg hEa_nn (rat_sq_nonneg Ea); grind
  · have hE2_sq_pos : 0 < sq E2 := by
      have hp : 0 < E2 := by grind
      have := Rat.mul_lt_mul_of_pos_left hp hp; unfold sq; simpa using this
    have hM_nn : 0 ≤ M := expProd_nonneg μ hnn _ fun ω => rat_mul_nonneg (by unfold Rat.abs; grind) (by unfold Rat.abs; grind)
    have hQ_nn : 0 ≤ Q := expProd_nonneg μ hnn _ fun ω => rat_mul_nonneg (by unfold Rat.abs; grind) (rat_sq_nonneg _)
    have h1 : sq E2 ≤ Ea * Q := by
      have := rat_mul_nonneg (show 0 ≤ M - E2 by grind) (show 0 ≤ M + E2 by grind); unfold sq at *; grind
    have h2 : sq (sq E2) ≤ sq (Ea * Q) := by
      have := rat_mul_nonneg (show 0 ≤ Ea * Q - sq E2 by grind) (show 0 ≤ Ea * Q + sq E2 by grind); unfold sq at *; grind
    have h3 : sq (Ea * Q) ≤ (Ea * sq Ea) * sq E2 := by
      have hQ2 : sq Q ≤ Ea * sq E2 := by
        have := rat_mul_nonneg hEa_nn (show 0 ≤ sq E2 - expProd μ (fun ω => q4 (T2u ω)) by grind); grind
      have := rat_mul_nonneg (rat_sq_nonneg Ea) (show 0 ≤ Ea * sq E2 - sq Q by grind); unfold sq at *; grind
    by_cases h : sq E2 ≤ Ea * sq Ea
    · exact h
    · exfalso
      have hgt := Rat.mul_lt_mul_of_pos_right (show Ea * sq Ea < sq E2 by grind) hE2_sq_pos
      unfold sq at *; grind

theorem noiseOp_lin {M S : Nat} (μ : Fin S → (Fin M → Rat)) (r a b : Rat)
    (f g : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) :
    noiseOp μ r (fun z => a * f z + b * g z) ω = a * noiseOp μ r f ω + b * noiseOp μ r g ω := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [noiseOp, ih]
    have hsum : sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x *
        (a * noiseOp (tailFin μ) r (fun y => f (consFin x y)) (tailFin ω) +
         b * noiseOp (tailFin μ) r (fun y => g (consFin x y)) (tailFin ω))) =
      a * sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * noiseOp (tailFin μ) r (fun y => f (consFin x y)) (tailFin ω)) +
      b * sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * noiseOp (tailFin μ) r (fun y => g (consFin x y)) (tailFin ω)) := by
      rw [← sumFinRat_mul_left, ← sumFinRat_mul_left, ← sumFinRat_add]; apply sumFinRat_congr; intro x; grind
    rw [hsum]; grind

theorem noiseOp_sub {M S : Nat} (μ : Fin S → (Fin M → Rat)) (r : Rat) (f g : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) :
    noiseOp μ r (fun z => f z - g z) ω = noiseOp μ r f ω - noiseOp μ r g ω := by
  have h := noiseOp_lin μ r 1 (-1) f g ω
  rw [show (fun z => (1 : Rat) * f z + (-1) * g z) = (fun z => f z - g z) by funext z; grind] at h; grind
theorem noiseOp_mul_left {M S : Nat} (μ : Fin S → (Fin M → Rat)) (r c : Rat) (f : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) :
    noiseOp μ r (fun z => c * f z) ω = c * noiseOp μ r f ω := by
  have h := noiseOp_lin μ r c 0 f f ω
  rw [show (fun z => c * f z + (0 : Rat) * f z) = (fun z => c * f z) by funext z; grind] at h; grind
theorem noiseOp_sumFin {M S n : Nat} (μ : Fin S → (Fin M → Rat)) (r : Rat)
    (F : Fin n → (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) :
    noiseOp μ r (fun z => sumFinRat (fun j => F j z)) ω = sumFinRat (fun j => noiseOp μ r (F j) ω) := by
  suffices ∀ l : List (Fin n), noiseOp μ r (fun z => sumListRat (fun j => F j z) l) ω =
      sumListRat (fun j => noiseOp μ r (F j) ω) l from this (List.finRange n)
  intro l; induction l with
  | nil =>
    have h := noiseOp_mul_left μ r 0 (fun _ => 1) ω
    rw [show (fun _ : Fin S → Fin M => (0 : Rat) * 1) = (fun _ => 0) by funext _; grind] at h; simp only [sumListRat]; grind
  | cons a as ih =>
    simp only [sumListRat]; have hadd := noiseOp_lin μ r 1 1 (F a) (fun z => sumListRat (fun j => F j z) as) ω
    simp only [Rat.one_mul] at hadd; rw [hadd, ih]

theorem noiseOp_one {M S : Nat} (μ : Fin S → (Fin M → Rat)) (f : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) :
    noiseOp μ 1 f ω = f ω := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [noiseOp, ih]
    have heta : consFin (ω ⟨0, Nat.succ_pos _⟩) (tailFin ω) = ω := by
      funext i; simp only [consFin, tailFin]
      by_cases h : i.val = 0
      · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
      · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; show i.val - 1 + 1 = i.val; omega
    rw [heta]; grind

end SplitPriceHyper
