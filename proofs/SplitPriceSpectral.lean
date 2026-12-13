module

public import SplitPriceHyper

/-!
# `SplitPriceSpectral`: Recursive Spectral Weight Decomposition and Efron–Stein Split

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Defines `specWeight μ w f` and proves the orthogonal Efron–Stein split:
`Var(f) ≤ (1 / r^(2*d)) * ∑_i E[(T_r (D_i f))^2] + (1 / d) * ∑_i E[(D_i f)^2]`.
-/

@[expose] public section

namespace SplitPriceSpectral

open SplinePotential ButterflyBarrierLB SplitPriceProb SplitPriceHyper

def avgCoord {M S : Nat} (μ : Fin S → (Fin M → Rat)) (i : Fin S)
    (f : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) : Rat := sumFinRat (fun x => μ i x * f (setCoord ω i x))
def diffCoord {M S : Nat} (μ : Fin S → (Fin M → Rat)) (i : Fin S)
    (f : (Fin S → Fin M) → Rat) (ω : Fin S → Fin M) : Rat := f ω - avgCoord μ i f ω
def specWeight {M : Nat} : {S : Nat} → (Fin S → (Fin M → Rat)) → (Nat → Rat) → ((Fin S → Fin M) → Rat) → Rat
  | 0, _, w, f => w 0 * sq (f (fun i => Fin.elim0 i))
  | _ + 1, μ, w, f =>
      let avg0 : (Fin _ → Fin M) → Rat := fun y => sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * f (consFin x y))
      specWeight (tailFin μ) w avg0 +
      sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * specWeight (tailFin μ) (fun j => w (j + 1)) (fun y => f (consFin x y) - avg0 y))

theorem sumFinRat_succ {k : Nat} (f : Fin (k + 1) → Rat) :
    sumFinRat f = f ⟨0, Nat.succ_pos _⟩ + sumFinRat (fun i : Fin k => f ⟨i.val + 1, by omega⟩) := by
  unfold sumFinRat; rw [List.finRange_succ, sumListRat]; congr 1
  suffices ∀ l : List (Fin k), sumListRat f (l.map (fun i => ⟨i.val + 1, by omega⟩)) =
      sumListRat (fun i : Fin k => f ⟨i.val + 1, by omega⟩) l from this (List.finRange k)
  intro l; induction l with | nil => rfl | cons a as ih => simp [sumListRat, ih]

theorem specWeight_mono {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hnn : ∀ i x, 0 ≤ μ i x)
    (w₁ w₂ : Nat → Rat) (hw : ∀ j, w₁ j ≤ w₂ j) (f : (Fin S → Fin M) → Rat) :
    specWeight μ w₁ f ≤ specWeight μ w₂ f := by
  induction S generalizing w₁ w₂ with
  | zero =>
    simp only [specWeight]
    have := rat_mul_nonneg (show 0 ≤ w₂ 0 - w₁ 0 by have := hw 0; grind) (rat_sq_nonneg (f (fun i => Fin.elim0 i)))
    grind
  | succ k ih =>
    simp only [specWeight]
    have htail : ∀ j x, 0 ≤ tailFin μ j x := fun j x => hnn ⟨j.val + 1, by omega⟩ x
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun z => μ ⟨0, Nat.succ_pos _⟩ z * f (consFin z y))
    have h1 := ih (tailFin μ) htail w₁ w₂ hw avg0
    have h2 : sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x *
        specWeight (tailFin μ) (fun j => w₁ (j + 1)) (fun y => f (consFin x y) - avg0 y)) ≤
      sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x *
        specWeight (tailFin μ) (fun j => w₂ (j + 1)) (fun y => f (consFin x y) - avg0 y)) := by
      apply sumFinRat_mono; intro x
      exact Rat.mul_le_mul_of_nonneg_left
        (ih (tailFin μ) htail (fun j => w₁ (j + 1)) (fun j => w₂ (j + 1)) (fun j => hw (j + 1)) _)
        (hnn ⟨0, Nat.succ_pos _⟩ x)
    grind

theorem specWeight_add {M S : Nat} (μ : Fin S → (Fin M → Rat)) (w₁ w₂ : Nat → Rat)
    (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j => w₁ j + w₂ j) f = specWeight μ w₁ f + specWeight μ w₂ f := by
  induction S generalizing w₁ w₂ with
  | zero => simp only [specWeight]; grind
  | succ k ih =>
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * f (consFin x y))
    simp only [specWeight, ih (tailFin μ) w₁ w₂, ih (tailFin μ) (fun j => w₁ (j + 1)) (fun j => w₂ (j + 1))]
    rw [sumFinRat_congr _ (fun x => μ ⟨0, Nat.succ_pos _⟩ x * specWeight (tailFin μ) (fun j => w₁ (j + 1)) (fun y => f (consFin x y) - avg0 y) +
          μ ⟨0, Nat.succ_pos _⟩ x * specWeight (tailFin μ) (fun j => w₂ (j + 1)) (fun y => f (consFin x y) - avg0 y))
          (fun x => by rw [Rat.mul_add]), sumFinRat_add]; grind

theorem specWeight_mul_left {M S : Nat} (μ : Fin S → (Fin M → Rat)) (c : Rat) (w : Nat → Rat)
    (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j => c * w j) f = c * specWeight μ w f := by
  induction S generalizing w with
  | zero => simp only [specWeight]; grind
  | succ k ih =>
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * f (consFin x y))
    simp only [specWeight, ih (tailFin μ) w, ih (tailFin μ) (fun j => w (j + 1))]
    rw [sumFinRat_congr _ (fun x => c * (μ ⟨0, Nat.succ_pos _⟩ x * specWeight (tailFin μ) (fun j => w (j + 1)) (fun y => f (consFin x y) - avg0 y)))
          (fun x => by grind), sumFinRat_mul_left]; grind

private theorem pythagoras_noise {M : Nat} (p : Fin M → Rat) (hp : IsProb p) (r : Rat) (h : Fin M → Rat) :
    let a := sumFinRat (fun x => p x * h x)
    sq a + sq r * sumFinRat (fun x => p x * sq (h x - a)) = sumFinRat (fun x => p x * sq (a + r * (h x - a))) := by
  intro a
  have hb0 : sumFinRat (fun x => p x * (h x - a)) = 0 := by
    rw [sumFinRat_congr _ (fun x => p x * h x - a * p x) (fun x => by grind),
        sumFinRat_sub, sumFinRat_mul_left, hp.2]; grind
  have h1 : sumFinRat (fun x => p x * sq (a + r * (h x - a))) =
      sumFinRat (fun x => sq a * p x + (2 * a * r) * (p x * (h x - a)) + sq r * (p x * sq (h x - a))) :=
    sumFinRat_congr _ _ fun x => by grind
  rw [h1, sumFinRat_add, sumFinRat_add, sumFinRat_mul_left, sumFinRat_mul_left, sumFinRat_mul_left, hp.2, hb0]; grind

theorem specWeight_noise {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (r : Rat) (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j => r ^ (2 * j)) f = expProd μ (fun ω => sq (noiseOp μ r f ω)) := by
  induction S with
  | zero => simp [specWeight, expProd, noiseOp]
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    let p := μ ⟨0, Nat.succ_pos _⟩
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun x => p x * f (consFin x y))
    have hpow : (fun j : Nat => r ^ (2 * (j + 1))) = (fun j => sq r * r ^ (2 * j)) := by
      funext j; rw [show 2 * (j + 1) = (2 * j) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
    simp only [specWeight, hpow, specWeight_mul_left, ih (tailFin μ) htail]
    rw [expProd_succ_swap μ hμ, sumFinRat_congr _ (fun x => expProd (tailFin μ) (fun y =>
          p x * (sq r * sq (noiseOp (tailFin μ) r (fun y' => f (consFin x y') - avg0 y') y))))
          (fun x => by rw [expProd_mul_left, expProd_mul_left]),
        ← expProd_sumFin (tailFin μ) htail, ← expProd_add]
    apply expProd_congr; intro y
    let Tf : Fin M → Rat := fun x => noiseOp (tailFin μ) r (fun y' => f (consFin x y')) y
    have hTavg : noiseOp (tailFin μ) r avg0 y = sumFinRat (fun x => p x * Tf x) := by
      unfold avg0; rw [noiseOp_sumFin]; apply sumFinRat_congr; intro x; exact noiseOp_mul_left _ _ _ _ _
    have hTdiff : ∀ x, noiseOp (tailFin μ) r (fun y' => f (consFin x y') - avg0 y') y = Tf x - sumFinRat (fun z => p z * Tf z) :=
      fun x => by rw [noiseOp_sub, hTavg]
    have hS : sumFinRat (fun x => p x * (sq r * sq (noiseOp (tailFin μ) r (fun y' => f (consFin x y') - avg0 y') y))) =
        sq r * sumFinRat (fun x => p x * sq (Tf x - sumFinRat (fun z => p z * Tf z))) := by
      rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro x; rw [hTdiff x]; grind
    rw [hTavg, hS, pythagoras_noise p (hμ ⟨0, Nat.succ_pos _⟩) r Tf]
    apply sumFinRat_congr; intro x
    have htail_c : tailFin (consFin x y) = y := by funext i; simp [tailFin, consFin]
    have hzero_c : consFin x y ⟨0, Nat.succ_pos _⟩ = x := by simp [consFin]
    simp only [noiseOp, htail_c, hzero_c, p, Tf]

theorem specWeight_one {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f : (Fin S → Fin M) → Rat) : specWeight μ (fun _ => 1) f = expProd μ (fun ω => sq (f ω)) := by
  have h1 := specWeight_noise μ hμ 1 f
  have hp1 : ∀ j : Nat, (1 : Rat) ^ (2 * j) = 1 := fun j => by
    induction (2 * j) with | zero => rfl | succ m ihm => rw [Rat.pow_succ, ihm]; grind
  simp only [hp1, noiseOp_one] at h1; exact h1

theorem specWeight_zero_at {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f : (Fin S → Fin M) → Rat) : specWeight μ (fun j => if j = 0 then 1 else 0) f = sq (expProd μ f) := by
  induction S with
  | zero => simp [specWeight, expProd]
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    have hz : ∀ g, specWeight (tailFin μ) (fun _ => 0) g = 0 := fun g => by
      have h := specWeight_mul_left (tailFin μ) 0 (fun _ => 1) g
      rw [show (fun _ : Nat => (0 : Rat) * 1) = (fun _ => 0) by funext _; grind] at h; grind
    simp only [specWeight, show ∀ j, (if j + 1 = 0 then (1 : Rat) else 0) = 0 from fun _ => rfl, hz, ih (tailFin μ) htail]
    rw [sumFinRat_congr _ (fun _ => 0) (fun _ => by grind), sumFinRat_const, expProd_succ_swap μ hμ]; grind

theorem specWeight_var {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j => if j = 0 then 0 else 1) f = expProd μ (fun ω => sq (f ω)) - sq (expProd μ f) := by
  have hsum : (fun j : Nat => (if j = 0 then (1 : Rat) else 0) + (if j = 0 then 0 else 1)) = (fun _ => 1) := by
    funext j; cases j <;> simp <;> grind
  have h := specWeight_add μ (fun j => if j = 0 then 1 else 0) (fun j => if j = 0 then 0 else 1) f
  rw [hsum, specWeight_one μ hμ, specWeight_zero_at μ hμ] at h; grind

private theorem diffCoord_zero_cons {M k : Nat} (μ : Fin (k + 1) → (Fin M → Rat))
    (f : (Fin (k + 1) → Fin M) → Rat) (x : Fin M) (y : Fin k → Fin M) :
    diffCoord μ ⟨0, Nat.succ_pos _⟩ f (consFin x y) =
    f (consFin x y) - sumFinRat (fun v => μ ⟨0, Nat.succ_pos _⟩ v * f (consFin v y)) := by
  unfold diffCoord avgCoord; congr 1; apply sumFinRat_congr; intro v
  have hset : setCoord (consFin x y) ⟨0, Nat.succ_pos _⟩ v = consFin v y := by
    funext j; simp only [setCoord, consFin]
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj; simp [hj0]
    · have hne : j ≠ 0 := fun h => hj (by rw [h]; rfl)
      simp [hj, hne]
  rw [hset]

private theorem diffCoord_succ_cons {M k : Nat} (μ : Fin (k + 1) → (Fin M → Rat))
    (f : (Fin (k + 1) → Fin M) → Rat) (i : Fin k) (x : Fin M) (y : Fin k → Fin M) :
    diffCoord μ ⟨i.val + 1, by omega⟩ f (consFin x y) =
    diffCoord (tailFin μ) i (fun y' => f (consFin x y')) y := by
  unfold diffCoord avgCoord; congr 1; apply sumFinRat_congr; intro v
  have hset : setCoord (consFin x y) ⟨i.val + 1, by omega⟩ v = consFin x (setCoord y i v) := by
    funext j; simp only [setCoord, consFin]
    by_cases hj0 : j.val = 0
    · have hne : j ≠ ⟨i.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
      simp [hj0, hne]
    · simp only [hj0, ↓reduceDIte]
      by_cases hji : j = ⟨i.val + 1, by omega⟩
      · subst hji; simp
      · have hne : (⟨j.val - 1, by omega⟩ : Fin k) ≠ i := fun h => by
          apply hji; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv ⊢; omega
        simp [hji, hne]
  rw [hset]; rfl

private theorem head_noise_inf_eq {M k : Nat} (μ : Fin (k + 1) → (Fin M → Rat))
    (hμ : ∀ i, IsProb (μ i)) (r : Rat) (f : (Fin (k + 1) → Fin M) → Rat) :
    let p := μ ⟨0, Nat.succ_pos _⟩
    let d0 : Fin M → (Fin k → Fin M) → Rat := fun x y => f (consFin x y) - sumFinRat (fun z => p z * f (consFin z y))
    expProd μ (fun ω => sq (noiseOp μ r (diffCoord μ ⟨0, Nat.succ_pos _⟩ f) ω)) =
    sumFinRat (fun x => p x * (sq r * expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (d0 x) y)))) := by
  intro p d0; simp only [expProd]; apply sumFinRat_congr; intro x; congr 1
  have hstep : ∀ y, noiseOp μ r (diffCoord μ ⟨0, Nat.succ_pos _⟩ f) (consFin x y) = r * noiseOp (tailFin μ) r (d0 x) y := fun y => by
    have hsum0 : sumFinRat (fun z => p z * noiseOp (tailFin μ) r (d0 z) y) = 0 := by
      have h1 : sumFinRat (fun z => p z * noiseOp (tailFin μ) r (d0 z) y) =
          noiseOp (tailFin μ) r (fun y' => sumFinRat (fun z => p z * d0 z y')) y := by
        rw [noiseOp_sumFin]; apply sumFinRat_congr; intro z; exact (noiseOp_mul_left _ _ _ _ _).symm
      have h2 : (fun y' => sumFinRat (fun z => p z * d0 z y')) = (fun _ => 0) := by
        funext y'; unfold d0
        rw [sumFinRat_congr _ (fun z => p z * f (consFin z y') - sumFinRat (fun v => p v * f (consFin v y')) * p z) (fun z => by grind),
            sumFinRat_sub, sumFinRat_mul_left, (hμ ⟨0, Nat.succ_pos _⟩).2]; grind
      rw [h1, h2]
      have hz := noiseOp_mul_left (tailFin μ) r 0 (fun _ => 1) y
      rw [show (fun _ : Fin k → Fin M => (0 : Rat) * 1) = (fun _ => 0) by funext _; grind] at hz; grind
    have htail_c : tailFin (consFin x y) = y := by funext j; simp [tailFin, consFin]
    have hzero_c : consFin x y ⟨0, Nat.succ_pos _⟩ = x := by simp [consFin]
    have hcon : ∀ z, noiseOp (tailFin μ) r (fun y' => diffCoord μ ⟨0, Nat.succ_pos _⟩ f (consFin z y')) y =
        noiseOp (tailFin μ) r (d0 z) y := fun z => by congr 1; funext y'; exact diffCoord_zero_cons μ f z y'
    simp only [noiseOp, htail_c, hzero_c, hcon]; change sumFinRat (fun z => p z * noiseOp (tailFin μ) r (d0 z) y) + _ = _
    rw [hsum0]; grind
  rw [expProd_congr _ _ (fun y => sq r * sq (noiseOp (tailFin μ) r (d0 x) y)) (fun y => by rw [hstep y]; grind), expProd_mul_left]

private theorem tail_noise_inf_eq {M k : Nat} (μ : Fin (k + 1) → (Fin M → Rat))
    (hμ : ∀ i, IsProb (μ i)) (r : Rat) (f : (Fin (k + 1) → Fin M) → Rat) (i : Fin k) :
    let p := μ ⟨0, Nat.succ_pos _⟩
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun x => p x * f (consFin x y))
    let d0 : Fin M → (Fin k → Fin M) → Rat := fun x y => f (consFin x y) - avg0 y
    expProd μ (fun ω => sq (noiseOp μ r (diffCoord μ ⟨i.val + 1, by omega⟩ f) ω)) =
    expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i avg0) y)) +
    sumFinRat (fun x => p x * (sq r * expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y)))) := by
  intro p avg0 d0
  have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
  have havg_comm : diffCoord (tailFin μ) i avg0 =
      fun y => sumFinRat (fun x => p x * diffCoord (tailFin μ) i (fun y' => f (consFin x y')) y) := by
    funext y
    have hRHS : sumFinRat (fun x => p x * diffCoord (tailFin μ) i (fun y' => f (consFin x y')) y) =
        sumFinRat (fun x => p x * f (consFin x y)) -
        sumFinRat (fun x => p x * sumFinRat (fun v => tailFin μ i v * f (consFin x (setCoord y i v)))) := by
      rw [← sumFinRat_sub]; apply sumFinRat_congr; intro x; unfold diffCoord avgCoord; grind
    rw [hRHS]; unfold diffCoord avgCoord avg0; congr 1
    rw [sumFinRat_congr _ (fun x => sumFinRat (fun v => tailFin μ i x * (p v * f (consFin v (setCoord y i x)))))
          (fun x => (sumFinRat_mul_left _ _).symm), sumFinRat_swap]
    apply sumFinRat_congr; intro x; rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro v; grind
  rw [expProd_succ_swap μ hμ, sumFinRat_congr _ (fun x => expProd (tailFin μ) (fun y =>
        p x * (sq r * sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y))))
        (fun x => by rw [expProd_mul_left, expProd_mul_left]),
      ← expProd_sumFin (tailFin μ) htail, ← expProd_add]
  apply expProd_congr; intro y
  let TD : Fin M → Rat := fun x => noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (fun y' => f (consFin x y'))) y
  have hTavg : noiseOp (tailFin μ) r (diffCoord (tailFin μ) i avg0) y = sumFinRat (fun x => p x * TD x) := by
    rw [havg_comm, noiseOp_sumFin]; apply sumFinRat_congr; intro x; exact noiseOp_mul_left _ _ _ _ _
  have hTd0 : ∀ x, noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y = TD x - sumFinRat (fun z => p z * TD z) := fun x => by
    have hfn : diffCoord (tailFin μ) i (d0 x) = fun y' => diffCoord (tailFin μ) i (fun y'' => f (consFin x y'')) y' - diffCoord (tailFin μ) i avg0 y' := by
      funext y'; unfold diffCoord avgCoord d0
      rw [sumFinRat_congr _ (fun v => tailFin μ i v * f (consFin x (setCoord y' i v)) - tailFin μ i v * avg0 (setCoord y' i v))
            (fun v => by grind), sumFinRat_sub]; grind
    rw [hfn, noiseOp_sub, hTavg]
  have hS : sumFinRat (fun x => p x * (sq r * sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y))) =
      sq r * sumFinRat (fun x => p x * sq (TD x - sumFinRat (fun z => p z * TD z))) := by
    rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro x; rw [hTd0 x]; grind
  have hR : sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i avg0) y) +
      sumFinRat (fun x => p x * (sq r * sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y))) =
      sumFinRat (fun x => p x * sq (sumFinRat (fun z => p z * TD z) + r * (TD x - sumFinRat (fun z => p z * TD z)))) := by
    rw [hTavg, hS, pythagoras_noise p (hμ ⟨0, Nat.succ_pos _⟩) r TD]
  rw [hR]; apply sumFinRat_congr; intro x
  have htail_c : tailFin (consFin x y) = y := by funext j; simp [tailFin, consFin]
  have hzero_c : consFin x y ⟨0, Nat.succ_pos _⟩ = x := by simp [consFin]
  have hcon : ∀ z, noiseOp (tailFin μ) r (fun y' => diffCoord μ ⟨i.val + 1, by omega⟩ f (consFin z y')) y = TD z := fun z => by
    congr 1; funext y'; exact diffCoord_succ_cons μ f i z y'
  simp only [noiseOp, htail_c, hzero_c, hcon, p]

theorem specWeight_noise_inf {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (r : Rat) (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j : Nat => (j : Rat) * r ^ (2 * j)) f =
    sumFinRat (fun i => expProd μ (fun ω => sq (noiseOp μ r (diffCoord μ i f) ω))) := by
  induction S with
  | zero => simp [specWeight, sumFinRat, sumListRat]
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    let p := μ ⟨0, Nat.succ_pos _⟩
    let avg0 : (Fin k → Fin M) → Rat := fun y => sumFinRat (fun x => p x * f (consFin x y))
    let d0 : Fin M → (Fin k → Fin M) → Rat := fun x y => f (consFin x y) - avg0 y
    have hw : (fun j : Nat => ((j + 1 : Nat) : Rat) * r ^ (2 * (j + 1))) =
        (fun j : Nat => sq r * ((j : Rat) * r ^ (2 * j)) + sq r * r ^ (2 * j)) := by
      funext j; rw [Rat.natCast_add, show 2 * (j + 1) = (2 * j) + 1 + 1 by omega, Rat.pow_succ, Rat.pow_succ]; grind
    simp only [specWeight, hw, specWeight_add, specWeight_mul_left, ih (tailFin μ) htail, specWeight_noise (tailFin μ) htail]
    rw [sumFinRat_succ, head_noise_inf_eq μ hμ r f,
        sumFinRat_congr _ _ (fun i => tail_noise_inf_eq μ hμ r f i), sumFinRat_add]
    have hswap : sumFinRat (fun i => sumFinRat (fun x => p x * (sq r * expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y))))) =
        sumFinRat (fun x => p x * (sq r * sumFinRat (fun i => expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y))))) := by
      rw [sumFinRat_swap]; apply sumFinRat_congr; intro x
      rw [← sumFinRat_mul_left, ← sumFinRat_mul_left]
    rw [hswap, sumFinRat_congr _ (fun x =>
          p x * (sq r * sumFinRat (fun i => expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (diffCoord (tailFin μ) i (d0 x)) y)))) +
          p x * (sq r * expProd (tailFin μ) (fun y => sq (noiseOp (tailFin μ) r (d0 x) y)))) (fun x => by rw [Rat.mul_add]),
        sumFinRat_add]
    have hcomm : ∀ A B C : Rat, A + (B + C) = C + (A + B) := fun A B C => by grind
    exact hcomm _ _ _

theorem specWeight_inf {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f : (Fin S → Fin M) → Rat) :
    specWeight μ (fun j : Nat => (j : Rat)) f = sumFinRat (fun i => expProd μ (fun ω => sq (diffCoord μ i f ω))) := by
  have h1 := specWeight_noise_inf μ hμ 1 f
  have hp1 : ∀ j : Nat, (j : Rat) * (1 : Rat) ^ (2 * j) = (j : Rat) := fun j => by
    have : (1 : Rat) ^ (2 * j) = 1 := by
      suffices ∀ n : Nat, (1 : Rat) ^ n = 1 from this (2 * j)
      intro n; induction n with | zero => rfl | succ m ihm => rw [Rat.pow_succ, ihm]; grind
    rw [this]; grind
  simp only [hp1, noiseOp_one] at h1; exact h1

/-- **Efron–Stein / Orthogonal Spectral Split:**
    `Var(f) ≤ (1 / r^(2*d)) * ∑_i E[(T_r (D_i f))^2] + (1 / d) * ∑_i E[(D_i f)^2]`. -/
theorem var_le_spectral_split {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    {r : Rat} (hr0 : 0 < r) (hr1 : r ≤ 1) {d : Nat} (hd : 1 ≤ d) (f : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => sq (f ω)) - sq (expProd μ f) ≤
    (1 / r ^ (2 * d)) * sumFinRat (fun i => expProd μ (fun ω => sq (noiseOp μ r (diffCoord μ i f) ω))) +
    (1 / (d : Rat)) * sumFinRat (fun i => expProd μ (fun ω => sq (diffCoord μ i f ω))) := by
  have hpow_pos : ∀ n : Nat, 0 < r ^ n := fun n => by
    induction n with | zero => rw [Rat.pow_zero]; decide | succ m ihm => rw [Rat.pow_succ]; have := Rat.mul_lt_mul_of_pos_left hr0 ihm; simpa using this
  have hpow_anti : ∀ a b : Nat, a ≤ b → r ^ b ≤ r ^ a := fun a b hab => by
    induction b with
    | zero => rw [show a = 0 by omega]; grind
    | succ m ihm =>
      by_cases ha : a = m + 1
      · subst ha; grind
      · have h1 := ihm (by omega)
        have h2 : r ^ (m + 1) ≤ r ^ m := by
          rw [Rat.pow_succ]; have := rat_mul_nonneg (show 0 ≤ r ^ m by have := hpow_pos m; grind) (show 0 ≤ 1 - r by grind); grind
        grind
  have hw_le : ∀ j : Nat, (if j = 0 then (0 : Rat) else 1) ≤
      (1 / r ^ (2 * d)) * ((j : Rat) * r ^ (2 * j)) + (1 / (d : Rat)) * (j : Rat) := fun j => by
    have hd_pos : (0 : Rat) < (d : Rat) := by have : ((0 : Nat) : Rat) < (d : Rat) := Rat.natCast_lt_natCast.mpr (by omega); simpa using this
    have hr2d_pos : 0 < r ^ (2 * d) := hpow_pos (2 * d)
    have hnn1 : 0 ≤ (1 / r ^ (2 * d)) * ((j : Rat) * r ^ (2 * j)) :=
      rat_mul_nonneg (rat_div_nonneg (by decide) hr2d_pos)
        (rat_mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le j)) (by have := hpow_pos (2 * j); grind))
    have hnn2 : 0 ≤ (1 / (d : Rat)) * (j : Rat) :=
      rat_mul_nonneg (rat_div_nonneg (by decide) hd_pos) (Rat.natCast_le_natCast.mpr (Nat.zero_le j))
    by_cases hj0 : j = 0
    · subst hj0; simp; grind
    · simp only [hj0, ↓reduceIte]
      by_cases hjd : j ≤ d
      · have hpow : r ^ (2 * d) ≤ r ^ (2 * j) := hpow_anti (2 * j) (2 * d) (by omega)
        have hj1 : (1 : Rat) ≤ (j : Rat) := by have : ((1 : Nat) : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr (by omega); simpa using this
        have hprod : r ^ (2 * d) ≤ (j : Rat) * r ^ (2 * j) := by
          have := rat_mul_nonneg (show 0 ≤ (j : Rat) - 1 by grind) (show 0 ≤ r ^ (2 * j) by have := hpow_pos (2 * j); grind); grind
        have h1 := rat_div_nonneg (show 0 ≤ (j : Rat) * r ^ (2 * j) - r ^ (2 * d) by grind) hr2d_pos
        have hid : ((j : Rat) * r ^ (2 * j) - r ^ (2 * d)) / r ^ (2 * d) = (1 / r ^ (2 * d)) * ((j : Rat) * r ^ (2 * j)) - 1 := by
          apply rat_mul_right_cancel (show r ^ (2 * d) ≠ 0 by grind)
          rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (1 : Rat)) (show r ^ (2 * d) ≠ 0 by grind); grind
        rw [hid] at h1; grind
      · have hdj : (d : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr (by omega)
        have h1 := rat_div_nonneg (show 0 ≤ (j : Rat) - (d : Rat) by grind) hd_pos
        have hid : ((j : Rat) - (d : Rat)) / (d : Rat) = (1 / (d : Rat)) * (j : Rat) - 1 := by
          apply rat_mul_right_cancel (show (d : Rat) ≠ 0 by grind)
          rw [Rat.div_mul_cancel (by grind)]; have := Rat.div_mul_cancel (a := (1 : Rat)) (show (d : Rat) ≠ 0 by grind); grind
        rw [hid] at h1; grind
  rw [← specWeight_var μ hμ, ← specWeight_noise_inf μ hμ, ← specWeight_inf μ hμ,
      ← specWeight_mul_left, ← specWeight_mul_left, ← specWeight_add]
  exact specWeight_mono μ (fun i => (hμ i).1) _ _ hw_le f

end SplitPriceSpectral
