module

public import ButterflyBarrierLB

/-!
# `SplitPriceProb`: Finite-Product Discrete Probability, Cauchy–Schwarz, and Generalized FKG

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Provides exact rational expectations over finite products `Fin S → Fin M` with arbitrary
per-coordinate probability laws `μ : Fin S → (Fin M → Rat)`, including:
- Linearity, monotonicity, finite-sum interchange, Cauchy–Schwarz (`expProd_cauchy_schwarz`)
- Coordinate independence and law-swap identities (`expProd_coord_indep`, `expProd_setCoord_indep`)
- Generalized product Harris/FKG inequality for monotone rational functions (`expProd_fkg`)
-/

@[expose] public section

namespace SplitPriceProb

open SplinePotential ButterflyBarrierLB

def IsProb {M : Nat} (p : Fin M → Rat) : Prop :=
  (∀ x, 0 ≤ p x) ∧ sumFinRat p = 1

def consFin {M S : Nat} (x : Fin M) (y : Fin S → Fin M) : Fin (S + 1) → Fin M :=
  fun i => if h : i.val = 0 then x else y ⟨i.val - 1, by omega⟩

def tailFin {α : Type} {S : Nat} (f : Fin (S + 1) → α) : Fin S → α :=
  fun i => f ⟨i.val + 1, by omega⟩

def setCoord {M S : Nat} (ω : Fin S → Fin M) (i : Fin S) (v : Fin M) : Fin S → Fin M :=
  fun j => if j = i then v else ω j

def expProd {M : Nat} : {S : Nat} → (Fin S → (Fin M → Rat)) → ((Fin S → Fin M) → Rat) → Rat
  | 0, _, f => f (fun i => Fin.elim0 i)
  | _ + 1, μ, f =>
      sumFinRat (fun x : Fin M => μ ⟨0, Nat.succ_pos _⟩ x * expProd (tailFin μ) (fun y => f (consFin x y)))

theorem sumFinRat_nonneg {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ sumFinRat f := by
  have h1 := sumFinRat_mono (fun _ => (0 : Rat)) f h; rw [sumFinRat_const] at h1; grind

theorem sumFinRat_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFinRat (fun i => f i * c) = sumFinRat f * c := by
  rw [sumFinRat_congr _ (fun i => c * f i) (fun i => by grind), sumFinRat_mul_left]; grind

theorem sumFinRat_swap {m n : Nat} (f : Fin m → Fin n → Rat) :
    sumFinRat (fun i => sumFinRat (fun j => f i j)) =
    sumFinRat (fun j => sumFinRat (fun i => f i j)) := by
  suffices ∀ (l1 : List (Fin m)) (l2 : List (Fin n)),
      sumListRat (fun i => sumListRat (fun j => f i j) l2) l1 =
      sumListRat (fun j => sumListRat (fun i => f i j) l1) l2 from
    this (List.finRange m) (List.finRange n)
  intro l1 l2
  induction l1 with
  | nil =>
    simp only [sumListRat]
    induction l2 with
    | nil => rfl
    | cons _ bs ihb => rw [sumListRat, ← ihb]; grind
  | cons a as iha =>
    simp only [sumListRat, iha]
    rw [← sumListRat_add]

theorem expProd_const {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i)) (c : Rat) :
    expProd μ (fun _ => c) = c := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [expProd, ih (tailFin μ) (fun i => hμ ⟨i.val + 1, by omega⟩)]
    rw [sumFinRat_mul_right, (hμ ⟨0, Nat.succ_pos _⟩).2]; grind

theorem expProd_add {M S : Nat} (μ : Fin S → (Fin M → Rat)) (f g : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => f ω + g ω) = expProd μ f + expProd μ g := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [expProd, ih (tailFin μ)]
    rw [← sumFinRat_add]; apply sumFinRat_congr; intro x; grind

theorem expProd_sub {M S : Nat} (μ : Fin S → (Fin M → Rat)) (f g : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => f ω - g ω) = expProd μ f - expProd μ g := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [expProd, ih (tailFin μ)]
    rw [← sumFinRat_sub]; apply sumFinRat_congr; intro x; grind

theorem expProd_mul_left {M S : Nat} (μ : Fin S → (Fin M → Rat)) (c : Rat) (f : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => c * f ω) = c * expProd μ f := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [expProd, ih (tailFin μ)]
    rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro x; grind

theorem expProd_congr {M S : Nat} (μ : Fin S → (Fin M → Rat)) (f g : (Fin S → Fin M) → Rat)
    (h : ∀ ω, f ω = g ω) : expProd μ f = expProd μ g := by
  rw [funext h]

theorem expProd_mono {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hnn : ∀ i x, 0 ≤ μ i x)
    (f g : (Fin S → Fin M) → Rat) (h : ∀ ω, f ω ≤ g ω) :
    expProd μ f ≤ expProd μ g := by
  induction S with
  | zero => exact h _
  | succ k ih =>
    simp only [expProd]
    apply sumFinRat_mono
    intro x
    have h1 := ih (tailFin μ) (fun i y => hnn ⟨i.val + 1, by omega⟩ y)
      (fun y => f (consFin x y)) (fun y => g (consFin x y)) (fun y => h (consFin x y))
    have h0 := hnn ⟨0, Nat.succ_pos _⟩ x
    have := rat_mul_nonneg h0 (show 0 ≤ expProd (tailFin μ) (fun y => g (consFin x y)) -
        expProd (tailFin μ) (fun y => f (consFin x y)) by grind)
    grind

theorem expProd_zero {M S : Nat} (μ : Fin S → (Fin M → Rat)) :
    expProd μ (fun _ => 0) = 0 := by
  induction S with
  | zero => rfl
  | succ k ih =>
    simp only [expProd, ih (tailFin μ)]
    have hfun : (fun x : Fin M => μ ⟨0, Nat.succ_pos _⟩ x * 0) = (fun _ => 0) := by funext x; grind
    rw [hfun, sumFinRat_const]; grind

theorem expProd_nonneg {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hnn : ∀ i x, 0 ≤ μ i x)
    (f : (Fin S → Fin M) → Rat) (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expProd μ f := by
  rw [← expProd_zero μ]
  exact expProd_mono μ hnn _ f hf

theorem expProd_sumList {M S : Nat} {α : Type} (μ : Fin S → (Fin M → Rat))
    (hμ : ∀ i, IsProb (μ i)) (l : List α) (f : α → (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => sumListRat (fun a => f a ω) l) =
    sumListRat (fun a => expProd μ (f a)) l := by
  induction l with
  | nil => simp only [sumListRat]; exact expProd_const μ hμ 0
  | cons a as ih => simp only [sumListRat, expProd_add, ih]

theorem expProd_sumFin {M S n : Nat} (μ : Fin S → (Fin M → Rat))
    (hμ : ∀ i, IsProb (μ i)) (f : Fin n → (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => sumFinRat (fun j => f j ω)) =
    sumFinRat (fun j => expProd μ (f j)) :=
  expProd_sumList μ hμ (List.finRange n) f

/-- Weighted Cauchy–Schwarz for `expProd`:
    `(E[w * f * g])^2 ≤ E[w * f^2] * E[w * g^2]` for any `w ≥ 0`. -/
theorem expProd_weighted_cs {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hnn : ∀ i x, 0 ≤ μ i x)
    (w f g : (Fin S → Fin M) → Rat) (hw : ∀ ω, 0 ≤ w ω) :
    expProd μ (fun ω => w ω * f ω * g ω) * expProd μ (fun ω => w ω * f ω * g ω) ≤
    expProd μ (fun ω => w ω * f ω * f ω) * expProd μ (fun ω => w ω * g ω * g ω) := by
  let A := expProd μ (fun ω => w ω * f ω * f ω)
  let B := expProd μ (fun ω => w ω * f ω * g ω)
  let C := expProd μ (fun ω => w ω * g ω * g ω)
  have hquad : ∀ t : Rat, 0 ≤ t * t * A - 2 * t * B + C := by
    intro t
    have h1 : 0 ≤ expProd μ (fun ω => w ω * ((t * f ω - g ω) * (t * f ω - g ω))) :=
      expProd_nonneg μ hnn _ fun ω => rat_mul_nonneg (hw ω) (rat_sq_nonneg _)
    have heq : (fun ω => w ω * ((t * f ω - g ω) * (t * f ω - g ω))) =
        (fun ω => (t * t) * (w ω * f ω * f ω) - (2 * t) * (w ω * f ω * g ω) + (w ω * g ω * g ω)) := by
      funext ω; grind
    rw [heq, expProd_add, expProd_sub, expProd_mul_left, expProd_mul_left] at h1
    exact h1
  have hA : 0 ≤ A := expProd_nonneg μ hnn _ fun ω => by
    have : w ω * f ω * f ω = w ω * (f ω * f ω) := by grind
    rw [this]; exact rat_mul_nonneg (hw ω) (rat_sq_nonneg _)
  by_cases hA0 : A = 0
  · by_cases hB0 : B = 0
    · change B * B ≤ A * C; rw [hA0, hB0]; grind
    · exfalso
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA0] at hq
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        have h2B : 2 * B ≠ 0 := by grind
        have := Rat.div_mul_cancel h2B (a := C + 1)
        grind
      grind
  · have hApos : 0 < A := by grind
    have hq := hquad (B / A)
    have h1 : (B / A) * A = B := Rat.div_mul_cancel hA0
    have hmul := rat_mul_nonneg hA hq
    have hid : A * ((B / A) * (B / A) * A - 2 * (B / A) * B + C) = A * C - B * B := by
      have h2 : (B / A) * (B / A) * A = (B / A) * B := by rw [Rat.mul_assoc, h1]
      rw [h2]; grind
    rw [hid] at hmul
    change B * B ≤ A * C; grind

theorem expProd_cauchy_schwarz {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hnn : ∀ i x, 0 ≤ μ i x)
    (f g : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω => f ω * g ω) * expProd μ (fun ω => f ω * g ω) ≤
    expProd μ (fun ω => f ω * f ω) * expProd μ (fun ω => g ω * g ω) := by
  have h := expProd_weighted_cs μ hnn (fun _ => 1) f g (fun _ => by decide)
  simpa only [Rat.one_mul] using h

theorem expProd_sq_le {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f : (Fin S → Fin M) → Rat) :
    expProd μ f * expProd μ f ≤ expProd μ (fun ω => f ω * f ω) := by
  have h := expProd_cauchy_schwarz μ (fun i => (hμ i).1) f (fun _ => 1)
  simp only [Rat.mul_one] at h
  rw [expProd_const μ hμ 1, Rat.mul_one] at h
  exact h

/-- Generalized product FKG / Harris inequality for coordinatewise increasing rational functions. -/
def MonoFin {M S : Nat} (f : (Fin S → Fin M) → Rat) : Prop :=
  ∀ ω₁ ω₂ : Fin S → Fin M, (∀ i, ω₁ i ≤ ω₂ i) → f ω₁ ≤ f ω₂

private theorem chebyshev_fin {M : Nat} (p : Fin M → Rat) (hp : IsProb p)
    (f g : Fin M → Rat) (hf : ∀ x y : Fin M, x ≤ y → f x ≤ f y)
    (hg : ∀ x y : Fin M, x ≤ y → g x ≤ g y) :
    sumFinRat (fun x => p x * f x) * sumFinRat (fun x => p x * g x) ≤
    sumFinRat (fun x => p x * (f x * g x)) := by
  have hnn : 0 ≤ sumFinRat (fun x => sumFinRat (fun y => p x * p y * ((f x - f y) * (g x - g y)))) := by
    apply sumFinRat_nonneg; intro x
    apply sumFinRat_nonneg; intro y
    have hfg : 0 ≤ (f x - f y) * (g x - g y) := by
      by_cases hxy : x ≤ y
      · have h1 := hf x y hxy; have h2 := hg x y hxy
        have := rat_mul_nonneg (show 0 ≤ f y - f x by grind) (show 0 ≤ g y - g x by grind)
        grind
      · have hyx : y ≤ x := by omega
        have h1 := hf y x hyx; have h2 := hg y x hyx
        exact rat_mul_nonneg (show 0 ≤ f x - f y by grind) (show 0 ≤ g x - g y by grind)
    exact rat_mul_nonneg (rat_mul_nonneg (hp.1 x) (hp.1 y)) hfg
  have hexp : sumFinRat (fun x => sumFinRat (fun y => p x * p y * ((f x - f y) * (g x - g y)))) =
      2 * (sumFinRat (fun x => p x * (f x * g x)) -
           sumFinRat (fun x => p x * f x) * sumFinRat (fun x => p x * g x)) := by
    have hsplit : ∀ x, sumFinRat (fun y => p x * p y * ((f x - f y) * (g x - g y))) =
        p x * (f x * g x) * sumFinRat p - (p x * f x) * sumFinRat (fun y => p y * g y) -
        (p x * g x) * sumFinRat (fun y => p y * f y) + p x * sumFinRat (fun y => p y * (f y * g y)) := by
      intro x
      have hfun : (fun y => p x * p y * ((f x - f y) * (g x - g y))) =
          (fun y => (p x * (f x * g x)) * p y - (p x * f x) * (p y * g y) -
                    (p x * g x) * (p y * f y) + p x * (p y * (f y * g y))) := by funext y; grind
      rw [hfun, sumFinRat_add, sumFinRat_sub, sumFinRat_sub,
          sumFinRat_mul_left, sumFinRat_mul_left, sumFinRat_mul_left, sumFinRat_mul_left]
    rw [sumFinRat_congr _ _ hsplit, sumFinRat_add, sumFinRat_sub, sumFinRat_sub]
    rw [hp.2]
    have h1 : sumFinRat (fun x => p x * (f x * g x) * 1) = sumFinRat (fun x => p x * (f x * g x)) :=
      sumFinRat_congr _ _ fun x => by grind
    rw [h1, sumFinRat_mul_right, sumFinRat_mul_right, sumFinRat_mul_right, hp.2]
    grind
  rw [hexp] at hnn; grind

theorem expProd_fkg {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (f g : (Fin S → Fin M) → Rat) (hf : MonoFin f) (hg : MonoFin g) :
    expProd μ f * expProd μ g ≤ expProd μ (fun ω => f ω * g ω) := by
  induction S with
  | zero => simp only [expProd]; grind
  | succ k ih =>
    have hcons_x : ∀ (x₁ x₂ : Fin M) (y : Fin k → Fin M), x₁ ≤ x₂ →
        ∀ i, consFin x₁ y i ≤ consFin x₂ y i := by
      intro x₁ x₂ y hx i; simp only [consFin]; split
      · exact hx
      · exact Fin.le_refl _
    have hcons_y : ∀ (x : Fin M) (y₁ y₂ : Fin k → Fin M), (∀ i, y₁ i ≤ y₂ i) →
        ∀ i, consFin x y₁ i ≤ consFin x y₂ i := by
      intro x y₁ y₂ hy i; simp only [consFin]; split
      · exact Fin.le_refl _
      · exact hy _
    have htail : ∀ i, IsProb (tailFin μ i) := fun i => hμ ⟨i.val + 1, by omega⟩
    let F : Fin M → Rat := fun x => expProd (tailFin μ) (fun y => f (consFin x y))
    let G : Fin M → Rat := fun x => expProd (tailFin μ) (fun y => g (consFin x y))
    have hF_mono : ∀ x₁ x₂ : Fin M, x₁ ≤ x₂ → F x₁ ≤ F x₂ := fun x₁ x₂ hx =>
      expProd_mono (tailFin μ) (fun i => (htail i).1) _ _ fun y => hf _ _ (hcons_x x₁ x₂ y hx)
    have hG_mono : ∀ x₁ x₂ : Fin M, x₁ ≤ x₂ → G x₁ ≤ G x₂ := fun x₁ x₂ hx =>
      expProd_mono (tailFin μ) (fun i => (htail i).1) _ _ fun y => hg _ _ (hcons_x x₁ x₂ y hx)
    have hcheb := chebyshev_fin (μ ⟨0, Nat.succ_pos _⟩) (hμ ⟨0, Nat.succ_pos _⟩) F G hF_mono hG_mono
    have hstep : sumFinRat (fun x => μ ⟨0, Nat.succ_pos _⟩ x * (F x * G x)) ≤
        expProd μ (fun ω => f ω * g ω) := by
      simp only [expProd]
      apply sumFinRat_mono; intro x
      have hih := ih (tailFin μ) htail (fun y => f (consFin x y)) (fun y => g (consFin x y))
        (fun y₁ y₂ hy => hf _ _ (hcons_y x y₁ y₂ hy)) (fun y₁ y₂ hy => hg _ _ (hcons_y x y₁ y₂ hy))
      have h0 := (hμ ⟨0, Nat.succ_pos _⟩).1 x
      have := rat_mul_nonneg h0 (show 0 ≤ expProd (tailFin μ) (fun y => f (consFin x y) * g (consFin x y)) - F x * G x by grind)
      grind
    simp only [expProd] at hcheb ⊢
    exact Rat.le_trans hcheb hstep

/-- Independence of coordinate `i` from any function `g` not depending on `i`. -/
theorem expProd_coord_indep {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (i : Fin S) (φ : Fin M → Rat) (g : (Fin S → Fin M) → Rat)
    (hg : ∀ ω v, g (setCoord ω i v) = g ω) :
    expProd μ (fun ω => φ (ω i) * g ω) =
    sumFinRat (fun x => μ i x * φ x) * expProd μ g := by
  induction S with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have htail : ∀ j, IsProb (tailFin μ j) := fun j => hμ ⟨j.val + 1, by omega⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
      subst hi_eq
      have hconst_g : ∀ x₁ x₂ : Fin M, ∀ y : Fin k → Fin M, g (consFin x₁ y) = g (consFin x₂ y) := by
        intro x₁ x₂ y
        have hset : setCoord (consFin x₂ y) ⟨0, Nat.succ_pos _⟩ x₁ = consFin x₁ y := by
          funext j; simp only [setCoord, consFin]
          by_cases hj : j.val = 0
          · have : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj; simp [this]
          · have hne : j ≠ 0 := fun h => hj (by rw [h]; rfl)
            simp [hj, hne]
        rw [← hset, hg]
      cases M with
      | zero => simp [expProd, sumFinRat, sumListRat]
      | succ M' =>
        let z0 : Fin (M' + 1) := ⟨0, Nat.succ_pos _⟩
        have h1 : ∀ x : Fin (M' + 1),
            expProd (tailFin μ) (fun y => φ (consFin x y ⟨0, Nat.succ_pos _⟩) * g (consFin x y)) =
            φ x * expProd (tailFin μ) (fun y => g (consFin z0 y)) := fun x => by
          rw [expProd_congr _ _ (fun y => φ x * g (consFin z0 y)) (fun y => by simp [consFin, hconst_g x z0 y]),
              expProd_mul_left]
        have h2 : expProd μ g = expProd (tailFin μ) (fun y => g (consFin z0 y)) := by
          simp only [expProd]
          rw [sumFinRat_congr _ (fun x => μ ⟨0, Nat.succ_pos _⟩ x * expProd (tailFin μ) (fun y => g (consFin z0 y)))
                (fun x => by congr 1; exact expProd_congr _ _ _ fun y => hconst_g x z0 y),
              sumFinRat_mul_right, (hμ ⟨0, Nat.succ_pos _⟩).2]; grind
        rw [h2]; simp only [expProd]
        rw [← sumFinRat_mul_right]; apply sumFinRat_congr; intro x; rw [h1 x]; grind
    · let i' : Fin k := ⟨i.val - 1, by omega⟩
      have hi_val : (⟨i'.val + 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by simp [i']; omega)
      simp only [expProd]
      have hstep : ∀ x : Fin M,
          expProd (tailFin μ) (fun y => φ (consFin x y i) * g (consFin x y)) =
          sumFinRat (fun v => μ i v * φ v) * expProd (tailFin μ) (fun y => g (consFin x y)) := by
        intro x
        rw [expProd_congr _ _ (fun y => φ (y i') * g (consFin x y)) (fun y => by simp [consFin, hi0, i'])]
        have hg' : ∀ y v, g (consFin x (setCoord y i' v)) = g (consFin x y) := by
          intro y v
          have hset : consFin x (setCoord y i' v) = setCoord (consFin x y) i v := by
            funext j; simp only [consFin, setCoord]
            by_cases hj0 : j.val = 0
            · have hji : j ≠ i := fun h => hi0 (by rw [← h]; exact hj0)
              simp [hj0, hji]
            · simp only [hj0, ↓reduceDIte]
              by_cases hji : j = i
              · subst hji; simp [i']
              · have hne : (⟨j.val - 1, by omega⟩ : Fin k) ≠ i' := fun h =>
                  hji (Fin.ext (by have := congrArg Fin.val h; simp [i'] at this; omega))
                simp [hji, hne]
          rw [hset, hg]
        simpa only [tailFin, hi_val] using ih (tailFin μ) htail i' (fun y => g (consFin x y)) hg'
      rw [← sumFinRat_mul_left]; apply sumFinRat_congr; intro x; rw [hstep x]; grind

theorem expProd_marginal_coord {M S : Nat} (μ : Fin S → (Fin M → Rat)) (hμ : ∀ i, IsProb (μ i))
    (i : Fin S) (φ : Fin M → Rat) :
    expProd μ (fun ω => φ (ω i)) = sumFinRat (fun x => μ i x * φ x) := by
  have h := expProd_coord_indep μ hμ i φ (fun _ => 1) (fun _ _ => rfl)
  simp only [Rat.mul_one] at h
  rw [expProd_const μ hμ 1, Rat.mul_one] at h
  exact h

end SplitPriceProb
