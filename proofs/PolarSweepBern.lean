module

public import PolarSweepWordsConc

/-!
# `PolarSweepBern`: Exact Bernoulli Product Expectations & Half-Layer Pushforwards

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines `bernWeight` and `bernExpect` on `allWords n` with `Pr[x_i = false] = p`, and proves:
1. Recursion (`bernExpect_succ`), block factorization (`bernExpect_split`), and weight decomposition.
2. Exact half-layer pushforwards (`bernExpect_and_half`, `bernExpect_or_half`) for comparator layers.
3. Exact binomial mean/variance (`bernExpect_weight_var`) and Cauchy–Schwarz (`bernExpect_sq_le`).
-/

@[expose] public section

namespace PolarSweepBern

open DarbouxLog SubtreeBudgetComb SubtreeBudgetWords

def bernWeight {n : Nat} (p : Rat) (x : Fin n → Bool) : Rat :=
  (1 - p) ^ weight x * p ^ (n - weight x)

def bernExpect (n : Nat) (p : Rat) (f : (Fin n → Bool) → Rat) : Rat :=
  sumListRat (fun x => bernWeight p x * f x) (allWords n)

theorem bernWeight_nonneg {n : Nat} {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ bernWeight p x :=
  rat_mul_nonneg (rat_pow_nonneg (by grind) _) (rat_pow_nonneg hp0 _)

theorem bernExpect_add (n : Nat) (p : Rat) (f g : (Fin n → Bool) → Rat) :
    bernExpect n p (fun x => f x + g x) = bernExpect n p f + bernExpect n p g := by
  unfold bernExpect; rw [← sumListRat_add]; exact sumListRat_congr fun _ _ => by grind

theorem bernExpect_sub (n : Nat) (p : Rat) (f g : (Fin n → Bool) → Rat) :
    bernExpect n p (fun x => f x - g x) = bernExpect n p f - bernExpect n p g := by
  have := bernExpect_add n p (fun x => f x - g x) g
  have hcon : (fun x => f x - g x + g x) = f := funext fun x => by grind
  rw [hcon] at this; grind

theorem bernExpect_smul (n : Nat) (p c : Rat) (f : (Fin n → Bool) → Rat) :
    bernExpect n p (fun x => c * f x) = c * bernExpect n p f := by
  unfold bernExpect; rw [← sumListRat_smul]; exact sumListRat_congr fun _ _ => by grind

theorem bernExpect_congr {n : Nat} {p : Rat} {f g : (Fin n → Bool) → Rat}
    (h : ∀ x, f x = g x) : bernExpect n p f = bernExpect n p g := by
  unfold bernExpect; exact sumListRat_congr fun x _ => by rw [h x]

theorem bernExpect_mono {n : Nat} {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : (Fin n → Bool) → Rat} (h : ∀ x, f x ≤ g x) :
    bernExpect n p f ≤ bernExpect n p g := by
  unfold bernExpect
  exact sumListRat_mono fun x _ => Rat.mul_le_mul_of_nonneg_left (h x) (bernWeight_nonneg hp0 hp1 x)

theorem bernExpect_zero (p : Rat) (f : (Fin 0 → Bool) → Rat) :
    bernExpect 0 p f = f Fin.elim0 := by
  unfold bernExpect bernWeight allWords weight; simp [sumListRat]; grind

theorem bernExpect_succ (n : Nat) (p : Rat) (f : (Fin (n + 1) → Bool) → Rat) :
    bernExpect (n + 1) p f =
      p * bernExpect n p (fun x => f (snocWord x false)) +
      (1 - p) * bernExpect n p (fun x => f (snocWord x true)) := by
  change sumListRat (fun x => bernWeight p x * f x)
      ((allWords n).map (fun x => snocWord x false) ++ (allWords n).map (fun x => snocWord x true)) =
    p * sumListRat (fun x => bernWeight p x * f (snocWord x false)) (allWords n) +
    (1 - p) * sumListRat (fun x => bernWeight p x * f (snocWord x true)) (allWords n)
  rw [sumListRat_append, sumListRat_map, sumListRat_map, ← sumListRat_smul, ← sumListRat_smul]
  congr 1
  · refine sumListRat_congr fun x _ => ?_
    have hw := weight_le n x; unfold bernWeight
    rw [weight_snoc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [show n + 1 - weight x = (n - weight x) + 1 by omega, Rat.pow_succ]; grind
  · refine sumListRat_congr fun x _ => ?_
    have hw := weight_le n x; unfold bernWeight
    rw [weight_snoc]; simp only [↓reduceIte]
    rw [show n + 1 - (weight x + 1) = n - weight x by omega, Rat.pow_succ]; grind

theorem bernExpect_const (n : Nat) (p c : Rat) : bernExpect n p (fun _ => c) = c := by
  induction n with
  | zero => exact bernExpect_zero p _
  | succ k ih => rw [bernExpect_succ, ih]; grind

theorem bernExpect_nonneg {n : Nat} {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (Fin n → Bool) → Rat} (h : ∀ x, 0 ≤ f x) : 0 ≤ bernExpect n p f := by
  rw [← bernExpect_const n p 0]; exact bernExpect_mono hp0 hp1 h

def concatWord {m k : Nat} (x : Fin m → Bool) (y : Fin k → Bool) : Fin (m + k) → Bool :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else y ⟨i.val - m, by omega⟩

theorem bernExpect_split (m k : Nat) (p : Rat) (f : (Fin (m + k) → Bool) → Rat) :
    bernExpect (m + k) p f = bernExpect m p (fun x => bernExpect k p (fun y => f (concatWord x y))) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, bernExpect_zero]
    exact bernExpect_congr fun x => by congr 1; funext i; unfold concatWord; simp [i.isLt]
  | succ r ih =>
    change bernExpect ((m + r) + 1) p f = _
    rw [bernExpect_succ, ih, ih]
    have hcomm : ∀ (b : Bool) (x : Fin m → Bool) (y : Fin r → Bool),
        snocWord (concatWord x y) b = concatWord x (snocWord y b) := fun b x y => by
      funext i; unfold snocWord concatWord
      by_cases h1 : i.val < m
      · simp [h1, show i.val < m + r by omega]
      · by_cases h2 : i.val < m + r
        · simp [h1, h2, show i.val - m < r by omega]
        · simp [h1, h2, show ¬(i.val - m < r) by omega]
    rw [← bernExpect_smul, ← bernExpect_smul, ← bernExpect_add]
    exact bernExpect_congr fun x => by
      rw [bernExpect_succ]; congr 2
      · exact bernExpect_congr fun y => by rw [hcomm false]
      · exact bernExpect_congr fun y => by rw [hcomm true]

theorem bernExpect_and_half (m : Nat) (p : Rat) (g : (Fin m → Bool) → Rat) :
    bernExpect (m + m) p (fun z => g (fun i => z ⟨i.val, by omega⟩ && z ⟨m + i.val, by omega⟩)) =
      bernExpect m (2 * p - p * p) g := by
  rw [bernExpect_split]
  have hcon : bernExpect m p (fun x => bernExpect m p (fun y => g (fun i => concatWord x y ⟨i.val, by omega⟩ && concatWord x y ⟨m + i.val, by omega⟩))) =
      bernExpect m p (fun x => bernExpect m p (fun y => g (fun i => x i && y i))) :=
    bernExpect_congr fun x => bernExpect_congr fun y => by
      congr 1; funext i; unfold concatWord
      simp only [i.isLt, ↓reduceDIte, show ¬(m + i.val < m) by omega, Nat.add_sub_cancel_left]
  rw [hcon]
  suffices ∀ (k : Nat) (h : (Fin k → Bool) → Rat),
      bernExpect k p (fun x => bernExpect k p (fun y => h (fun i => x i && y i))) =
      bernExpect k (2 * p - p * p) h from this m g
  intro k; induction k with
  | zero =>
    intro h; simp only [bernExpect_zero]; congr 1; funext i; exact Fin.elim0 i
  | succ r ih =>
    intro h
    rw [bernExpect_succ]
    have hsn : ∀ (b1 b2 : Bool) (x y : Fin r → Bool),
        (fun i : Fin (r + 1) => snocWord x b1 i && snocWord y b2 i) = snocWord (fun i => x i && y i) (b1 && b2) := by
      intro b1 b2 x y; funext i; unfold snocWord; by_cases hi : i.val < r <;> simp [hi]
    have hexp : ∀ b1 : Bool,
        bernExpect r p (fun x => bernExpect (r + 1) p (fun y => h (fun i => snocWord x b1 i && y i))) =
        p * bernExpect r (2 * p - p * p) (fun u => h (snocWord u (b1 && false))) +
        (1 - p) * bernExpect r (2 * p - p * p) (fun u => h (snocWord u (b1 && true))) := fun b1 => by
      have h1 := bernExpect_congr (n := r) (p := p)
        (f := fun x => bernExpect (r + 1) p (fun y => h (fun i => snocWord x b1 i && y i)))
        (g := fun x => p * bernExpect r p (fun y => h (snocWord (fun i => x i && y i) (b1 && false))) +
          (1 - p) * bernExpect r p (fun y => h (snocWord (fun i => x i && y i) (b1 && true))))
        fun x => by
          rw [bernExpect_succ]; congr 2
          · exact bernExpect_congr fun y => by rw [hsn]
          · exact bernExpect_congr fun y => by rw [hsn]
      rw [h1, bernExpect_add, bernExpect_smul, bernExpect_smul,
          ih (fun u => h (snocWord u (b1 && false))), ih (fun u => h (snocWord u (b1 && true)))]
    rw [hexp false, hexp true, bernExpect_succ]
    simp only [Bool.false_and, Bool.true_and, Bool.and_false]
    grind

theorem bernExpect_or_half (m : Nat) (p : Rat) (g : (Fin m → Bool) → Rat) :
    bernExpect (m + m) p (fun z => g (fun i => z ⟨i.val, by omega⟩ || z ⟨m + i.val, by omega⟩)) =
      bernExpect m (p * p) g := by
  rw [bernExpect_split]
  have hcon : bernExpect m p (fun x => bernExpect m p (fun y => g (fun i => concatWord x y ⟨i.val, by omega⟩ || concatWord x y ⟨m + i.val, by omega⟩))) =
      bernExpect m p (fun x => bernExpect m p (fun y => g (fun i => x i || y i))) :=
    bernExpect_congr fun x => bernExpect_congr fun y => by
      congr 1; funext i; unfold concatWord
      simp only [i.isLt, ↓reduceDIte, show ¬(m + i.val < m) by omega, Nat.add_sub_cancel_left]
  rw [hcon]
  suffices ∀ (k : Nat) (h : (Fin k → Bool) → Rat),
      bernExpect k p (fun x => bernExpect k p (fun y => h (fun i => x i || y i))) =
      bernExpect k (p * p) h from this m g
  intro k; induction k with
  | zero => intro h; simp only [bernExpect_zero]; congr 1; funext i; exact Fin.elim0 i
  | succ r ih =>
    intro h; rw [bernExpect_succ]
    have hsn : ∀ (b1 b2 : Bool) (x y : Fin r → Bool),
        (fun i : Fin (r + 1) => snocWord x b1 i || snocWord y b2 i) = snocWord (fun i => x i || y i) (b1 || b2) := by
      intro b1 b2 x y; funext i; unfold snocWord; by_cases hi : i.val < r <;> simp [hi]
    have hexp : ∀ b1 : Bool,
        bernExpect r p (fun x => bernExpect (r + 1) p (fun y => h (fun i => snocWord x b1 i || y i))) =
        p * bernExpect r (p * p) (fun u => h (snocWord u (b1 || false))) +
        (1 - p) * bernExpect r (p * p) (fun u => h (snocWord u (b1 || true))) := fun b1 => by
      have h1 := bernExpect_congr (n := r) (p := p)
        (f := fun x => bernExpect (r + 1) p (fun y => h (fun i => snocWord x b1 i || y i)))
        (g := fun x => p * bernExpect r p (fun y => h (snocWord (fun i => x i || y i) (b1 || false))) +
          (1 - p) * bernExpect r p (fun y => h (snocWord (fun i => x i || y i) (b1 || true))))
        fun x => by
          rw [bernExpect_succ]; congr 2
          · exact bernExpect_congr fun y => by rw [hsn]
          · exact bernExpect_congr fun y => by rw [hsn]
      rw [h1, bernExpect_add, bernExpect_smul, bernExpect_smul,
          ih (fun u => h (snocWord u (b1 || false))), ih (fun u => h (snocWord u (b1 || true)))]
    rw [hexp false, hexp true, bernExpect_succ]
    simp only [Bool.false_or, Bool.true_or, Bool.or_true]
    grind

theorem bernExpect_eq_sum_weights (n : Nat) (p : Rat) (f : (Fin n → Bool) → Rat) :
    bernExpect n p f =
      sumRange (n + 1) (fun k => (1 - p) ^ k * p ^ (n - k) * sumListRat f (wordsOfWeight n k)) := by
  have hpart : ∀ (m : Nat) (g : (Fin n → Bool) → Rat),
      sumRange m (fun k => sumListRat (fun x => if weight x == k then g x else 0) (allWords n)) =
      sumListRat (fun x => if weight x < m then g x else 0) (allWords n) := fun m g => by
    induction m with
    | zero =>
      simp only [sumRange, Nat.not_lt_zero, ↓reduceIte]
      rw [sumListRat_const]; grind
    | succ r ih =>
      rw [sumRange, ih, ← sumListRat_add]
      refine sumListRat_congr fun x _ => ?_
      by_cases h1 : weight x < r
      · have hne : (weight x == r) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [h1, hne, show weight x < r + 1 by omega, Bool.false_eq_true, ↓reduceIte]; grind
      · by_cases h2 : weight x = r
        · simp only [h2, beq_self_eq_true, show r < r + 1 by omega, ↓reduceIte]; grind
        · have hne : (weight x == r) = false := beq_eq_false_iff_ne.mpr h2
          simp only [h1, hne, show ¬(weight x < r + 1) by omega, Bool.false_eq_true, ↓reduceIte]; grind
  have htot := hpart (n + 1) (fun x => bernWeight p x * f x)
  have hlt : sumListRat (fun x => if weight x < n + 1 then bernWeight p x * f x else 0) (allWords n) = bernExpect n p f := by
    unfold bernExpect; exact sumListRat_congr fun x _ => by simp [show weight x < n + 1 by have := weight_le n x; omega]
  rw [← hlt, ← htot]
  refine sumRange_congr (n + 1) _ _ fun k _ => ?_
  unfold wordsOfWeight; rw [sumListRat_filter_ind, ← sumListRat_smul]
  refine sumListRat_congr fun x _ => ?_
  by_cases hwk : weight x = k
  · unfold bernWeight; simp only [hwk, beq_self_eq_true, ↓reduceIte]
  · simp only [beq_eq_false_iff_ne.mpr hwk, Bool.false_eq_true, ↓reduceIte]; grind

theorem bernExpect_weight_mean (n : Nat) (p : Rat) :
    bernExpect n p (fun x => (weight x : Rat)) = (n : Rat) * (1 - p) := by
  induction n with
  | zero => rw [bernExpect_zero]; unfold weight; simp
  | succ k ih =>
    rw [bernExpect_succ]
    have h0 : bernExpect k p (fun x => (weight (snocWord x false) : Rat)) = (k : Rat) * (1 - p) :=
      (bernExpect_congr fun x => by rw [weight_snoc]; simp).trans ih
    have h1 : bernExpect k p (fun x => (weight (snocWord x true) : Rat)) = (k : Rat) * (1 - p) + 1 := by
      have hcon := bernExpect_congr (n := k) (p := p)
        (f := fun x => (weight (snocWord x true) : Rat)) (g := fun x => (weight x : Rat) + 1)
        fun x => by rw [weight_snoc]; simp [Rat.natCast_add]
      rw [hcon, bernExpect_add, ih, bernExpect_const]
    rw [h0, h1, Rat.natCast_add]; grind

theorem bernExpect_weight_var (n : Nat) (p : Rat) :
    bernExpect n p (fun x => ((weight x : Rat) - (n : Rat) * (1 - p)) * ((weight x : Rat) - (n : Rat) * (1 - p))) =
      (n : Rat) * p * (1 - p) := by
  induction n with
  | zero => rw [bernExpect_zero]; unfold weight; simp; grind
  | succ k ih =>
    rw [bernExpect_succ]
    let μ := (k : Rat) * (1 - p)
    have hshift0 : ∀ x : Fin k → Bool,
        ((weight (snocWord x false) : Rat) - ((k + 1 : Nat) : Rat) * (1 - p)) *
        ((weight (snocWord x false) : Rat) - ((k + 1 : Nat) : Rat) * (1 - p)) =
        ((weight x : Rat) - μ) * ((weight x : Rat) - μ) - 2 * (1 - p) * ((weight x : Rat) - μ) + (1 - p) * (1 - p) := fun x => by
      rw [weight_snoc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Rat.natCast_add]; dsimp only [μ]; grind
    have hshift1 : ∀ x : Fin k → Bool,
        ((weight (snocWord x true) : Rat) - ((k + 1 : Nat) : Rat) * (1 - p)) *
        ((weight (snocWord x true) : Rat) - ((k + 1 : Nat) : Rat) * (1 - p)) =
        ((weight x : Rat) - μ) * ((weight x : Rat) - μ) + 2 * p * ((weight x : Rat) - μ) + p * p := fun x => by
      rw [weight_snoc]; simp only [↓reduceIte, Rat.natCast_add]; dsimp only [μ]; grind
    have hmean0 : bernExpect k p (fun x => (weight x : Rat) - μ) = 0 := by
      rw [bernExpect_sub, bernExpect_weight_mean, bernExpect_const]; dsimp only [μ]; grind
    rw [bernExpect_congr hshift0, bernExpect_congr hshift1]
    simp only [bernExpect_add, bernExpect_sub, bernExpect_smul, bernExpect_const, hmean0]
    dsimp only [μ]; rw [ih, Rat.natCast_add]; grind

theorem bernExpect_sq_le {n : Nat} {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin n → Bool) → Rat) :
    bernExpect n p f * bernExpect n p f ≤ bernExpect n p (fun x => f x * f x) := by
  let t := bernExpect n p f
  have hnn : 0 ≤ bernExpect n p (fun x => (f x - t) * (f x - t)) :=
    bernExpect_nonneg hp0 hp1 fun x => by
      by_cases h : 0 ≤ f x - t; · exact rat_mul_nonneg h h
      · have := rat_mul_nonneg (show 0 ≤ -(f x - t) by grind) (show 0 ≤ -(f x - t) by grind); grind
  have hexp : bernExpect n p (fun x => (f x - t) * (f x - t)) =
      bernExpect n p (fun x => f x * f x) - 2 * t * bernExpect n p f + t * t := by
    rw [bernExpect_congr fun x => show (f x - t) * (f x - t) = f x * f x - (2 * t) * f x + t * t by grind]
    rw [bernExpect_add, bernExpect_sub, bernExpect_smul, bernExpect_const]
  rw [hexp] at hnn; dsimp only [t] at hnn; grind

end PolarSweepBern

end
