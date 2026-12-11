module

public import EntropyVariancePotential

/-!
# `SortingLowerBound`: Machine-Checked `1.2450 n log₂ n` Sorting-Network Size Lower Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).

Combines:
1. Boolean FKG / Harris positive correlation on `{0, 1}^n` (`boolean_fkg`).
2. Entropy–variance potential telescoping across any comparator network (`avgCollisions_ge_potential_drop`).
3. Elementary coupling + Cauchy-Schwarz output potential bound (`output_potential_le`).
4. Red–Blue Splitting / Binomial Pruning (`binomial_pruning`).
5. Zero-table strong induction for all `n ≥ 1`, yielding two pure-`Nat` headline theorems:
   - `sort_lower_bound_factorial`:
       `∀ n ≥ 1, ∀ net : Net n, Sorts n net → (fact n) ^ 249 ≤ 2 ^ (200 * net.length + 11400 * n)`
   - `sort_lower_bound_pow2`:
       `∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net → 249 * m * 2 ^ m ≤ 200 * net.length + 12000 * 2 ^ m`
   (i.e. `S(2^m) ≥ 1.2450 N log₂ N - 60 N` for all `N = 2^m`, strictly improving the
    31-year-old `1.12 n log₂ n` STOC 1995 lower bound of Kahalé–Leighton–Ma–Plaxton–Suel–Szemerédi).
-/

@[expose] public section

namespace SortingLowerBound

open DarbouxLog EntropyVariancePotential

/-! ### Part 1: Comparator Networks, Sorting, and Collisions -/

/-- A directed comparator putting `min` on `lo` and `max` on `hi`. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

abbrev Net (n : Nat) := List (CE n)

def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

/-- Number of `0`-`1` cross-cut comparators (collisions) encountered on binary input `v`. -/
def collisions {n : Nat} : Net n → (Fin n → Bool) → Nat
  | [], _ => 0
  | c :: cs, v => (if v c.lo ≠ v c.hi then 1 else 0) + collisions cs (c.applyBool v)

theorem applyNet_append {n : Nat} (net1 net2 : Net n) (v : Fin n → Bool) :
    applyNet (net1 ++ net2) v = applyNet net2 (applyNet net1 v) := by
  induction net1 generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyBool v)

/-! ### Part 2: Finite Sums Over `{0, 1}^n`, Boolean FKG, and Binomial Moments -/

def consBool {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else x ⟨i.val - 1, by omega⟩

/-- Sum of a `Nat`-valued function over all `2^n` Boolean inputs `Fin n → Bool`. -/
def sumBool : (n : Nat) → ((Fin n → Bool) → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumBool n (fun x => f (consBool false x)) + sumBool n (fun x => f (consBool true x))

/-- Sum of a `QReal`-valued function over all `2^n` Boolean inputs `Fin n → Bool`. -/
def sumBoolQ : (n : Nat) → ((Fin n → Bool) → QReal) → QReal
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumBoolQ n (fun x => f (consBool false x)) + sumBoolQ n (fun x => f (consBool true x))

theorem sumBool_const (n c : Nat) : sumBool n (fun _ => c) = c * 2 ^ n := by
  induction n with
  | zero => simp [sumBool]
  | succ k ih => rw [sumBool, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

theorem sumBool_add (n : Nat) (f g : (Fin n → Bool) → Nat) :
    sumBool n (fun x => f x + g x) = sumBool n f + sumBool n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBool, ih]; omega

theorem sumBool_mul (n c : Nat) (f : (Fin n → Bool) → Nat) :
    sumBool n (fun x => c * f x) = c * sumBool n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBool, ih, Nat.mul_add]

theorem sumBool_mono (n : Nat) (f g : (Fin n → Bool) → Nat) (h : ∀ x, f x ≤ g x) :
    sumBool n f ≤ sumBool n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBool]
    exact Nat.add_le_add (ih _ _ fun x => h _) (ih _ _ fun x => h _)

theorem sumBool_congr (n : Nat) (f g : (Fin n → Bool) → Nat) (h : ∀ x, f x = g x) :
    sumBool n f = sumBool n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBool]
    rw [ih _ _ (fun x => h _), ih _ _ (fun x => h _)]

theorem sumBool_le_pow2 (n : Nat) (f : (Fin n → Bool) → Bool) :
    sumBool n (fun x => if f x then 1 else 0) ≤ 2 ^ n := by
  calc sumBool n (fun x => if f x then 1 else 0)
      ≤ sumBool n (fun _ => 1) := sumBool_mono n _ _ fun x => by cases f x <;> decide
    _ = 2 ^ n := by rw [sumBool_const, Nat.one_mul]

theorem sumBool_coord (n : Nat) (i : Fin n) :
    sumBool n (fun x => if x i then 1 else 0) = 2 ^ (n - 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumBool, Nat.add_sub_cancel]
    by_cases h0 : i.val = 0
    · have h1 : (fun x : Fin k → Bool => if consBool false x i then 1 else 0) = (fun _ => 0) := by
        funext x; simp [consBool, h0]
      have h2 : (fun x : Fin k → Bool => if consBool true x i then 1 else 0) = (fun _ => 1) := by
        funext x; simp [consBool, h0]
      rw [h1, h2, sumBool_const, sumBool_const]; omega
    · let j : Fin k := ⟨i.val - 1, by omega⟩
      have h1 : (fun x : Fin k → Bool => if consBool false x i then 1 else 0) =
          (fun x => if x j then 1 else 0) := by funext x; simp [consBool, h0, j]
      have h2 : (fun x : Fin k → Bool => if consBool true x i then 1 else 0) =
          (fun x => if x j then 1 else 0) := by funext x; simp [consBool, h0, j]
      rw [h1, h2, ih j]
      cases k with
      | zero => exact Fin.elim0 j
      | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega

theorem sumBoolQ_const (n : Nat) (c : QReal) : sumBoolQ n (fun _ => c) = ((2 ^ n : Nat) : Rat) • c := by
  induction n with
  | zero => simp [sumBoolQ, show ((1 : Nat) : Rat) = 1 from rfl, QReal.one_smul]
  | succ k ih =>
    simp only [sumBoolQ, ih, ← QReal.add_smul]
    congr 1; rw [Nat.pow_succ, Rat.natCast_mul]; grind

theorem sumBoolQ_add (n : Nat) (f g : (Fin n → Bool) → QReal) :
    sumBoolQ n (fun x => f x + g x) = sumBoolQ n f + sumBoolQ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumBoolQ, ih]
    ac_rfl

theorem sumBoolQ_mono (n : Nat) (f g : (Fin n → Bool) → QReal) (h : ∀ x, f x ≤ g x) :
    sumBoolQ n f ≤ sumBoolQ n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBoolQ]
    exact QReal.add_le_add (ih _ _ fun x => h _) (ih _ _ fun x => h _)

theorem sumBoolQ_congr (n : Nat) (f g : (Fin n → Bool) → QReal) (h : ∀ x, f x = g x) :
    sumBoolQ n f = sumBoolQ n g := by
  induction n with
  | zero => exact h _
  | succ k ih =>
    simp only [sumBoolQ]
    rw [ih _ _ (fun x => h _), ih _ _ (fun x => h _)]

theorem sumBoolQ_ofNat_smul (n : Nat) (f : (Fin n → Bool) → Nat) (c : QReal) :
    sumBoolQ n (fun x => (f x : Rat) • c) = ((sumBool n f : Nat) : Rat) • c := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumBoolQ, sumBool, ih, Rat.natCast_add, QReal.add_smul]

theorem sumBoolQ_ofRat_nat (n : Nat) (f : (Fin n → Bool) → Nat) :
    sumBoolQ n (fun x => QReal.ofRat (f x : Rat)) = QReal.ofRat ((sumBool n f : Nat) : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumBoolQ, sumBool, ih, Rat.natCast_add, QReal.ofRat_add]

theorem sumBoolQ_sub (n : Nat) (f g : (Fin n → Bool) → QReal) :
    sumBoolQ n (fun x => f x - g x) = sumBoolQ n f - sumBoolQ n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumBoolQ]
    rw [ih (fun x => f (consBool false x)) (fun x => g (consBool false x)),
        ih (fun x => f (consBool true x)) (fun x => g (consBool true x))]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add]
    ac_rfl

/-- Monotone Boolean function on `{0, 1}^n`. -/
def MonotoneBool {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- **Boolean FKG / Harris Positive-Correlation Inequality** (15-line induction on `n`):
    For monotone `f, g : (Fin n → Bool) → Bool`,
    `(∑ f) * (∑ g) ≤ 2^n * ∑ (f && g)`. -/
theorem boolean_fkg (n : Nat) (f g : (Fin n → Bool) → Bool)
    (hf : MonotoneBool f) (hg : MonotoneBool g) :
    sumBool n (fun x => if f x then 1 else 0) * sumBool n (fun x => if g x then 1 else 0) ≤
      2 ^ n * sumBool n (fun x => if f x && g x then 1 else 0) := by
  induction n with
  | zero =>
    simp only [sumBool, Nat.pow_zero, Nat.one_mul]
    cases f (fun i => Fin.elim0 i) <;> cases g (fun i => Fin.elim0 i) <;> decide
  | succ k ih =>
    let f0 := fun x => f (consBool false x)
    let f1 := fun x => f (consBool true x)
    let g0 := fun x => g (consBool false x)
    let g1 := fun x => g (consBool true x)
    have hcons : ∀ (b : Bool) (x y : Fin k → Bool),
        (∀ i, x i = true → y i = true) → ∀ i, consBool b x i = true → consBool b y i = true := by
      intro b x y hxy i hi
      simp only [consBool] at hi ⊢
      split at hi
      · next h => simp [h, hi]
      · next h => simp [h]; exact hxy _ hi
    have h01 : ∀ (x : Fin k → Bool) (i : Fin (k + 1)), consBool false x i = true → consBool true x i = true := by
      intro x i hi; simp only [consBool] at hi ⊢
      split at hi
      · next h => simp [h]
      · next h => simp [h, hi]
    have hf0 : MonotoneBool f0 := fun x y hxy => hf _ _ (hcons false x y hxy)
    have hf1 : MonotoneBool f1 := fun x y hxy => hf _ _ (hcons true x y hxy)
    have hg0 : MonotoneBool g0 := fun x y hxy => hg _ _ (hcons false x y hxy)
    have hg1 : MonotoneBool g1 := fun x y hxy => hg _ _ (hcons true x y hxy)
    have hF : sumBool k (fun x => if f0 x then 1 else 0) ≤ sumBool k (fun x => if f1 x then 1 else 0) :=
      sumBool_mono k _ _ fun x => by
        by_cases h : f0 x = true
        · have h1 : f1 x = true := hf _ _ (h01 x) h
          simp [h, h1]
        · simp [h]
    have hG : sumBool k (fun x => if g0 x then 1 else 0) ≤ sumBool k (fun x => if g1 x then 1 else 0) :=
      sumBool_mono k _ _ fun x => by
        by_cases h : g0 x = true
        · have h1 : g1 x = true := hg _ _ (h01 x) h
          simp [h, h1]
        · simp [h]
    have ih0 := ih f0 g0 hf0 hg0
    have ih1 := ih f1 g1 hf1 hg1
    let F0 := sumBool k (fun x => if f0 x then 1 else 0)
    let F1 := sumBool k (fun x => if f1 x then 1 else 0)
    let G0 := sumBool k (fun x => if g0 x then 1 else 0)
    let G1 := sumBool k (fun x => if g1 x then 1 else 0)
    let H0 := sumBool k (fun x => if f0 x && g0 x then 1 else 0)
    let H1 := sumBool k (fun x => if f1 x && g1 x then 1 else 0)
    change (F0 + F1) * (G0 + G1) ≤ 2 ^ (k + 1) * (H0 + H1)
    -- Chebyshev: `(F0 + F1)(G0 + G1) ≤ 2(F0*G0 + F1*G1)` since `(F1 - F0)(G1 - G0) ≥ 0`!
    have hcheb : (F0 + F1) * (G0 + G1) ≤ 2 * (F0 * G0 + F1 * G1) := by
      have hdiff : (F1 - F0) * (G1 - G0) ≥ 0 := Nat.zero_le _
      have h1 : F0 * G1 + F1 * G0 ≤ F0 * G0 + F1 * G1 := by
        have hm : F0 * (G1 - G0) ≤ F1 * (G1 - G0) := Nat.mul_le_mul_right _ hF
        have e1 : F0 * G0 + F0 * (G1 - G0) = F0 * G1 := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hG]
        have e2 : F1 * G0 + F1 * (G1 - G0) = F1 * G1 := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hG]
        omega
      have hexp : (F0 + F1) * (G0 + G1) = F0 * G0 + F0 * G1 + F1 * G0 + F1 * G1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    have hpow : 2 ^ (k + 1) * (H0 + H1) = 2 * (2 ^ k * H0 + 2 ^ k * H1) := by
      rw [Nat.pow_succ, Nat.mul_add]; grind
    have hih : 2 * (F0 * G0 + F1 * G1) ≤ 2 * (2 ^ k * H0 + 2 ^ k * H1) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add ih0 ih1)
    omega

/-! ### Part 3: Potential Telescoping Across Any Comparator Network -/

def marg {n : Nat} (f : (Fin n → Bool) → Bool) : Rat :=
  (sumBool n (fun x => if f x then 1 else 0) : Rat) / ((2 ^ n : Nat) : Rat)

theorem marg_bounds {n : Nat} (f : (Fin n → Bool) → Bool) : 0 ≤ marg f ∧ marg f ≤ 1 := by
  unfold marg
  have h2p : (0 : Rat) < ((2 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  constructor
  · exact rat_div_nonneg (rat_natCast_nonneg _) h2p
  · rw [rat_div_le_iff h2p, Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (sumBool_le_pow2 n f)

theorem ce_preserves_monotone {n : Nat} (c : CE n) (st : (Fin n → Bool) → (Fin n → Bool))
    (hm : ∀ i, MonotoneBool (fun x => st x i)) :
    ∀ i, MonotoneBool (fun x => c.applyBool (st x) i) := by
  intro i x y hxy hi
  simp only [CE.applyBool] at hi ⊢
  split at hi
  · next h =>
    simp only [h, ↓reduceIte, Bool.and_eq_true] at hi ⊢
    exact ⟨hm c.lo x y hxy hi.1, hm c.hi x y hxy hi.2⟩
  · next h =>
    simp only [h, ↓reduceIte] at hi ⊢
    split at hi
    · next h2 =>
      simp only [h2, ↓reduceIte, Bool.or_eq_true] at hi ⊢
      rcases hi with h1 | h2'
      · exact Or.inl (hm c.lo x y hxy h1)
      · exact Or.inr (hm c.hi x y hxy h2')
    · next h2 =>
      simp only [h2, ↓reduceIte] at hi ⊢
      exact hm i x y hxy hi

theorem sumFinQ_split_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (g : Fin n → QReal) :
    QReal.sumFinQ g = g a + g b + QReal.sumFinQ (fun i => if i = a ∨ i = b then 0 else g i) := by
  suffices h1 : ∀ (o : Fin n) (f : Fin n → QReal),
      QReal.sumFinQ f = f o + QReal.sumFinQ (fun i => if i = o then 0 else f i) by
    rw [h1 a g, h1 b (fun i => if i = a then 0 else g i)]
    simp only [Ne.symm hab, ↓reduceIte, QReal.add_assoc]
    congr 1; congr 1
    have hfn : (fun i => if i = b then (0 : QReal) else if i = a then 0 else g i) =
        (fun i => if i = a ∨ i = b then 0 else g i) := by
      funext i; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    rw [hfn]
  intro o f
  suffices ∀ l : List (Fin n), l.Nodup → o ∈ l →
      QReal.sumListQ f l = f o + QReal.sumListQ (fun i => if i = o then 0 else f i) l by
    exact this _ (List.nodup_finRange n) (List.mem_finRange o)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [QReal.sumListQ]
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte, QReal.zero_add]
      congr 1
      suffices ∀ m : List (Fin n), (∀ y ∈ m, y ≠ x) →
          QReal.sumListQ f m = QReal.sumListQ (fun i => if i = x then 0 else f i) m from
        this xs (fun y hy heq => hxnot (heq ▸ hy))
      intro m; induction m with
      | nil => intro _; rfl
      | cons z zs ihm =>
        intro hz
        simp only [QReal.sumListQ, hz z (List.mem_cons_self ..), ↓reduceIte,
                   ihm fun y hy => hz y (List.mem_cons_of_mem z hy)]
    · simp only [hxo, ↓reduceIte]
      have hmem' : o ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxo)
      rw [ih hxs hmem']
      ac_rfl

/-- Single-comparator potential drop is bounded by the gate's collision probability times `ln 2`. -/
theorem ce_potential_drop {n : Nat} (c : CE n) (st : (Fin n → Bool) → (Fin n → Bool))
    (hm : ∀ i, MonotoneBool (fun x => st x i)) :
    QReal.sumFinQ (fun i => phiNat (marg (fun x => st x i))) -
    QReal.sumFinQ (fun i => phiNat (marg (fun x => c.applyBool (st x) i))) ≤
    ((sumBool n (fun x => if st x c.lo ≠ st x c.hi then 1 else 0) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 := by
  by_cases hdeg : c.lo = c.hi
  · have hsame : ∀ x, c.applyBool (st x) = st x := by
      intro x; funext w; simp only [CE.applyBool, hdeg]
      by_cases hw : w = c.hi <;> simp [hw]
    have hzero : sumBool n (fun x => if st x c.lo ≠ st x c.hi then 1 else 0) = 0 := by
      rw [hdeg]
      have : (fun x : Fin n → Bool => if st x c.hi ≠ st x c.hi then 1 else 0) = (fun _ => 0) := by
        funext x; simp
      rw [this, sumBool_const, Nat.zero_mul]
    simp only [hsame, QReal.sub_self, hzero]
    rw [show ((0 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) = 0 by
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul], QReal.zero_smul]
    exact QReal.le_refl 0
  -- Non-degenerate comparator `c.lo ≠ c.hi`:
  let f : (Fin n → Bool) → Bool := fun x => st x c.lo
  let g : (Fin n → Bool) → Bool := fun x => st x c.hi
  let p : Rat := marg f
  let q : Rat := marg g
  let r : Rat := marg (fun x => f x && g x)
  have h2p : (0 : Rat) < ((2 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hp := marg_bounds f
  have hq := marg_bounds g
  -- FKG: `p * q ≤ r`!
  have hr_lo : p * q ≤ r := by
    have hfkg := boolean_fkg n f g (hm c.lo) (hm c.hi)
    have hrat : ((sumBool n (fun x => if f x then 1 else 0) * sumBool n (fun x => if g x then 1 else 0) : Nat) : Rat) ≤
        ((2 ^ n * sumBool n (fun x => if f x && g x then 1 else 0) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr hfkg
    simp only [Rat.natCast_mul] at hrat
    have h2ne : ((2 ^ n : Nat) : Rat) ≠ 0 := by grind
    have hdiv := rat_div_le_div_of_pos_right hrat (rat_mul_pos h2p h2p)
    have hlhs : (sumBool n (fun x => if f x then 1 else 0) : Rat) *
        (sumBool n (fun x => if g x then 1 else 0) : Rat) / (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) =
        p * q := by
      simp only [p, q, marg]
      rw [← rat_div_div h2ne h2ne, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hrhs : ((2 ^ n : Nat) : Rat) * (sumBool n (fun x => if f x && g x then 1 else 0) : Rat) /
        (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) = r := by
      simp only [r, marg]
      exact rat_mul_div_mul_left h2ne h2ne
    rwa [hlhs, hrhs] at hdiv
  have hr_p : r ≤ p := rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr
    (sumBool_mono n _ _ fun x => by cases h1 : st x c.lo <;> cases h2 : st x c.hi <;> simp [f, g, h1, h2])) h2p
  have hr_q : r ≤ q := rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr
    (sumBool_mono n _ _ fun x => by cases h1 : st x c.lo <;> cases h2 : st x c.hi <;> simp [f, g, h1, h2])) h2p
  have hor : marg (fun x => f x || g x) = p + q - r := by
    have hsum : sumBool n (fun x => if f x && g x then 1 else 0) +
        sumBool n (fun x => if f x || g x then 1 else 0) =
        sumBool n (fun x => if f x then 1 else 0) + sumBool n (fun x => if g x then 1 else 0) := by
      rw [← sumBool_add, ← sumBool_add]
      exact sumBool_congr n _ _ fun x => by cases f x <;> cases g x <;> simp
    have hrat := congrArg (fun k : Nat => (k : Rat) / ((2 ^ n : Nat) : Rat)) hsum
    simp only [Rat.natCast_add, ← rat_div_add_div] at hrat
    simp only [p, q, r, marg] at hrat ⊢; grind
  have hcoll : ((sumBool n (fun x => if st x c.lo ≠ st x c.hi then 1 else 0) : Rat) / ((2 ^ n : Nat) : Rat)) =
      p + q - 2 * r := by
    have hsum : sumBool n (fun x => if st x c.lo ≠ st x c.hi then 1 else 0) +
        2 * sumBool n (fun x => if f x && g x then 1 else 0) =
        sumBool n (fun x => if f x then 1 else 0) + sumBool n (fun x => if g x then 1 else 0) := by
      rw [← sumBool_mul, ← sumBool_add, ← sumBool_add]
      exact sumBool_congr n _ _ fun x => by
        simp only [f, g]
        by_cases h1 : st x c.lo = true <;> by_cases h2 : st x c.hi = true <;> simp [h1, h2]
    have hrat := congrArg (fun k : Nat => (k : Rat) / ((2 ^ n : Nat) : Rat)) hsum
    simp only [Rat.natCast_add, Rat.natCast_mul, ← rat_div_add_div] at hrat
    simp only [p, q, r, marg] at hrat ⊢
    rw [Rat.div_def] at hrat ⊢; grind
  -- Split both sums at `{c.lo, c.hi}`: all other wires are unchanged!
  rw [sumFinQ_split_two c.lo c.hi hdeg (fun i => phiNat (marg (fun x => st x i))),
      sumFinQ_split_two c.lo c.hi hdeg (fun i => phiNat (marg (fun x => c.applyBool (st x) i)))]
  have hrest :
      QReal.sumFinQ (fun i => if i = c.lo ∨ i = c.hi then 0 else phiNat (marg (fun x => st x i))) =
      QReal.sumFinQ (fun i => if i = c.lo ∨ i = c.hi then 0 else phiNat (marg (fun x => c.applyBool (st x) i))) := by
    congr 1; funext i
    by_cases h : i = c.lo ∨ i = c.hi
    · simp [h]
    · simp only [h, ↓reduceIte]
      have h1 : i ≠ c.lo := fun h' => h (Or.inl h')
      have h2 : i ≠ c.hi := fun h' => h (Or.inr h')
      congr 1; unfold marg; congr 1
      exact congrArg (fun k : Nat => (k : Rat))
        (sumBool_congr n _ _ fun x => by simp [CE.applyBool, h1, h2])
  have hlo_eq : marg (fun x => c.applyBool (st x) c.lo) = r := by
    unfold marg r; congr 1
    exact congrArg (fun k : Nat => (k : Rat)) (sumBool_congr n _ _ fun x => by simp [CE.applyBool, f, g])
  have hhi_eq : marg (fun x => c.applyBool (st x) c.hi) = p + q - r := by
    rw [← hor]; unfold marg; congr 1
    exact congrArg (fun k : Nat => (k : Rat))
      (sumBool_congr n _ _ fun x => by simp [CE.applyBool, Ne.symm hdeg, f, g])
  rw [hrest, hlo_eq, hhi_eq, hcoll]
  have hcancel : ∀ (A B C D R : QReal), (A + B + R) - (C + D + R) = A + B - C - D := by
    intro A B C D R
    simp only [QReal.sub_eq_add_neg, QReal.neg_add]
    calc A + B + R + (-C + -D + -R)
        = (A + B + -C + -D) + (R + -R) := by ac_rfl
      _ = A + B + -C + -D := by rw [QReal.add_neg_cancel, QReal.add_zero]
  rw [hcancel]
  exact phiNat_fkg_gate hp.1 hp.2 hq.1 hq.2 hr_lo hr_p hr_q

/-- **Telescoping Potential Lower Bound on Average Collisions:**
    For EVERY `net : Net n` (`n ≥ 1`),
    `((249/200) * n) • ln 2 - ∑_j phiNat(p_j^out) ≤ (avgCollisions net) • ln 2`. -/
theorem avgCollisions_ge_potential_drop {n : Nat} (hn : 1 ≤ n) (net : Net n) :
    ((249 / 200 : Rat) * (n : Rat)) • ln 2 -
    QReal.sumFinQ (fun i => phiNat (marg (fun x => applyNet net x i))) ≤
    ((sumBool n (fun x => collisions net x) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 := by
  suffices hgen : ∀ (cs : Net n) (st : (Fin n → Bool) → (Fin n → Bool)),
      (∀ i, MonotoneBool (fun x => st x i)) →
      QReal.sumFinQ (fun i => phiNat (marg (fun x => st x i))) -
      QReal.sumFinQ (fun i => phiNat (marg (fun x => applyNet cs (st x) i))) ≤
      ((sumBool n (fun x => collisions cs (st x)) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 by
    have hm0 : ∀ i : Fin n, MonotoneBool (fun x : Fin n → Bool => x i) := fun i _ _ hxy hi => hxy i hi
    have h := hgen net id hm0
    have hinit : QReal.sumFinQ (fun i : Fin n => phiNat (marg (fun x => x i))) =
        ((249 / 200 : Rat) * (n : Rat)) • ln 2 := by
      have hhalf : ∀ i : Fin n, marg (fun x : Fin n → Bool => x i) = 1 / 2 := by
        intro i; unfold marg
        rw [sumBool_coord n i]
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega
        rw [hpow, Rat.natCast_mul]
        have hne : ((2 ^ (n - 1) : Nat) : Rat) ≠ 0 := by
          have := rat_natCast_pos (Nat.pow_pos (a := 2) (n := n - 1) (by decide)); grind
        calc ((2 ^ (n - 1) : Nat) : Rat) / (((2 : Nat) : Rat) * ((2 ^ (n - 1) : Nat) : Rat))
            = (((2 ^ (n - 1) : Nat) : Rat) * 1) / (((2 ^ (n - 1) : Nat) : Rat) * 2) := by
                congr 1; grind; rw [Rat.mul_comm]; rfl
          _ = 1 / 2 := rat_mul_div_mul_left hne (by grind)
      have hfn : (fun i : Fin n => phiNat (marg (fun x : Fin n → Bool => x i))) =
          (fun _ => (249 / 200 : Rat) • ln 2) := by
        funext i; rw [hhalf i, phiNat_half]
      rw [hfn, QReal.sumFinQ_const, QReal.smul_smul, Rat.mul_comm]
    simpa [id, hinit] using h
  intro cs
  induction cs with
  | nil =>
    intro st _
    simp only [applyNet, collisions, QReal.sub_self]
    rw [sumBool_const, Nat.zero_mul]
    rw [show ((0 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) = 0 by
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul], QReal.zero_smul]
    exact QReal.le_refl 0
  | cons c rest ih =>
    intro st hm
    have h1 := ce_potential_drop c st hm
    have h2 := ih (fun x => c.applyBool (st x)) (ce_preserves_monotone c st hm)
    have hsum := QReal.add_le_add h1 h2
    have hlhs :
        (QReal.sumFinQ (fun i => phiNat (marg (fun x => st x i))) -
         QReal.sumFinQ (fun i => phiNat (marg (fun x => c.applyBool (st x) i)))) +
        (QReal.sumFinQ (fun i => phiNat (marg (fun x => c.applyBool (st x) i))) -
         QReal.sumFinQ (fun i => phiNat (marg (fun x => applyNet rest (c.applyBool (st x)) i)))) =
        QReal.sumFinQ (fun i => phiNat (marg (fun x => st x i))) -
        QReal.sumFinQ (fun i => phiNat (marg (fun x => applyNet (c :: rest) (st x) i))) := by
      simp only [applyNet, QReal.sub_eq_add_neg]
      let A := QReal.sumFinQ (fun i => phiNat (marg (fun x => st x i)))
      let B := QReal.sumFinQ (fun i => phiNat (marg (fun x => c.applyBool (st x) i)))
      let C := QReal.sumFinQ (fun i => phiNat (marg (fun x => applyNet rest (c.applyBool (st x)) i)))
      change (A + -B) + (B + -C) = A + -C
      calc (A + -B) + (B + -C) = (A + -C) + (-B + B) := by ac_rfl
        _ = A + -C := by rw [QReal.neg_add_cancel, QReal.add_zero]
    have hrhs :
        ((sumBool n (fun x => if st x c.lo ≠ st x c.hi then 1 else 0) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 +
        ((sumBool n (fun x => collisions rest (c.applyBool (st x))) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 =
        ((sumBool n (fun x => collisions (c :: rest) (st x)) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 := by
      rw [← QReal.add_smul, rat_div_add_div, ← Rat.natCast_add, ← sumBool_add]
      rfl
    rwa [hlhs, hrhs] at hsum

/-! ### Part 4: Output Potential Bound `∑_j phiNat(p_j^out) ≤ 3 * (r34 n + 1)` -/

/-- Exact integer fourth root of `n^3`: `r34 n ^ 4 ≤ n ^ 3 < (r34 n + 1) ^ 4`. -/
def r34 (n : Nat) : Nat := Nat.sqrt (Nat.sqrt (n ^ 3))

theorem r34_bounds (n : Nat) : r34 n ^ 4 ≤ n ^ 3 ∧ n ^ 3 < (r34 n + 1) ^ 4 := by
  let m := Nat.sqrt (n ^ 3)
  let r := Nat.sqrt m
  have hm1 : m * m ≤ n ^ 3 := Nat.sqrt_le (n ^ 3)
  have hm2 : n ^ 3 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n ^ 3)
  have hr1 : r * r ≤ m := Nat.sqrt_le m
  have hr2 : m < (r + 1) * (r + 1) := Nat.lt_succ_sqrt m
  constructor
  · have h1 : r ^ 4 = (r * r) * (r * r) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    calc r ^ 4 = (r * r) * (r * r) := h1
      _ ≤ m * m := Nat.mul_le_mul hr1 hr1
      _ ≤ n ^ 3 := hm1
  · have h2 : (r + 1) ^ 4 = ((r + 1) * (r + 1)) * ((r + 1) * (r + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hle : m + 1 ≤ (r + 1) * (r + 1) := hr2
    calc n ^ 3 < (m + 1) * (m + 1) := hm2
      _ ≤ ((r + 1) * (r + 1)) * ((r + 1) * (r + 1)) := Nat.mul_le_mul hle hle
      _ = (r + 1) ^ 4 := h2.symm

def countOnes {n : Nat} (v : Fin n → Bool) : Nat :=
  (List.finRange n).foldr (fun i acc => (if v i then 1 else 0) + acc) 0

theorem countOnes_consBool {n : Nat} (b : Bool) (x : Fin n → Bool) :
    countOnes (consBool b x) = (if b then 1 else 0) + countOnes x := by
  unfold countOnes
  have hrange : List.finRange (n + 1) =
      ⟨0, Nat.succ_pos n⟩ :: (List.finRange n).map (fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    rw [List.finRange_succ]; rfl
  rw [hrange, List.foldr_cons, List.foldr_map]
  simp only [consBool, ↓reduceDIte]
  congr 1

theorem countOnes_ce {n : Nat} (c : CE n) (v : Fin n → Bool) :
    countOnes (c.applyBool v) = countOnes v := by
  by_cases hdeg : c.lo = c.hi
  · have hsame : c.applyBool v = v := by
      funext w; simp only [CE.applyBool, hdeg]; by_cases hw : w = c.hi <;> simp [hw]
    rw [hsame]
  unfold countOnes
  suffices hsplit : ∀ (a b : Fin n), a ≠ b → ∀ (f : Fin n → Nat),
      (List.finRange n).foldr (fun i acc => f i + acc) 0 =
      f a + f b + (List.finRange n).foldr (fun i acc => (if i = a ∨ i = b then 0 else f i) + acc) 0 by
    rw [hsplit c.lo c.hi hdeg (fun i => if c.applyBool v i then 1 else 0),
        hsplit c.lo c.hi hdeg (fun i => if v i then 1 else 0)]
    have hrest :
        (List.finRange n).foldr (fun i acc => (if i = c.lo ∨ i = c.hi then 0 else if c.applyBool v i then 1 else 0) + acc) 0 =
        (List.finRange n).foldr (fun i acc => (if i = c.lo ∨ i = c.hi then 0 else if v i then 1 else 0) + acc) 0 := by
      congr 1; funext i acc
      by_cases h : i = c.lo ∨ i = c.hi
      · simp [h]
      · have h1 : i ≠ c.lo := fun h' => h (Or.inl h')
        have h2 : i ≠ c.hi := fun h' => h (Or.inr h')
        simp [CE.applyBool, h1, h2]
    rw [hrest]
    simp only [CE.applyBool, ↓reduceIte, Ne.symm hdeg]
    cases v c.lo <;> cases v c.hi <;> simp <;> omega
  intro a b hab f
  suffices h1 : ∀ (o : Fin n) (g : Fin n → Nat),
      (List.finRange n).foldr (fun i acc => g i + acc) 0 =
      g o + (List.finRange n).foldr (fun i acc => (if i = o then 0 else g i) + acc) 0 by
    rw [h1 a f, h1 b (fun i => if i = a then 0 else f i)]
    simp only [Ne.symm hab, ↓reduceIte]
    have hfn : (fun i acc => (if i = b then 0 else if i = a then 0 else f i) + acc) =
        (fun i acc => (if i = a ∨ i = b then 0 else f i) + acc) := by
      funext i acc; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
    rw [hfn]; omega
  intro o g
  suffices ∀ l : List (Fin n), l.Nodup → o ∈ l →
      l.foldr (fun i acc => g i + acc) 0 =
      g o + l.foldr (fun i acc => (if i = o then 0 else g i) + acc) 0 from
    this _ (List.nodup_finRange n) (List.mem_finRange o)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem; rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [List.foldr_cons]
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte, Nat.zero_add]; congr 1
      suffices ∀ m : List (Fin n), (∀ y ∈ m, y ≠ x) →
          m.foldr (fun i acc => g i + acc) 0 =
          m.foldr (fun i acc => (if i = x then 0 else g i) + acc) 0 from
        this xs (fun y hy heq => hxnot (heq ▸ hy))
      intro m; induction m with
      | nil => intro _; rfl
      | cons z zs ihm =>
        intro hz
        simp only [List.foldr_cons, hz z (List.mem_cons_self ..), ↓reduceIte,
                   ihm fun y hy => hz y (List.mem_cons_of_mem z hy)]
    · simp only [hxo, ↓reduceIte]
      have hmem' := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxo)
      have := ih hxs hmem'; omega

theorem countOnes_applyNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    countOnes (applyNet net v) = countOnes v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => rw [applyNet, ih, countOnes_ce]

theorem countOnes_le {n : Nat} (v : Fin n → Bool) : countOnes v ≤ n := by
  unfold countOnes
  suffices ∀ l : List (Fin n), l.foldr (fun i acc => (if v i then 1 else 0) + acc) 0 ≤ l.length by
    simpa using this (List.finRange n)
  intro l; induction l with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.length_cons]; cases v x <;> simp <;> omega

/-- A sorted Boolean vector `v` has `v j = true ↔ n ≤ j.val + countOnes v`. -/
theorem sorted_iff_countOnes {n : Nat} {v : Fin n → Bool} (hs : IsSorted v) (j : Fin n) :
    v j = true ↔ n ≤ j.val + countOnes v := by
  -- Count ones in `Fin n` directly by splitting into `{i | i < j}` and `{i | j ≤ i}`:
  have hcount_split : ∀ (k : Nat) (hk : k ≤ n) (P : Fin n → Bool),
      (∀ i : Fin n, i.val < k → P i = false) → (∀ i : Fin n, k ≤ i.val → P i = true) →
      countOnes P = n - k := by
    intro k hk P hlo hhi
    unfold countOnes
    suffices ∀ l : List (Fin n),
        l.foldr (fun i acc => (if P i then 1 else 0) + acc) 0 = (l.filter (fun i => decide (k ≤ i.val))).length by
      rw [this (List.finRange n)]
      have hlen : ((List.finRange n).filter (fun i => decide (k ≤ i.val))).length = n - k := by
        suffices ∀ m, ((List.finRange m).filter (fun i => decide (k ≤ i.val))).length = m - k from
          this n
        intro m
        induction m with
        | zero => simp
        | succ t iht =>
          -- finRange (t+1) = finRange t mapped + ⟨t, _⟩? Use reverse induction via List.finRange_succ_last!
          have hlast : List.finRange (t + 1) =
              (List.finRange t).map (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ++ [⟨t, Nat.lt_succ_self t⟩] := by
            exact List.finRange_succ_last
          rw [hlast, List.filter_append, List.length_append, List.filter_map, List.length_map]
          have hfn : ((fun i : Fin (t + 1) => decide (k ≤ i.val)) ∘ (fun x : Fin t => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)) =
              (fun x : Fin t => decide (k ≤ x.val)) := rfl
          rw [hfn, iht]
          simp only [List.filter_cons, List.filter_nil]
          by_cases hkt : k ≤ t
          · simp only [decide_eq_true hkt, ↓reduceIte, List.length_cons, List.length_nil]; omega
          · simp only [decide_eq_false hkt, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
      exact hlen
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.filter_cons, ih]
      by_cases hkx : k ≤ x.val
      · simp [hkx, hhi x hkx]; omega
      · simp [hkx, hlo x (by omega)]
  -- Find the first index `k` where `v k = true` (or `k = n` if all false):
  have hex : ∃ k : Nat, k ≤ n ∧ (∀ i : Fin n, i.val < k → v i = false) ∧ (∀ i : Fin n, k ≤ i.val → v i = true) := by
    suffices ∀ m, m ≤ n → (∀ i : Fin n, m ≤ i.val → v i = true) →
        ∃ k, k ≤ m ∧ (∀ i : Fin n, i.val < k → v i = false) ∧ (∀ i : Fin n, k ≤ i.val → v i = true) from
      let ⟨k, hk, h1, h2⟩ := this n (Nat.le_refl n) (fun i hi => by omega)
      ⟨k, hk, h1, h2⟩
    intro m; induction m with
    | zero => intro _ h; exact ⟨0, Nat.le_refl 0, fun i hi => by omega, h⟩
    | succ t ih =>
      intro htm hge
      by_cases ht : v ⟨t, by omega⟩ = true
      · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) fun i hi => by
          by_cases heq : i.val = t
          · have : i = ⟨t, by omega⟩ := Fin.ext heq; rw [this]; exact ht
          · exact hge i (by omega)
        exact ⟨k, by omega, h1, h2⟩
      · refine ⟨t + 1, Nat.le_refl _, ?_, hge⟩
        intro i hi
        by_cases hv : v i = true
        · exfalso
          have hle : i.val ≤ t := by omega
          exact ht (hs i ⟨t, by omega⟩ hle hv)
        · cases hvi : v i <;> simp_all
  obtain ⟨k, hkn, hlo, hhi⟩ := hex
  have hc : countOnes v = n - k := hcount_split k hkn v hlo hhi
  constructor
  · intro hvj
    by_cases hkj : k ≤ j.val
    · omega
    · have := hlo j (by omega); simp_all
  · intro hle
    exact hhi j (by omega)

/-- Exact binomial moments: `∑_x (2 * countOnes x - n) = 0` and `∑_x (2 * countOnes x - n)^2 = n * 2^n`. -/
def sumBoolInt : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f => sumBoolInt n (fun x => f (consBool false x)) + sumBoolInt n (fun x => f (consBool true x))

theorem sumBoolInt_add (n : Nat) (f g : (Fin n → Bool) → Int) :
    sumBoolInt n (fun x => f x + g x) = sumBoolInt n f + sumBoolInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBoolInt, ih]; omega

theorem sumBoolInt_const (n : Nat) (c : Int) : sumBoolInt n (fun _ => c) = c * (2 ^ n : Nat) := by
  induction n with
  | zero => simp [sumBoolInt]
  | succ k ih => simp only [sumBoolInt, ih, Nat.pow_succ, Int.natCast_mul]; grind

theorem sumBoolInt_nat (n : Nat) (f : (Fin n → Bool) → Nat) :
    sumBoolInt n (fun x => (f x : Int)) = (sumBool n f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumBoolInt, sumBool, ih, Int.natCast_add]

theorem binomial_mean_centered (n : Nat) :
    sumBoolInt n (fun x => 2 * (countOnes x : Int) - (n : Int)) = 0 := by
  induction n with
  | zero => simp [sumBoolInt, countOnes]
  | succ k ih =>
    simp only [sumBoolInt, countOnes_consBool, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← sumBoolInt_add]
    have hfn : (fun x : Fin k → Bool =>
        (2 * (countOnes x : Int) - ((k + 1 : Nat) : Int)) +
        (2 * ((1 + countOnes x : Nat) : Int) - ((k + 1 : Nat) : Int))) =
        (fun x : Fin k → Bool => (2 * (countOnes x : Int) - (k : Int)) + (2 * (countOnes x : Int) - (k : Int))) := by
      funext x; simp only [Int.natCast_add]; omega
    rw [hfn, sumBoolInt_add, ih]; omega

theorem binomial_var_centered (n : Nat) :
    sumBoolInt n (fun x => (2 * (countOnes x : Int) - (n : Int)) ^ 2) = (n : Int) * (2 ^ n : Nat) := by
  induction n with
  | zero => simp [sumBoolInt, countOnes]
  | succ k ih =>
    simp only [sumBoolInt, countOnes_consBool, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [← sumBoolInt_add]
    have hfn : (fun x : Fin k → Bool =>
        (2 * (countOnes x : Int) - ((k + 1 : Nat) : Int)) ^ 2 +
        (2 * ((1 + countOnes x : Nat) : Int) - ((k + 1 : Nat) : Int)) ^ 2) =
        (fun x : Fin k → Bool =>
          ((2 * (countOnes x : Int) - (k : Int)) ^ 2 + (2 * (countOnes x : Int) - (k : Int)) ^ 2) + 2) := by
      funext x; simp only [Int.natCast_add]; grind
    rw [hfn, sumBoolInt_add, sumBoolInt_add, ih, sumBoolInt_const, Nat.pow_succ, Int.natCast_mul, Int.natCast_add]
    grind

/-- Cauchy-Schwarz over `{0, 1}^n`: `(∑ f)^2 ≤ 2^n * ∑ (f^2)` in `Nat`. -/
theorem sumBool_cauchy_schwarz (n : Nat) (f : (Fin n → Bool) → Nat) :
    (sumBool n f) ^ 2 ≤ 2 ^ n * sumBool n (fun x => f x ^ 2) := by
  induction n with
  | zero => simp [sumBool]
  | succ k ih =>
    simp only [sumBool]
    let A := sumBool k (fun x => f (consBool false x))
    let B := sumBool k (fun x => f (consBool true x))
    let S1 := sumBool k (fun x => f (consBool false x) ^ 2)
    let S2 := sumBool k (fun x => f (consBool true x) ^ 2)
    have h1 : A ^ 2 ≤ 2 ^ k * S1 := ih (fun x => f (consBool false x))
    have h2 : B ^ 2 ≤ 2 ^ k * S2 := ih (fun x => f (consBool true x))
    have hab : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by
      have hsq : 0 ≤ ((A : Int) - (B : Int)) * ((A : Int) - (B : Int)) := by
        by_cases h : 0 ≤ (A : Int) - (B : Int)
        · exact Int.mul_nonneg h h
        · rw [show ((A : Int) - (B : Int)) * ((A : Int) - (B : Int)) = (-((A : Int) - (B : Int))) * (-((A : Int) - (B : Int))) by grind]
          exact Int.mul_nonneg (by omega) (by omega)
      have hcast : (((A + B) ^ 2 : Nat) : Int) ≤ ((2 * (A ^ 2 + B ^ 2) : Nat) : Int) := by
        simp only [Nat.pow_two, Int.natCast_mul, Int.natCast_add]; grind
      exact Int.ofNat_le.mp hcast
    have hpow : 2 ^ (k + 1) * (S1 + S2) = 2 * (2 ^ k * S1 + 2 ^ k * S2) := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
    have hle : 2 * (A ^ 2 + B ^ 2) ≤ 2 * (2 ^ k * S1 + 2 ^ k * S2) :=
      Nat.mul_le_mul_left 2 (Nat.add_le_add h1 h2)
    exact Nat.le_trans hab (hpow ▸ hle)

/-- Double Cauchy-Schwarz over `{0, 1}^n × {0, 1}^n`:
    `(∑_{x,y} f x y)^2 ≤ 2^(2n) * ∑_{x,y} (f x y)^2`. -/
theorem sumBool2_cauchy_schwarz (n : Nat) (f : (Fin n → Bool) → (Fin n → Bool) → Nat) :
    (sumBool n (fun x => sumBool n (fun y => f x y))) ^ 2 ≤
      2 ^ n * 2 ^ n * sumBool n (fun x => sumBool n (fun y => f x y ^ 2)) := by
  have h1 := sumBool_cauchy_schwarz n (fun x => sumBool n (fun y => f x y))
  have h2 : sumBool n (fun x => (sumBool n (fun y => f x y)) ^ 2) ≤
      2 ^ n * sumBool n (fun x => sumBool n (fun y => f x y ^ 2)) := by
    rw [← sumBool_mul]
    exact sumBool_mono n _ _ fun x => sumBool_cauchy_schwarz n (fun y => f x y)
  calc (sumBool n (fun x => sumBool n (fun y => f x y))) ^ 2
      ≤ 2 ^ n * sumBool n (fun x => (sumBool n (fun y => f x y)) ^ 2) := h1
    _ ≤ 2 ^ n * (2 ^ n * sumBool n (fun x => sumBool n (fun y => f x y ^ 2))) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ n * 2 ^ n * sumBool n (fun x => sumBool n (fun y => f x y ^ 2)) := (Nat.mul_assoc _ _ _).symm

/-- Exact coupling + Cauchy-Schwarz output variance bound:
    For any sorting network `net : Net n`,
    `(∑_j 4 * p_j^out * (1 - p_j^out))^2 ≤ 2 * n`. -/
theorem output_var_sq_le {n : Nat} (net : Net n) (hsort : Sorts n net) :
    let sum4pq : Rat :=
      (List.finRange n).foldr (fun j acc =>
        4 * marg (fun x => applyNet net x j) * (1 - marg (fun x => applyNet net x j)) + acc) 0
    sum4pq ^ 2 ≤ 2 * (n : Rat) := by
  intro sum4pq
  -- Define integer sum `S := ∑_j 4 * k_j * (2^n - k_j)` where `k_j = sumBool n (out_j = true)`.
  let out (x : Fin n → Bool) := applyNet net x
  let kj (j : Fin n) : Nat := sumBool n (fun x => if out x j then 1 else 0)
  let S : Nat := (List.finRange n).foldr (fun j acc => 4 * kj j * (2 ^ n - kj j) + acc) 0
  have hS_eq : sum4pq = (S : Rat) / (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) := by
    have h2p : (0 : Rat) < ((2 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have hterm : ∀ j : Fin n,
        4 * marg (fun x => out x j) * (1 - marg (fun x => out x j)) =
        ((4 * kj j * (2 ^ n - kj j) : Nat) : Rat) / (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) := by
      intro j
      have hkj_le : kj j ≤ 2 ^ n := sumBool_le_pow2 n _
      have hsub : ((2 ^ n - kj j : Nat) : Rat) = ((2 ^ n : Nat) : Rat) - (kj j : Rat) := by
        have := congrArg (fun m : Nat => (m : Rat)) (Nat.sub_add_cancel hkj_le)
        rw [Rat.natCast_add] at this; grind
      simp only [marg, kj, Rat.natCast_mul, hsub]
      have h1m : 1 - (sumBool n (fun x => if out x j then 1 else 0) : Rat) / ((2 ^ n : Nat) : Rat) =
          (((2 ^ n : Nat) : Rat) - (sumBool n (fun x => if out x j then 1 else 0) : Rat)) / ((2 ^ n : Nat) : Rat) := by
        have h1 : (1 : Rat) = ((2 ^ n : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
        rw [h1, rat_div_sub_div]
      rw [h1m, ← rat_div_div (by grind) (by grind), Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    suffices ∀ l : List (Fin n),
        l.foldr (fun j acc => 4 * marg (fun x => out x j) * (1 - marg (fun x => out x j)) + acc) 0 =
        ((l.foldr (fun j acc => 4 * kj j * (2 ^ n - kj j) + acc) 0 : Nat) : Rat) /
          (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) from this (List.finRange n)
    intro l; induction l with
    | nil => simp [Rat.div_def]
    | cons j js ih =>
      simp only [List.foldr_cons, ih, hterm j, Rat.natCast_add, rat_div_add_div]
  -- Exact coupling identity: `S = 2 * ∑_{x, y} |countOnes x - countOnes y|`!
  have hcouple : S = 2 * sumBool n (fun x => sumBool n (fun y =>
      Int.natAbs ((countOnes x : Int) - (countOnes y : Int)))) := by
    -- First express `2 * kj j * (2^n - kj j) = ∑_{x, y} 1[out x j ≠ out y j]`:
    have hpair : ∀ j : Fin n,
        2 * kj j * (2 ^ n - kj j) =
        sumBool n (fun x => sumBool n (fun y => if out x j ≠ out y j then 1 else 0)) := by
      intro j
      have hnot : sumBool n (fun y => if out y j then 0 else 1) = 2 ^ n - kj j := by
        have hsum : kj j + sumBool n (fun y => if out y j then 0 else 1) = 2 ^ n := by
          simp only [kj]; rw [← sumBool_add]
          have : (fun y : Fin n → Bool => (if out y j then 1 else 0) + (if out y j then 0 else 1)) = (fun _ => 1) := by
            funext y; cases out y j <;> decide
          rw [this, sumBool_const, Nat.one_mul]
        omega
      have hinner : ∀ x : Fin n → Bool,
          sumBool n (fun y => if out x j ≠ out y j then 1 else 0) =
          if out x j then 2 ^ n - kj j else kj j := by
        intro x
        cases hx : out x j
        · simp only [Bool.false_eq_true, ↓reduceIte, kj]
          exact sumBool_congr n _ _ fun y => by cases out y j <;> decide
        · simp only [↓reduceIte, ← hnot]
          exact sumBool_congr n _ _ fun y => by cases out y j <;> decide
      rw [sumBool_congr n _ _ hinner]
      have hsplit : sumBool n (fun x => if out x j then 2 ^ n - kj j else kj j) =
          sumBool n (fun x => (2 ^ n - kj j) * (if out x j then 1 else 0)) +
          sumBool n (fun x => kj j * (if out x j then 0 else 1)) := by
        rw [← sumBool_add]
        exact sumBool_congr n _ _ fun x => by cases out x j <;> simp
      rw [hsplit, sumBool_mul, sumBool_mul, hnot]
      change 2 * kj j * (2 ^ n - kj j) = (2 ^ n - kj j) * kj j + kj j * (2 ^ n - kj j)
      rw [Nat.mul_comm (2 ^ n - kj j) (kj j), ← Nat.two_mul, ← Nat.mul_assoc]
    -- Swap sums: `∑_j ∑_{x,y} 1[out x j ≠ out y j] = ∑_{x,y} ∑_j 1[out x j ≠ out y j]`:
    have hswap : ∀ l : List (Fin n),
        l.foldr (fun j acc => 2 * kj j * (2 ^ n - kj j) + acc) 0 =
        sumBool n (fun x => sumBool n (fun y =>
          l.foldr (fun j acc => (if out x j ≠ out y j then 1 else 0) + acc) 0)) := by
      intro l; induction l with
      | nil =>
        simp only [List.foldr_nil]
        have h0 : (fun _ : Fin n → Bool => sumBool n (fun _ => 0)) = (fun _ => 0) := by
          funext _; rw [sumBool_const, Nat.zero_mul]
        rw [h0, sumBool_const, Nat.zero_mul]
      | cons j js ih =>
        simp only [List.foldr_cons, ih, hpair j]
        rw [← sumBool_add]
        exact sumBool_congr n _ _ fun x => (sumBool_add n _ _).symm
    have hS2 : S = 2 * (List.finRange n).foldr (fun j acc => 2 * kj j * (2 ^ n - kj j) + acc) 0 := by
      suffices ∀ l : List (Fin n),
          l.foldr (fun j acc => 4 * kj j * (2 ^ n - kj j) + acc) 0 =
          2 * l.foldr (fun j acc => 2 * kj j * (2 ^ n - kj j) + acc) 0 from this (List.finRange n)
      intro l; induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.foldr_cons, ih, Nat.mul_add]
        have : 2 * (2 * kj j * (2 ^ n - kj j)) = 4 * kj j * (2 ^ n - kj j) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        rw [this]
    rw [hS2, hswap (List.finRange n)]
    congr 1
    refine sumBool_congr n _ _ fun x => sumBool_congr n _ _ fun y => ?_
    -- For sorted `out x` and `out y`, `#{j | out x j ≠ out y j} = |countOnes x - countOnes y|`!
    have hx_c : countOnes (out x) = countOnes x := countOnes_applyNet net x
    have hy_c : countOnes (out y) = countOnes y := countOnes_applyNet net y
    have hiff : ∀ j : Fin n, (out x j ≠ out y j) ↔
        ((n ≤ j.val + countOnes x ∧ ¬(n ≤ j.val + countOnes y)) ∨
         (¬(n ≤ j.val + countOnes x) ∧ n ≤ j.val + countOnes y)) := by
      intro j
      have hx := sorted_iff_countOnes (hsort x) j; rw [hx_c] at hx
      have hy := sorted_iff_countOnes (hsort y) j; rw [hy_c] at hy
      cases hxj : out x j <;> cases hyj : out y j <;> simp at hx hy ⊢ <;> grind
    let a := countOnes x
    let b := countOnes y
    have ha : a ≤ n := countOnes_le x
    have hb : b ≤ n := countOnes_le y
    let lo := min (n - a) (n - b)
    let hi := max (n - a) (n - b)
    have hmem : ∀ j : Fin n, (out x j ≠ out y j) ↔ (lo ≤ j.val ∧ j.val < hi) := by
      intro j; rw [hiff j]; simp only [lo, hi, a, b]; omega
    have hcnt : (List.finRange n).foldr (fun j acc => (if out x j ≠ out y j then 1 else 0) + acc) 0 =
        hi - lo := by
      suffices ∀ m,
          (List.finRange m).foldr (fun j acc => (if lo ≤ j.val ∧ j.val < hi then 1 else 0) + acc) 0 =
          min m hi - min m lo by
        have hcongr : ∀ l : List (Fin n),
            l.foldr (fun j acc => (if out x j ≠ out y j then 1 else 0) + acc) 0 =
            l.foldr (fun j acc => (if lo ≤ j.val ∧ j.val < hi then 1 else 0) + acc) 0 := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih => simp only [List.foldr_cons, ih, hmem j]
        rw [hcongr, this n]
        have hhi : hi ≤ n := by simp only [hi]; omega
        have hlo : lo ≤ n := by simp only [lo]; omega
        omega
      intro m
      induction m with
      | zero => simp
      | succ t iht =>
        rw [List.finRange_succ_last, List.foldr_append, List.foldr_map]
        simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero, Fin.val_castSucc, Fin.val_last]
        have hshift : ∀ (l : List (Fin t)) (c : Nat),
            l.foldr (fun z acc => (if lo ≤ z.val ∧ z.val < hi then 1 else 0) + acc) c =
            l.foldr (fun z acc => (if lo ≤ z.val ∧ z.val < hi then 1 else 0) + acc) 0 + c := by
          intro l c; induction l with
          | nil => simp
          | cons z zs ihz => simp only [List.foldr_cons, ihz]; omega
        rw [hshift, iht]
        by_cases hcond : lo ≤ t ∧ t < hi <;> simp [hcond] <;> omega
    rw [hcnt]; simp only [lo, hi, a, b]; omega
  -- Apply double Cauchy-Schwarz to `S`:
  have hS_sq : S ^ 2 ≤ 2 * n * (2 ^ n * 2 ^ n) ^ 2 := by
    rw [hcouple]
    have hcs := sumBool2_cauchy_schwarz n (fun x y => Int.natAbs ((countOnes x : Int) - (countOnes y : Int)))
    -- Compute `4 * ∑_{x,y} (countOnes x - countOnes y)^2 = 2 * n * 2^(2n)`!
    have hvar2 : 4 * sumBool n (fun x => sumBool n (fun y =>
        Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2)) = 2 * n * 2 ^ n * 2 ^ n := by
      have hint : (4 * sumBool n (fun x => sumBool n (fun y =>
          Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2)) : Int) =
          (2 * n * 2 ^ n * 2 ^ n : Int) := by
        rw [← sumBoolInt_nat]
        have hmul4 : (4 : Int) * sumBoolInt n (fun x => (sumBool n (fun y =>
            Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2) : Int)) =
            sumBoolInt n (fun x => sumBoolInt n (fun y =>
              (2 * (countOnes x : Int) - (n : Int)) ^ 2 +
              (2 * (countOnes y : Int) - (n : Int)) ^ 2 -
              2 * (2 * (countOnes x : Int) - (n : Int)) * (2 * (countOnes y : Int) - (n : Int)))) := by
          have hscale : ∀ (m : Nat) (c : Int) (f : (Fin m → Bool) → Int),
              c * sumBoolInt m f = sumBoolInt m (fun z => c * f z) := by
            intro m c f; induction m with
            | zero => rfl
            | succ k ih => simp only [sumBoolInt, ih, Int.mul_add]
          rw [hscale]
          congr 1; funext x
          rw [← sumBoolInt_nat, hscale]
          congr 1; funext y
          have habs : ((Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2 : Nat) : Int) =
              ((countOnes x : Int) - (countOnes y : Int)) ^ 2 := by
            rw [Nat.pow_two, Int.natAbs_mul_self]; grind
          rw [habs]; grind
        rw [hmul4]
        have hinner : ∀ x : Fin n → Bool,
            sumBoolInt n (fun y =>
              (2 * (countOnes x : Int) - (n : Int)) ^ 2 +
              (2 * (countOnes y : Int) - (n : Int)) ^ 2 -
              2 * (2 * (countOnes x : Int) - (n : Int)) * (2 * (countOnes y : Int) - (n : Int))) =
            (2 * (countOnes x : Int) - (n : Int)) ^ 2 * (2 ^ n : Nat) + (n : Int) * (2 ^ n : Nat) := by
          intro x
          have hsub : ∀ (m : Nat) (f g : (Fin m → Bool) → Int),
              sumBoolInt m (fun z => f z - g z) = sumBoolInt m f - sumBoolInt m g := by
            intro m f g; induction m with
            | zero => rfl
            | succ k ih => simp only [sumBoolInt, ih]; omega
          have hscale : ∀ (m : Nat) (c : Int) (f : (Fin m → Bool) → Int),
              sumBoolInt m (fun z => c * f z) = c * sumBoolInt m f := by
            intro m c f; induction m with
            | zero => rfl
            | succ k ih => simp only [sumBoolInt, ih, Int.mul_add]
          rw [hsub, sumBoolInt_add, sumBoolInt_const, binomial_var_centered, hscale, binomial_mean_centered]
          grind
        have hcongr : ∀ (m : Nat) (f g : (Fin m → Bool) → Int), (∀ z, f z = g z) →
            sumBoolInt m f = sumBoolInt m g := by
          intro m f g h; induction m with
          | zero => exact h _
          | succ k ih => simp only [sumBoolInt]; rw [ih _ _ (fun z => h _), ih _ _ (fun z => h _)]
        rw [hcongr n _ _ hinner, sumBoolInt_add, sumBoolInt_const]
        have hscaleR : ∀ (m : Nat) (c : Int) (f : (Fin m → Bool) → Int),
            sumBoolInt m (fun z => f z * c) = sumBoolInt m f * c := by
          intro m c f; induction m with
          | zero => rfl
          | succ k ih => simp only [sumBoolInt, ih, Int.add_mul]
        rw [hscaleR, binomial_var_centered]; grind
      exact Int.ofNat_inj.mp (by simpa [Int.natCast_mul] using hint)
    have hpow2 : (2 * sumBool n (fun x => sumBool n (fun y =>
        Int.natAbs ((countOnes x : Int) - (countOnes y : Int))))) ^ 2 =
        4 * (sumBool n (fun x => sumBool n (fun y =>
        Int.natAbs ((countOnes x : Int) - (countOnes y : Int))))) ^ 2 := by
      simp only [Nat.pow_two]
      let M := sumBool n (fun x => sumBool n (fun y => Int.natAbs ((countOnes x : Int) - (countOnes y : Int))))
      change (2 * M) * (2 * M) = 4 * (M * M)
      calc (2 * M) * (2 * M) = (2 * 2) * (M * M) := by ac_rfl
        _ = 4 * (M * M) := rfl
    rw [hpow2]
    calc 4 * (sumBool n (fun x => sumBool n (fun y => Int.natAbs ((countOnes x : Int) - (countOnes y : Int))))) ^ 2
        ≤ 4 * (2 ^ n * 2 ^ n * sumBool n (fun x => sumBool n (fun y => Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2))) :=
          Nat.mul_le_mul_left 4 hcs
      _ = 2 ^ n * 2 ^ n * (4 * sumBool n (fun x => sumBool n (fun y => Int.natAbs ((countOnes x : Int) - (countOnes y : Int)) ^ 2))) := by
          rw [Nat.mul_left_comm]
      _ = 2 ^ n * 2 ^ n * (2 * n * 2 ^ n * 2 ^ n) := by rw [hvar2]
      _ = 2 * n * (2 ^ n * 2 ^ n) ^ 2 := by
          simp only [Nat.pow_two]; ac_rfl
  rw [hS_eq]
  have h2p : (0 : Rat) < ((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat) :=
    rat_mul_pos (rat_natCast_pos (Nat.pow_pos (by decide))) (rat_natCast_pos (Nat.pow_pos (by decide)))
  have hden_sq : 0 < (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) ^ 2 := rat_pow_pos h2p 2
  have hsq_eq : ((S : Rat) / (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat))) ^ 2 =
      ((S ^ 2 : Nat) : Rat) / ((((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) ^ 2) := by
    rw [Nat.pow_two, Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def]
    have hinv2 : ((((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)) ^ 2)⁻¹ =
        (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat))⁻¹ * (((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat))⁻¹ := by
      let D := ((2 ^ n : Nat) : Rat) * ((2 ^ n : Nat) : Rat)
      have hD : D ≠ 0 := by grind
      have hm : D ^ 2 * (D⁻¹ * D⁻¹) = 1 := by
        calc D ^ 2 * (D⁻¹ * D⁻¹) = (D * D⁻¹) * (D * D⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel D hD]
          _ = 1 := by simp
      have h2 := congrArg ((D ^ 2)⁻¹ * ·) hm
      have hne : D ^ 2 ≠ 0 := by have := rat_pow_pos h2p 2; grind
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel (D ^ 2) hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [hinv2]; grind
  rw [hsq_eq, rat_div_le_iff hden_sq]
  have hrat := Rat.natCast_le_natCast.mpr hS_sq
  simp only [Rat.natCast_mul, Nat.pow_two] at hrat ⊢
  grind

/-- **Output Potential Bound:** For every `n ≥ 1` and sorting network `net : Net n`,
    `∑_j phiNat(p_j^out) ≤ 3 * (r34 n + 1)`. -/
theorem output_potential_le {n : Nat} (hn : 1 ≤ n) (net : Net n) (hsort : Sorts n net) :
    QReal.sumFinQ (fun j => phiNat (marg (fun x => applyNet net x j))) ≤
      QReal.ofRat (3 * ((r34 n + 1 : Nat) : Rat)) := by
  let p (j : Fin n) : Rat := marg (fun x => applyNet net x j)
  let q (j : Fin n) : Rat := if p j ≤ 1 / 2 then p j else 1 - p j
  let T : Nat := Nat.sqrt (Nat.sqrt n) + 1
  have hT1 : 1 ≤ T := Nat.succ_le_succ (Nat.zero_le _)
  have hTm1_4 : (T - 1) ^ 4 ≤ n := by
    let m := Nat.sqrt n
    let t := Nat.sqrt m
    have htm1 : T - 1 = t := Nat.add_sub_cancel _ 1
    rw [htm1]
    have h1 : t * t ≤ m := Nat.sqrt_le m
    have h2 : m * m ≤ n := Nat.sqrt_le n
    have h4 : t ^ 4 = (t * t) * (t * t) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    calc t ^ 4 = (t * t) * (t * t) := h4
      _ ≤ m * m := Nat.mul_le_mul h1 h1
      _ ≤ n := h2
  have hT4_gt : n < T ^ 4 := by
    let m := Nat.sqrt n
    let t := Nat.sqrt m
    have h1 : m < (t + 1) * (t + 1) := Nat.lt_succ_sqrt m
    have h2 : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
    have h4 : T ^ 4 = (T * T) * (T * T) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    have hle : m + 1 ≤ T * T := h1
    calc n < (m + 1) * (m + 1) := h2
      _ ≤ (T * T) * (T * T) := Nat.mul_le_mul hle hle
      _ = T ^ 4 := h4.symm
  -- Pointwise bound on each wire `j`:
  --   `h2 (p j) = h2 (q j) ≤ q j * (T - 1) + 1 / T`,
  --   `q j ≤ 2 * p j * (1 - p j)`,
  --   `((49/50) * p j * (1 - p j)) • ln 2 ≤ ofRat (p j * (1 - p j))` (since `ln 2 ≤ 1`, `49/50 ≤ 1`).
  have hpw : ∀ j : Fin n,
      phiNat (p j) ≤ QReal.ofRat ((((T - 1 : Nat) : Rat) / 2 + 1 / 4) * (4 * p j * (1 - p j)) + 1 / (T : Rat)) := by
    intro j
    have hp := marg_bounds (fun x => applyNet net x j)
    have hq0 : 0 ≤ q j := by simp only [q]; grind
    have hq1 : q j ≤ 1 / 2 := by simp only [q]; grind
    have hq_le : q j ≤ 2 * p j * (1 - p j) := by
      simp only [q]; split
      · next h =>
        have := Rat.mul_le_mul_of_nonneg_left (by grind : (1 / 2 : Rat) ≤ 1 - p j) hp.1; grind
      · next h =>
        have := rat_mul_le_mul_of_nonneg_right (by grind : (1 / 2 : Rat) ≤ p j) (by grind : 0 ≤ 1 - p j); grind
    have hh2_eq : h2 (p j) = h2 (q j) := by
      simp only [q]; split
      · rfl
      · exact (h2_symm (p j)).symm
    have hh2 := h2_le_linear_T hq0 hq1 hT1
    rw [← hh2_eq] at hh2
    have hln2_le1 : ln 2 ≤ QReal.ofRat 1 := by
      have := ln_le_sub_one (by grind : (0 : Rat) < 2)
      rwa [show (2 - 1 : Rat) = 1 by grind] at this
    have hquad_nn : 0 ≤ (49 / 50 : Rat) * p j * (1 - p j) :=
      rat_mul_nonneg (rat_mul_nonneg (by grind) hp.1) (by grind)
    have hquad := QReal.smul_le_smul_of_nonneg hquad_nn hln2_le1
    rw [QReal.ofRat_smul, Rat.mul_one] at hquad
    unfold phiNat
    have hsum := QReal.add_le_add hh2 hquad
    rw [← QReal.ofRat_add] at hsum
    refine QReal.le_trans hsum (QReal.ofRat_le_ofRat.mpr ?_)
    have hm := rat_mul_le_mul_of_nonneg_right hq_le (rat_natCast_nonneg (T - 1))
    have hp1p : 0 ≤ p j * (1 - p j) := rat_mul_nonneg hp.1 (by grind)
    grind
  -- Sum over `j : Fin n`:
  have hsum := QReal.sumFinQ_mono _ _ hpw
  unfold QReal.sumFinQ at hsum
  rw [QReal.sumListQ_ofRat] at hsum
  refine QReal.le_trans hsum (QReal.ofRat_le_ofRat.mpr ?_)
  let sum4pq : Rat :=
    (List.finRange n).foldr (fun j acc => 4 * p j * (1 - p j) + acc) 0
  have hfold : (List.finRange n).foldr (fun j acc =>
      ((((T - 1 : Nat) : Rat) / 2 + 1 / 4) * (4 * p j * (1 - p j)) + 1 / (T : Rat)) + acc) 0 =
      (((T - 1 : Nat) : Rat) / 2 + 1 / 4) * sum4pq + (n : Rat) / (T : Rat) := by
    suffices ∀ l : List (Fin n),
        l.foldr (fun j acc =>
          ((((T - 1 : Nat) : Rat) / 2 + 1 / 4) * (4 * p j * (1 - p j)) + 1 / (T : Rat)) + acc) 0 =
        (((T - 1 : Nat) : Rat) / 2 + 1 / 4) * l.foldr (fun j acc => 4 * p j * (1 - p j) + acc) 0 +
        (l.length : Rat) / (T : Rat) by
      simpa [sum4pq] using this (List.finRange n)
    intro l; induction l with
    | nil => simp [Rat.div_def]; grind
    | cons j js ih =>
      simp only [List.foldr_cons, List.length_cons, ih, Rat.natCast_add, ← rat_div_add_div]
      rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
  rw [hfold]
  -- Bound the three rational terms against `R := (r34 n + 1 : Rat)` using fourth-power comparisons!
  let R : Rat := ((r34 n + 1 : Nat) : Rat)
  have hRpos : 0 < R := rat_natCast_pos (Nat.succ_pos _)
  have hR4 : (n : Rat) ^ 3 < R ^ 4 := by
    have h := Rat.natCast_lt_natCast.mpr (r34_bounds n).2
    have hp3 : ((n ^ 3 : Nat) : Rat) = (n : Rat) ^ 3 := by
      simp [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul]
    have hp4 : (((r34 n + 1) ^ 4 : Nat) : Rat) = R ^ 4 := by
      simp [R, Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul]
    rwa [hp3, hp4] at h
  have hsum4pq_nn : 0 ≤ sum4pq := by
    suffices ∀ l : List (Fin n), 0 ≤ l.foldr (fun j acc => 4 * p j * (1 - p j) + acc) 0 from this _
    intro l; induction l with
    | nil => simp only [List.foldr_nil]; grind
    | cons j js ih =>
      simp only [List.foldr_cons]
      have hp := marg_bounds (fun x => applyNet net x j)
      have := rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4) hp.1) (by grind : 0 ≤ 1 - p j)
      grind
  have hvar : sum4pq ^ 2 ≤ 2 * (n : Rat) := output_var_sq_le net hsort
  have hpow4_mono : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := by
    intro a b ha hb h4
    exact Classical.byContradiction fun hlt => by
      have hba : b < a := by grind
      have h2 : b ^ 2 < a ^ 2 := by
        have m1 := Rat.mul_le_mul_of_nonneg_left (by grind : b ≤ a) hb
        have m2 := Rat.mul_lt_mul_of_pos_right hba (by grind : 0 < a)
        grind
      have h4' : b ^ 4 < a ^ 4 := by
        have hb2 : 0 ≤ b ^ 2 := rat_pow_nonneg hb 2
        have ha2 : 0 < a ^ 2 := rat_pow_pos (by grind) 2
        have m1 := Rat.mul_le_mul_of_nonneg_left (by grind : b ^ 2 ≤ a ^ 2) hb2
        have m2 := Rat.mul_lt_mul_of_pos_right h2 ha2
        grind
      grind
  -- Term 1: `((T - 1) / 2) * sum4pq ≤ R` (fourth power `≤ n * (2n)^2 / 16 = n^3 / 4 ≤ R^4`)!
  have ht1 : (((T - 1 : Nat) : Rat) / 2) * sum4pq ≤ R := by
    refine hpow4_mono _ _ (rat_mul_nonneg (rat_div_nonneg (rat_natCast_nonneg _) (by grind)) hsum4pq_nn)
      (by grind) ?_
    have hTm : ((T - 1 : Nat) : Rat) ^ 4 ≤ (n : Rat) := by
      have h := Rat.natCast_le_natCast.mpr hTm1_4
      simpa [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul] using h
    have hsq2 : sum4pq ^ 4 ≤ 4 * (n : Rat) ^ 2 := by
      have hnn : 0 ≤ sum4pq ^ 2 := rat_pow_nonneg hsum4pq_nn 2
      have h1 := rat_mul_le_mul_of_nonneg_right hvar hnn
      have h2 := Rat.mul_le_mul_of_nonneg_left hvar (by have := rat_natCast_nonneg n; grind : 0 ≤ 2 * (n : Rat))
      grind
    have hprod := rat_mul_le_mul_of_nonneg_right hTm (rat_pow_nonneg hsum4pq_nn 4)
    have hprod2 := Rat.mul_le_mul_of_nonneg_left hsq2 (rat_natCast_nonneg n)
    have hexp : ((((T - 1 : Nat) : Rat) / 2) * sum4pq) ^ 4 = ((T - 1 : Nat) : Rat) ^ 4 * sum4pq ^ 4 / 16 := by
      rw [Rat.div_def, Rat.div_def]; grind
    have hn3 : 0 ≤ (n : Rat) ^ 3 := rat_pow_nonneg (rat_natCast_nonneg n) 3
    rw [hexp]; grind
  -- Term 2: `(1 / 4) * sum4pq ≤ R` (fourth power `≤ 4 * n^2 / 256 ≤ n^3 ≤ R^4`)!
  have ht2 : (1 / 4 : Rat) * sum4pq ≤ R := by
    refine hpow4_mono _ _ (rat_mul_nonneg (by grind) hsum4pq_nn) (by grind) ?_
    have hsq2 : sum4pq ^ 4 ≤ 4 * (n : Rat) ^ 2 := by
      have hnn : 0 ≤ sum4pq ^ 2 := rat_pow_nonneg hsum4pq_nn 2
      have h1 := rat_mul_le_mul_of_nonneg_right hvar hnn
      have h2 := Rat.mul_le_mul_of_nonneg_left hvar (by have := rat_natCast_nonneg n; grind : 0 ≤ 2 * (n : Rat))
      grind
    have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
    have hn23 : (n : Rat) ^ 2 ≤ (n : Rat) ^ 3 := by
      have := Rat.mul_le_mul_of_nonneg_left hn1 (rat_pow_nonneg (rat_natCast_nonneg n) 2); grind
    have hexp : ((1 / 4 : Rat) * sum4pq) ^ 4 = sum4pq ^ 4 / 256 := by rw [Rat.div_def, Rat.div_def]; grind
    rw [hexp]; grind
  -- Term 3: `(n : Rat) / T ≤ R` (fourth power `= n^4 / T^4 < n^3 < R^4`)!
  have ht3 : (n : Rat) / (T : Rat) ≤ R := by
    have hTpos : (0 : Rat) < (T : Rat) := rat_natCast_pos (by omega)
    refine hpow4_mono _ _ (rat_div_nonneg (rat_natCast_nonneg n) hTpos) (by grind) ?_
    have hT4 : (n : Rat) < (T : Rat) ^ 4 := by
      have h := Rat.natCast_lt_natCast.mpr hT4_gt
      simpa [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul] using h
    have hexp : ((n : Rat) / (T : Rat)) ^ 4 = (n : Rat) ^ 4 / (T : Rat) ^ 4 := by
      rw [Rat.div_def, Rat.div_def]
      have hinv4 : ((T : Rat) ^ 4)⁻¹ = ((T : Rat)⁻¹) ^ 4 := by
        have hm : (T : Rat) ^ 4 * ((T : Rat)⁻¹) ^ 4 = 1 := by
          calc (T : Rat) ^ 4 * ((T : Rat)⁻¹) ^ 4
              = ((T : Rat) * (T : Rat)⁻¹) ^ 4 := by grind
            _ = (1 : Rat) ^ 4 := by rw [Rat.mul_inv_cancel (T : Rat) (by grind)]
            _ = 1 := by grind
        have h2 := congrArg (((T : Rat) ^ 4)⁻¹ * ·) hm
        simpa [← Rat.mul_assoc, Rat.inv_mul_cancel ((T : Rat) ^ 4) (by have := rat_pow_pos hTpos 4; grind)] using h2.symm
      rw [hinv4]; grind
    rw [hexp, rat_div_le_iff (rat_pow_pos hTpos 4)]
    have hn3 : 0 ≤ (n : Rat) ^ 3 := rat_pow_nonneg (rat_natCast_nonneg n) 3
    have h1 := Rat.mul_le_mul_of_nonneg_left (by grind : (n : Rat) ≤ (T : Rat) ^ 4) hn3
    have h2 := rat_mul_le_mul_of_nonneg_right (by grind : (n : Rat) ^ 3 ≤ R ^ 4) (rat_pow_nonneg (by grind : 0 ≤ (T : Rat)) 4)
    grind
  grind

/-! ### Part 5: Red–Blue Splitting (Binomial Pruning) -/

/-- Wire-transposition swap on `Fin n`. -/
def swapFin {n : Nat} (a b w : Fin n) : Fin n :=
  if w = a then b else if w = b then a else w

theorem swapFin_involutive {n : Nat} (a b w : Fin n) : swapFin a b (swapFin a b w) = w := by
  unfold swapFin; grind

/-- Relabel all wires of a network by a permutation `π : Fin k → Fin k`. -/
def relabelNet {k : Nat} (π : Fin k → Fin k) : Net k → Net k
  | [] => []
  | c :: cs => ⟨π c.lo, π c.hi⟩ :: relabelNet π cs

theorem relabelNet_length {k : Nat} (π : Fin k → Fin k) (net : Net k) :
    (relabelNet π net).length = net.length := by
  induction net with
  | nil => rfl
  | cons _ cs ih => simp [relabelNet, ih]

theorem applyNet_relabel {k : Nat} (π inv : Fin k → Fin k)
    (h1 : ∀ i, inv (π i) = i) (_h2 : ∀ i, π (inv i) = i)
    (net : Net k) (u : Fin k → Bool) :
    ∀ i, applyNet (relabelNet π net) u (π i) = applyNet net (fun j => u (π j)) i := by
  induction net generalizing u with
  | nil => intro i; rfl
  | cons c cs ih =>
    intro i
    simp only [relabelNet, applyNet]
    rw [ih]
    congr 1
    funext j
    simp only [CE.applyBool]
    have hinj : ∀ a b : Fin k, π a = π b ↔ a = b := fun a b =>
      ⟨fun h => by rw [← h1 a, ← h1 b, h], fun h => by rw [h]⟩
    simp only [hinj]

/-- Split a network `net : Net n` along a binary coloring `b : Fin n → Bool` tracked by a
    bijection `tag : Fin n → Sum (Fin k0) (Fin k1)` (where `b w = false ↔ (tag w).isLeft`). -/
def splitNet {n k0 k1 : Nat} : Net n → (Fin n → Sum (Fin k0) (Fin k1)) →
    Net k0 × Net k1 × (Fin n → Sum (Fin k0) (Fin k1))
  | [], tag => ([], [], tag)
  | c :: cs, tag =>
    match tag c.lo, tag c.hi with
    | Sum.inl i, Sum.inl j =>
      let (n0, n1, tag') := splitNet cs tag
      (⟨i, j⟩ :: n0, n1, tag')
    | Sum.inr i, Sum.inr j =>
      let (n0, n1, tag') := splitNet cs tag
      (n0, ⟨i, j⟩ :: n1, tag')
    | Sum.inl _, Sum.inr _ =>
      splitNet cs tag
    | Sum.inr _, Sum.inl _ =>
      splitNet cs (fun w => tag (swapFin c.lo c.hi w))

def lift0 {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) (u0 : Fin k0 → Bool) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl i => u0 i | Sum.inr _ => true

def lift1 {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) (u1 : Fin k1 → Bool) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl _ => false | Sum.inr j => u1 j

def tagColor {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl _ => false | Sum.inr _ => true

theorem splitNet_spec {n k0 k1 : Nat} (net : Net n) (tag : Fin n → Sum (Fin k0) (Fin k1))
    (hinj : ∀ w1 w2, tag w1 = tag w2 → w1 = w2) :
    let (n0, n1, tag') := splitNet net tag
    (∀ w1 w2, tag' w1 = tag' w2 → w1 = w2) ∧
    (tagColor tag' = applyNet net (tagColor tag)) ∧
    (n0.length + n1.length + collisions net (tagColor tag) = net.length) ∧
    (∀ u0, applyNet net (lift0 tag u0) = lift0 tag' (applyNet n0 u0)) ∧
    (∀ u1, applyNet net (lift1 tag u1) = lift1 tag' (applyNet n1 u1)) := by
  induction net generalizing tag with
  | nil =>
    exact ⟨hinj, rfl, by simp [collisions], fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    simp only [splitNet, applyNet, collisions]
    cases hlo : tag c.lo with
    | inl i =>
      cases hhi : tag c.hi with
      | inl j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hnc : ¬(tagColor tag c.lo ≠ tagColor tag c.hi) := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag (CE.applyBool ⟨i, j⟩ u0) := by
          intro u0; funext w
          simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2
              have hij : j ≠ i := fun h => hw1 (hinj _ _ (by rw [hlo, hhi, h]))
              simp [hw1, hhi, hij]
            · cases htw : tag w with
              | inl m =>
                have hm1 : m ≠ i := fun h => hw1 (hinj _ _ (by rw [htw, hlo, h]))
                have hm2 : m ≠ j := fun h => hw2 (hinj _ _ (by rw [htw, hhi, h]))
                simp [hw1, hw2, hm1, hm2]
              | inr _ => simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp only [hnc, ↓reduceIte, Nat.zero_add, hcol, List.length_cons]; omega
        · intro u0; simp only [applyNet]; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
      | inr j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hc : tagColor tag c.lo ≠ tagColor tag c.hi := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp [tagColor, hlo, hhi, hcol]; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
    | inr i =>
      cases hhi : tag c.hi with
      | inl j =>
        let tagS := fun w => tag (swapFin c.lo c.hi w)
        have hne : c.lo ≠ c.hi := fun h => by rw [h, hhi] at hlo; cases hlo
        have hinjS : ∀ w1 w2, tagS w1 = tagS w2 → w1 = w2 := fun w1 w2 h => by
          have hs := hinj _ _ h
          have := congrArg (swapFin c.lo c.hi) hs
          simpa [swapFin_involutive] using this
        have hcol : c.applyBool (tagColor tag) = tagColor tagS := by
          funext w; simp only [CE.applyBool, tagColor, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        have hc : tagColor tag c.lo ≠ tagColor tag c.hi := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tagS u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tagS u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        rcases ih tagS hinjS with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp [tagColor, hlo, hhi, hcol, tagS]; simp only [tagS] at hlen; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
      | inr j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hnc : ¬(tagColor tag c.lo ≠ tagColor tag c.hi) := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag (CE.applyBool ⟨i, j⟩ u1) := by
          intro u1; funext w
          simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2
              have hij : j ≠ i := fun h => hw1 (hinj _ _ (by rw [hlo, hhi, h]))
              simp [hw1, hhi, hij]
            · cases htw : tag w with
              | inl _ => simp [hw1, hw2]
              | inr m =>
                have hm1 : m ≠ i := fun h => hw1 (hinj _ _ (by rw [htw, hlo, h]))
                have hm2 : m ≠ j := fun h => hw2 (hinj _ _ (by rw [htw, hhi, h]))
                simp [hw1, hw2, hm1, hm2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp only [hnc, ↓reduceIte, Nat.zero_add, hcol, List.length_cons]; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; simp only [applyNet]; rw [hl1, hsim1]

/-- Build an initial injective tag `Fin n → Sum (Fin (n - countOnes x)) (Fin (countOnes x))`
    matching `tagColor tag = x`. -/
def mkInitTag {n : Nat} (x : Fin n → Bool) :
    { tag : Fin n → Sum (Fin (n - countOnes x)) (Fin (countOnes x)) //
      (∀ w1 w2, tag w1 = tag w2 → w1 = w2) ∧ tagColor tag = x } := by
  let cnt0 (m : Nat) : Nat := ((List.finRange n).take m).foldr (fun i acc => (if x i then 0 else 1) + acc) 0
  let cnt1 (m : Nat) : Nat := ((List.finRange n).take m).foldr (fun i acc => (if x i then 1 else 0) + acc) 0
  have htake_succ : ∀ (m : Nat) (hm : m < n),
      (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
    intro m hm
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm)]
    simp [List.getElem_finRange]
  have hstep : ∀ (m : Nat) (hm : m < n),
      cnt0 (m + 1) = cnt0 m + (if x ⟨m, hm⟩ then 0 else 1) ∧
      cnt1 (m + 1) = cnt1 m + (if x ⟨m, hm⟩ then 1 else 0) := by
    intro m hm
    have hfold_app : ∀ (f : Fin n → Nat) (l : List (Fin n)) (a : Fin n),
        (l ++ [a]).foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => f i + acc) 0 + f a := by
      intro f l a; induction l with
      | nil => simp
      | cons z zs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega
    exact ⟨by simp only [cnt0, htake_succ m hm, hfold_app],
           by simp only [cnt1, htake_succ m hm, hfold_app]⟩
  have htot1 : cnt1 n = countOnes x := by
    simp only [cnt1, countOnes, List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))]
  have htot01 : cnt0 n + cnt1 n = n := by
    simp only [cnt0, cnt1, List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))]
    suffices ∀ l : List (Fin n),
        l.foldr (fun i acc => (if x i then 0 else 1) + acc) 0 +
        l.foldr (fun i acc => (if x i then 1 else 0) + acc) 0 = l.length by
      have := this (List.finRange n)
      rwa [List.length_finRange] at this
    intro l; induction l with
    | nil => simp
    | cons z zs ih => simp only [List.foldr_cons, List.length_cons]; cases x z <;> simp <;> omega
  have hmono0 : ∀ a b, a ≤ b → b ≤ n → cnt0 a ≤ cnt0 b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega)
        have hs := (hstep k (by omega)).1; omega
  have hmono1 : ∀ a b, a ≤ b → b ≤ n → cnt1 a ≤ cnt1 b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega)
        have hs := (hstep k (by omega)).2; omega
  refine ⟨fun w =>
    if hx : x w = false then
      Sum.inl ⟨cnt0 w.val, by
        have hs := (hstep w.val w.isLt).1
        have hm := hmono0 (w.val + 1) n (by omega) (Nat.le_refl n)
        simp only [Fin.eta, hx, Bool.false_eq_true, ↓reduceIte] at hs; omega⟩
    else
      Sum.inr ⟨cnt1 w.val, by
        have hs := (hstep w.val w.isLt).2
        have hm := hmono1 (w.val + 1) n (by omega) (Nat.le_refl n)
        have hxt : x w = true := by cases h : x w <;> simp_all
        simp only [Fin.eta, hxt, ↓reduceIte] at hs; omega⟩, ?_, ?_⟩
  · intro w1 w2 heq
    by_cases h1 : x w1 = false <;> by_cases h2 : x w2 = false
    · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
      exact Classical.byContradiction fun hne => by
        by_cases hlt : w1.val < w2.val
        · have hs := (hstep w1.val w1.isLt).1
          have hm := hmono0 (w1.val + 1) w2.val (by omega) (by omega)
          simp only [Fin.eta, h1, Bool.false_eq_true, ↓reduceIte] at hs; omega
        · have hgt : w2.val < w1.val := by have : w1.val ≠ w2.val := fun h => hne (Fin.ext h); omega
          have hs := (hstep w2.val w2.isLt).1
          have hm := hmono0 (w2.val + 1) w1.val (by omega) (by omega)
          simp only [Fin.eta, h2, Bool.false_eq_true, ↓reduceIte] at hs; omega
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp [h1, h2] at heq
      have h1t : x w1 = true := by cases h : x w1 <;> simp_all
      have h2t : x w2 = true := by cases h : x w2 <;> simp_all
      exact Classical.byContradiction fun hne => by
        by_cases hlt : w1.val < w2.val
        · have hs := (hstep w1.val w1.isLt).2
          have hm := hmono1 (w1.val + 1) w2.val (by omega) (by omega)
          simp only [Fin.eta, h1t, ↓reduceIte] at hs; omega
        · have hgt : w2.val < w1.val := by have : w1.val ≠ w2.val := fun h => hne (Fin.ext h); omega
          have hs := (hstep w2.val w2.isLt).2
          have hm := hmono1 (w2.val + 1) w1.val (by omega) (by omega)
          simp only [Fin.eta, h2t, ↓reduceIte] at hs; omega
  · funext w; simp only [tagColor]
    by_cases hx : x w = false
    · simp [hx]
    · have hxt : x w = true := by cases h : x w <;> simp_all
      simp [hxt]

/-- Any injective function `Fin k → Fin k` is bijective (has an inverse). -/
theorem fin_inj_bijective {k : Nat} (f : Fin k → Fin k) (hinj : ∀ a b, f a = f b → a = b) :
    ∃ inv : Fin k → Fin k, (∀ i, inv (f i) = i) ∧ (∀ i, f (inv i) = i) := by
  have hnodup_map : ∀ (l : List (Fin k)), l.Nodup → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as iha =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, iha has⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact ha (hinj b a hfb ▸ hb)
  have hsurj : ∀ y : Fin k, ∃ x : Fin k, f x = y := by
    intro y
    have hnodup : ((List.finRange k).map f).Nodup := hnodup_map _ (List.nodup_finRange k)
    have hmem : y ∈ (List.finRange k).map f := by
      exact Classical.byContradiction fun hnot => by
        have hnd2 : (y :: (List.finRange k).map f).Nodup := List.nodup_cons.mpr ⟨hnot, hnodup⟩
        have hsub : ∀ z ∈ y :: (List.finRange k).map f, z ∈ List.finRange k := fun z _ => List.mem_finRange z
        have hle : (y :: (List.finRange k).map f).length ≤ (List.finRange k).length := by
          suffices ∀ (l1 l2 : List (Fin k)), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length from
            this _ _ hnd2 hsub
          intro l1; induction l1 with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a as iha =>
            intro l2 hnd hs
            rcases List.nodup_cons.mp hnd with ⟨hanot, has⟩
            have ha2 : a ∈ l2 := hs a (List.mem_cons_self ..)
            have hle' := iha (l2.erase a) has fun z hz => by
              have hza : z ≠ a := fun h => hanot (h ▸ hz)
              exact (List.mem_erase_of_ne hza).mpr (hs z (List.mem_cons_of_mem a hz))
            have hlen : (l2.erase a).length + 1 = l2.length := by
              rw [List.length_erase_of_mem ha2]
              have : 0 < l2.length := List.length_pos_of_mem ha2; omega
            simp only [List.length_cons]; omega
        simp at hle; omega
    rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  let inv : Fin k → Fin k := fun y => Classical.choose (hsurj y)
  have h2 : ∀ y, f (inv y) = y := fun y => Classical.choose_spec (hsurj y)
  have h1 : ∀ x, inv (f x) = x := fun x => hinj _ _ (h2 (f x))
  exact ⟨inv, h1, h2⟩

/-- **Red–Blue Splitting / Binomial Pruning Theorem:**
    For any sorting network `net : Net n` and any binary coloring `x : Fin n → Bool` with
    `k1 = countOnes x` ones and `k0 = n - k1` zeros, there exist sorting networks
    `net0 : Net k0` and `net1 : Net k1` such that `net0.length + net1.length + collisions net x = net.length`. -/
theorem binomial_pruning {n : Nat} (net : Net n) (hsort : Sorts n net) (x : Fin n → Bool) :
    ∃ (net0 : Net (n - countOnes x)) (net1 : Net (countOnes x)),
      Sorts (n - countOnes x) net0 ∧ Sorts (countOnes x) net1 ∧
      net0.length + net1.length + collisions net x = net.length := by
  let k1 := countOnes x
  let k0 := n - k1
  have hk1_le : k1 ≤ n := countOnes_le x
  have hk0_add : k0 + k1 = n := Nat.sub_add_cancel hk1_le
  obtain ⟨tag, hinj, hcol⟩ := mkInitTag x
  have hspec := splitNet_spec net tag hinj
  rcases hsplit : splitNet net tag with ⟨n0, n1, tag'⟩
  rw [hsplit] at hspec
  rcases hspec with ⟨hinj', htc, hlen, hsim0, hsim1⟩
  rw [hcol] at htc hlen
  -- At output, `applyNet net x` is sorted with `k1` ones: wires `< k0` are `false` (`Sum.inl`),
  -- wires `≥ k0` are `true` (`Sum.inr`).
  have hout_c : countOnes (applyNet net x) = k1 := countOnes_applyNet net x
  have hleft : ∀ j : Fin k0, ∃ i : Fin k0, tag' ⟨j.val, by omega⟩ = Sum.inl i := by
    intro j
    have hfalse : applyNet net x ⟨j.val, by omega⟩ = false := by
      have hiff := sorted_iff_countOnes (hsort x) ⟨j.val, by omega⟩
      rw [hout_c] at hiff
      cases hv : applyNet net x ⟨j.val, by omega⟩
      · rfl
      · exfalso; have hle := hiff.mp hv; simp only at hle; have := j.isLt; omega
    have htc' := congrFun htc ⟨j.val, by omega⟩
    rw [hfalse] at htc'
    cases ht : tag' ⟨j.val, by omega⟩ with
    | inl i => exact ⟨i, rfl⟩
    | inr _ => simp [tagColor, ht] at htc'
  have hright : ∀ j : Fin k1, ∃ i : Fin k1, tag' ⟨k0 + j.val, by omega⟩ = Sum.inr i := by
    intro j
    have htrue : applyNet net x ⟨k0 + j.val, by omega⟩ = true := by
      have hiff := sorted_iff_countOnes (hsort x) ⟨k0 + j.val, by omega⟩
      rw [hout_c] at hiff
      exact hiff.mpr (by show n ≤ k0 + j.val + k1; omega)
    have htc' := congrFun htc ⟨k0 + j.val, by omega⟩
    rw [htrue] at htc'
    cases ht : tag' ⟨k0 + j.val, by omega⟩ with
    | inl _ => simp [tagColor, ht] at htc'
    | inr i => exact ⟨i, rfl⟩
  let f0 : Fin k0 → Fin k0 := fun j => Classical.choose (hleft j)
  have hf0_spec : ∀ j, tag' ⟨j.val, by omega⟩ = Sum.inl (f0 j) := fun j => Classical.choose_spec (hleft j)
  have hf0_inj : ∀ a b, f0 a = f0 b → a = b := fun a b h => by
    have heq := hinj' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by rw [hf0_spec, hf0_spec, h])
    exact Fin.ext (Fin.mk.inj heq)
  obtain ⟨π0, hπ0_1, hπ0_2⟩ := fin_inj_bijective f0 hf0_inj
  let f1 : Fin k1 → Fin k1 := fun j => Classical.choose (hright j)
  have hf1_spec : ∀ j, tag' ⟨k0 + j.val, by omega⟩ = Sum.inr (f1 j) := fun j => Classical.choose_spec (hright j)
  have hf1_inj : ∀ a b, f1 a = f1 b → a = b := fun a b h => by
    have heq := hinj' ⟨k0 + a.val, by omega⟩ ⟨k0 + b.val, by omega⟩ (by rw [hf1_spec, hf1_spec, h])
    have : k0 + a.val = k0 + b.val := Fin.mk.inj heq
    exact Fin.ext (by omega)
  obtain ⟨π1, hπ1_1, hπ1_2⟩ := fin_inj_bijective f1 hf1_inj
  -- Relabel `n0` by `π0` and `n1` by `π1`!
  refine ⟨relabelNet π0 n0, relabelNet π1 n1, ?_, ?_, ?_⟩
  · -- `relabelNet π0 n0` sorts `k0` wires:
    intro u0 j1 j2 hj h1
    have h1' : applyNet n0 (fun i => u0 (π0 i)) (f0 j1) = true := by
      have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j1)
      rw [hπ0_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n0 (fun i => u0 (π0 i)) (f0 j2) = true := by
      have hnet_sort := hsort (lift0 tag (fun i => u0 (π0 i))) ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hj
      rw [hsim0] at hnet_sort
      simp only [lift0, hf0_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j2)
    rwa [hπ0_1 j2, h2'] at this
  · -- `relabelNet π1 n1` sorts `k1` wires:
    intro u1 j1 j2 hj h1
    have h1' : applyNet n1 (fun i => u1 (π1 i)) (f1 j1) = true := by
      have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j1)
      rw [hπ1_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n1 (fun i => u1 (π1 i)) (f1 j2) = true := by
      have hnet_sort := hsort (lift1 tag (fun i => u1 (π1 i))) ⟨k0 + j1.val, by omega⟩ ⟨k0 + j2.val, by omega⟩
        (show k0 + j1.val ≤ k0 + j2.val from Nat.add_le_add_left hj k0)
      rw [hsim1] at hnet_sort
      simp only [lift1, hf1_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j2)
    rwa [hπ1_1 j2, h2'] at this
  · rw [relabelNet_length, relabelNet_length]; exact hlen

/-! ### Part 6: Algebraic `n^(3/4)` Splitting Lemma and All-`n` Strong Induction -/

/-- Pure algebra: for all `x ∈ [-1, 1]`, `(1 + (3/4)*x - (1/4)*x^2)^4 ≤ (1 + x)^3`. -/
private theorem poly34_bound {x : Rat} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (1 + (3 / 4 : Rat) * x - (1 / 4 : Rat) * x ^ 2) ^ 4 ≤ (1 + x) ^ 3 := by
  have hfac : (1 + x) ^ 3 - (1 + (3 / 4 : Rat) * x - (1 / 4 : Rat) * x ^ 2) ^ 4 =
      (1 + x) ^ 3 * (x ^ 2 * (160 - 80 * x + 15 * x ^ 2 - x ^ 3)) / 256 := by
    rw [Rat.div_def]; grind
  have h1px3 : 0 ≤ (1 + x) ^ 3 := rat_pow_nonneg (by grind) 3
  have hx2_nn : 0 ≤ x ^ 2 := by
    rw [show x ^ 2 = x * x by grind]
    by_cases h : 0 ≤ x
    · exact rat_mul_nonneg h h
    · rw [show x * x = (-x) * (-x) by grind]; exact rat_mul_nonneg (by grind) (by grind)
  have hx3_le : x ^ 3 ≤ 1 := by
    have h1 : x ^ 2 ≤ 1 := by
      rw [show x ^ 2 = x * x by grind]
      by_cases h : 0 ≤ x
      · have := Rat.mul_le_mul_of_nonneg_left hx2 h; grind
      · rw [show x * x = (-x) * (-x) by grind]
        have := Rat.mul_le_mul_of_nonneg_left (by grind : -x ≤ 1) (by grind : 0 ≤ -x); grind
    have := Rat.mul_le_mul_of_nonneg_left hx2 hx2_nn; grind
  have hinner : 0 ≤ 160 - 80 * x + 15 * x ^ 2 - x ^ 3 := by grind
  have hnn : 0 ≤ (1 + x) ^ 3 * (x ^ 2 * (160 - 80 * x + 15 * x ^ 2 - x ^ 3)) / 256 :=
    rat_div_nonneg (rat_mul_nonneg h1px3 (rat_mul_nonneg hx2_nn hinner)) (by grind)
  grind

/-- Pointwise `r34` splitting bound: for `n ≥ 1` and `0 ≤ k ≤ n`,
    `r34 k + r34 (n - k) + 2 ≥ (19 / 16) * r34 n * (1 - (1 / 4) * ((2k - n) / n)^2)`. -/
private theorem r34_split_pointwise {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) :
    (19 / 16 : Rat) * (r34 n : Rat) * (1 - (1 / 4 : Rat) * (((2 * (k : Int) - (n : Int)) : Rat) / (n : Rat)) ^ 2) ≤
      ((r34 k + r34 (n - k) + 2 : Nat) : Rat) := by
  have hnpos : (0 : Rat) < (n : Rat) := rat_natCast_pos (by omega)
  let x : Rat := ((2 * (k : Int) - (n : Int)) : Rat) / (n : Rat)
  have hx_lo : -1 ≤ x := by
    simp only [x]; rw [rat_le_div_iff hnpos]
    have h1 : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
    have hcast : ((2 * (k : Int) - (n : Int)) : Rat) = 2 * (k : Rat) - (n : Rat) := by
      simp [Rat.intCast_natCast]
    rw [hcast]; grind
  have hx_hi : x ≤ 1 := by
    simp only [x]; rw [rat_div_le_iff hnpos]
    have h1 : (k : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hk
    have hcast : ((2 * (k : Int) - (n : Int)) : Rat) = 2 * (k : Rat) - (n : Rat) := by
      simp [Rat.intCast_natCast]
    rw [hcast]; grind
  have h19 : (19 / 32 : Rat) ^ 4 ≤ 1 / 8 := by grind
  have hpow4_mono : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := by
    intro a b ha hb h4
    exact Classical.byContradiction fun hlt => by
      have hba : b < a := by grind
      have h2 : b ^ 2 < a ^ 2 := by
        have m1 := Rat.mul_le_mul_of_nonneg_left (by grind : b ≤ a) hb
        have m2 := Rat.mul_lt_mul_of_pos_right hba (by grind : 0 < a)
        grind
      have h4' : b ^ 4 < a ^ 4 := by
        have m1 := Rat.mul_le_mul_of_nonneg_left (by grind : b ^ 2 ≤ a ^ 2) (rat_pow_nonneg hb 2)
        have m2 := Rat.mul_lt_mul_of_pos_right h2 (rat_pow_pos (by grind : 0 < a) 2)
        grind
      grind
  have hone : ∀ (m : Nat) (y : Rat), -1 ≤ y → y ≤ 1 → (m : Rat) = (n : Rat) * (1 + y) / 2 →
      (19 / 32 : Rat) * (r34 n : Rat) * (1 + (3 / 4 : Rat) * y - (1 / 4 : Rat) * y ^ 2) ≤ ((r34 m + 1 : Nat) : Rat) := by
    intro m y hy1 hy2 hm
    have hbase : 0 ≤ 1 + (3 / 4 : Rat) * y - (1 / 4 : Rat) * y ^ 2 := by
      have : 1 + (3 / 4 : Rat) * y - (1 / 4 : Rat) * y ^ 2 = (1 + y) * (4 - y) / 4 := by grind
      rw [this]; exact rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (by grind)
    refine hpow4_mono _ _ (rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_natCast_nonneg _)) hbase)
      (rat_natCast_nonneg _) ?_
    have hrn4 : (r34 n : Rat) ^ 4 ≤ (n : Rat) ^ 3 := by
      have h := Rat.natCast_le_natCast.mpr (r34_bounds n).1
      simpa [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul] using h
    have hrm4 : (m : Rat) ^ 3 ≤ ((r34 m + 1 : Nat) : Rat) ^ 4 := by
      have h := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (r34_bounds m).2)
      simpa [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul] using h
    have hm3 : (m : Rat) ^ 3 = (1 / 8 : Rat) * (n : Rat) ^ 3 * (1 + y) ^ 3 := by
      rw [hm, Rat.div_def, Rat.div_def]; grind
    have hpoly := poly34_bound hy1 hy2
    have h1 := rat_mul_le_mul_of_nonneg_right h19 (rat_pow_nonneg (rat_natCast_nonneg (r34 n)) 4)
    have h2 := Rat.mul_le_mul_of_nonneg_left hrn4 (by grind : (0 : Rat) ≤ 1 / 8)
    have h3 := rat_mul_le_mul_of_nonneg_right (by grind : (19 / 32 : Rat) ^ 4 * (r34 n : Rat) ^ 4 ≤ (1 / 8 : Rat) * (n : Rat) ^ 3)
      (rat_pow_nonneg hbase 4)
    have h4 := Rat.mul_le_mul_of_nonneg_left hpoly (rat_mul_nonneg (by grind : (0 : Rat) ≤ 1 / 8) (rat_pow_nonneg (rat_natCast_nonneg n) 3))
    have hexp : ((19 / 32 : Rat) * (r34 n : Rat) * (1 + (3 / 4 : Rat) * y - (1 / 4 : Rat) * y ^ 2)) ^ 4 =
        (19 / 32 : Rat) ^ 4 * (r34 n : Rat) ^ 4 * (1 + (3 / 4 : Rat) * y - (1 / 4 : Rat) * y ^ 2) ^ 4 := by grind
    rw [hexp]; grind
  have hk_eq : (k : Rat) = (n : Rat) * (1 + x) / 2 := by
    simp only [x]
    have hcast : ((2 * (k : Int) - (n : Int)) : Rat) = 2 * (k : Rat) - (n : Rat) := by
      simp [Rat.intCast_natCast]
    rw [hcast]
    have hnx : (n : Rat) * ((2 * (k : Rat) - (n : Rat)) / (n : Rat)) = 2 * (k : Rat) - (n : Rat) := by
      rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have h1 : (n : Rat) * (1 + (2 * (k : Rat) - (n : Rat)) / (n : Rat)) = 2 * (k : Rat) := by
      calc (n : Rat) * (1 + (2 * (k : Rat) - (n : Rat)) / (n : Rat))
          = (n : Rat) + (n : Rat) * ((2 * (k : Rat) - (n : Rat)) / (n : Rat)) := by grind
        _ = 2 * (k : Rat) := by rw [hnx]; grind
    rw [h1, Rat.div_def]; grind
  have hnk_eq : ((n - k : Nat) : Rat) = (n : Rat) * (1 + (-x)) / 2 := by
    have hsub : ((n - k : Nat) : Rat) = (n : Rat) - (k : Rat) := by
      have := congrArg (fun m : Nat => (m : Rat)) (Nat.sub_add_cancel hk)
      rw [Rat.natCast_add] at this; grind
    rw [hsub, hk_eq, Rat.div_def, Rat.div_def]; grind
  have h_k := hone k x hx_lo hx_hi hk_eq
  have h_nk := hone (n - k) (-x) (by grind) (by grind) hnk_eq
  simp only [Rat.natCast_add] at h_k h_nk ⊢
  grind

/-- Binomial-expected `r34` splitting gain for `n ≥ 1`:
    `∑_x (r34(k(x)) + r34(n - k(x))) ≥ 2^n * ((19/16 - 19/(64*n)) * r34 n - 2)`. -/
theorem sumBool_r34_split {n : Nat} (hn : 1 ≤ n) :
    ((2 ^ n : Nat) : Rat) * (((19 / 16 : Rat) - (19 / 64 : Rat) / (n : Rat)) * (r34 n : Rat) - 2) ≤
      (sumBool n (fun x => r34 (countOnes x) + r34 (n - countOnes x)) : Rat) := by
  have hnpos : (0 : Rat) < (n : Rat) := rat_natCast_pos (by omega)
  have hpw : ∀ x : Fin n → Bool,
      (19 / 16 : Rat) * (r34 n : Rat) -
      ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 - 2 ≤
      ((r34 (countOnes x) + r34 (n - countOnes x) : Nat) : Rat) := by
    intro x
    have h := r34_split_pointwise hn (countOnes_le x)
    have hsq : (((2 * (countOnes x : Int) - (n : Int)) : Rat) / (n : Rat)) ^ 2 =
        ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 / ((n : Rat) ^ 2) := by
      rw [Rat.div_def, Rat.div_def]
      have hinv2 : ((n : Rat) ^ 2)⁻¹ = (n : Rat)⁻¹ * (n : Rat)⁻¹ := by
        have hm : (n : Rat) ^ 2 * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = 1 := by
          calc (n : Rat) ^ 2 * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = ((n : Rat) * (n : Rat)⁻¹) * ((n : Rat) * (n : Rat)⁻¹) := by grind
            _ = 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
        have h2 := congrArg (((n : Rat) ^ 2)⁻¹ * ·) hm
        simpa [← Rat.mul_assoc, Rat.inv_mul_cancel ((n : Rat) ^ 2) (by have := rat_pow_pos hnpos 2; grind)] using h2.symm
      rw [hinv2]; grind
    rw [hsq] at h
    simp only [Rat.div_def] at h ⊢
    simp only [Rat.natCast_add] at h ⊢
    grind
  -- Sum over all `2^n` inputs `x` using `sumBoolQ` (embedded via `ofRat`) and `binomial_var_centered`!
  have hq : sumBoolQ n (fun x => QReal.ofRat (
      (19 / 16 : Rat) * (r34 n : Rat) -
      ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 - 2)) ≤
      sumBoolQ n (fun x => QReal.ofRat ((r34 (countOnes x) + r34 (n - countOnes x) : Nat) : Rat)) :=
    sumBoolQ_mono n _ _ fun x => QReal.ofRat_le_ofRat.mpr (hpw x)
  rw [sumBoolQ_ofRat_nat] at hq
  -- Evaluate LHS using `binomial_var_centered`:
  have hlhs : sumBoolQ n (fun x => QReal.ofRat (
      (19 / 16 : Rat) * (r34 n : Rat) -
      ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 - 2)) =
      QReal.ofRat (((2 ^ n : Nat) : Rat) * (((19 / 16 : Rat) - (19 / 64 : Rat) / (n : Rat)) * (r34 n : Rat) - 2)) := by
    have hsplit : (fun x : Fin n → Bool => QReal.ofRat (
        (19 / 16 : Rat) * (r34 n : Rat) -
        ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 - 2)) =
        (fun x => QReal.ofRat ((19 / 16 : Rat) * (r34 n : Rat) - 2) -
          ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) •
            QReal.ofRat (((2 * (countOnes x : Int) - (n : Int)) ^ 2 : Int) : Rat)) := by
      funext x
      rw [QReal.ofRat_smul, ← QReal.ofRat_sub]
      congr 1
      have hcast : (((2 * (countOnes x : Int) - (n : Int)) ^ 2 : Int) : Rat) =
          ((2 * (countOnes x : Int) - (n : Int)) : Rat) ^ 2 := by
        simp [Int.pow_succ, Rat.pow_succ, Rat.intCast_mul]
      rw [hcast]; grind
    rw [hsplit, sumBoolQ_sub, sumBoolQ_const]
    have hsmul : ∀ (m : Nat) (c : Rat) (f : (Fin m → Bool) → QReal),
        sumBoolQ m (fun z => c • f z) = c • sumBoolQ m f := by
      intro m c f; induction m with
      | zero => rfl
      | succ k ih => simp only [sumBoolQ, ih, QReal.smul_add]
    have hint_cast : ∀ (m : Nat) (f : (Fin m → Bool) → Int),
        sumBoolQ m (fun z => QReal.ofRat (f z : Rat)) = QReal.ofRat ((sumBoolInt m f : Int) : Rat) := by
      intro m f; induction m with
      | zero => rfl
      | succ k ih => simp only [sumBoolQ, sumBoolInt, ih, ← QReal.ofRat_add, Rat.intCast_add]
    rw [hsmul, hint_cast, binomial_var_centered, QReal.ofRat_smul, QReal.ofRat_smul, ← QReal.ofRat_sub]
    congr 1
    rw [Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast]
    have hdiv : ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((n : Rat) * ((2 ^ n : Nat) : Rat)) =
        ((2 ^ n : Nat) : Rat) * ((19 / 64 : Rat) / (n : Rat) * (r34 n : Rat)) := by
      have hmul : ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((n : Rat) * ((2 ^ n : Nat) : Rat)) * (n : Rat) =
          ((2 ^ n : Nat) : Rat) * ((19 / 64 : Rat) / (n : Rat) * (r34 n : Rat)) * (n : Rat) := by
        calc ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2)) * ((n : Rat) * ((2 ^ n : Nat) : Rat)) * (n : Rat)
            = ((19 / 64 : Rat) * (r34 n : Rat) / ((n : Rat) ^ 2) * (n : Rat) ^ 2) * ((2 ^ n : Nat) : Rat) := by grind
          _ = (19 / 64 : Rat) * (r34 n : Rat) * ((2 ^ n : Nat) : Rat) := by
              rw [rat_div_mul_cancel (by have := rat_pow_pos hnpos 2; grind)]
          _ = ((2 ^ n : Nat) : Rat) * (((19 / 64 : Rat) / (n : Rat) * (n : Rat)) * (r34 n : Rat)) := by
              rw [rat_div_mul_cancel (by grind)]; grind
          _ = ((2 ^ n : Nat) : Rat) * ((19 / 64 : Rat) / (n : Rat) * (r34 n : Rat)) * (n : Rat) := by grind
      have h2 := congrArg (· / (n : Rat)) hmul
      rwa [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at h2
    rw [hdiv]; grind
  rw [hlhs] at hq
  exact QReal.ofRat_le_ofRat.mp hq

/-- Minimal self-contained factorial (zero Mathlib). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_zero : fact 0 = 1 := rfl
theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Pointwise binomial coefficient bound: `fact n ≤ fact k * fact (n - k) * 2 ^ n`.
    Zero `Nat.choose` needed: direct 8-line Pascal induction on `n`! -/
theorem factorial_le_choose_pow2 : ∀ (n k : Nat), k ≤ n →
    fact n ≤ fact k * fact (n - k) * 2 ^ n
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; decide
  | n + 1, k, hk => by
    by_cases hk0 : k = 0
    · subst hk0; simp only [fact_zero, Nat.sub_zero, Nat.one_mul]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    by_cases hkn : k = n + 1
    · subst hkn; simp only [Nat.sub_self, fact_zero, Nat.mul_one]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    let j := k - 1
    have hkj : k = j + 1 := by omega
    have hj_lt : j < n := by omega
    have hnj : n + 1 - k = (n - j - 1) + 1 := by omega
    have h1 := factorial_le_choose_pow2 n j (by omega)
    have h2 := factorial_le_choose_pow2 n (j + 1) (by omega)
    have hnj_eq : n - j = n + 1 - k := by omega
    have hfac_k : fact k = (j + 1) * fact j := by rw [hkj, fact_succ]
    have hfac_nk : fact (n + 1 - k) = (n - j) * fact (n - j - 1) := by
      rw [hnj, fact_succ]; congr 1; omega
    have hsplit : fact (n + 1) = (j + 1) * fact n + (n - j) * fact n := by
      rw [fact_succ, ← Nat.add_mul]; congr 1; omega
    have ha : (j + 1) * fact n ≤ fact k * fact (n + 1 - k) * 2 ^ n := by
      calc (j + 1) * fact n
          ≤ (j + 1) * (fact j * fact (n - j) * 2 ^ n) := Nat.mul_le_mul_left _ h1
        _ = ((j + 1) * fact j) * fact (n - j) * 2 ^ n := by ac_rfl
        _ = fact k * fact (n + 1 - k) * 2 ^ n := by rw [← hfac_k, hnj_eq]
    have hb : (n - j) * fact n ≤ fact k * fact (n + 1 - k) * 2 ^ n := by
      have hsub : n - (j + 1) = n - j - 1 := by omega
      rw [hsub] at h2
      calc (n - j) * fact n
          ≤ (n - j) * (fact (j + 1) * fact (n - j - 1) * 2 ^ n) := Nat.mul_le_mul_left _ h2
        _ = fact (j + 1) * ((n - j) * fact (n - j - 1)) * 2 ^ n := by ac_rfl
        _ = fact k * fact (n + 1 - k) * 2 ^ n := by rw [← hkj, ← hfac_nk]
    rw [hsplit, Nat.pow_succ]
    have hadd := Nat.add_le_add ha hb
    have hmul2 : fact k * fact (n + 1 - k) * (2 ^ n * 2) =
        fact k * fact (n + 1 - k) * 2 ^ n +
        fact k * fact (n + 1 - k) * 2 ^ n := by
      rw [← Nat.mul_assoc, Nat.mul_two]
    omega

/-- Target lower-bound expression `G(n) := (249/200) ln(n!) + 32 r34(n) - 57 n ln 2`. -/
def G (n : Nat) : QReal :=
  (249 / 200 : Rat) • ln (fact n : Rat) +
  QReal.ofRat (32 * (r34 n : Rat)) -
  (57 * (n : Rat)) • ln 2

theorem G_zero : G 0 = 0 := by
  unfold G
  have h0 : r34 0 = 0 := by decide
  rw [h0, fact_zero, show ((1 : Nat) : Rat) = 1 from rfl, ln_one, QReal.smul_zero]
  rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.mul_zero, QReal.zero_smul]
  change (0 : QReal) + 0 - 0 = 0
  rw [QReal.add_zero, QReal.sub_self]

/-- **Core Inductive Lower Bound (All `n : Nat`):**
    For every `n : Nat` and every sorting network `net : Net n`, `G n ≤ net.length • ln 2`. -/
theorem sort_lower_bound_G : ∀ (n : Nat) (net : Net n), Sorts n net → G n ≤ (net.length : Rat) • ln 2 := by
  intro n
  refine Nat.strongRecOn n fun n ih net hsort => ?_
  by_cases hn80 : n ≤ 80
  · -- Base cases `0 ≤ n ≤ 80`: `G n ≤ 0 ≤ net.length • ln 2` (zero lookup tables!).
    have hnonneg : (0 : QReal) ≤ (net.length : Rat) • ln 2 := by
      have := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg net.length) (ln_nonneg (by grind : (1 : Rat) ≤ 2))
      rwa [QReal.smul_zero] at this
    refine QReal.le_trans ?_ hnonneg
    -- Show `G n ≤ 0`:
    -- 1) `n! ≤ 128^n = (2^7)^n`, so `ln(n!) ≤ (7 * n) • ln 2`.
    have hfac_le : fact n ≤ 2 ^ (7 * n) := by
      have hpow : ∀ m, m ≤ 80 → fact m ≤ 128 ^ m := by
        intro m; induction m with
        | zero => intro _; decide
        | succ t iht =>
          intro ht
          rw [fact_succ, Nat.pow_succ]
          calc (t + 1) * fact t ≤ 128 * 128 ^ t :=
                Nat.mul_le_mul (by omega) (iht (by omega))
            _ = 128 ^ t * 128 := Nat.mul_comm _ _
      calc fact n ≤ 128 ^ n := hpow n hn80
        _ = (2 ^ 7) ^ n := rfl
        _ = 2 ^ (7 * n) := (Nat.pow_mul 2 7 n).symm
    have hln_fac : ln (fact n : Rat) ≤ (7 * (n : Rat)) • ln 2 := by
      have hpos : (0 : Rat) < (fact n : Rat) := rat_natCast_pos (fact_pos n)
      have h1 := ln_mono hpos (Rat.natCast_le_natCast.mpr hfac_le)
      have hpow_cast : ((2 ^ (7 * n) : Nat) : Rat) = (2 : Rat) ^ (7 * n) := by
        induction (7 * n) with
        | zero => rfl
        | succ k ihk => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ihk]; rfl
      rw [hpow_cast, ln_pow (by grind : (0 : Rat) < 2), Rat.natCast_mul] at h1
      simpa using h1
    -- 2) `r34 n ≤ n`, and `2/3 ≤ ln 2`, so `ofRat (32 * r34 n) ≤ (48 * n) • ln 2`.
    have hr_le : r34 n ≤ n := by
      have h4 := (r34_bounds n).1
      exact Classical.byContradiction fun hlt => by
        have hgt : n + 1 ≤ r34 n := by omega
        have h1 : (n + 1) ^ 4 ≤ r34 n ^ 4 := Nat.pow_le_pow_left hgt 4
        have h2 : n ^ 3 < (n + 1) ^ 4 := by
          have : n ^ 3 < (n + 1) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by decide)
          have : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
          omega
        omega
    have hr_ln : QReal.ofRat (32 * (r34 n : Rat)) ≤ (48 * (n : Rat)) • ln 2 := by
      have h1 := QReal.smul_le_smul_of_nonneg (by have := rat_natCast_nonneg n; grind : 0 ≤ 48 * (n : Rat)) ln_two_ge_two_thirds
      rw [QReal.ofRat_smul] at h1
      refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) h1
      have hle : (r34 n : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hr_le
      grind
    unfold G
    have hterm1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 249 / 200) hln_fac
    rw [QReal.smul_smul] at hterm1
    have hsum := QReal.add_le_add hterm1 hr_ln
    rw [← QReal.add_smul] at hsum
    have hle57 : ((249 / 200 : Rat) * (7 * (n : Rat)) + 48 * (n : Rat)) • ln 2 ≤ (57 * (n : Rat)) • ln 2 := by
      have hnn := QReal.smul_le_smul_of_nonneg
        (by have := rat_natCast_nonneg n; grind : 0 ≤ 57 * (n : Rat) - ((249 / 200 : Rat) * (7 * (n : Rat)) + 48 * (n : Rat)))
        (ln_nonneg (by grind : (1 : Rat) ≤ 2))
      rw [QReal.smul_zero, QReal.sub_smul] at hnn
      exact QReal.sub_nonneg_iff.mp hnn
    have htot := QReal.le_trans hsum hle57
    exact QReal.sub_le_of_le_add (by rwa [QReal.zero_add])
  · -- Inductive step `n ≥ 81`!
    have hn81 : 81 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    -- Step 1: For every input `x : Fin n → Bool`, apply `binomial_pruning`:
    --   - If `0 < countOnes x < n`, strong IH gives `G(n - k) + G(k) + C(net, x) • ln 2 ≤ net.length • ln 2`.
    --   - If `countOnes x = 0` or `countOnes x = n`, we have `net.length • ln 2 ≤ net.length • ln 2`
    --     (and `G(0) = 0`, `collisions = 0` — wait: we don't even need `collisions = 0`, just `0 ≤ C • ln 2`!).
    -- Define `rem(x) := if countOnes x = 0 ∨ countOnes x = n then (net.length : Rat) • ln 2 else G(n - countOnes x) + G(countOnes x) + (collisions net x : Rat) • ln 2`.
    -- Even cleaner: for EVERY `x`,
    --   `(if countOnes x = 0 ∨ countOnes x = n then (net.length : Rat) • ln 2 else G(n - countOnes x) + G(countOnes x)) + (collisions net x : Rat) • ln 2 ≤ ...`
    -- Wait: on `x = all false` (`countOnes x = 0`), `collisions net x = 0`, and on `x = all true` (`countOnes x = n`), `collisions net x = 0`!
    have hcoll_zero : ∀ x : Fin n → Bool, (countOnes x = 0 ∨ countOnes x = n) → collisions net x = 0 := by
      intro x hx
      have hconst : ∀ (b : Bool), (∀ i, x i = b) → ∀ (cs : Net n), collisions cs x = 0 := by
        intro b hb cs
        suffices ∀ (cs : Net n) (v : Fin n → Bool), (∀ i, v i = b) → collisions cs v = 0 from this cs x hb
        intro cs; induction cs with
        | nil => intro _ _; rfl
        | cons c rest ihr =>
          intro v hv
          have hsame : c.applyBool v = v := by
            funext w; simp only [CE.applyBool, hv]; by_cases h1 : w = c.lo <;> by_cases h2 : w = c.hi <;> cases b <;> simp [h1, h2]
          simp only [collisions, hv, ne_eq, not_true_eq_false, ↓reduceIte, Nat.zero_add, hsame]
          exact ihr v hv
      rcases hx with h0 | hn'
      · refine hconst false (fun i => ?_) net
        exact Classical.byContradiction fun hne => by
          have hti : x i = true := by cases h : x i <;> simp_all
          have hge1 : 1 ≤ countOnes x := by
            unfold countOnes
            suffices ∀ l : List (Fin n), i ∈ l → 1 ≤ l.foldr (fun j acc => (if x j then 1 else 0) + acc) 0 from
              this _ (List.mem_finRange i)
            intro l; induction l with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro hm; simp only [List.foldr_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · simp [hti]
              · have := ihz hm'; omega
          omega
      · refine hconst true (fun i => ?_) net
        exact Classical.byContradiction fun hne => by
          have hfi : x i = false := by cases h : x i <;> simp_all
          have hlt : countOnes x < n := by
            unfold countOnes
            suffices ∀ l : List (Fin n), i ∈ l → l.foldr (fun j acc => (if x j then 1 else 0) + acc) 0 < l.length by
              simpa using this _ (List.mem_finRange i)
            intro l; induction l with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro hm; simp only [List.foldr_cons, List.length_cons]
              rcases List.mem_cons.mp hm with rfl | hm'
              · have hle : zs.foldr (fun j acc => (if x j then 1 else 0) + acc) 0 ≤ zs.length := by
                  suffices ∀ m : List (Fin n), m.foldr (fun j acc => (if x j then 1 else 0) + acc) 0 ≤ m.length from this zs
                  intro m; induction m with
                  | nil => simp
                  | cons w ws ihw => simp only [List.foldr_cons, List.length_cons]; cases x w <;> simp <;> omega
                simp [hfi]; omega
              · have := ihz hm'; cases x z <;> simp <;> omega
          omega
    -- Step 2: Pointwise inequality for EVERY `x : Fin n → Bool`!
    have hpw_x : ∀ x : Fin n → Bool,
        G (n - countOnes x) + G (countOnes x) + (collisions net x : Rat) • ln 2 +
        (if countOnes x = 0 ∨ countOnes x = n then (net.length : Rat) • ln 2 - G n else 0) ≤
        (net.length : Rat) • ln 2 := by
      intro x
      by_cases hext : countOnes x = 0 ∨ countOnes x = n
      · simp only [hext, ↓reduceIte, hcoll_zero x hext]
        rw [show ((0 : Nat) : Rat) = 0 from rfl, QReal.zero_smul, QReal.add_zero]
        have hgg : G (n - countOnes x) + G (countOnes x) = G n := by
          rcases hext with h0 | hn'
          · rw [h0, Nat.sub_zero, G_zero, QReal.add_zero]
          · rw [hn', Nat.sub_self, G_zero, QReal.zero_add]
        rw [hgg, QReal.sub_eq_add_neg]
        have hcan : G n + ((net.length : Rat) • ln 2 + -G n) = (net.length : Rat) • ln 2 := by
          calc G n + ((net.length : Rat) • ln 2 + -G n)
              = (net.length : Rat) • ln 2 + (G n + -G n) := by ac_rfl
            _ = (net.length : Rat) • ln 2 := by rw [QReal.add_neg_cancel, QReal.add_zero]
        rw [hcan]; exact QReal.le_refl _
      · simp only [hext, ↓reduceIte, QReal.add_zero]
        have hk_lt : countOnes x < n := by have := countOnes_le x; omega
        have hnk_lt : n - countOnes x < n := by omega
        obtain ⟨net0, net1, hs0, hs1, hlen⟩ := binomial_pruning net hsort x
        have h0 := ih (n - countOnes x) hnk_lt net0 hs0
        have h1 := ih (countOnes x) hk_lt net1 hs1
        have hsum := QReal.add_le_add (QReal.add_le_add h0 h1) (QReal.le_refl ((collisions net x : Rat) • ln 2))
        rw [← QReal.add_smul, ← QReal.add_smul, ← Rat.natCast_add, ← Rat.natCast_add, hlen] at hsum
        exact hsum
    -- Step 3: Sum `hpw_x` over all `2^n` inputs `x`!
    have hsum_x := sumBoolQ_mono n _ _ hpw_x
    rw [sumBoolQ_const, sumBoolQ_add, sumBoolQ_add, sumBoolQ_ofNat_smul] at hsum_x
    -- Count how many inputs have `countOnes x = 0 ∨ countOnes x = n`: EXACTLY 2!
    have hcount_ext : sumBool n (fun x => if countOnes x = 0 ∨ countOnes x = n then 1 else 0) = 2 := by
      have h0 : sumBool n (fun x => if countOnes x = 0 then 1 else 0) = 1 := by
        suffices ∀ m, sumBool m (fun x => if countOnes x = 0 then 1 else 0) = 1 from this n
        intro m; induction m with
        | zero => simp [sumBool, countOnes]
        | succ k ihk =>
          simp only [sumBool, countOnes_consBool, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have h1 : (fun x : Fin k → Bool => if 1 + countOnes x = 0 then 1 else 0) = (fun _ => 0) := by
            funext x; simp
          rw [h1, sumBool_const, Nat.zero_mul, Nat.add_zero]
          exact ihk
      have hn_eq : sumBool n (fun x => if countOnes x = n then 1 else 0) = 1 := by
        suffices ∀ m, sumBool m (fun x => if countOnes x = m then 1 else 0) = 1 from this n
        intro m; induction m with
        | zero => simp [sumBool, countOnes]
        | succ k ihk =>
          simp only [sumBool, countOnes_consBool, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have h0' : (fun x : Fin k → Bool => if countOnes x = k + 1 then 1 else 0) = (fun _ => 0) := by
            funext x; have := countOnes_le x; simp; omega
          have h1' : (fun x : Fin k → Bool => if 1 + countOnes x = k + 1 then 1 else 0) =
              (fun x => if countOnes x = k then 1 else 0) := by
            funext x; by_cases h : countOnes x = k <;> simp [h] <;> omega
          rw [h0', h1', sumBool_const, Nat.zero_mul, Nat.zero_add]
          exact ihk
      have hdisj : sumBool n (fun x => if countOnes x = 0 ∨ countOnes x = n then 1 else 0) =
          sumBool n (fun x => if countOnes x = 0 then 1 else 0) +
          sumBool n (fun x => if countOnes x = n then 1 else 0) := by
        rw [← sumBool_add]
        exact sumBool_congr n _ _ fun x => by
          by_cases h1' : countOnes x = 0 <;> by_cases h2' : countOnes x = n <;> simp [h1', h2'] <;> omega
      rw [hdisj, h0, hn_eq]
    have hext_sum :
        sumBoolQ n (fun x => if countOnes x = 0 ∨ countOnes x = n then (net.length : Rat) • ln 2 - G n else 0) =
        (2 : Rat) • ((net.length : Rat) • ln 2 - G n) := by
      have hfn : (fun x : Fin n → Bool => if countOnes x = 0 ∨ countOnes x = n then (net.length : Rat) • ln 2 - G n else 0) =
          (fun x => ((if countOnes x = 0 ∨ countOnes x = n then 1 else 0 : Nat) : Rat) • ((net.length : Rat) • ln 2 - G n)) := by
        funext x; split
        · simp [show ((1 : Nat) : Rat) = 1 from rfl, QReal.one_smul]
        · simp [show ((0 : Nat) : Rat) = 0 from rfl, QReal.zero_smul]
      rw [hfn, sumBoolQ_ofNat_smul, hcount_ext]; rfl
    rw [hext_sum] at hsum_x
    -- Step 4: Lower bound `sumBoolQ n (fun x => G(n - k(x)) + G(k(x))) + (sumBool n (collisions net)) • ln 2 ≥ 2^n • G n`!
    have hstep_G : ((2 ^ n : Nat) : Rat) • G n ≤
        sumBoolQ n (fun x => G (n - countOnes x) + G (countOnes x)) +
        ((sumBool n (fun x => collisions net x) : Nat) : Rat) • ln 2 := by
      -- 4a) Collisions lower bound from `avgCollisions_ge_potential_drop` + `output_potential_le`:
      have hcoll_lb : ((2 ^ n : Nat) : Rat) •
          (((249 / 200 : Rat) * (n : Rat)) • ln 2 - QReal.ofRat (3 * ((r34 n + 1 : Nat) : Rat))) ≤
          ((sumBool n (fun x => collisions net x) : Nat) : Rat) • ln 2 := by
        have h1 := avgCollisions_ge_potential_drop hn1 net
        have h2 := output_potential_le hn1 net hsort
        have h3 : ((249 / 200 : Rat) * (n : Rat)) • ln 2 - QReal.ofRat (3 * ((r34 n + 1 : Nat) : Rat)) ≤
            ((sumBool n (fun x => collisions net x) : Rat) / ((2 ^ n : Nat) : Rat)) • ln 2 :=
          QReal.le_trans (QReal.add_le_add (QReal.le_refl _) (QReal.neg_le_neg h2)) h1
        have h4 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ n)) h3
        rw [QReal.smul_smul] at h4
        have hcan : ((2 ^ n : Nat) : Rat) * ((sumBool n (fun x => collisions net x) : Rat) / ((2 ^ n : Nat) : Rat)) =
            ((sumBool n (fun x => collisions net x) : Nat) : Rat) := by
          have h2p : (0 : Rat) < ((2 ^ n : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
          rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
        rwa [hcan] at h4
      -- 4b) Factorial term: for EVERY `x`, `ln(n!) - n • ln 2 ≤ ln((n-k)!) + ln(k!)`!
      have hfac_x : ∀ x : Fin n → Bool,
          (249 / 200 : Rat) • ln (fact n : Rat) - ((249 / 200 : Rat) * (n : Rat)) • ln 2 ≤
          (249 / 200 : Rat) • ln (fact (n - countOnes x) : Rat) +
          (249 / 200 : Rat) • ln (fact (countOnes x) : Rat) := by
        intro x
        have hle := factorial_le_choose_pow2 n (countOnes x) (countOnes_le x)
        have h1 := ln_mono (rat_natCast_pos (fact_pos n)) (Rat.natCast_le_natCast.mpr hle)
        simp only [Rat.natCast_mul] at h1
        have hpow_c : ∀ m : Nat, ((2 ^ m : Nat) : Rat) = (2 : Rat) ^ m := by
          intro m; induction m with
          | zero => rfl
          | succ t iht => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, iht]; rfl
        rw [hpow_c n, ln_mul (rat_mul_pos (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _)))
              (rat_pow_pos (by grind : (0 : Rat) < 2) n),
            ln_mul (rat_natCast_pos (fact_pos _)) (rat_natCast_pos (fact_pos _)),
            ln_pow (by grind : (0 : Rat) < 2) n] at h1
        have h2 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 249 / 200) h1
        rw [QReal.smul_add, QReal.smul_add, QReal.smul_smul, QReal.add_comm ((249 / 200 : Rat) • ln (fact (countOnes x) : Rat))] at h2
        exact QReal.sub_le_of_le_add h2
      -- 4c) Sum `G(n - k) + G(k)` over `x`:
      have hG_split : sumBoolQ n (fun x => G (n - countOnes x) + G (countOnes x)) =
          sumBoolQ n (fun x => (249 / 200 : Rat) • ln (fact (n - countOnes x) : Rat) +
                               (249 / 200 : Rat) • ln (fact (countOnes x) : Rat)) +
          QReal.ofRat (32 * (sumBool n (fun x => r34 (countOnes x) + r34 (n - countOnes x)) : Rat)) -
          ((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2) := by
        have hfn : ∀ x : Fin n → Bool,
            G (n - countOnes x) + G (countOnes x) =
            ((249 / 200 : Rat) • ln (fact (n - countOnes x) : Rat) +
             (249 / 200 : Rat) • ln (fact (countOnes x) : Rat)) +
            (32 : Rat) • QReal.ofRat ((r34 (countOnes x) + r34 (n - countOnes x) : Nat) : Rat) -
            (57 * (n : Rat)) • ln 2 := by
          intro x; unfold G
          have hk_sub : ((n - countOnes x : Nat) : Rat) + (countOnes x : Rat) = (n : Rat) := by
            rw [← Rat.natCast_add, Nat.sub_add_cancel (countOnes_le x)]
          have h57 : (57 * ((n - countOnes x : Nat) : Rat)) • ln 2 + (57 * (countOnes x : Rat)) • ln 2 =
              (57 * (n : Rat)) • ln 2 := by
            rw [← QReal.add_smul]; congr 1; grind
          have h32 : QReal.ofRat (32 * (r34 (n - countOnes x) : Rat)) + QReal.ofRat (32 * (r34 (countOnes x) : Rat)) =
              (32 : Rat) • QReal.ofRat ((r34 (countOnes x) + r34 (n - countOnes x) : Nat) : Rat) := by
            rw [← QReal.ofRat_add, QReal.ofRat_smul, Rat.natCast_add]; congr 1; grind
          simp only [QReal.sub_eq_add_neg]
          rw [← h57, QReal.neg_add, ← h32]
          ac_rfl
        rw [sumBoolQ_congr n _ _ hfn, sumBoolQ_sub, sumBoolQ_add, sumBoolQ_const]
        have hsmul : ∀ (m : Nat) (c : Rat) (f : (Fin m → Bool) → QReal),
            sumBoolQ m (fun z => c • f z) = c • sumBoolQ m f := by
          intro m c f; induction m with
          | zero => rfl
          | succ k ihk => simp only [sumBoolQ, ihk, QReal.smul_add]
        rw [hsmul, sumBoolQ_ofRat_nat, QReal.ofRat_smul]
      -- 4d) Check the `r34` slack for `n ≥ 81`: `r34 n ≥ 27`, so `32 * ((19/16 - 19/(64n)) * r34 n - 2) ≥ 32 * r34 n + 3 * (r34 n + 1)`!
      have hr27 : 27 ≤ r34 n := by
        have hlt := (r34_bounds n).2
        have h27 : 27 ^ 4 ≤ n ^ 3 := by
          have : 27 ^ 4 = 81 ^ 3 := by decide
          rw [this]; exact Nat.pow_le_pow_left hn81 3
        exact Classical.byContradiction fun h => by
          have hle : r34 n + 1 ≤ 27 := by omega
          have := Nat.pow_le_pow_left hle 4; omega
      have hslack : ((2 ^ n : Nat) : Rat) * (32 * (r34 n : Rat) + 3 * ((r34 n + 1 : Nat) : Rat)) ≤
          32 * (sumBool n (fun x => r34 (countOnes x) + r34 (n - countOnes x)) : Rat) := by
        have hsplit := sumBool_r34_split hn1
        have hmul := Rat.mul_le_mul_of_nonneg_left hsplit (by grind : (0 : Rat) ≤ 32)
        refine Rat.le_trans ?_ hmul
        have h2nn : (0 : Rat) ≤ ((2 ^ n : Nat) : Rat) := rat_natCast_nonneg _
        rw [show (32 : Rat) * (((2 ^ n : Nat) : Rat) * (((19 / 16 : Rat) - (19 / 64 : Rat) / (n : Rat)) * (r34 n : Rat) - 2)) =
            ((2 ^ n : Nat) : Rat) * (32 * (((19 / 16 : Rat) - (19 / 64 : Rat) / (n : Rat)) * (r34 n : Rat) - 2)) by grind]
        refine Rat.mul_le_mul_of_nonneg_left ?_ h2nn
        have hn81r : (81 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn81
        have hr27r : (27 : Rat) ≤ (r34 n : Rat) := Rat.natCast_le_natCast.mpr hr27
        have hdiv_le : (19 / 64 : Rat) / (n : Rat) ≤ 1 / 64 := by
          rw [rat_div_le_iff (rat_natCast_pos (by omega))]; grind
        have hcoeff : (11 / 64 : Rat) ≤ (3 / 16 : Rat) - (19 / 64 : Rat) / (n : Rat) := by grind
        have hmulr := rat_mul_le_mul_of_nonneg_right hcoeff (rat_natCast_nonneg (r34 n))
        simp only [Rat.natCast_add]; grind
      -- Combine 4a + 4b + 4c + 4d!
      have hfac_sum := sumBoolQ_mono n _ _ hfac_x
      rw [sumBoolQ_const] at hfac_sum
      rw [hG_split]
      have hcomb := QReal.add_le_add (QReal.add_le_add hfac_sum (QReal.ofRat_le_ofRat.mpr hslack)) hcoll_lb
      have hsub := QReal.add_le_add hcomb (QReal.le_refl (-(((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2))))
      have hlhs_eq :
          (((2 ^ n : Nat) : Rat) • ((249 / 200 : Rat) • ln (fact n : Rat) - ((249 / 200 : Rat) * (n : Rat)) • ln 2) +
           QReal.ofRat (((2 ^ n : Nat) : Rat) * (32 * (r34 n : Rat) + 3 * ((r34 n + 1 : Nat) : Rat))) +
           ((2 ^ n : Nat) : Rat) • (((249 / 200 : Rat) * (n : Rat)) • ln 2 - QReal.ofRat (3 * ((r34 n + 1 : Nat) : Rat)))) +
          -(((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2)) =
          ((2 ^ n : Nat) : Rat) • G n := by
        unfold G
        rw [← QReal.ofRat_smul, QReal.ofRat_add, QReal.smul_add, QReal.smul_sub, QReal.smul_sub,
            QReal.smul_sub, QReal.smul_add]
        simp only [QReal.sub_eq_add_neg]
        let A := ((2 ^ n : Nat) : Rat) • ((249 / 200 : Rat) • ln (fact n : Rat))
        let B := ((2 ^ n : Nat) : Rat) • (((249 / 200 : Rat) * (n : Rat)) • ln 2)
        let C := ((2 ^ n : Nat) : Rat) • QReal.ofRat (32 * (r34 n : Rat))
        let D := ((2 ^ n : Nat) : Rat) • QReal.ofRat (3 * ((r34 n + 1 : Nat) : Rat))
        let E := ((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2)
        change ((A + -B) + (C + D) + (B + -D)) + -E = (A + C) + -E
        calc ((A + -B) + (C + D) + (B + -D)) + -E
            = ((A + C) + -E) + (-B + B) + (D + -D) := by ac_rfl
          _ = (A + C) + -E := by rw [QReal.neg_add_cancel, QReal.add_neg_cancel, QReal.add_zero, QReal.add_zero]
      have hrhs_eq :
          (sumBoolQ n (fun x => (249 / 200 : Rat) • ln (fact (n - countOnes x) : Rat) +
                                (249 / 200 : Rat) • ln (fact (countOnes x) : Rat)) +
           QReal.ofRat (32 * (sumBool n (fun x => r34 (countOnes x) + r34 (n - countOnes x)) : Rat)) +
           ((sumBool n (fun x => collisions net x) : Nat) : Rat) • ln 2) +
          -(((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2)) =
          (sumBoolQ n (fun x => (249 / 200 : Rat) • ln (fact (n - countOnes x) : Rat) +
                                (249 / 200 : Rat) • ln (fact (countOnes x) : Rat)) +
           QReal.ofRat (32 * (sumBool n (fun x => r34 (countOnes x) + r34 (n - countOnes x)) : Rat)) -
           ((2 ^ n : Nat) : Rat) • ((57 * (n : Rat)) • ln 2)) +
          ((sumBool n (fun x => collisions net x) : Nat) : Rat) • ln 2 := by
        simp only [QReal.sub_eq_add_neg]; ac_rfl
      rwa [hlhs_eq, hrhs_eq] at hsub
    -- Step 5: Combine `hstep_G` with `hsum_x`, cancel `(2^n - 2) > 0`!
    have hcomb := QReal.le_trans (QReal.add_le_add hstep_G (QReal.le_refl ((2 : Rat) • ((net.length : Rat) • ln 2 - G n)))) hsum_x
    have hcancel : (((2 ^ n : Nat) : Rat) - 2) • G n ≤ (((2 ^ n : Nat) : Rat) - 2) • ((net.length : Rat) • ln 2) := by
      have hdiff := QReal.sub_nonneg_iff.mpr hcomb
      have hrew : ((2 ^ n : Nat) : Rat) • ((net.length : Rat) • ln 2) -
          (((2 ^ n : Nat) : Rat) • G n + (2 : Rat) • ((net.length : Rat) • ln 2 - G n)) =
          (((2 ^ n : Nat) : Rat) - 2) • ((net.length : Rat) • ln 2) - (((2 ^ n : Nat) : Rat) - 2) • G n := by
        rw [QReal.smul_sub, QReal.sub_smul, QReal.sub_smul]
        simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
        ac_rfl
      rw [hrew] at hdiff
      exact QReal.sub_nonneg_iff.mp hdiff
    have h2n_gt2 : (0 : Rat) < ((2 ^ n : Nat) : Rat) - 2 := by
      have : 4 ≤ 2 ^ n := by
        have h2 : 2 ≤ n := by omega
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h2
      have := Rat.natCast_le_natCast.mpr this; grind
    exact QReal.le_of_smul_le_smul_of_pos h2n_gt2 hcancel

/-! ### Part 7: Pure-`Nat` Headline Theorems (Zero `QReal`, Zero `ln` in Statements!) -/

/-- **Headline Theorem 1 (All `n ≥ 1`, Exact Factorial Form):**
    For EVERY `n ≥ 1` and EVERY sorting network `net : Net n`,
    `(n!)^249 ≤ 2^(200 * net.length + 11400 * n)`
    (equivalently `S(n) ≥ 1.2450 log₂(n!) - 57 n`). -/
theorem sort_lower_bound_factorial (n : Nat) (net : Net n) (hsort : Sorts n net) :
    (fact n) ^ 249 ≤ 2 ^ (200 * net.length + 11400 * n) := by
  have hG := sort_lower_bound_G n net hsort
  unfold G at hG
  have hr_nn : (0 : QReal) ≤ QReal.ofRat (32 * (r34 n : Rat)) :=
    QReal.ofRat_le_ofRat.mpr (rat_mul_nonneg (by grind) (rat_natCast_nonneg _))
  have hdrop : (249 / 200 : Rat) • ln (fact n : Rat) - (57 * (n : Rat)) • ln 2 ≤
      (net.length : Rat) • ln 2 := by
    refine QReal.le_trans ?_ hG
    simp only [QReal.sub_eq_add_neg]
    have h1 := QReal.add_le_add (QReal.le_refl ((249 / 200 : Rat) • ln (fact n : Rat))) hr_nn
    rw [QReal.add_zero] at h1
    exact QReal.add_le_add h1 (QReal.le_refl _)
  have hmove := QReal.le_add_of_sub_le hdrop
  rw [← QReal.add_smul] at hmove
  have h200 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 200) hmove
  rw [QReal.smul_smul, QReal.smul_smul] at h200
  have hlhs : ((200 : Rat) * (249 / 200)) • ln (fact n : Rat) =
      ln (((fact n ^ 249 : Nat) : Rat)) := by
    have hpow_c : ((fact n ^ 249 : Nat) : Rat) = (fact n : Rat) ^ 249 := by
      induction 249 with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ih]
    rw [hpow_c, ln_pow (rat_natCast_pos (fact_pos n)) 249]
    congr 1; grind
  have hrhs : (200 * ((net.length : Rat) + 57 * (n : Rat))) • ln 2 =
      ln (((2 ^ (200 * net.length + 11400 * n) : Nat) : Rat)) := by
    have hpow_c : ((2 ^ (200 * net.length + 11400 * n) : Nat) : Rat) =
        (2 : Rat) ^ (200 * net.length + 11400 * n) := by
      induction (200 * net.length + 11400 * n) with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ih]; rfl
    rw [hpow_c, ln_pow (by grind : (0 : Rat) < 2)]
    congr 1; simp only [Rat.natCast_add, Rat.natCast_mul]; grind
  rw [hlhs, hrhs] at h200
  have hrat := le_of_ln_le
    (rat_natCast_pos (Nat.pow_pos (fact_pos n)))
    (rat_natCast_pos (Nat.pow_pos (by decide))) h200
  exact Rat.natCast_le_natCast.mp hrat

/-- Pure-`Nat` Stirling-free lower bound on `n!`: `n^n ≤ 4^n * n!` for all `n : Nat`. -/
theorem pow_le_four_pow_mul_factorial (n : Nat) : n ^ n ≤ 4 ^ n * fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    have hk_pos : 0 < k := by omega
    -- Show `(k + 1) ^ k ≤ 4 * k ^ k` in 2 lines from `ln (1 + 1/k) ≤ 1/k` and `2/3 ≤ ln 2`!
    have hstep : (k + 1) ^ k ≤ 4 * k ^ k := by
      have hk_r : (0 : Rat) < (k : Rat) := rat_natCast_pos hk_pos
      have h1 : ln ((((k + 1 : Nat) : Rat) / (k : Rat)) ^ k) ≤ ln (4 : Rat) := by
        rw [ln_pow (rat_div_pos (rat_natCast_pos (Nat.succ_pos k)) hk_r) k]
        have hle1 : ln (((k + 1 : Nat) : Rat) / (k : Rat)) ≤ QReal.ofRat (1 / (k : Rat)) := by
          have h := ln_le_sub_one (rat_div_pos (rat_natCast_pos (Nat.succ_pos k)) hk_r)
          have heq : ((k + 1 : Nat) : Rat) / (k : Rat) - 1 = 1 / (k : Rat) := by
            rw [Rat.natCast_add, ← rat_div_add_div,
                show (k : Rat) / (k : Rat) = 1 from by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]]
            rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
          rwa [heq] at h
        have h2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg k) hle1
        rw [QReal.ofRat_smul, show (k : Rat) * (1 / (k : Rat)) = 1 from by
          rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]] at h2
        have hln4 : QReal.ofRat 1 ≤ ln (4 : Rat) := by
          rw [show (4 : Rat) = 2 * 2 by grind, ln_mul (by grind) (by grind)]
          have h3 := QReal.add_le_add ln_two_ge_two_thirds ln_two_ge_two_thirds
          rw [← QReal.ofRat_add] at h3
          exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind)) h3
        exact QReal.le_trans h2 hln4
      have hrat := le_of_ln_le
        (rat_pow_pos (rat_div_pos (rat_natCast_pos (Nat.succ_pos k)) hk_r) k) (by grind) h1
      have hpow_div : ((((k + 1 : Nat) : Rat) / (k : Rat)) ^ k) =
          (((k + 1) ^ k : Nat) : Rat) / ((k ^ k : Nat) : Rat) := by
        have hgen : ∀ m : Nat, (((k + 1 : Nat) : Rat) / (k : Rat)) ^ m =
            (((k + 1) ^ m : Nat) : Rat) / ((k ^ m : Nat) : Rat) := by
          intro m; induction m with
          | zero => simp [Rat.div_def]; grind
          | succ r ihr =>
            rw [Rat.pow_succ, ihr, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul]
            rw [Rat.div_def, Rat.div_def, Rat.div_def]
            have hinv : (((k ^ r : Nat) : Rat) * (k : Rat))⁻¹ = ((k ^ r : Nat) : Rat)⁻¹ * (k : Rat)⁻¹ := by
              have hne1 : ((k ^ r : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos (Nat.pow_pos hk_pos (n := r)); grind
              have hne2 : (k : Rat) ≠ 0 := by grind
              have hm : (((k ^ r : Nat) : Rat) * (k : Rat)) * (((k ^ r : Nat) : Rat)⁻¹ * (k : Rat)⁻¹) = 1 := by
                calc (((k ^ r : Nat) : Rat) * (k : Rat)) * (((k ^ r : Nat) : Rat)⁻¹ * (k : Rat)⁻¹)
                    = (((k ^ r : Nat) : Rat) * ((k ^ r : Nat) : Rat)⁻¹) * ((k : Rat) * (k : Rat)⁻¹) := by grind
                  _ = 1 := by rw [Rat.mul_inv_cancel _ hne1, Rat.mul_inv_cancel _ hne2, Rat.mul_one]
              have h2 := congrArg ((((k ^ r : Nat) : Rat) * (k : Rat))⁻¹ * ·) hm
              have hne12 : ((k ^ r : Nat) : Rat) * (k : Rat) ≠ 0 := by
                have := rat_mul_pos (rat_natCast_pos (Nat.pow_pos hk_pos (n := r))) hk_r; grind
              rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne12, Rat.one_mul, Rat.mul_one] at h2
              exact h2.symm
            rw [hinv]; grind
        exact hgen k
      rw [hpow_div, rat_div_le_iff (rat_natCast_pos (Nat.pow_pos hk_pos))] at hrat
      exact Rat.natCast_le_natCast.mp (by simpa [Rat.natCast_mul] using hrat)
    calc (k + 1) ^ (k + 1)
        = (k + 1) ^ k * (k + 1) := Nat.pow_succ (k + 1) k
      _ ≤ (4 * k ^ k) * (k + 1) := Nat.mul_le_mul_right (k + 1) hstep
      _ ≤ (4 * (4 ^ k * fact k)) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) (Nat.mul_le_mul_left 4 ih)
      _ = 4 ^ (k + 1) * fact (k + 1) := by
          rw [Nat.pow_succ, fact_succ]; ac_rfl

/-- **Headline Theorem 2 (All Powers of Two `N = 2^m`, Explicit All-`m` Constant):**
    For EVERY `m : Nat` and EVERY sorting network `net : Net (2 ^ m)`,
    `249 * m * 2 ^ m ≤ 200 * net.length + 12000 * 2 ^ m`
    (equivalently `S(2^m) ≥ 1.2450 N log₂ N - 60 N`). -/
theorem sort_lower_bound_pow2 (m : Nat) (net : Net (2 ^ m)) (hsort : Sorts (2 ^ m) net) :
    249 * m * 2 ^ m ≤ 200 * net.length + 12000 * 2 ^ m := by
  let N := 2 ^ m
  change 249 * m * N ≤ 200 * net.length + 12000 * N
  have hfac := sort_lower_bound_factorial N net hsort
  have hstirl := pow_le_four_pow_mul_factorial N
  have hpowN : 2 ^ (m * N) = N ^ N := by
    simp only [N, ← Nat.pow_mul]
  have h4N : 4 ^ N = 2 ^ (2 * N) := by
    calc 4 ^ N = (2 ^ 2) ^ N := rfl
      _ = 2 ^ (2 * N) := (Nat.pow_mul 2 2 N).symm
  have hchain : 2 ^ (249 * m * N) ≤ 2 ^ (200 * net.length + 12000 * N) := by
    calc 2 ^ (249 * m * N)
        = (2 ^ (m * N)) ^ 249 := by rw [← Nat.pow_mul]; congr 1; ac_rfl
      _ = (N ^ N) ^ 249 := by rw [hpowN]
      _ ≤ (4 ^ N * fact N) ^ 249 := Nat.pow_le_pow_left hstirl 249
      _ = (2 ^ (2 * N)) ^ 249 * (fact N) ^ 249 := by rw [Nat.mul_pow, h4N]
      _ ≤ 2 ^ (498 * N) * 2 ^ (200 * net.length + 11400 * N) := by
          rw [← Nat.pow_mul, show 2 * N * 249 = 498 * N by omega]
          exact Nat.mul_le_mul_left _ hfac
      _ = 2 ^ (498 * N + (200 * net.length + 11400 * N)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (200 * net.length + 12000 * N) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Classical.byContradiction fun hlt => by
    have hgt : 200 * net.length + 12000 * N < 249 * m * N := by omega
    have hpow_lt : 2 ^ (200 * net.length + 12000 * N) < 2 ^ (249 * m * N) :=
      Nat.pow_lt_pow_right (by decide) hgt
    omega

end SortingLowerBound
