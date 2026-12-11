module

public import SplinePotential

/-!
# `ButterflyBarrierLB`: Machine-Checked `1.270894 n log₂ n` Sorting-Network Size Lower Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero logarithms).

Proves the sorting-network size lower bound breaking the 1995 KLMPSS butterfly barrier
(`1.266435 n log₂ n`) via chronological first-move pairing, block-product FKG positive
correlation, the 68-piece concave rational cubic spline `SplinePotential.h` with
`V_fresh = 635447 / 500000 = 1.270894`, two-copy coupling + AM-GM output bound, and
red–blue splitting induction on bit-count `m`:
- `sort_lower_bound_all_n`:
    `∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net → 635447 * m * n ≤ 500000 * net.length + 8364500 * n`
- `sort_lower_bound_pow2`:
    `∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net → 635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m`
(Since `1.270894 + 8364500 / 500000 = 17.999894 < 18`, this certifies `S(n) ≥ 1.270894 n log₂ n - 18 n`
for all `n ≥ 1`.)
-/

@[expose] public section

namespace ButterflyBarrierLB

open SplinePotential

/-! ### Part 1: Comparator Networks, Sorting, Collisions, and Finite Rational Sums -/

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

def collisions {n : Nat} : Net n → (Fin n → Bool) → Nat
  | [], _ => 0
  | c :: cs, v => (if v c.lo ≠ v c.hi then 1 else 0) + collisions cs (c.applyBool v)

def countOnes {n : Nat} (v : Fin n → Bool) : Nat :=
  (List.finRange n).foldr (fun i acc => (if v i then 1 else 0) + acc) 0

def sumListRat {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | a :: as => f a + sumListRat f as

def sumFinRat {n : Nat} (f : Fin n → Rat) : Rat :=
  sumListRat f (List.finRange n)

def indBool (b : Bool) : Rat := if b then 1 else 0

theorem sumListRat_const {α : Type} (c : Rat) (l : List α) :
    sumListRat (fun _ => c) l = (l.length : Rat) * c := by
  induction l with
  | nil => simp [sumListRat]
  | cons _ xs ih =>
    simp only [sumListRat, List.length_cons, Rat.natCast_add, ih]
    grind

theorem sumFinRat_const {n : Nat} (c : Rat) :
    sumFinRat (n := n) (fun _ => c) = (n : Rat) * c := by
  unfold sumFinRat
  rw [sumListRat_const, List.length_finRange]

theorem sumListRat_add {α : Type} (f g : α → Rat) (l : List α) :
    sumListRat (fun a => f a + g a) l = sumListRat f l + sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]; grind
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_add {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i + g i) = sumFinRat f + sumFinRat g :=
  sumListRat_add f g (List.finRange n)

theorem sumListRat_sub {α : Type} (f g : α → Rat) (l : List α) :
    sumListRat (fun a => f a - g a) l = sumListRat f l - sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]; grind
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_sub {n : Nat} (f g : Fin n → Rat) :
    sumFinRat (fun i => f i - g i) = sumFinRat f - sumFinRat g :=
  sumListRat_sub f g (List.finRange n)

theorem sumListRat_mul_left {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    sumListRat (fun a => c * f a) l = c * sumListRat f l := by
  induction l with
  | nil => simp [sumListRat]
  | cons _ xs ih => simp only [sumListRat, ih]; grind

theorem sumFinRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFinRat (fun i => c * f i) = c * sumFinRat f :=
  sumListRat_mul_left c f (List.finRange n)

theorem sumListRat_mono {α : Type} (f g : α → Rat) (l : List α) (h : ∀ a ∈ l, f a ≤ g a) :
    sumListRat f l ≤ sumListRat g l := by
  induction l with
  | nil => simp [sumListRat]
  | cons x xs ih =>
    simp only [sumListRat]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun a ha => h a (List.mem_cons_of_mem x ha)
    grind

theorem sumFinRat_mono {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    sumFinRat f ≤ sumFinRat g :=
  sumListRat_mono f g (List.finRange n) fun i _ => h i

theorem sumListRat_congr {α : Type} (f g : α → Rat) (l : List α) (h : ∀ a ∈ l, f a = g a) :
    sumListRat f l = sumListRat g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListRat, h x (List.mem_cons_self ..), ih fun a ha => h a (List.mem_cons_of_mem x ha)]

theorem sumFinRat_congr {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    sumFinRat f = sumFinRat g :=
  sumListRat_congr f g (List.finRange n) fun i _ => h i

theorem sumFinRat_split_one {n : Nat} (o : Fin n) (f : Fin n → Rat) :
    sumFinRat f = f o + sumFinRat (fun i => if i = o then 0 else f i) := by
  suffices ∀ l : List (Fin n), l.Nodup → o ∈ l →
      sumListRat f l = f o + sumListRat (fun i => if i = o then 0 else f i) l from
    this _ (List.nodup_finRange n) (List.mem_finRange o)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [sumListRat]
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte]
      have hrest : sumListRat f xs = sumListRat (fun i => if i = x then 0 else f i) xs :=
        sumListRat_congr _ _ xs fun y hy => by
          have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
          simp [hne]
      rw [hrest]; grind
    · simp only [hxo, ↓reduceIte]
      have hmem' : o ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxo)
      rw [ih hxs hmem']; grind

theorem sumFinRat_split_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → Rat) :
    sumFinRat f = f a + f b + sumFinRat (fun i => if i = a ∨ i = b then 0 else f i) := by
  rw [sumFinRat_split_one a f, sumFinRat_split_one b (fun i => if i = a then 0 else f i)]
  simp only [Ne.symm hab, ↓reduceIte]
  have hfn : (fun i => if i = b then (0 : Rat) else if i = a then 0 else f i) =
      (fun i => if i = a ∨ i = b then 0 else f i) := by
    funext i; by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  rw [hfn]; grind

theorem countOnes_eq_sumFinRat {n : Nat} (v : Fin n → Bool) :
    (countOnes v : Rat) = sumFinRat (fun i => indBool (v i)) := by
  suffices ∀ l : List (Fin n),
      ((l.foldr (fun i acc => (if v i then 1 else 0) + acc) 0 : Nat) : Rat) =
      sumListRat (fun i => indBool (v i)) l from this (List.finRange n)
  intro l; induction l with
  | nil => simp [sumListRat]
  | cons x xs ih =>
    simp only [List.foldr_cons, Rat.natCast_add, ih, sumListRat, indBool]
    cases v x <;> simp

theorem countOnes_le {n : Nat} (v : Fin n → Bool) : countOnes v ≤ n := by
  suffices ∀ l : List (Fin n),
      l.foldr (fun i acc => (if v i then 1 else 0) + acc) 0 ≤ l.length by
    have := this (List.finRange n); rwa [List.length_finRange] at this
  intro l; induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    cases v x <;> simp <;> omega

theorem countOnes_ce {n : Nat} (c : CE n) (v : Fin n → Bool) :
    countOnes (c.applyBool v) = countOnes v := by
  have hrat : (countOnes (c.applyBool v) : Rat) = (countOnes v : Rat) := by
    rw [countOnes_eq_sumFinRat, countOnes_eq_sumFinRat]
    by_cases hdeg : c.lo = c.hi
    · apply sumFinRat_congr; intro i
      simp only [CE.applyBool, hdeg]
      by_cases hi : i = c.hi <;> simp [hi]
    · rw [sumFinRat_split_two c.lo c.hi hdeg (fun i => indBool (c.applyBool v i)),
          sumFinRat_split_two c.lo c.hi hdeg (fun i => indBool (v i))]
      have hrest : sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else indBool (c.applyBool v i)) =
          sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else indBool (v i)) := by
        apply sumFinRat_congr; intro i
        by_cases h : i = c.lo ∨ i = c.hi
        · simp [h]
        · have h1 : i ≠ c.lo := fun e => h (Or.inl e)
          have h2 : i ≠ c.hi := fun e => h (Or.inr e)
          simp [CE.applyBool, h1, h2]
      rw [hrest]
      simp only [CE.applyBool, Ne.symm hdeg, ↓reduceIte, indBool]
      cases v c.lo <;> cases v c.hi <;> simp <;> grind
  exact Rat.natCast_inj.mp hrat

theorem countOnes_applyNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    countOnes (applyNet net v) = countOnes v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact (ih (c.applyBool v)).trans (countOnes_ce c v)

theorem sorted_iff_countOnes {n : Nat} {v : Fin n → Bool} (hs : IsSorted v) (i : Fin n) :
    v i = true ↔ n ≤ i.val + countOnes v := by
  -- Count ones in `l` with `j.val < k` vs `j.val ≥ k`
  have hsplit : ∀ (k : Nat) (hk : k ≤ n),
      (∀ j : Fin n, j.val < k → v j = false) → (∀ j : Fin n, k ≤ j.val → v j = true) →
      countOnes v = n - k := by
    intro k hk hlo hhi
    have hcount : ∀ m : Nat, m ≤ n →
        ((List.finRange n).take m).foldr (fun j acc => (if v j then 1 else 0) + acc) 0 =
          if m ≤ k then 0 else m - k := by
      intro m hm; induction m with
      | zero => simp
      | succ r ihr =>
        have htake : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (show r < n by omega))]
          simp [List.getElem_finRange]
        have hfold_app : ∀ (l : List (Fin n)) (a : Fin n),
            (l ++ [a]).foldr (fun j acc => (if v j then 1 else 0) + acc) 0 =
            l.foldr (fun j acc => (if v j then 1 else 0) + acc) 0 + (if v a then 1 else 0) := by
          intro l a; induction l with
          | nil => simp
          | cons z zs ihz => simp only [List.cons_append, List.foldr_cons, ihz]; omega
        rw [htake, hfold_app, ihr (by omega)]
        by_cases hrk : r < k
        · have hf := hlo ⟨r, by omega⟩ (by show r < k; exact hrk)
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          split <;> split <;> omega
        · have ht := hhi ⟨r, by omega⟩ (by show k ≤ r; omega)
          simp only [ht, ↓reduceIte]
          split <;> split <;> omega
    have hfull := hcount n (Nat.le_refl n)
    rw [List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))] at hfull
    unfold countOnes; rw [hfull]
    by_cases hnk : n ≤ k <;> simp [hnk] <;> omega
  -- Find first `true` index (or `n` if none)
  let firstTrue : Nat → Nat := fun m =>
    ((List.finRange n).take m).foldr (fun j acc => if v j then j.val else acc) n
  have hft : ∃ k : Nat, k ≤ n ∧ (∀ j : Fin n, j.val < k → v j = false) ∧ (∀ j : Fin n, k ≤ j.val → v j = true) := by
    suffices ∀ m : Nat, m ≤ n →
        (∃ k : Nat, k ≤ m ∧ (∀ j : Fin n, j.val < k → v j = false) ∧
          (∀ j : Fin n, k ≤ j.val → j.val < m → v j = true)) by
      rcases this n (Nat.le_refl n) with ⟨k, hkn, hlo, hhi⟩
      exact ⟨k, hkn, hlo, fun j hj => hhi j hj j.isLt⟩
    intro m hm; induction m with
    | zero => exact ⟨0, Nat.le_refl 0, fun _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨k, hkr, hlo, hhi⟩
      by_cases hvr : v ⟨r, by omega⟩ = true
      · by_cases hk_eq : k = r
        · exact ⟨r, by omega, fun j hj => hlo j (by omega), fun j hj1 hj2 => by
            by_cases hjr : j.val = r
            · have : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [this]; exact hvr
            · exact hhi j (by omega) (by omega)⟩
        · exact ⟨k, by omega, hlo, fun j hj1 hj2 => by
            by_cases hjr : j.val = r
            · have : j = ⟨r, by omega⟩ := Fin.ext hjr; rw [this]; exact hvr
            · exact hhi j hj1 (by omega)⟩
      · have hvf : v ⟨r, by omega⟩ = false := by cases h : v ⟨r, by omega⟩ <;> simp_all
        have hlo' : ∀ j : Fin n, j.val < r + 1 → v j = false := by
          intro j hj
          cases hvj : v j
          · rfl
          · exfalso
            have ht := hs j ⟨r, by omega⟩ (by show j.val ≤ r; omega) hvj
            rw [hvf] at ht; cases ht
        exact ⟨r + 1, Nat.le_refl _, hlo', fun _ hj1 hj2 => absurd hj2 (by omega)⟩
  rcases hft with ⟨k, hkn, hlo, hhi⟩
  have hc := hsplit k hkn hlo hhi
  rw [hc]
  constructor
  · intro hvi
    by_cases hlt : i.val < k
    · have hf := hlo i hlt; rw [hf] at hvi; cases hvi
    · omega
  · intro hge
    exact hhi i (by omega)

/-- On two sorted binary vectors `u, v`, the Hamming distance equals `|countOnes u - countOnes v|`. -/
theorem sorted_hamming_sq {n : Nat} {u v : Fin n → Bool} (hu : IsSorted u) (hv : IsSorted v) :
    (sumFinRat (fun j => indBool (u j != v j))) * (sumFinRat (fun j => indBool (u j != v j))) =
    ((countOnes u : Rat) - (countOnes v : Rat)) * ((countOnes u : Rat) - (countOnes v : Rat)) := by
  have h1 : ∀ a b : Fin n → Bool, IsSorted a → IsSorted b → countOnes a ≤ countOnes b →
      sumFinRat (fun j => indBool (a j != b j)) = (countOnes b : Rat) - (countOnes a : Rat) := by
    intro a b ha hb hle
    have hdiff : ∀ j : Fin n, indBool (a j != b j) = indBool (b j) - indBool (a j) := by
      intro j
      have hia := sorted_iff_countOnes ha j
      have hib := sorted_iff_countOnes hb j
      cases haj : a j <;> cases hbj : b j
      · simp [indBool]; grind
      · simp [indBool]; grind
      · exfalso
        have h1 := hia.mp haj
        have h2 := hib.mpr (by omega)
        rw [hbj] at h2; cases h2
      · simp [indBool]; grind
    rw [sumFinRat_congr _ _ hdiff, sumFinRat_sub, ← countOnes_eq_sumFinRat, ← countOnes_eq_sumFinRat]
  by_cases hle : countOnes u ≤ countOnes v
  · rw [h1 u v hu hv hle]; grind
  · have hsym : sumFinRat (fun j => indBool (u j != v j)) = sumFinRat (fun j => indBool (v j != u j)) :=
      sumFinRat_congr _ _ fun j => by cases u j <;> cases v j <;> rfl
    rw [hsym, h1 v u hv hu (by omega)]

/-! ### Part 2: Block-Product Measure, FKG Positive Correlation, and Independence -/

inductive Block (n : Nat) where
  | single (u : Fin n) : Block n
  | pair (u v : Fin n) : Block n
  deriving DecidableEq

def Block.wires {n : Nat} : Block n → List (Fin n)
  | .single u => [u]
  | .pair u v => [u, v]

def allWires {n : Nat} : List (Block n) → List (Fin n)
  | [] => []
  | b :: bs => b.wires ++ allWires bs

def ValidBlocks {n : Nat} (bs : List (Block n)) : Prop :=
  (allWires bs).Nodup

def setWire {n : Nat} (x : Fin n → Bool) (u : Fin n) (b : Bool) : Fin n → Bool :=
  fun w => if w = u then b else x w

def expBlockAt {n : Nat} : List (Block n) → (Fin n → Bool) → ((Fin n → Bool) → Rat) → Rat
  | [], x, f => f x
  | .single u :: bs, x, f =>
      (1 / 2 : Rat) * expBlockAt bs (setWire x u false) f +
      (1 / 2 : Rat) * expBlockAt bs (setWire x u true) f
  | .pair u v :: bs, x, f =>
      (3 / 8 : Rat) * expBlockAt bs (setWire (setWire x u false) v false) f +
      (1 / 8 : Rat) * expBlockAt bs (setWire (setWire x u false) v true) f +
      (1 / 8 : Rat) * expBlockAt bs (setWire (setWire x u true) v false) f +
      (3 / 8 : Rat) * expBlockAt bs (setWire (setWire x u true) v true) f

def expBlock {n : Nat} (bs : List (Block n)) (f : (Fin n → Bool) → Rat) : Rat :=
  expBlockAt bs (fun _ => false) f

def margBlock {n : Nat} (bs : List (Block n)) (f : (Fin n → Bool) → Bool) : Rat :=
  expBlock bs (fun x => indBool (f x))

theorem expBlockAt_const {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (c : Rat) :
    expBlockAt bs x (fun _ => c) = c := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | single u => simp only [expBlockAt, ih]; grind
    | pair u v => simp only [expBlockAt, ih]; grind

theorem expBlockAt_add {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f g : (Fin n → Bool) → Rat) :
    expBlockAt bs x (fun z => f z + g z) = expBlockAt bs x f + expBlockAt bs x g := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | single u => simp only [expBlockAt, ih]; grind
    | pair u v => simp only [expBlockAt, ih]; grind

theorem expBlockAt_sub {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f g : (Fin n → Bool) → Rat) :
    expBlockAt bs x (fun z => f z - g z) = expBlockAt bs x f - expBlockAt bs x g := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | single u => simp only [expBlockAt, ih]; grind
    | pair u v => simp only [expBlockAt, ih]; grind

theorem expBlockAt_mul_left {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (c : Rat) (f : (Fin n → Bool) → Rat) :
    expBlockAt bs x (fun z => c * f z) = c * expBlockAt bs x f := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | single u => simp only [expBlockAt, ih]; grind
    | pair u v => simp only [expBlockAt, ih]; grind

theorem expBlockAt_mono {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f g : (Fin n → Bool) → Rat)
    (h : ∀ z, f z ≤ g z) :
    expBlockAt bs x f ≤ expBlockAt bs x g := by
  induction bs generalizing x with
  | nil => exact h x
  | cons b bs ih =>
    cases b with
    | single u =>
      simp only [expBlockAt]
      have h0 := ih (setWire x u false)
      have h1 := ih (setWire x u true)
      grind
    | pair u v =>
      simp only [expBlockAt]
      have h00 := ih (setWire (setWire x u false) v false)
      have h01 := ih (setWire (setWire x u false) v true)
      have h10 := ih (setWire (setWire x u true) v false)
      have h11 := ih (setWire (setWire x u true) v true)
      grind

theorem expBlockAt_congr {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f g : (Fin n → Bool) → Rat)
    (h : ∀ z, f z = g z) :
    expBlockAt bs x f = expBlockAt bs x g := by
  induction bs generalizing x with
  | nil => exact h x
  | cons b bs ih =>
    cases b with
    | single u => simp only [expBlockAt, ih]
    | pair u v => simp only [expBlockAt, ih]

theorem expBlockAt_nonneg {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f : (Fin n → Bool) → Rat)
    (h : ∀ z, 0 ≤ f z) :
    0 ≤ expBlockAt bs x f := by
  have := expBlockAt_mono bs x (fun _ => 0) f h
  rwa [expBlockAt_const] at this

theorem expBlockAt_sumList {n : Nat} {α : Type} (bs : List (Block n)) (x : Fin n → Bool)
    (l : List α) (f : α → (Fin n → Bool) → Rat) :
    expBlockAt bs x (fun z => sumListRat (fun a => f a z) l) =
    sumListRat (fun a => expBlockAt bs x (f a)) l := by
  induction l with
  | nil => simp [sumListRat, expBlockAt_const]
  | cons a as ih => simp only [sumListRat, expBlockAt_add, ih]

theorem expBlock_sumFin {n : Nat} (bs : List (Block n)) (f : Fin n → (Fin n → Bool) → Rat) :
    expBlock bs (fun z => sumFinRat (fun i => f i z)) =
    sumFinRat (fun i => expBlock bs (f i)) :=
  expBlockAt_sumList bs _ (List.finRange n) f

/-- Jensen / Cauchy–Schwarz for `expBlockAt`: `(E[f])^2 ≤ E[f^2]`. -/
theorem expBlockAt_sq_le {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (f : (Fin n → Bool) → Rat) :
    expBlockAt bs x f * expBlockAt bs x f ≤ expBlockAt bs x (fun z => f z * f z) := by
  let μ := expBlockAt bs x f
  have hnn : 0 ≤ expBlockAt bs x (fun z => (f z - μ) * (f z - μ)) :=
    expBlockAt_nonneg bs x _ fun z => rat_sq_nonneg (f z - μ)
  have hexp : expBlockAt bs x (fun z => (f z - μ) * (f z - μ)) =
      expBlockAt bs x (fun z => f z * f z) - 2 * μ * expBlockAt bs x f + μ * μ := by
    have hfun : (fun z => (f z - μ) * (f z - μ)) = (fun z => f z * f z - (2 * μ) * f z + μ * μ) := by
      funext z; grind
    rw [hfun, expBlockAt_add, expBlockAt_sub, expBlockAt_mul_left, expBlockAt_const]
  rw [hexp] at hnn
  grind

theorem margBlock_bounds {n : Nat} (bs : List (Block n)) (f : (Fin n → Bool) → Bool) :
    0 ≤ margBlock bs f ∧ margBlock bs f ≤ 1 := by
  constructor
  · exact expBlockAt_nonneg bs _ _ fun z => by cases f z <;> simp [indBool] <;> grind
  · have := expBlockAt_mono bs (fun _ => false) (fun z => indBool (f z)) (fun _ => 1)
      fun z => by cases f z <;> simp [indBool] <;> grind
    rwa [expBlockAt_const] at this

def MonotoneBool {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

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

private theorem expBlockAt_monotone_wire {n : Nat} (bs : List (Block n))
    (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true)
    (f : (Fin n → Bool) → Bool) (hf : MonotoneBool f) :
    expBlockAt bs x (fun z => indBool (f z)) ≤ expBlockAt bs y (fun z => indBool (f z)) := by
  induction bs generalizing x y with
  | nil =>
    simp only [expBlockAt, indBool]
    cases hx : f x
    · cases f y <;> decide
    · have hy := hf x y hxy hx; simp [hy]
  | cons b bs ih =>
    have hset : ∀ (u : Fin n) (c : Bool) (a b' : Fin n → Bool),
        (∀ i, a i = true → b' i = true) →
        ∀ i, setWire a u c i = true → setWire b' u c i = true := by
      intro u c a b' hab i hi
      simp only [setWire] at hi ⊢
      split at hi
      · next h => simp [h, hi]
      · next h => simp [h]; exact hab i hi
    cases b with
    | single u =>
      simp only [expBlockAt]
      have h0 := ih _ _ (hset u false x y hxy)
      have h1 := ih _ _ (hset u true x y hxy)
      grind
    | pair u v =>
      simp only [expBlockAt]
      have h00 := ih _ _ (hset v false _ _ (hset u false x y hxy))
      have h01 := ih _ _ (hset v true _ _ (hset u false x y hxy))
      have h10 := ih _ _ (hset v false _ _ (hset u true x y hxy))
      have h11 := ih _ _ (hset v true _ _ (hset u true x y hxy))
      grind

private theorem fkg_pair_step {F00 F01 F10 F11 G00 G01 G10 G11 : Rat}
    (hF01 : F00 ≤ F01) (hF02 : F00 ≤ F10) (hF13 : F01 ≤ F11) (hF23 : F10 ≤ F11)
    (hG01 : G00 ≤ G01) (hG02 : G00 ≤ G10) (hG13 : G01 ≤ G11) (hG23 : G10 ≤ G11) :
    ((3 / 8 : Rat) * F00 + (1 / 8) * F01 + (1 / 8) * F10 + (3 / 8) * F11) *
    ((3 / 8 : Rat) * G00 + (1 / 8) * G01 + (1 / 8) * G10 + (3 / 8) * G11) ≤
    (3 / 8 : Rat) * (F00 * G00) + (1 / 8) * (F01 * G01) + (1 / 8) * (F10 * G10) + (3 / 8) * (F11 * G11) := by
  have t1 := rat_mul_nonneg (show 0 ≤ F01 - F00 by grind) (show 0 ≤ G01 - G00 by grind)
  have t2 := rat_mul_nonneg (show 0 ≤ F10 - F00 by grind) (show 0 ≤ G10 - G00 by grind)
  have t3 := rat_mul_nonneg (show 0 ≤ F11 - F01 by grind) (show 0 ≤ G11 - G01 by grind)
  have t4 := rat_mul_nonneg (show 0 ≤ F11 - F10 by grind) (show 0 ≤ G11 - G10 by grind)
  have t5 := rat_mul_nonneg (show 0 ≤ F11 - F00 by grind) (show 0 ≤ G11 - G00 by grind)
  have t6 := rat_mul_nonneg (show 0 ≤ (F11 - F01) + (F10 - F00) by grind) (show 0 ≤ (G11 - G01) + (G10 - G00) by grind)
  have t7 := rat_mul_nonneg (show 0 ≤ (F11 - F10) + (F01 - F00) by grind) (show 0 ≤ (G11 - G10) + (G01 - G00) by grind)
  have hid : 128 * (((3 / 8 : Rat) * (F00 * G00) + (1 / 8) * (F01 * G01) + (1 / 8) * (F10 * G10) + (3 / 8) * (F11 * G11)) -
      ((3 / 8 : Rat) * F00 + (1 / 8) * F01 + (1 / 8) * F10 + (3 / 8) * F11) *
      ((3 / 8 : Rat) * G00 + (1 / 8) * G01 + (1 / 8) * G10 + (3 / 8) * G11)) =
      6 * ((F01 - F00) * (G01 - G00)) + 6 * ((F10 - F00) * (G10 - G00)) +
      6 * ((F11 - F01) * (G11 - G01)) + 6 * ((F11 - F10) * (G11 - G10)) +
      16 * ((F11 - F00) * (G11 - G00)) +
      ((F11 - F01) + (F10 - F00)) * ((G11 - G01) + (G10 - G00)) +
      ((F11 - F10) + (F01 - F00)) * ((G11 - G10) + (G01 - G00)) := by grind
  grind

/-- **Block-Product FKG Inequality**: For any valid block-product measure `bs` of independent
    `Bern(1/2)` singletons and `ν_{3/8}` pairs, monotone Boolean functions are positively correlated. -/
theorem expBlockAt_fkg {n : Nat} (bs : List (Block n)) (hval : ValidBlocks bs)
    (x : Fin n → Bool) (f g : (Fin n → Bool) → Bool)
    (hf : MonotoneBool f) (hg : MonotoneBool g) :
    expBlockAt bs x (fun z => indBool (f z)) * expBlockAt bs x (fun z => indBool (g z)) ≤
    expBlockAt bs x (fun z => indBool (f z && g z)) := by
  induction bs generalizing x with
  | nil =>
    simp only [expBlockAt, indBool]
    cases f x <;> cases g x <;> simp <;> grind
  | cons b bs ih =>
    cases b with
    | single u =>
      have hval' : ValidBlocks bs := (List.nodup_cons.mp hval).2
      have h01 : ∀ i, setWire x u false i = true → setWire x u true i = true := by
        intro i hi; simp only [setWire] at hi ⊢; split at hi
        · next h => simp [h]
        · next h => simp [h, hi]
      let F0 := expBlockAt bs (setWire x u false) (fun z => indBool (f z))
      let F1 := expBlockAt bs (setWire x u true) (fun z => indBool (f z))
      let G0 := expBlockAt bs (setWire x u false) (fun z => indBool (g z))
      let G1 := expBlockAt bs (setWire x u true) (fun z => indBool (g z))
      have hF : F0 ≤ F1 := expBlockAt_monotone_wire bs _ _ h01 f hf
      have hG : G0 ≤ G1 := expBlockAt_monotone_wire bs _ _ h01 g hg
      have ih0 := ih hval' (setWire x u false)
      have ih1 := ih hval' (setWire x u true)
      have hprod := rat_mul_nonneg (show 0 ≤ F1 - F0 by grind) (show 0 ≤ G1 - G0 by grind)
      simp only [expBlockAt]
      grind
    | pair u v =>
      have hnd := hval
      simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨_, hval'⟩
      have huv : u ≠ v := fun heq => hu_not (heq ▸ List.mem_cons_self ..)
      have hle01 : ∀ i, setWire (setWire x u false) v false i = true → setWire (setWire x u false) v true i = true := by
        intro i hi; simp only [setWire] at hi ⊢; split at hi
        · next h => simp [h]
        · next h => simp [h, hi]
      have hle02 : ∀ i, setWire (setWire x u false) v false i = true → setWire (setWire x u true) v false i = true := by
        intro i hi; simp only [setWire] at hi ⊢
        by_cases hiv : i = v
        · simp [hiv] at hi
        · simp only [hiv, ↓reduceIte] at hi ⊢
          by_cases hiu : i = u
          · simp [hiu] at hi
          · simp [hiu] at hi ⊢; exact hi
      have hle13 : ∀ i, setWire (setWire x u false) v true i = true → setWire (setWire x u true) v true i = true := by
        intro i hi; simp only [setWire] at hi ⊢
        by_cases hiv : i = v
        · simp [hiv]
        · simp only [hiv, ↓reduceIte] at hi ⊢
          by_cases hiu : i = u
          · simp [hiu] at hi
          · simp [hiu] at hi ⊢; exact hi
      have hle23 : ∀ i, setWire (setWire x u true) v false i = true → setWire (setWire x u true) v true i = true := by
        intro i hi; simp only [setWire] at hi ⊢; split at hi
        · next h => simp [h]
        · next h => simp [h, hi]
      have hF01 := expBlockAt_monotone_wire bs _ _ hle01 f hf
      have hF02 := expBlockAt_monotone_wire bs _ _ hle02 f hf
      have hF13 := expBlockAt_monotone_wire bs _ _ hle13 f hf
      have hF23 := expBlockAt_monotone_wire bs _ _ hle23 f hf
      have hG01 := expBlockAt_monotone_wire bs _ _ hle01 g hg
      have hG02 := expBlockAt_monotone_wire bs _ _ hle02 g hg
      have hG13 := expBlockAt_monotone_wire bs _ _ hle13 g hg
      have hG23 := expBlockAt_monotone_wire bs _ _ hle23 g hg
      have ih00 := ih hval' (setWire (setWire x u false) v false)
      have ih01 := ih hval' (setWire (setWire x u false) v true)
      have ih10 := ih hval' (setWire (setWire x u true) v false)
      have ih11 := ih hval' (setWire (setWire x u true) v true)
      have hstep := fkg_pair_step hF01 hF02 hF13 hF23 hG01 hG02 hG13 hG23
      simp only [expBlockAt]
      grind

/-- If `u ∉ allWires bs`, then `expBlockAt bs x` never modifies coordinate `u`. -/
theorem expBlockAt_untouched {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (u : Fin n)
    (hnot : u ∉ allWires bs) (f : (Fin n → Bool) → Rat) :
    expBlockAt bs x f = expBlockAt bs x (fun z => f (setWire z u (x u))) := by
  induction bs generalizing x with
  | nil =>
    have hset : setWire x u (x u) = x := by funext w; simp only [setWire]; split <;> simp_all
    simp only [expBlockAt, hset]
  | cons b bs ih =>
    cases b with
    | single w =>
      simp only [allWires, Block.wires, List.cons_append, List.nil_append, List.mem_cons, not_or] at hnot
      have hne : u ≠ w := hnot.1
      have hnot' : u ∉ allWires bs := hnot.2
      simp only [expBlockAt]
      have h0 : setWire x w false u = x u := by simp [setWire, hne]
      have h1 : setWire x w true u = x u := by simp [setWire, hne]
      rw [ih (setWire x w false) hnot', ih (setWire x w true) hnot', h0, h1]
    | pair w1 w2 =>
      simp only [allWires, Block.wires, List.cons_append, List.nil_append, List.mem_cons, not_or] at hnot
      have hne1 : u ≠ w1 := hnot.1
      have hne2 : u ≠ w2 := hnot.2.1
      have hnot' : u ∉ allWires bs := hnot.2.2
      simp only [expBlockAt]
      have h00 : setWire (setWire x w1 false) w2 false u = x u := by simp [setWire, hne1, hne2]
      have h01 : setWire (setWire x w1 false) w2 true u = x u := by simp [setWire, hne1, hne2]
      have h10 : setWire (setWire x w1 true) w2 false u = x u := by simp [setWire, hne1, hne2]
      have h11 : setWire (setWire x w1 true) w2 true u = x u := by simp [setWire, hne1, hne2]
      rw [ih _ hnot', ih _ hnot', ih _ hnot', ih _ hnot', h00, h01, h10, h11]

/-- If `f` does not depend on `u`, then `expBlockAt bs (setWire x u c) f` does not depend on `c`. -/
theorem expBlockAt_indep_init {n : Nat} (bs : List (Block n)) (x : Fin n → Bool) (u : Fin n) (c : Bool)
    (f : (Fin n → Bool) → Rat) (hindep : ∀ z b, f (setWire z u b) = f z) :
    expBlockAt bs (setWire x u c) f = expBlockAt bs x f := by
  induction bs generalizing x c with
  | nil => exact hindep x c
  | cons b bs ih =>
    have hcomm : ∀ (w : Fin n) (d : Bool) (z : Fin n → Bool), w ≠ u →
        setWire (setWire z u c) w d = setWire (setWire z w d) u c := by
      intro w d z hne; funext i; simp only [setWire]
      by_cases hiw : i = w <;> by_cases hiu : i = u <;> simp_all
    have hsame : ∀ (d : Bool) (z : Fin n → Bool), setWire (setWire z u c) u d = setWire z u d := by
      intro d z; funext i; simp only [setWire]; by_cases h : i = u <;> simp [h]
    cases b with
    | single w =>
      simp only [expBlockAt]
      by_cases hwu : w = u
      · subst hwu; simp only [hsame]
      · rw [hcomm w false x hwu, hcomm w true x hwu, ih _ c, ih _ c]
    | pair w1 w2 =>
      simp only [expBlockAt]
      have h2 : ∀ (d1 d2 : Bool),
          expBlockAt bs (setWire (setWire (setWire x u c) w1 d1) w2 d2) f =
          expBlockAt bs (setWire (setWire x w1 d1) w2 d2) f := by
        intro d1 d2
        by_cases h1 : w1 = u
        · subst h1; simp only [hsame]
        · rw [hcomm w1 d1 x h1]
          by_cases h2 : w2 = u
          · subst h2; simp only [hsame]
          · rw [hcomm w2 d2 _ h2, ih _ c]
      rw [h2 false false, h2 false true, h2 true false, h2 true true]

/-- Independence of a `.single u` block from any function `g` independent of `u`. -/
theorem expBlockAt_single_indep {n : Nat} (bs : List (Block n)) (hval : ValidBlocks bs)
    (x : Fin n → Bool) (u : Fin n) (hmem : Block.single u ∈ bs)
    (g : (Fin n → Bool) → Rat) (hg : ∀ z b, g (setWire z u b) = g z)
    (phi : Bool → Rat) :
    expBlockAt bs x (fun z => phi (z u) * g z) =
    ((1 / 2 : Rat) * phi false + (1 / 2 : Rat) * phi true) * expBlockAt bs x g := by
  induction bs generalizing x with
  | nil => cases hmem
  | cons b bs ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hnot : u ∉ allWires bs := (List.nodup_cons.mp hval).1
      simp only [expBlockAt]
      rw [expBlockAt_untouched bs (setWire x u false) u hnot,
          expBlockAt_untouched bs (setWire x u true) u hnot]
      have hsf : setWire x u false u = false := by simp [setWire]
      have hst : setWire x u true u = true := by simp [setWire]
      rw [hsf, hst]
      have hf0 : (fun z => phi (setWire z u false u) * g (setWire z u false)) = (fun z => phi false * g z) := by
        funext z; simp [setWire, hg]
      have hf1 : (fun z => phi (setWire z u true u) * g (setWire z u true)) = (fun z => phi true * g z) := by
        funext z; simp [setWire, hg]
      rw [hf0, hf1, expBlockAt_mul_left, expBlockAt_mul_left,
          expBlockAt_indep_init bs x u false g hg, expBlockAt_indep_init bs x u true g hg]
      grind
    · cases b with
      | single w =>
        have hval' : ValidBlocks bs := (List.nodup_cons.mp hval).2
        simp only [expBlockAt, ih hval' _ hmem']
        grind
      | pair w1 w2 =>
        have hnd := hval
        simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
        have hval' : ValidBlocks bs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        simp only [expBlockAt, ih hval' _ hmem']
        grind

/-- Marginal of any function of a `.pair u v` block. -/
theorem expBlockAt_pair_eval {n : Nat} (bs : List (Block n)) (hval : ValidBlocks bs)
    (x : Fin n → Bool) (u v : Fin n) (hmem : Block.pair u v ∈ bs)
    (phi : Bool → Bool → Rat) :
    expBlockAt bs x (fun z => phi (z u) (z v)) =
    (3 / 8 : Rat) * phi false false + (1 / 8) * phi false true +
    (1 / 8) * phi true false + (3 / 8) * phi true true := by
  induction bs generalizing x with
  | nil => cases hmem
  | cons b bs ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hnd := hval
      simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨hv_not, _⟩
      have huv : u ≠ v := fun e => hu_not (e ▸ List.mem_cons_self ..)
      have hu_bs : u ∉ allWires bs := fun h => hu_not (List.mem_cons_of_mem v h)
      have hv_bs : v ∉ allWires bs := hv_not
      simp only [expBlockAt]
      have hbranch : ∀ a b : Bool,
          expBlockAt bs (setWire (setWire x u a) v b) (fun z => phi (z u) (z v)) = phi a b := by
        intro a b
        rw [expBlockAt_untouched bs _ u hu_bs, expBlockAt_untouched bs _ v hv_bs]
        have hu' : setWire (setWire x u a) v b u = a := by simp [setWire, huv]
        have hv' : setWire (setWire x u a) v b v = b := by simp [setWire]
        rw [hu', hv']
        have hcon : (fun z : Fin n → Bool => phi (setWire (setWire z v b) u a u) (setWire (setWire z v b) u a v)) =
            (fun _ => phi a b) := by
          funext z; simp [setWire, Ne.symm huv]
        rw [hcon, expBlockAt_const]
      rw [hbranch false false, hbranch false true, hbranch true false, hbranch true true]
    · cases b with
      | single w =>
        have hval' : ValidBlocks bs := (List.nodup_cons.mp hval).2
        simp only [expBlockAt, ih hval' _ hmem']
        grind
      | pair w1 w2 =>
        have hnd := hval
        simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
        have hval' : ValidBlocks bs := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        simp only [expBlockAt, ih hval' _ hmem']
        grind

/-- Centered sum over blocks: `E[∑_{w ∈ bs} (x w - 1/2)] = 0` and `E[(∑_{w ∈ bs} (x w - 1/2))^2] ≤ (3/8) * (allWires bs).length`. -/
theorem expBlockAt_centered_moments {n : Nat} (bs : List (Block n)) (hval : ValidBlocks bs)
    (x : Fin n → Bool) :
    expBlockAt bs x (fun z => sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs)) = 0 ∧
    expBlockAt bs x (fun z =>
      sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs) *
      sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs)) ≤
    (3 / 8 : Rat) * ((allWires bs).length : Rat) := by
  induction bs generalizing x with
  | nil =>
    simp [allWires, sumListRat, expBlockAt]
  | cons b bs ih =>
    cases b with
    | single u =>
      have hnd := hval
      simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hval'⟩
      let S_rest : (Fin n → Bool) → Rat := fun z => sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs)
      have hS_indep : ∀ z c, S_rest (setWire z u c) = S_rest z := by
        intro z c; apply sumListRat_congr; intro w hw
        have hwu : w ≠ u := fun e => hu_not (e ▸ hw)
        simp [setWire, hwu]
      have hsum_eq : ∀ z, sumListRat (fun w => indBool (z w) - 1 / 2) (allWires (.single u :: bs)) =
          (indBool (z u) - 1 / 2) + S_rest z := by
        intro z; simp [allWires, Block.wires, sumListRat, S_rest]
      have hlen : ((allWires (.single u :: bs)).length : Rat) = 1 + ((allWires bs).length : Rat) := by
        simp [allWires, Block.wires, Rat.natCast_add]; grind
      have hmean : expBlockAt (.single u :: bs) x (fun z => (indBool (z u) - 1 / 2) + S_rest z) = 0 := by
        simp only [expBlockAt_add, expBlockAt]
        have h1 : expBlockAt bs (setWire x u false) (fun z => indBool (z u) - 1 / 2) = -1 / 2 := by
          rw [expBlockAt_untouched bs _ u hu_not]
          simp only [setWire, ↓reduceIte, indBool]; rw [expBlockAt_const]; grind
        have h2 : expBlockAt bs (setWire x u true) (fun z => indBool (z u) - 1 / 2) = 1 / 2 := by
          rw [expBlockAt_untouched bs _ u hu_not]
          simp only [setWire, ↓reduceIte, indBool]; rw [expBlockAt_const]; grind
        rw [h1, h2, (ih hval' (setWire x u false)).1, (ih hval' (setWire x u true)).1]; grind
      have hvar : expBlockAt (.single u :: bs) x (fun z => ((indBool (z u) - 1 / 2) + S_rest z) * ((indBool (z u) - 1 / 2) + S_rest z)) ≤
          (3 / 8 : Rat) * (1 + ((allWires bs).length : Rat)) := by
        simp only [expBlockAt]
        have hbr : ∀ c : Bool,
            expBlockAt bs (setWire x u c) (fun z => ((indBool (z u) - 1 / 2) + S_rest z) * ((indBool (z u) - 1 / 2) + S_rest z)) =
            (1 / 4 : Rat) + 2 * (indBool c - 1 / 2) * expBlockAt bs (setWire x u c) S_rest +
            expBlockAt bs (setWire x u c) (fun z => S_rest z * S_rest z) := by
          intro c
          rw [expBlockAt_untouched bs _ u hu_not]
          have hfu : setWire x u c u = c := by simp [setWire]
          rw [hfu]
          have hfun : (fun z => ((indBool (setWire z u c u) - 1 / 2) + S_rest (setWire z u c)) *
              ((indBool (setWire z u c u) - 1 / 2) + S_rest (setWire z u c))) =
              (fun z => (1 / 4 : Rat) + (2 * (indBool c - 1 / 2)) * S_rest z + S_rest z * S_rest z) := by
            funext z; simp only [setWire, ↓reduceIte, hS_indep]
            have hsq : (indBool c - 1 / 2) * (indBool c - 1 / 2) = 1 / 4 := by cases c <;> simp [indBool] <;> grind
            grind
          rw [hfun, expBlockAt_add, expBlockAt_add, expBlockAt_const, expBlockAt_mul_left]
        rw [hbr false, hbr true, (ih hval' (setWire x u false)).1, (ih hval' (setWire x u true)).1]
        have hv0 := (ih hval' (setWire x u false)).2
        have hv1 := (ih hval' (setWire x u true)).2
        grind
      exact ⟨by rw [expBlockAt_congr _ _ _ _ hsum_eq]; exact hmean,
             by rw [expBlockAt_congr _ _ _ _ (fun z => by rw [hsum_eq z]), hlen]; exact hvar⟩
    | pair u v =>
      have hnd := hval
      simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append] at hnd
      rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨hv_not, hval'⟩
      have huv : u ≠ v := fun e => hu_not (e ▸ List.mem_cons_self ..)
      have hu_bs : u ∉ allWires bs := fun h => hu_not (List.mem_cons_of_mem v h)
      have hv_bs : v ∉ allWires bs := hv_not
      let S_rest : (Fin n → Bool) → Rat := fun z => sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs)
      have hS_indep_u : ∀ z c, S_rest (setWire z u c) = S_rest z := by
        intro z c; apply sumListRat_congr; intro w hw
        have hwu : w ≠ u := fun e => hu_bs (e ▸ hw)
        simp [setWire, hwu]
      have hS_indep_v : ∀ z c, S_rest (setWire z v c) = S_rest z := by
        intro z c; apply sumListRat_congr; intro w hw
        have hwv : w ≠ v := fun e => hv_bs (e ▸ hw)
        simp [setWire, hwv]
      have hsum_eq : ∀ z, sumListRat (fun w => indBool (z w) - 1 / 2) (allWires (.pair u v :: bs)) =
          (indBool (z u) + indBool (z v) - 1) + S_rest z := by
        intro z; simp only [allWires, Block.wires, List.cons_append, List.nil_append, sumListRat, S_rest]; grind
      have hlen : ((allWires (.pair u v :: bs)).length : Rat) = 2 + ((allWires bs).length : Rat) := by
        simp [allWires, Block.wires, Rat.natCast_add]; grind
      have hbr_mean : ∀ a b : Bool,
          expBlockAt bs (setWire (setWire x u a) v b) (fun z => (indBool (z u) + indBool (z v) - 1) + S_rest z) =
          indBool a + indBool b - 1 := by
        intro a b
        rw [expBlockAt_add, (ih hval' _).1, Rat.add_zero]
        rw [expBlockAt_untouched bs _ u hu_bs, expBlockAt_untouched bs _ v hv_bs]
        have hu' : setWire (setWire x u a) v b u = a := by simp [setWire, huv]
        have hv' : setWire (setWire x u a) v b v = b := by simp [setWire]
        rw [hu', hv']
        have hcon : (fun z : Fin n → Bool => indBool (setWire (setWire z v b) u a u) + indBool (setWire (setWire z v b) u a v) - 1) =
            (fun _ => indBool a + indBool b - 1) := by
          funext z; simp [setWire, Ne.symm huv]
        rw [hcon, expBlockAt_const]
      have hmean : expBlockAt (.pair u v :: bs) x (fun z => (indBool (z u) + indBool (z v) - 1) + S_rest z) = 0 := by
        simp only [expBlockAt]
        rw [hbr_mean false false, hbr_mean false true, hbr_mean true false, hbr_mean true true]
        simp only [indBool]; grind
      have hbr_var : ∀ a b : Bool,
          expBlockAt bs (setWire (setWire x u a) v b)
            (fun z => ((indBool (z u) + indBool (z v) - 1) + S_rest z) * ((indBool (z u) + indBool (z v) - 1) + S_rest z)) =
          (indBool a + indBool b - 1) * (indBool a + indBool b - 1) +
          expBlockAt bs (setWire (setWire x u a) v b) (fun z => S_rest z * S_rest z) := by
        intro a b
        rw [expBlockAt_untouched bs _ u hu_bs, expBlockAt_untouched bs _ v hv_bs]
        have hu' : setWire (setWire x u a) v b u = a := by simp [setWire, huv]
        have hv' : setWire (setWire x u a) v b v = b := by simp [setWire]
        rw [hu', hv']
        have hfun : (fun z : Fin n → Bool =>
            ((indBool (setWire (setWire z v b) u a u) + indBool (setWire (setWire z v b) u a v) - 1) +
              S_rest (setWire (setWire z v b) u a)) *
            ((indBool (setWire (setWire z v b) u a u) + indBool (setWire (setWire z v b) u a v) - 1) +
              S_rest (setWire (setWire z v b) u a))) =
            (fun z => (indBool a + indBool b - 1) * (indBool a + indBool b - 1) +
              (2 * (indBool a + indBool b - 1)) * S_rest z + S_rest z * S_rest z) := by
          funext z; simp only [setWire, Ne.symm huv, ↓reduceIte, hS_indep_u, hS_indep_v]; grind
        rw [hfun, expBlockAt_add, expBlockAt_add, expBlockAt_const, expBlockAt_mul_left, (ih hval' _).1]
        grind
      have hvar : expBlockAt (.pair u v :: bs) x
          (fun z => ((indBool (z u) + indBool (z v) - 1) + S_rest z) * ((indBool (z u) + indBool (z v) - 1) + S_rest z)) ≤
          (3 / 8 : Rat) * (2 + ((allWires bs).length : Rat)) := by
        simp only [expBlockAt]
        rw [hbr_var false false, hbr_var false true, hbr_var true false, hbr_var true true]
        simp only [indBool]
        have hv00 := (ih hval' (setWire (setWire x u false) v false)).2
        have hv01 := (ih hval' (setWire (setWire x u false) v true)).2
        have hv10 := (ih hval' (setWire (setWire x u true) v false)).2
        have hv11 := (ih hval' (setWire (setWire x u true) v true)).2
        grind
      exact ⟨by rw [expBlockAt_congr _ _ _ _ hsum_eq]; exact hmean,
             by rw [expBlockAt_congr _ _ _ _ (fun z => by rw [hsum_eq z]), hlen]; exact hvar⟩

/-! ### Part 3: Chronological First-Move Pairing and Single-Pass Potential Telescoping -/

def pairScanWithSeen {n : Nat} : Net n → (Fin n → Bool) → List (Block n) × (Fin n → Bool)
  | [], seen => ([], seen)
  | c :: cs, seen =>
      if c.lo = c.hi then pairScanWithSeen cs seen
      else if !seen c.lo && !seen c.hi then
        let seen' := setWire (setWire seen c.lo true) c.hi true
        let (bs, seenF) := pairScanWithSeen cs seen'
        (.pair c.lo c.hi :: bs, seenF)
      else
        let seen' := setWire (setWire seen c.lo true) c.hi true
        let (bs, seenF) := pairScanWithSeen cs seen'
        let b1 := if !seen c.lo then [.single c.lo] else []
        let b2 := if !seen c.hi then [.single c.hi] else []
        (b1 ++ b2 ++ bs, seenF)

def addRemaining {n : Nat} (seen : Fin n → Bool) : List (Fin n) → List (Block n)
  | [] => []
  | w :: ws => if seen w then addRemaining seen ws else .single w :: addRemaining seen ws

def buildBlocks {n : Nat} (net : Net n) : List (Block n) :=
  let (bs, seen) := pairScanWithSeen net (fun _ => false)
  bs ++ addRemaining seen (List.finRange n)

private theorem pairScan_spec {n : Nat} (net : Net n) (seen : Fin n → Bool) :
    let (bs, seenF) := pairScanWithSeen net seen
    ValidBlocks bs ∧
    (∀ w, w ∈ allWires bs ↔ seen w = false ∧ seenF w = true) ∧
    (∀ w, seen w = true → seenF w = true) := by
  induction net generalizing seen with
  | nil =>
    simp only [pairScanWithSeen, ValidBlocks, allWires, List.nodup_nil, List.not_mem_nil, false_iff]
    refine ⟨trivial, fun w => by cases seen w <;> simp, fun w h => h⟩
  | cons c cs ih =>
    simp only [pairScanWithSeen]
    split
    · exact ih seen
    · rename_i hne
      split
      · rename_i hboth
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
        let seen' := setWire (setWire seen c.lo true) c.hi true
        rcases ih seen' with ⟨hval', hmem', hmono'⟩
        have hlo_not : c.lo ∉ allWires (pairScanWithSeen cs seen').1 := by
          intro h; have h1 := ((hmem' c.lo).mp h).1
          have h2 : seen' c.lo = true := by simp [seen', setWire, hne]
          rw [h2] at h1; cases h1
        have hhi_not : c.hi ∉ allWires (pairScanWithSeen cs seen').1 := by
          intro h; have h1 := ((hmem' c.hi).mp h).1
          have h2 : seen' c.hi = true := by simp [seen', setWire]
          rw [h2] at h1; cases h1
        refine ⟨?_, ?_, ?_⟩
        · simp only [ValidBlocks, allWires, Block.wires, List.cons_append, List.nil_append]
          exact List.nodup_cons.mpr ⟨fun h => by
            rcases List.mem_cons.mp h with heq | htail
            · exact hne heq
            · exact hlo_not htail,
            List.nodup_cons.mpr ⟨hhi_not, hval'⟩⟩
        · intro w
          simp only [allWires, Block.wires, List.cons_append, List.nil_append, List.mem_cons]
          by_cases hw1 : w = c.lo
          · subst hw1
            have hsf : (pairScanWithSeen cs seen').2 c.lo = true := hmono' c.lo (by simp [seen', setWire, hne])
            exact ⟨fun _ => ⟨hboth.1, hsf⟩, fun _ => Or.inl rfl⟩
          · by_cases hw2 : w = c.hi
            · subst hw2
              have hsf : (pairScanWithSeen cs seen').2 c.hi = true := hmono' c.hi (by simp [seen', setWire])
              exact ⟨fun _ => ⟨hboth.2, hsf⟩, fun _ => Or.inr (Or.inl rfl)⟩
            · simp only [hw1, hw2, false_or]
              rw [hmem' w]
              have hs : seen' w = seen w := by simp [seen', setWire, hw1, hw2]
              rw [hs]
        · intro w hw
          apply hmono' w
          simp only [seen', setWire]
          by_cases h1 : w = c.hi <;> by_cases h2 : w = c.lo <;> simp [h1, h2, hw]
      · rename_i hnotboth
        let seen' := setWire (setWire seen c.lo true) c.hi true
        rcases ih seen' with ⟨hval', hmem', hmono'⟩
        have hlo_not : c.lo ∉ allWires (pairScanWithSeen cs seen').1 := by
          intro h; have h1 := ((hmem' c.lo).mp h).1
          have h2 : seen' c.lo = true := by simp [seen', setWire, hne]
          rw [h2] at h1; cases h1
        have hhi_not : c.hi ∉ allWires (pairScanWithSeen cs seen').1 := by
          intro h; have h1 := ((hmem' c.hi).mp h).1
          have h2 : seen' c.hi = true := by simp [seen', setWire]
          rw [h2] at h1; cases h1
        cases hslo : seen c.lo <;> cases hshi : seen c.hi
        · exfalso; apply hnotboth; simp [hslo, hshi]
        · -- `c.lo` fresh, `c.hi` already pool
          refine ⟨?_, ?_, ?_⟩
          · simp only [ValidBlocks, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       List.append_nil, List.cons_append, List.nil_append, allWires, Block.wires]
            exact List.nodup_cons.mpr ⟨hlo_not, hval'⟩
          · intro w
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       List.append_nil, List.cons_append, List.nil_append, allWires, Block.wires, List.mem_cons]
            by_cases hw1 : w = c.lo
            · subst hw1
              have hsf : (pairScanWithSeen cs seen').2 c.lo = true := hmono' c.lo (by simp [seen', setWire, hne])
              exact ⟨fun _ => ⟨hslo, hsf⟩, fun _ => Or.inl rfl⟩
            · simp only [hw1, false_or]
              rw [hmem' w]
              by_cases hw2 : w = c.hi
              · subst hw2; simp [seen', setWire, hshi]
              · have hs : seen' w = seen w := by simp [seen', setWire, hw1, hw2]
                rw [hs]
          · intro w hw
            apply hmono' w; simp only [seen', setWire]
            by_cases h1 : w = c.hi <;> by_cases h2 : w = c.lo <;> simp [h1, h2, hw]
        · -- `c.lo` already pool, `c.hi` fresh
          refine ⟨?_, ?_, ?_⟩
          · simp only [ValidBlocks, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       List.nil_append, List.cons_append, allWires, Block.wires]
            exact List.nodup_cons.mpr ⟨hhi_not, hval'⟩
          · intro w
            simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       List.nil_append, List.cons_append, allWires, Block.wires, List.mem_cons]
            by_cases hw2 : w = c.hi
            · subst hw2
              have hsf : (pairScanWithSeen cs seen').2 c.hi = true := hmono' c.hi (by simp [seen', setWire])
              exact ⟨fun _ => ⟨hshi, hsf⟩, fun _ => Or.inl rfl⟩
            · simp only [hw2, false_or]
              rw [hmem' w]
              by_cases hw1 : w = c.lo
              · subst hw1; simp [seen', setWire, hslo, hne]
              · have hs : seen' w = seen w := by simp [seen', setWire, hw1, hw2]
                rw [hs]
          · intro w hw
            apply hmono' w; simp only [seen', setWire]
            by_cases h1 : w = c.hi <;> by_cases h2 : w = c.lo <;> simp [h1, h2, hw]
        · -- both already pool
          refine ⟨?_, ?_, ?_⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]; exact hval'
          · intro w
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            rw [hmem' w]
            by_cases hw1 : w = c.lo
            · subst hw1; simp [seen', setWire, hslo, hne]
            · by_cases hw2 : w = c.hi
              · subst hw2; simp [seen', setWire, hshi]
              · have hs : seen' w = seen w := by simp [seen', setWire, hw1, hw2]
                rw [hs]
          · intro w hw
            apply hmono' w; simp only [seen', setWire]
            by_cases h1 : w = c.hi <;> by_cases h2 : w = c.lo <;> simp [h1, h2, hw]

private theorem addRemaining_spec {n : Nat} (seen : Fin n → Bool) (l : List (Fin n)) (hnd : l.Nodup) :
    ValidBlocks (addRemaining seen l) ∧
    (∀ w, w ∈ allWires (addRemaining seen l) ↔ w ∈ l ∧ seen w = false) := by
  induction l with
  | nil => simp [addRemaining, ValidBlocks, allWires]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    rcases ih hxs with ⟨hval', hmem'⟩
    simp only [addRemaining]
    cases hsx : seen x
    · simp only [Bool.false_eq_true, ↓reduceIte, ValidBlocks, allWires, Block.wires,
                 List.cons_append, List.nil_append, List.mem_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun h => hxnot ((hmem' x).mp h).1, hval'⟩, fun w => ?_⟩
      by_cases hwx : w = x
      · subst hwx; simp [hsx]
      · simp [hwx, hmem' w]
    · simp only [↓reduceIte]
      refine ⟨hval', fun w => ?_⟩
      rw [hmem' w]
      by_cases hwx : w = x
      · subst hwx; simp [hsx]
      · simp [hwx]

theorem allWires_append {n : Nat} (l1 l2 : List (Block n)) :
    allWires (l1 ++ l2) = allWires l1 ++ allWires l2 := by
  induction l1 with
  | nil => rfl
  | cons a as ih => simp [allWires, ih, List.append_assoc]

theorem buildBlocks_spec {n : Nat} (net : Net n) :
    ValidBlocks (buildBlocks net) ∧
    (∀ w : Fin n, w ∈ allWires (buildBlocks net)) ∧
    (allWires (buildBlocks net)).length = n := by
  unfold buildBlocks
  have hp := pairScan_spec net (fun _ => false)
  rcases hps : pairScanWithSeen net (fun _ => false) with ⟨bs, seenF⟩
  rw [hps] at hp
  rcases hp with ⟨hval1, hmem1, _⟩
  rcases addRemaining_spec seenF (List.finRange n) (List.nodup_finRange n) with ⟨hval2, hmem2⟩
  have hval : ValidBlocks (bs ++ addRemaining seenF (List.finRange n)) := by
    unfold ValidBlocks; rw [allWires_append]
    exact List.nodup_append.mpr ⟨hval1, hval2, fun a ha b hb hab => by
      subst hab
      have h1 := ((hmem1 a).mp ha).2
      have h2 := ((hmem2 a).mp hb).2
      rw [h1] at h2; cases h2⟩
  have hcov : ∀ w : Fin n, w ∈ allWires (bs ++ addRemaining seenF (List.finRange n)) := by
    intro w; rw [allWires_append, List.mem_append]
    cases hs : seenF w
    · exact Or.inr ((hmem2 w).mpr ⟨List.mem_finRange w, hs⟩)
    · exact Or.inl ((hmem1 w).mpr ⟨rfl, hs⟩)
  have hlen : (allWires (bs ++ addRemaining seenF (List.finRange n))).length = n := by
    have hsub : ∀ (l1 l2 : List (Fin n)), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
      intro l1; induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a as iha =>
        intro l2 hnd hs
        rcases List.nodup_cons.mp hnd with ⟨hanot, has⟩
        have ha2 : a ∈ l2 := hs a (List.mem_cons_self ..)
        have hle' := iha (l2.erase a) has fun z hz => by
          have hza : z ≠ a := fun h => hanot (h ▸ hz)
          exact (List.mem_erase_of_ne hza).mpr (hs z (List.mem_cons_of_mem a hz))
        have hlen' : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha2]
          have : 0 < l2.length := List.length_pos_of_mem ha2; omega
        simp only [List.length_cons]; omega
    have h1 := hsub _ (List.finRange n) hval (fun z _ => List.mem_finRange z)
    have h2 := hsub (List.finRange n) _ (List.nodup_finRange n) (fun z _ => hcov z)
    rw [List.length_finRange] at h1 h2
    omega
  exact ⟨hval, hcov, hlen⟩

/-- Every valid `List (Fin n)` with `Nodup` and full coverage gives the same `sumListRat` as `sumFinRat`. -/
theorem sumListRat_perm_fin {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) (hcov : ∀ w, w ∈ l)
    (f : Fin n → Rat) :
    sumListRat f l = sumFinRat f := by
  suffices ∀ (l1 l2 : List (Fin n)), l1.Nodup → l2.Nodup → (∀ w, w ∈ l1 ↔ w ∈ l2) →
      sumListRat f l1 = sumListRat f l2 from
    this l (List.finRange n) hnd (List.nodup_finRange n) (fun w => ⟨fun _ => List.mem_finRange w, fun _ => hcov w⟩)
  intro l1; induction l1 with
  | nil =>
    intro l2 _ _ hiff
    cases l2 with
    | nil => rfl
    | cons y _ => exfalso; exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons x xs ih =>
    intro l2 hnd1 hnd2 hiff
    rcases List.nodup_cons.mp hnd1 with ⟨hxnot, hxs⟩
    have hx2 : x ∈ l2 := (hiff x).mp (List.mem_cons_self ..)
    have herase : ∀ (m : List (Fin n)), x ∈ m → sumListRat f m = f x + sumListRat f (m.erase x) := by
      intro m; induction m with
      | nil => intro h; cases h
      | cons z zs ihm =>
        intro hm
        by_cases hzx : z = x
        · subst hzx; simp [sumListRat, List.erase_cons_head]
        · have hne : (z == x) = false := beq_false_of_ne hzx
          have hxm : x ∈ zs := (List.mem_cons.mp hm).resolve_left (Ne.symm hzx)
          simp only [sumListRat, List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, ihm hxm]; grind
    rw [herase l2 hx2]
    simp only [sumListRat]
    congr 1
    apply ih (l2.erase x) hxs (hnd2.erase x)
    intro w
    by_cases hwx : w = x
    · subst hwx; simp only [hxnot, false_iff]
      exact hnd2.not_mem_erase
    · rw [List.mem_erase_of_ne hwx, ← hiff w]
      simp [hwx]

/-- State potential with respect to `seen` mask: fresh wires hold `V_fresh`, pool wires hold `h(p_w)`. -/
def statePotential {n : Nat} (bs : List (Block n)) (seen : Fin n → Bool)
    (st : (Fin n → Bool) → (Fin n → Bool)) : Rat :=
  sumFinRat fun w => if seen w then h (margBlock bs (fun x => st x w)) else V_fresh

/-- Prefix invariant during chronological scan:
    fresh wires still equal input `x w`, and pool wires depend only on `seen` inputs. -/
def StateInv {n : Nat} (seen : Fin n → Bool) (st : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  (∀ w, MonotoneBool (fun x => st x w)) ∧
  (∀ w, seen w = false → ∀ x, st x w = x w) ∧
  (∀ w, seen w = true → ∀ x y, (∀ u, seen u = true → x u = y u) → st x w = st y w)

private theorem stateInv_step {n : Nat} (c : CE n) (seen : Fin n → Bool)
    (st : (Fin n → Bool) → (Fin n → Bool)) (hinv : StateInv seen st) :
    StateInv (setWire (setWire seen c.lo true) c.hi true) (fun x => c.applyBool (st x)) := by
  rcases hinv with ⟨hmono, hfresh, hpool⟩
  refine ⟨ce_preserves_monotone c st hmono, ?_, ?_⟩
  · intro w hwf x
    have hw1 : w ≠ c.hi := by intro e; subst e; simp [setWire] at hwf
    have hw2 : w ≠ c.lo := by intro e; subst e; simp [setWire, hw1] at hwf
    have hseenw : seen w = false := by simpa [setWire, hw1, hw2] using hwf
    simp only [CE.applyBool, hw2, hw1, ↓reduceIte]
    exact hfresh w hseenw x
  · intro w _ x y hagree
    have hval_at : ∀ z : Fin n, setWire (setWire seen c.lo true) c.hi true z = true → st x z = st y z := by
      intro z hz
      cases hsz : seen z
      · rw [hfresh z hsz x, hfresh z hsz y]
        exact hagree z hz
      · apply hpool z hsz x y
        intro u hu
        apply hagree u
        simp only [setWire]
        by_cases h1 : u = c.hi <;> by_cases h2 : u = c.lo <;> simp [h1, h2, hu]
    have hlo_t : setWire (setWire seen c.lo true) c.hi true c.lo = true := by
      simp only [setWire]; by_cases h : c.lo = c.hi <;> simp [h]
    have hhi_t : setWire (setWire seen c.lo true) c.hi true c.hi = true := by simp [setWire]
    simp only [CE.applyBool]
    by_cases hw1 : w = c.lo
    · subst hw1; simp only [↓reduceIte, hval_at c.lo hlo_t, hval_at c.hi hhi_t]
    · by_cases hw2 : w = c.hi
      · subst hw2; simp only [hw1, ↓reduceIte, hval_at c.lo hlo_t, hval_at c.hi hhi_t]
      · simp only [hw1, hw2, ↓reduceIte]
        have hsw : seen w = true := by
          rename_i hwt; simpa [setWire, hw1, hw2] using hwt
        exact hpool w hsw x y fun u hu => hagree u (by
          simp only [setWire]; by_cases h1 : u = c.hi <;> by_cases h2 : u = c.lo <;> simp [h1, h2, hu])

/-- Main telescoping theorem over a suffix `net` starting from state `(seen, st)` whose future
    blocks `pairScanWithSeen net seen` are all contained in `bs`. -/
private theorem potential_telescope {n : Nat} (bs : List (Block n)) (hval : ValidBlocks bs)
    (net : Net n) (seen : Fin n → Bool) (st : (Fin n → Bool) → (Fin n → Bool))
    (hinv : StateInv seen st)
    (hsub : ∀ b ∈ (pairScanWithSeen net seen).1, b ∈ bs) :
    statePotential bs seen st -
      statePotential bs (pairScanWithSeen net seen).2 (fun x => applyNet net (st x)) ≤
    expBlock bs (fun x => (collisions net (st x) : Rat)) := by
  induction net generalizing seen st with
  | nil =>
    simp [pairScanWithSeen, applyNet, collisions, expBlock, expBlockAt_const]; grind
  | cons c cs ih =>
    by_cases hdeg : c.lo = c.hi
    · have hsame : ∀ x, c.applyBool (st x) = st x := by
        intro x; funext w; simp only [CE.applyBool, hdeg]; by_cases hw : w = c.hi <;> simp [hw]
      have hcoll : (fun x => (collisions (c :: cs) (st x) : Rat)) = (fun x => (collisions cs (st x) : Rat)) := by
        funext x; simp [collisions, hdeg, hsame x]
      have hscan : pairScanWithSeen (c :: cs) seen = pairScanWithSeen cs seen := by
        simp [pairScanWithSeen, hdeg]
      have happ : (fun x => applyNet (c :: cs) (st x)) = (fun x => applyNet cs (st x)) := by
        funext x; simp [applyNet, hsame x]
      rw [hcoll, hscan, happ]
      exact ih seen st hinv (by rw [← hscan]; exact hsub)
    · let seen' := setWire (setWire seen c.lo true) c.hi true
      let st' := fun x => c.applyBool (st x)
      have hinv' : StateInv seen' st' := stateInv_step c seen st hinv
      have hscan_eq : (pairScanWithSeen (c :: cs) seen).2 = (pairScanWithSeen cs seen').2 := by
        simp only [pairScanWithSeen, hdeg, ↓reduceIte]
        split <;> rfl
      have hsub' : ∀ b ∈ (pairScanWithSeen cs seen').1, b ∈ bs := by
        intro b hb; apply hsub
        simp only [pairScanWithSeen, hdeg, ↓reduceIte]
        split
        · exact List.mem_cons_of_mem _ hb
        · exact List.mem_append_right _ hb
      have htail := ih seen' st' hinv' hsub'
      -- Now prove the single-gate step: `statePotential seen st - statePotential seen' st' ≤ P(st c.lo ≠ st c.hi)`
      have hstep : statePotential bs seen st - statePotential bs seen' st' ≤
          expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) := by
        unfold statePotential
        rw [sumFinRat_split_two c.lo c.hi hdeg (fun w => if seen w then h (margBlock bs (fun x => st x w)) else V_fresh),
            sumFinRat_split_two c.lo c.hi hdeg (fun w => if seen' w then h (margBlock bs (fun x => st' x w)) else V_fresh)]
        have hrest :
            sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else if seen i then h (margBlock bs (fun x => st x i)) else V_fresh) =
            sumFinRat (fun i => if i = c.lo ∨ i = c.hi then 0 else if seen' i then h (margBlock bs (fun x => st' x i)) else V_fresh) := by
          apply sumFinRat_congr; intro i
          by_cases h : i = c.lo ∨ i = c.hi
          · simp [h]
          · have h1 : i ≠ c.lo := fun e => h (Or.inl e)
            have h2 : i ≠ c.hi := fun e => h (Or.inr e)
            have hs' : seen' i = seen i := by simp [seen', setWire, h1, h2]
            have hst' : (fun x => st' x i) = (fun x => st x i) := by
              funext x; simp [st', CE.applyBool, h1, h2]
            simp [h, hs', hst']
        rw [hrest]
        have hlo_t : seen' c.lo = true := by simp [seen', setWire, hdeg]
        have hhi_t : seen' c.hi = true := by simp [seen', setWire]
        have hst_lo : (fun x => st' x c.lo) = (fun x => st x c.lo && st x c.hi) := by
          funext x; simp [st', CE.applyBool]
        have hst_hi : (fun x => st' x c.hi) = (fun x => st x c.lo || st x c.hi) := by
          funext x; simp [st', CE.applyBool, Ne.symm hdeg]
        rw [hlo_t, hhi_t, hst_lo, hst_hi]
        simp only [↓reduceIte]
        have hcancel : ∀ A B C D R : Rat, (A + B + R) - (C + D + R) = A + B - C - D := by
          intro A B C D R; grind
        rw [hcancel]
        rcases hinv with ⟨hmono, hfresh, hpool⟩
        cases hslo : seen c.lo <;> cases hshi : seen c.hi
        · -- Case 1: Fresh–Fresh (`.pair c.lo c.hi ∈ bs`)
          have hpair_mem : Block.pair c.lo c.hi ∈ bs := by
            apply hsub
            simp [pairScanWithSeen, hdeg, hslo, hshi]
          have hfl : ∀ x, st x c.lo = x c.lo := hfresh c.lo hslo
          have hfh : ∀ x, st x c.hi = x c.hi := hfresh c.hi hshi
          have h_and : margBlock bs (fun x => st x c.lo && st x c.hi) = 3 / 8 := by
            unfold margBlock expBlock
            rw [expBlockAt_congr bs _ _ (fun z => indBool (z c.lo && z c.hi)) (fun z => by dsimp only; rw [hfl, hfh]),
                expBlockAt_pair_eval bs hval _ c.lo c.hi hpair_mem (fun a b => indBool (a && b))]
            simp [indBool]; grind
          have h_or : margBlock bs (fun x => st x c.lo || st x c.hi) = 5 / 8 := by
            unfold margBlock expBlock
            rw [expBlockAt_congr bs _ _ (fun z => indBool (z c.lo || z c.hi)) (fun z => by dsimp only; rw [hfl, hfh]),
                expBlockAt_pair_eval bs hval _ c.lo c.hi hpair_mem (fun a b => indBool (a || b))]
            simp [indBool]; grind
          have h_col : expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) = 1 / 4 := by
            unfold expBlock
            rw [expBlockAt_congr bs _ _ (fun z => indBool (z c.lo != z c.hi)) (fun z => by rw [hfl, hfh]),
                expBlockAt_pair_eval bs hval _ c.lo c.hi hpair_mem (fun a b => indBool (a != b))]
            simp [indBool]; grind
          rw [h_and, h_or, h_col]
          have h58 : h (5 / 8) = h (3 / 8) := by
            have := h_symm (x := 3 / 8) (by grind) (by grind)
            have h1 : (1 : Rat) - 3 / 8 = 5 / 8 := by grind
            rwa [h1] at this
          rw [h58]
          have hff := SplinePotential.h_ff
          grind
        · -- Case 2a: `c.lo` Fresh (`.single c.lo ∈ bs`), `c.hi` Pool
          have hsing_mem : Block.single c.lo ∈ bs := by
            apply hsub
            simp [pairScanWithSeen, hdeg, hslo, hshi]
          have hfl : ∀ x, st x c.lo = x c.lo := hfresh c.lo hslo
          have hg_indep : ∀ z b, st (setWire z c.lo b) c.hi = st z c.hi := by
            intro z b; apply hpool c.hi hshi; intro u hu
            have hne : u ≠ c.lo := fun e => by subst e; rw [hslo] at hu; cases hu
            simp [setWire, hne]
          let q := margBlock bs (fun x => st x c.hi)
          have hq_bd := margBlock_bounds bs (fun x => st x c.hi)
          have h_and : margBlock bs (fun x => st x c.lo && st x c.hi) = q / 2 := by
            unfold margBlock expBlock
            have hfun : (fun z => indBool (st z c.lo && st z c.hi)) = (fun z => indBool (z c.lo) * indBool (st z c.hi)) := by
              funext z; rw [hfl z]; cases z c.lo <;> cases st z c.hi <;> simp [indBool]
            rw [hfun, expBlockAt_single_indep bs hval _ c.lo hsing_mem (fun z => indBool (st z c.hi))
                (fun z b => by rw [hg_indep z b]) indBool]
            simp only [indBool, q, margBlock, expBlock]; grind
          have h_or : margBlock bs (fun x => st x c.lo || st x c.hi) = (1 + q) / 2 := by
            unfold margBlock expBlock
            have hfun : (fun z => indBool (st z c.lo || st z c.hi)) =
                (fun z => indBool (z c.lo) * (1 : Rat) + indBool (!z c.lo) * indBool (st z c.hi)) := by
              funext z; rw [hfl z]; cases z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
            rw [hfun, expBlockAt_add,
                expBlockAt_single_indep bs hval _ c.lo hsing_mem (fun _ => 1) (fun _ _ => rfl) indBool,
                expBlockAt_single_indep bs hval _ c.lo hsing_mem (fun z => indBool (st z c.hi))
                  (fun z b => by rw [hg_indep z b]) (fun b => indBool (!b)),
                expBlockAt_const]
            simp only [indBool, q, margBlock, expBlock]; grind
          have h_col : expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) = 1 / 2 := by
            unfold expBlock
            have hfun : (fun z => indBool (st z c.lo != st z c.hi)) =
                (fun z => indBool (z c.lo) * (1 - indBool (st z c.hi)) + indBool (!z c.lo) * indBool (st z c.hi)) := by
              funext z; rw [hfl z]; cases z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
            rw [hfun, expBlockAt_add,
                expBlockAt_single_indep bs hval _ c.lo hsing_mem (fun z => 1 - indBool (st z c.hi))
                  (fun z b => by rw [hg_indep z b]) indBool,
                expBlockAt_single_indep bs hval _ c.lo hsing_mem (fun z => indBool (st z c.hi))
                  (fun z b => by rw [hg_indep z b]) (fun b => indBool (!b)),
                expBlockAt_sub, expBlockAt_const]
            simp only [indBool]; grind
          rw [h_and, h_or, h_col]
          exact SplinePotential.h_fp hq_bd.1 hq_bd.2
        · -- Case 2b: `c.lo` Pool, `c.hi` Fresh (`.single c.hi ∈ bs`)
          have hsing_mem : Block.single c.hi ∈ bs := by
            apply hsub
            simp [pairScanWithSeen, hdeg, hslo, hshi]
          have hfh : ∀ x, st x c.hi = x c.hi := hfresh c.hi hshi
          have hg_indep : ∀ z b, st (setWire z c.hi b) c.lo = st z c.lo := by
            intro z b; apply hpool c.lo hslo; intro u hu
            have hne : u ≠ c.hi := fun e => by subst e; rw [hshi] at hu; cases hu
            simp [setWire, hne]
          let p := margBlock bs (fun x => st x c.lo)
          have hp_bd := margBlock_bounds bs (fun x => st x c.lo)
          have h_and : margBlock bs (fun x => st x c.lo && st x c.hi) = p / 2 := by
            unfold margBlock expBlock
            have hfun : (fun z => indBool (st z c.lo && st z c.hi)) = (fun z => indBool (z c.hi) * indBool (st z c.lo)) := by
              funext z; rw [hfh z]; cases z c.hi <;> cases st z c.lo <;> simp [indBool]
            rw [hfun, expBlockAt_single_indep bs hval _ c.hi hsing_mem (fun z => indBool (st z c.lo))
                (fun z b => by rw [hg_indep z b]) indBool]
            simp only [indBool, p, margBlock, expBlock]; grind
          have h_or : margBlock bs (fun x => st x c.lo || st x c.hi) = (1 + p) / 2 := by
            unfold margBlock expBlock
            have hfun : (fun z => indBool (st z c.lo || st z c.hi)) =
                (fun z => indBool (z c.hi) * (1 : Rat) + indBool (!z c.hi) * indBool (st z c.lo)) := by
              funext z; rw [hfh z]; cases z c.hi <;> cases st z c.lo <;> simp [indBool] <;> grind
            rw [hfun, expBlockAt_add,
                expBlockAt_single_indep bs hval _ c.hi hsing_mem (fun _ => 1) (fun _ _ => rfl) indBool,
                expBlockAt_single_indep bs hval _ c.hi hsing_mem (fun z => indBool (st z c.lo))
                  (fun z b => by rw [hg_indep z b]) (fun b => indBool (!b)),
                expBlockAt_const]
            simp only [indBool, p, margBlock, expBlock]; grind
          have h_col : expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) = 1 / 2 := by
            unfold expBlock
            have hfun : (fun z => indBool (st z c.lo != st z c.hi)) =
                (fun z => indBool (z c.hi) * (1 - indBool (st z c.lo)) + indBool (!z c.hi) * indBool (st z c.lo)) := by
              funext z; rw [hfh z]; cases z c.hi <;> cases st z c.lo <;> simp [indBool] <;> grind
            rw [hfun, expBlockAt_add,
                expBlockAt_single_indep bs hval _ c.hi hsing_mem (fun z => 1 - indBool (st z c.lo))
                  (fun z b => by rw [hg_indep z b]) indBool,
                expBlockAt_single_indep bs hval _ c.hi hsing_mem (fun z => indBool (st z c.lo))
                  (fun z b => by rw [hg_indep z b]) (fun b => indBool (!b)),
                expBlockAt_sub, expBlockAt_const]
            simp only [indBool]; grind
          rw [h_and, h_or, h_col]
          have hfp := SplinePotential.h_fp hp_bd.1 hp_bd.2
          grind
        · -- Case 3: Pool–Pool (Global FKG!)
          let p := margBlock bs (fun x => st x c.lo)
          let q := margBlock bs (fun x => st x c.hi)
          let r := margBlock bs (fun x => st x c.lo && st x c.hi)
          have hp_bd := margBlock_bounds bs (fun x => st x c.lo)
          have hq_bd := margBlock_bounds bs (fun x => st x c.hi)
          have hr_lo : p * q ≤ r :=
            expBlockAt_fkg bs hval _ (fun x => st x c.lo) (fun x => st x c.hi) (hmono c.lo) (hmono c.hi)
          have hr_p : r ≤ p :=
            expBlockAt_mono bs _ _ _ fun z => by cases st z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
          have hr_q : r ≤ q :=
            expBlockAt_mono bs _ _ _ fun z => by cases st z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
          have h_or : margBlock bs (fun x => st x c.lo || st x c.hi) = p + q - r := by
            dsimp only [p, q, r, margBlock, expBlock]
            rw [← expBlockAt_add, ← expBlockAt_sub]
            exact expBlockAt_congr bs _ _ _ fun z => by cases st z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
          have h_col : expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) = p + q - 2 * r := by
            dsimp only [p, q, r, margBlock, expBlock]
            rw [← expBlockAt_mul_left, ← expBlockAt_add, ← expBlockAt_sub]
            exact expBlockAt_congr bs _ _ _ fun z => by cases st z c.lo <;> cases st z c.hi <;> simp [indBool] <;> grind
          rw [h_or, h_col]
          exact SplinePotential.h_fkg_gate hp_bd.1 hp_bd.2 hq_bd.1 hq_bd.2 hr_lo hr_p hr_q
      -- Combine single-gate step and tail IH
      have hcoll_step : expBlock bs (fun x => (collisions (c :: cs) (st x) : Rat)) =
          expBlock bs (fun x => indBool (st x c.lo != st x c.hi)) +
          expBlock bs (fun x => (collisions cs (st' x) : Rat)) := by
        unfold expBlock
        rw [← expBlockAt_add]
        apply expBlockAt_congr; intro x
        simp only [collisions, Rat.natCast_add, indBool, st']
        by_cases h : st x c.lo = st x c.hi <;> simp [h]
      rw [hscan_eq, hcoll_step]
      have happ_step : (fun x => applyNet (c :: cs) (st x)) = (fun x => applyNet cs (st' x)) := rfl
      rw [happ_step]
      grind

/-- Any sorting network on `n ≥ 2` wires touches every wire in at least one non-degenerate comparator. -/
private theorem sorts_touches_all {n : Nat} (hn : 2 ≤ n) (net : Net n) (hsort : Sorts n net) :
    ∀ w : Fin n, (pairScanWithSeen net (fun _ => false)).2 w = true := by
  have hinv_init : StateInv (n := n) (fun _ => false) id :=
    ⟨fun i _ _ hxy hi => hxy i hi, fun _ _ _ => rfl, fun _ h => by cases h⟩
  have hinv_end : ∀ (l : Net n) (seen : Fin n → Bool) (st : (Fin n → Bool) → (Fin n → Bool)),
      StateInv seen st →
      StateInv (pairScanWithSeen l seen).2 (fun x => applyNet l (st x)) := by
    intro l; induction l with
    | nil => intro _ _ h; exact h
    | cons c cs ih =>
      intro seen st hinv
      simp only [pairScanWithSeen]
      by_cases hdeg : c.lo = c.hi
      · simp only [hdeg, ↓reduceIte]
        have hsame : (fun x => applyNet (c :: cs) (st x)) = (fun x => applyNet cs (st x)) := by
          funext x; simp only [applyNet]; congr 1; funext w
          simp only [CE.applyBool, hdeg]; by_cases hw : w = c.hi <;> simp [hw]
        rw [hsame]; exact ih seen st hinv
      · simp only [hdeg, ↓reduceIte]
        split
        · exact ih _ _ (stateInv_step c seen st hinv)
        · exact ih _ _ (stateInv_step c seen st hinv)
  have hfin := hinv_end net (fun _ => false) id hinv_init
  intro w
  cases hsw : (pairScanWithSeen net (fun _ => false)).2 w
  · exfalso
    have hfixed : ∀ x : Fin n → Bool, applyNet net x w = x w := hfin.2.1 w hsw
    by_cases hw0 : w.val = 0
    · -- Feed single `1` at wire `w` (`0`), `0` elsewhere; output has `1` one so wire `0` must be `false` (since `n ≥ 2`)!
      let x : Fin n → Bool := fun i => decide (i = w)
      have hcnt : countOnes x = 1 := by
        have hrat : (countOnes x : Rat) = 1 := by
          rw [countOnes_eq_sumFinRat, sumFinRat_split_one w]
          have hrest : sumFinRat (fun i => if i = w then 0 else indBool (x i)) = 0 := by
            rw [sumFinRat_congr _ (fun _ => 0) (fun i => by by_cases h : i = w <;> simp [h, x, indBool]),
                sumFinRat_const]; grind
          rw [hrest]; simp [x, indBool]; grind
        exact Rat.natCast_inj.mp hrat
      have htrue : applyNet net x w = true := by rw [hfixed]; simp [x]
      have hge := (sorted_iff_countOnes (hsort x) w).mp htrue
      rw [countOnes_applyNet, hcnt, hw0] at hge
      omega
    · -- Feed `0` at wire `w` (`w ≥ 1`), `1` elsewhere; output has `n - 1` ones so wire `w ≥ 1` must be `true`!
      let x : Fin n → Bool := fun i => decide (i ≠ w)
      have hcnt : countOnes x = n - 1 := by
        have hrat : (countOnes x : Rat) = (n : Rat) - 1 := by
          rw [countOnes_eq_sumFinRat, sumFinRat_split_one w]
          have hrest : sumFinRat (fun i => if i = w then 0 else indBool (x i)) = (n : Rat) - 1 := by
            have h1 := sumFinRat_split_one w (fun _ : Fin n => (1 : Rat))
            rw [sumFinRat_const, Rat.mul_one] at h1
            have h2 : sumFinRat (fun i => if i = w then 0 else indBool (x i)) =
                sumFinRat (fun i => if i = w then 0 else (1 : Rat)) :=
              sumFinRat_congr _ _ fun i => by by_cases h : i = w <;> simp [h, x, indBool]
            rw [h2]; grind
          rw [hrest]; simp [x, indBool]; grind
        have hcast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
          have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (show 1 ≤ n by omega))
          rw [Rat.natCast_add] at this; grind
        rw [← hcast] at hrat; exact Rat.natCast_inj.mp hrat
      have hfalse : applyNet net x w = false := by rw [hfixed]; simp [x]
      have htrue := (sorted_iff_countOnes (hsort x) w).mpr (by rw [countOnes_applyNet, hcnt]; omega)
      rw [hfalse] at htrue; cases htrue
  · rfl

/-! ### Part 4: Two-Copy Output Coupling + AM-GM Single-Pass Lower Bound -/

/-- Output potential bound via `h_env`, two-copy coupling, and `Var(K) ≤ 3n/8`:
    `(∑_j h(p_j^out))^2 ≤ 48 n`. -/
theorem output_potential_sq_le {n : Nat} (net : Net n) (hsort : Sorts n net) :
    let bs := buildBlocks net
    let Sout := sumFinRat (fun j => h (margBlock bs (fun x => applyNet net x j)))
    Sout * Sout ≤ 48 * (n : Rat) := by
  let bs := buildBlocks net
  rcases buildBlocks_spec net with ⟨hval, hcov, hlen⟩
  let p : Fin n → Rat := fun j => margBlock bs (fun x => applyNet net x j)
  let Sout := sumFinRat (fun j => h (p j))
  let D := sumFinRat (fun j => 2 * p j * (1 - p j))
  have hS_nn : 0 ≤ Sout := by
    have := sumFinRat_mono (fun _ => 0) (fun j => h (p j)) fun j =>
      h_nonneg (margBlock_bounds bs _).1 (margBlock_bounds bs _).2
    rwa [sumFinRat_const, Rat.mul_zero] at this
  have hS_le : Sout ≤ 8 * D := by
    rw [← sumFinRat_mul_left]
    apply sumFinRat_mono; intro j
    have hp := margBlock_bounds bs (fun x => applyNet net x j)
    have henv := SplinePotential.h_env hp.1 hp.2
    grind
  -- Two-copy expectation of Hamming distance equals `D`:
  have hD_eq : D = expBlock bs (fun x => expBlock bs (fun y =>
      sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)))) := by
    have hinner : ∀ x, expBlock bs (fun y => sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j))) =
        sumFinRat (fun j => expBlock bs (fun y => indBool (applyNet net x j != applyNet net y j))) :=
      fun x => expBlock_sumFin bs _
    rw [show expBlock bs (fun x => expBlock bs (fun y => sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)))) =
        expBlock bs (fun x => sumFinRat (fun j => expBlock bs (fun y => indBool (applyNet net x j != applyNet net y j)))) from
        expBlockAt_congr bs _ _ _ hinner, expBlock_sumFin]
    apply sumFinRat_congr; intro j
    have h1 : ∀ x, expBlock bs (fun y => indBool (applyNet net x j != applyNet net y j)) =
        indBool (applyNet net x j) * (1 - p j) + (1 - indBool (applyNet net x j)) * p j := by
      intro x
      cases hxj : applyNet net x j
      · have hfun : (fun y => indBool (false != applyNet net y j)) = (fun y => indBool (applyNet net y j)) := by
          funext y; cases applyNet net y j <;> rfl
        rw [hfun]; simp only [indBool, p, margBlock]; grind
      · have hfun : (fun y => indBool (true != applyNet net y j)) = (fun y => 1 - indBool (applyNet net y j)) := by
          funext y; cases applyNet net y j <;> simp [indBool] <;> grind
        rw [hfun]; unfold expBlock; rw [expBlockAt_sub, expBlockAt_const]
        simp only [indBool, p, margBlock, expBlock]; grind
    change _ = expBlockAt bs (fun _ => false) _
    rw [expBlockAt_congr bs _ _ _ h1]
    rw [expBlockAt_add, expBlockAt_congr bs _ (fun x => indBool (applyNet net x j) * (1 - p j))
        (fun x => (1 - p j) * indBool (applyNet net x j)) (fun _ => by grind),
        expBlockAt_mul_left,
        expBlockAt_congr bs _ (fun x => (1 - indBool (applyNet net x j)) * p j)
        (fun x => p j * (1 - indBool (applyNet net x j))) (fun _ => by grind),
        expBlockAt_mul_left, expBlockAt_sub, expBlockAt_const]
    simp only [p, margBlock, expBlock]; grind
  -- Apply two-copy Jensen: `D^2 ≤ E_X[E_Y[hamming(X, Y)^2]] = E_X[E_Y[(K(X) - K(Y))^2]]`
  have hD_sq : D * D ≤ expBlock bs (fun x => expBlock bs (fun y =>
      ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat)))) := by
    rw [hD_eq]
    have h1 := expBlockAt_sq_le bs (fun _ => false)
      (fun x => expBlock bs (fun y => sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j))))
    have h2 : expBlock bs (fun x =>
        expBlock bs (fun y => sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j))) *
        expBlock bs (fun y => sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)))) ≤
        expBlock bs (fun x => expBlock bs (fun y =>
          sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)) *
          sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)))) :=
      expBlockAt_mono bs _ _ _ fun x => expBlockAt_sq_le bs (fun _ => false) _
    have h3 : expBlock bs (fun x => expBlock bs (fun y =>
        sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)) *
        sumFinRat (fun j => indBool (applyNet net x j != applyNet net y j)))) =
        expBlock bs (fun x => expBlock bs (fun y =>
          ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat)))) := by
      apply expBlockAt_congr; intro x; apply expBlockAt_congr; intro y
      rw [sorted_hamming_sq (hsort x) (hsort y), countOnes_applyNet, countOnes_applyNet]
    unfold expBlock at h1 h2 h3 ⊢
    exact Rat.le_trans h1 (Rat.le_trans h2 (by rw [h3]; exact Rat.le_refl))
  -- Evaluate `E_X[E_Y[(K(X) - K(Y))^2]] = 2 * E[(K - n/2)^2] ≤ (3/4) * n`
  let Z : (Fin n → Bool) → Rat := fun z => sumListRat (fun w => indBool (z w) - 1 / 2) (allWires bs)
  have hZ_eq : ∀ z, Z z = (countOnes z : Rat) - (n : Rat) / 2 := by
    intro z
    simp only [Z, sumListRat_perm_fin (allWires bs) hval hcov, sumFinRat_sub,
               ← countOnes_eq_sumFinRat, sumFinRat_const]
    grind
  have ⟨hZ_mean, hZ_var⟩ := expBlockAt_centered_moments bs hval (fun _ => false)
  rw [hlen] at hZ_var
  have hKdiff : expBlock bs (fun x => expBlock bs (fun y =>
      ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat)))) =
      2 * expBlock bs (fun z => Z z * Z z) := by
    have hinner : ∀ x, expBlock bs (fun y =>
        ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat))) =
        Z x * Z x + expBlock bs (fun y => Z y * Z y) := by
      intro x
      have hfun : (fun y => ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat))) =
          (fun y => Z x * Z x - (2 * Z x) * Z y + Z y * Z y) := by
        funext y; rw [hZ_eq x, hZ_eq y]; grind
      unfold expBlock
      rw [hfun, expBlockAt_add, expBlockAt_sub, expBlockAt_const, expBlockAt_mul_left, hZ_mean]
      grind
    rw [show expBlock bs (fun x => expBlock bs (fun y =>
          ((countOnes x : Rat) - (countOnes y : Rat)) * ((countOnes x : Rat) - (countOnes y : Rat)))) =
        expBlock bs (fun x => Z x * Z x + expBlock bs (fun y => Z y * Z y)) from
        expBlockAt_congr bs _ _ _ hinner]
    unfold expBlock
    rw [expBlockAt_add, expBlockAt_const]
    grind
  have hD_nn : 0 ≤ D := by
    have := sumFinRat_mono (fun _ => 0) (fun j => 2 * p j * (1 - p j)) fun j => by
      have hp := margBlock_bounds bs (fun x => applyNet net x j)
      exact rat_mul_nonneg (rat_mul_nonneg (by decide) hp.1) (by grind)
    rwa [sumFinRat_const, Rat.mul_zero] at this
  have hS_sq : Sout * Sout ≤ 64 * (D * D) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hS_le hS_nn
    have h2 := Rat.mul_le_mul_of_nonneg_left hS_le (show 0 ≤ 8 * D by grind)
    grind
  have hD_bd : D * D ≤ (3 / 4 : Rat) * (n : Rat) := by
    rw [hKdiff] at hD_sq
    unfold expBlock at hD_sq
    grind
  grind

/-- **Single-Pass Collision Lower Bound** (for ALL `n : Nat`, ALL sorting networks `net`, and ALL `t > 0`):
    `E_{X ~ μ(net)}[collisions(net, X)] ≥ V_fresh * n - (24 * n / t + t / 2)`. -/
theorem single_pass_bound {n : Nat} (net : Net n) (hsort : Sorts n net) {t : Rat} (ht : 0 < t) :
    V_fresh * (n : Rat) - (24 * (n : Rat) / t + t / 2) ≤
    expBlock (buildBlocks net) (fun x => (collisions net x : Rat)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hnn : 0 ≤ expBlock (buildBlocks net) (fun x => (collisions net x : Rat)) :=
      expBlockAt_nonneg _ _ _ fun x => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]; grind
  by_cases hn1 : n = 1
  · subst hn1
    have hnn : 0 ≤ expBlock (buildBlocks net) (fun x => (collisions net x : Rat)) :=
      expBlockAt_nonneg _ _ _ fun x => Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1]
    have hsq : 0 ≤ (t - 6) * (t - 6) := rat_sq_nonneg (t - 6)
    have hdiv := rat_div_nonneg (show 0 ≤ (t - 6) * (t - 6) + 12 by grind) (show 0 < 2 * t by grind)
    have hid : ((t - 6) * (t - 6) + 12) / (2 * t) = 24 / t + t / 2 - 6 := by
      apply rat_mul_right_cancel (show 2 * t ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have ht1 : (24 / t) * t = 24 := Rat.div_mul_cancel (by grind)
      have h2 : (24 / t + t / 2 - 6) * (2 * t) = 2 * ((24 / t) * t) + t * t - 12 * t := by grind
      rw [h2, ht1]; grind
    have hV6 : V_fresh ≤ 6 := by unfold V_fresh; grind
    rw [hid] at hdiv; grind
  · -- `n ≥ 2`: every wire is touched by `net`!
    have hn2 : 2 ≤ n := by omega
    let bs := buildBlocks net
    have hval : ValidBlocks bs := (buildBlocks_spec net).1
    have hinv_init : StateInv (n := n) (fun _ => false) id :=
      ⟨fun i _ _ hxy hi => hxy i hi, fun _ _ _ => rfl, fun _ h => by cases h⟩
    have hsub : ∀ b ∈ (pairScanWithSeen net (fun _ => false)).1, b ∈ bs := fun b hb =>
      List.mem_append_left _ hb
    have htel := potential_telescope bs hval net (fun _ => false) id hinv_init hsub
    dsimp only [id] at htel
    have hstart : statePotential bs (fun _ => false) id = V_fresh * (n : Rat) := by
      unfold statePotential; simp only [Bool.false_eq_true, ↓reduceIte, sumFinRat_const]; grind
    have htouch := sorts_touches_all hn2 net hsort
    have hend : statePotential bs (pairScanWithSeen net (fun _ => false)).2 (fun x => applyNet net x) =
        sumFinRat (fun j => h (margBlock bs (fun x => applyNet net x j))) := by
      unfold statePotential
      exact sumFinRat_congr _ _ fun j => by simp [htouch j]
    rw [hstart, hend] at htel
    let Sout := sumFinRat (fun j => h (margBlock bs (fun x => applyNet net x j)))
    have hsq_bd : Sout * Sout ≤ 48 * (n : Rat) := output_potential_sq_le net hsort
    -- AM-GM: `Sout ≤ 24 * n / t + t / 2` (from `0 ≤ (Sout - t)^2`)
    have hamgm : Sout ≤ 24 * (n : Rat) / t + t / 2 := by
      have hsq := rat_sq_nonneg (Sout - t)
      have h2t : 0 < 2 * t := by grind
      have hdiv := rat_div_nonneg (show 0 ≤ 48 * (n : Rat) + t * t - 2 * t * Sout by grind) h2t
      have hid : (48 * (n : Rat) + t * t - 2 * t * Sout) / (2 * t) = 24 * (n : Rat) / t + t / 2 - Sout := by
        apply rat_mul_right_cancel (show 2 * t ≠ 0 by grind)
        rw [Rat.div_mul_cancel (by grind)]
        have ht1 : (24 * (n : Rat) / t) * t = 24 * (n : Rat) := Rat.div_mul_cancel (by grind)
        have h2 : (24 * (n : Rat) / t + t / 2 - Sout) * (2 * t) =
            2 * ((24 * (n : Rat) / t) * t) + t * t - 2 * t * Sout := by grind
        rw [h2, ht1]; grind
      rw [hid] at hdiv; grind
    grind

/-! ### Part 5: Red–Blue Splitting (Binomial Pruning) -/

def swapFin {n : Nat} (a b w : Fin n) : Fin n :=
  if w = a then b else if w = b then a else w

theorem swapFin_involutive {n : Nat} (a b w : Fin n) : swapFin a b (swapFin a b w) = w := by
  unfold swapFin; grind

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
    intro i; simp only [relabelNet, applyNet]; rw [ih]; congr 1; funext j
    simp only [CE.applyBool]
    have hinj : ∀ a b : Fin k, π a = π b ↔ a = b := fun a b =>
      ⟨fun h => by rw [← h1 a, ← h1 b, h], fun h => by rw [h]⟩
    simp only [hinj]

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
  | nil => exact ⟨hinj, rfl, by simp [collisions], fun _ => rfl, fun _ => rfl⟩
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
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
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
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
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
      have := this (List.finRange n); rwa [List.length_finRange] at this
    intro l; induction l with
    | nil => simp
    | cons z zs ih => simp only [List.foldr_cons, List.length_cons]; cases x z <;> simp <;> omega
  have hmono0 : ∀ a b, a ≤ b → b ≤ n → cnt0 a ≤ cnt0 b := by
    intro a b hab hbn; induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega); have hs := (hstep k (by omega)).1; omega
  have hmono1 : ∀ a b, a ≤ b → b ≤ n → cnt1 a ≤ cnt1 b := by
    intro a b hab hbn; induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega); have hs := (hstep k (by omega)).2; omega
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

theorem fin_inj_bijective {k : Nat} (f : Fin k → Fin k) (hinj : ∀ a b, f a = f b → a = b) :
    ∃ inv : Fin k → Fin k, (∀ i, inv (f i) = i) ∧ (∀ i, f (inv i) = i) := by
  have hnodup_map : ∀ (l : List (Fin k)), l.Nodup → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as iha =>
      intro hnd; rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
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
  exact ⟨inv, fun x => hinj _ _ (Classical.choose_spec (hsurj (f x))), fun y => Classical.choose_spec (hsurj y)⟩

theorem binomial_pruning {n : Nat} (net : Net n) (hsort : Sorts n net) (x : Fin n → Bool) :
    ∃ (net0 : Net (n - countOnes x)) (net1 : Net (countOnes x)),
      Sorts (n - countOnes x) net0 ∧ Sorts (countOnes x) net1 ∧
      net0.length + net1.length + collisions net x = net.length := by
  let k1 := countOnes x
  let k0 := n - k1
  have hk1_le : k1 ≤ n := countOnes_le x
  obtain ⟨tag, hinj, hcol⟩ := mkInitTag x
  have hspec := splitNet_spec net tag hinj
  rcases hsplit : splitNet net tag with ⟨n0, n1, tag'⟩
  rw [hsplit] at hspec
  rcases hspec with ⟨hinj', htc, hlen, hsim0, hsim1⟩
  rw [hcol] at htc hlen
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
  refine ⟨relabelNet π0 n0, relabelNet π1 n1, ?_, ?_, ?_⟩
  · intro u0 j1 j2 hj h1
    have h1' : applyNet n0 (fun i => u0 (π0 i)) (f0 j1) = true := by
      have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j1)
      rw [hπ0_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n0 (fun i => u0 (π0 i)) (f0 j2) = true := by
      have hnet_sort := hsort (lift0 tag (fun i => u0 (π0 i))) ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hj
      rw [hsim0] at hnet_sort; simp only [lift0, hf0_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j2)
    rwa [hπ0_1 j2, h2'] at this
  · intro u1 j1 j2 hj h1
    have h1' : applyNet n1 (fun i => u1 (π1 i)) (f1 j1) = true := by
      have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j1)
      rw [hπ1_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n1 (fun i => u1 (π1 i)) (f1 j2) = true := by
      have hnet_sort := hsort (lift1 tag (fun i => u1 (π1 i))) ⟨k0 + j1.val, by omega⟩ ⟨k0 + j2.val, by omega⟩
        (show k0 + j1.val ≤ k0 + j2.val from Nat.add_le_add_left hj k0)
      rw [hsim1] at hnet_sort; simp only [lift1, hf1_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j2)
    rwa [hπ1_1 j2, h2'] at this
  · rw [relabelNet_length, relabelNet_length]; exact hlen

/-! ### Part 6: Multi-Level Scale Induction and Pure-`Nat` Headline Theorems -/

def errA : List Rat → Rat
  | [] => 0
  | t :: ts => 24 / t + errA ts

def errB : List Rat → Rat
  | [] => 0
  | t :: ts => t / 2 + 2 * errB ts

/-- **Multi-Level Splitting Induction** (zero `sqrt`, zero `r34`, zero base tables):
    For any list `ts` of positive rational scales, any `n : Nat`, and any sorting network `net : Net n`:
    `|net| ≥ ts.length * V_fresh * n - (errA ts * n + errB ts)`. -/
theorem multi_level_bound (ts : List Rat) (hpos : ∀ t ∈ ts, 0 < t) :
    ∀ (n : Nat) (net : Net n), Sorts n net →
      (ts.length : Rat) * V_fresh * (n : Rat) - (errA ts * (n : Rat) + errB ts) ≤ (net.length : Rat) := by
  induction ts with
  | nil =>
    intro n net _
    simp only [List.length_nil, errA, errB]
    have hnn : (0 : Rat) ≤ (net.length : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]; grind
  | cons t ts ih =>
    intro n net hsort
    have ht : 0 < t := hpos t (List.mem_cons_self ..)
    have hts : ∀ s ∈ ts, 0 < s := fun s hs => hpos s (List.mem_cons_of_mem t hs)
    have hpw : ∀ x : Fin n → Bool,
        (collisions net x : Rat) + (ts.length : Rat) * V_fresh * (n : Rat) -
          (errA ts * (n : Rat) + 2 * errB ts) ≤ (net.length : Rat) := by
      intro x
      obtain ⟨net0, net1, hs0, hs1, hlen⟩ := binomial_pruning net hsort x
      have h0 := ih hts (n - countOnes x) net0 hs0
      have h1 := ih hts (countOnes x) net1 hs1
      have hsum_k : ((n - countOnes x : Nat) : Rat) + (countOnes x : Rat) = (n : Rat) := by
        rw [← Rat.natCast_add, Nat.sub_add_cancel (countOnes_le x)]
      have hlen_r : (net0.length : Rat) + (net1.length : Rat) + (collisions net x : Rat) = (net.length : Rat) := by
        rw [← Rat.natCast_add, ← Rat.natCast_add, hlen]
      have hcomb : ∀ A B k0 k1 n0 n1 c tot : Rat,
          k0 + k1 = (n : Rat) → n0 + n1 + c = tot →
          A * k0 - (B * k0 + errB ts) ≤ n0 →
          A * k1 - (B * k1 + errB ts) ≤ n1 →
          c + A * (n : Rat) - (B * (n : Rat) + 2 * errB ts) ≤ tot := by
        intro A B k0 k1 n0 n1 c tot hk hl ha hb
        rw [← hk, Rat.mul_add, Rat.mul_add]
        grind
      exact hcomb ((ts.length : Rat) * V_fresh) (errA ts) _ _ _ _ _ _ hsum_k hlen_r h0 h1
    have hexp := expBlockAt_mono (buildBlocks net) (fun _ => false) _ (fun _ => (net.length : Rat)) hpw
    rw [expBlockAt_const] at hexp
    have hsplit : expBlock (buildBlocks net) (fun x =>
        (collisions net x : Rat) + (ts.length : Rat) * V_fresh * (n : Rat) -
          (errA ts * (n : Rat) + 2 * errB ts)) =
        expBlock (buildBlocks net) (fun x => (collisions net x : Rat)) +
          (ts.length : Rat) * V_fresh * (n : Rat) -
          (errA ts * (n : Rat) + 2 * errB ts) := by
      unfold expBlock
      rw [expBlockAt_sub, expBlockAt_add, expBlockAt_const, expBlockAt_const]
    rw [show expBlockAt (buildBlocks net) (fun _ => false) _ = _ from hsplit] at hexp
    have hsp := single_pass_bound net hsort ht
    simp only [List.length_cons, Rat.natCast_add, errA, errB]
    have hdiv : 24 * (n : Rat) / t = (24 / t) * (n : Rat) := by rw [Rat.div_def, Rat.div_def]; grind
    rw [hdiv] at hsp
    grind

def scaleFor (j : Nat) : Rat :=
  (if j % 2 == 0 then (7 : Rat) else 10) * ((2 ^ (j / 2) : Nat) : Rat)

def mkScales : Nat → List Rat
  | 0 => []
  | k + 1 => scaleFor (k + 1) :: mkScales k

private theorem mkScales_length (m : Nat) : (mkScales m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [mkScales, ih]

private theorem scaleFor_pos (j : Nat) : 0 < scaleFor j := by
  unfold scaleFor
  have h2 : (0 : Rat) < ((2 ^ (j / 2) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  split
  · have := Rat.mul_lt_mul_of_pos_right (show (0 : Rat) < 7 by decide) h2; simpa using this
  · have := Rat.mul_lt_mul_of_pos_right (show (0 : Rat) < 10 by decide) h2; simpa using this

private theorem mkScales_pos (m : Nat) : ∀ t ∈ mkScales m, 0 < t := by
  induction m with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
    · exact scaleFor_pos (k + 1)
    · exact ih t ht'

private theorem errB_nonneg (ts : List Rat) (hpos : ∀ t ∈ ts, 0 < t) : 0 ≤ errB ts := by
  induction ts with
  | nil => simp [errB]
  | cons t ts ih =>
    have ht := hpos t (List.mem_cons_self ..)
    have hts := ih fun s hs => hpos s (List.mem_cons_of_mem t hs)
    simp only [errB]; grind

/-- Exact closed form for the geometric scale error:
    `errA (mkScales m) + errB (mkScales m) / 2^m ≤ 1171 / 70` for all `m : Nat`. -/
private theorem mkScales_err_exact (m : Nat) :
    errA (mkScales m) + errB (mkScales m) / ((2 ^ m : Nat) : Rat) =
    if m % 2 = 0 then (1171 / 70 : Rat) - (1171 / 70 : Rat) / ((2 ^ (m / 2) : Nat) : Rat)
    else (1171 / 70 : Rat) - (828 / 70 : Rat) / ((2 ^ (m / 2) : Nat) : Rat) := by
  induction m with
  | zero => simp [mkScales, errA, errB]; grind
  | succ k ih =>
    simp only [mkScales, errA, errB]
    have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
    have h2k_ne : ((2 ^ k : Nat) : Rat) ≠ 0 := by grind
    have h2q_pos : (0 : Rat) < ((2 ^ (k / 2) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
    have h2q_ne : ((2 ^ (k / 2) : Nat) : Rat) ≠ 0 := by grind
    have hpow_succ : ((2 ^ (k + 1) : Nat) : Rat) = 2 * ((2 ^ k : Nat) : Rat) := by
      rw [Nat.pow_succ, Rat.natCast_mul]; grind
    have hsplitB : (scaleFor (k + 1) / 2 + 2 * errB (mkScales k)) / ((2 ^ (k + 1) : Nat) : Rat) =
        scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat)) + errB (mkScales k) / ((2 ^ k : Nat) : Rat) := by
      rw [hpow_succ]
      apply rat_mul_right_cancel (show 2 * ((2 ^ k : Nat) : Rat) ≠ 0 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      have h1 : (scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat))) * (4 * ((2 ^ k : Nat) : Rat)) = scaleFor (k + 1) :=
        Rat.div_mul_cancel (by grind)
      have h2 : (errB (mkScales k) / ((2 ^ k : Nat) : Rat)) * ((2 ^ k : Nat) : Rat) = errB (mkScales k) :=
        Rat.div_mul_cancel h2k_ne
      have h3 : (scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat)) + errB (mkScales k) / ((2 ^ k : Nat) : Rat)) *
          (2 * ((2 ^ k : Nat) : Rat)) =
          ((scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat))) * (4 * ((2 ^ k : Nat) : Rat))) / 2 +
          2 * ((errB (mkScales k) / ((2 ^ k : Nat) : Rat)) * ((2 ^ k : Nat) : Rat)) := by grind
      rw [h3, h1, h2]
    rw [hsplitB]
    have hrearr : 24 / scaleFor (k + 1) + errA (mkScales k) +
        (scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat)) + errB (mkScales k) / ((2 ^ k : Nat) : Rat)) =
        (24 / scaleFor (k + 1) + scaleFor (k + 1) / (4 * ((2 ^ k : Nat) : Rat))) +
        (errA (mkScales k) + errB (mkScales k) / ((2 ^ k : Nat) : Rat)) := by grind
    rw [hrearr, ih]
    by_cases hkeven : k % 2 = 0
    · -- `k = 2q`, `k + 1 = 2q + 1`: `scaleFor (k + 1) = 10 * 2^q`
      have hkp1_odd : ¬((k + 1) % 2 = 0) := by omega
      have hdiv_eq : (k + 1) / 2 = k / 2 := by omega
      have hpow_k : ((2 ^ k : Nat) : Rat) = ((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat) := by
        have hnat : 2 ^ k = 2 ^ (k / 2) * 2 ^ (k / 2) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hnat, Rat.natCast_mul]
      have hsc : scaleFor (k + 1) = 10 * ((2 ^ (k / 2) : Nat) : Rat) := by
        unfold scaleFor
        have hbeq : ((k + 1) % 2 == 0) = false := beq_false_of_ne hkp1_odd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hdiv_eq]
      simp only [hkeven, hkp1_odd, ↓reduceIte, hdiv_eq]
      rw [hsc, hpow_k]
      have hterm : 24 / (10 * ((2 ^ (k / 2) : Nat) : Rat)) +
          10 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))) =
          (49 / 10 : Rat) / ((2 ^ (k / 2) : Nat) : Rat) := by
        apply rat_mul_right_cancel h2q_ne
        rw [Rat.div_mul_cancel h2q_ne]
        have ha : (24 / (10 * ((2 ^ (k / 2) : Nat) : Rat))) * (10 * ((2 ^ (k / 2) : Nat) : Rat)) = 24 :=
          Rat.div_mul_cancel (by grind)
        have hden_ne : 4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)) ≠ 0 := by
          have := Rat.mul_lt_mul_of_pos_right h2q_pos h2q_pos; simp at this; grind
        have hb : (10 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) *
            (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))) = 10 * ((2 ^ (k / 2) : Nat) : Rat) :=
          Rat.div_mul_cancel hden_ne
        have h1 : (24 / (10 * ((2 ^ (k / 2) : Nat) : Rat))) * ((2 ^ (k / 2) : Nat) : Rat) = 24 / 10 := by
          apply rat_mul_right_cancel (show (10 : Rat) ≠ 0 by decide); grind
        have h2 : (10 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) *
            ((2 ^ (k / 2) : Nat) : Rat) = 10 / 4 := by
          apply rat_mul_right_cancel (show 4 * ((2 ^ (k / 2) : Nat) : Rat) ≠ 0 by grind)
          have hl : (10 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) *
              ((2 ^ (k / 2) : Nat) : Rat) * (4 * ((2 ^ (k / 2) : Nat) : Rat)) =
              (10 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) *
              (4 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))) := by grind
          rw [hl, hb]; grind
        rw [Rat.add_mul, h1, h2]; grind
      rw [hterm]
      have hcomb : ∀ x : Rat, (49 / 10 : Rat) / x + ((1171 / 70 : Rat) - (1171 / 70 : Rat) / x) =
          (1171 / 70 : Rat) - (828 / 70 : Rat) / x := by
        intro x; simp only [Rat.div_def]; grind
      exact hcomb _
    · -- `k = 2q + 1`, `k + 1 = 2(q + 1)`: `scaleFor (k + 1) = 7 * 2^(q + 1)`
      have hkp1_even : (k + 1) % 2 = 0 := by omega
      have hdiv_succ : (k + 1) / 2 = k / 2 + 1 := by omega
      have h2qp1 : ((2 ^ ((k + 1) / 2) : Nat) : Rat) = 2 * ((2 ^ (k / 2) : Nat) : Rat) := by
        rw [hdiv_succ, Nat.pow_succ, Rat.natCast_mul]; grind
      have hpow_k : ((2 ^ k : Nat) : Rat) = 2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)) := by
        have hnat : 2 ^ k = 2 * (2 ^ (k / 2) * 2 ^ (k / 2)) := by
          rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
        rw [hnat, Rat.natCast_mul, Rat.natCast_mul]; grind
      have hsc : scaleFor (k + 1) = 14 * ((2 ^ (k / 2) : Nat) : Rat) := by
        unfold scaleFor
        have hbeq : ((k + 1) % 2 == 0) = true := beq_iff_eq.mpr hkp1_even
        simp only [hbeq, ↓reduceIte, h2qp1]; grind
      simp only [hkeven, hkp1_even, ↓reduceIte]
      rw [hsc, hpow_k, h2qp1]
      have hterm : 24 / (14 * ((2 ^ (k / 2) : Nat) : Rat)) +
          14 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) =
          (97 / 28 : Rat) / ((2 ^ (k / 2) : Nat) : Rat) := by
        apply rat_mul_right_cancel h2q_ne
        rw [Rat.div_mul_cancel h2q_ne]
        have ha : (24 / (14 * ((2 ^ (k / 2) : Nat) : Rat))) * (14 * ((2 ^ (k / 2) : Nat) : Rat)) = 24 :=
          Rat.div_mul_cancel (by grind)
        have hden_ne : 4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))) ≠ 0 := by
          have := Rat.mul_lt_mul_of_pos_right h2q_pos h2q_pos; simp at this; grind
        have hb : (14 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))))) *
            (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) = 14 * ((2 ^ (k / 2) : Nat) : Rat) :=
          Rat.div_mul_cancel hden_ne
        have h1 : (24 / (14 * ((2 ^ (k / 2) : Nat) : Rat))) * ((2 ^ (k / 2) : Nat) : Rat) = 24 / 14 := by
          apply rat_mul_right_cancel (show (14 : Rat) ≠ 0 by decide); grind
        have h2 : (14 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))))) *
            ((2 ^ (k / 2) : Nat) : Rat) = 14 / 8 := by
          apply rat_mul_right_cancel (show 8 * ((2 ^ (k / 2) : Nat) : Rat) ≠ 0 by grind)
          have hl : (14 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))))) *
              ((2 ^ (k / 2) : Nat) : Rat) * (8 * ((2 ^ (k / 2) : Nat) : Rat)) =
              (14 * ((2 ^ (k / 2) : Nat) : Rat) / (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat))))) *
              (4 * (2 * (((2 ^ (k / 2) : Nat) : Rat) * ((2 ^ (k / 2) : Nat) : Rat)))) := by grind
          rw [hl, hb]; grind
        rw [Rat.add_mul, h1, h2]; grind
      rw [hterm]
      have hcomb : ∀ x : Rat, x ≠ 0 →
          (97 / 28 : Rat) / x + ((1171 / 70 : Rat) - (828 / 70 : Rat) / x) =
          (1171 / 70 : Rat) - (1171 / 70 : Rat) / (2 * x) := by
        intro x hx
        have hinv : (2 * x)⁻¹ = (1 / 2 : Rat) * x⁻¹ := by
          apply rat_mul_right_cancel (show 2 * x ≠ 0 by grind)
          rw [Rat.inv_mul_cancel _ (by grind)]
          have : (1 / 2 : Rat) * x⁻¹ * (2 * x) = x⁻¹ * x := by grind
          rw [this, Rat.inv_mul_cancel _ hx]
        simp only [Rat.div_def, hinv]; grind
      exact hcomb _ h2q_ne

private theorem mkScales_err_le (m : Nat) :
    errA (mkScales m) + errB (mkScales m) / ((2 ^ m : Nat) : Rat) ≤ 8364500 / 500000 := by
  rw [mkScales_err_exact]
  have h2q_pos : (0 : Rat) < ((2 ^ (m / 2) : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  split
  · have hnn := rat_div_nonneg (show (0 : Rat) ≤ 1171 / 70 by grind) h2q_pos
    have hlt : (1171 / 70 : Rat) ≤ 8364500 / 500000 := by grind
    grind
  · have hnn := rat_div_nonneg (show (0 : Rat) ≤ 828 / 70 by grind) h2q_pos
    have hlt : (1171 / 70 : Rat) ≤ 8364500 / 500000 := by grind
    grind

/-- **Headline Theorem 1 (All `n ≥ 1`, pure `Nat` statement):**
    For every `n, m : Nat` with `2 ^ m ≤ n` and every `n`-wire sorting network `net`,
    `635447 * m * n ≤ 500000 * net.length + 8364500 * n`,
    i.e., `|net| ≥ 1.270894 * n * ⌊log₂ n⌋ - 16.729 * n ≥ 1.270894 * n * log₂ n - 18 * n`. -/
theorem sort_lower_bound_all_n (n m : Nat) (hmn : 2 ^ m ≤ n) (net : Net n) (hsort : Sorts n net) :
    635447 * m * n ≤ 500000 * net.length + 8364500 * n := by
  have hml := multi_level_bound (mkScales m) (mkScales_pos m) n net hsort
  rw [mkScales_length] at hml
  have h2m_pos : (0 : Rat) < ((2 ^ m : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  have h2m_le : ((2 ^ m : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hmn
  have hB_nn : 0 ≤ errB (mkScales m) := errB_nonneg (mkScales m) (mkScales_pos m)
  have hB_le : errB (mkScales m) ≤ (errB (mkScales m) / ((2 ^ m : Nat) : Rat)) * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h2m_le (rat_div_nonneg hB_nn h2m_pos)
    rwa [Rat.div_mul_cancel (by grind)] at h1
  have herr := mkScales_err_le m
  have hn_nn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  have herr_n : (errA (mkScales m) + errB (mkScales m) / ((2 ^ m : Nat) : Rat)) * (n : Rat) ≤
      (8364500 / 500000 : Rat) * (n : Rat) := by
    have := rat_mul_nonneg (show 0 ≤ (8364500 / 500000 : Rat) - (errA (mkScales m) + errB (mkScales m) / ((2 ^ m : Nat) : Rat)) by grind) hn_nn
    grind
  have hrat_bd : (m : Rat) * V_fresh * (n : Rat) - (8364500 / 500000 : Rat) * (n : Rat) ≤ (net.length : Rat) := by
    grind
  unfold V_fresh at hrat_bd
  have h500 : ((635447 * m * n : Nat) : Rat) ≤ ((500000 * net.length + 8364500 * n : Nat) : Rat) := by
    simp only [Rat.natCast_add, Rat.natCast_mul]
    grind
  exact Rat.natCast_le_natCast.mp h500

/-- **Headline Theorem 2 (Powers of two, pure `Nat` statement):**
    For every `m : Nat` and every `(2^m)`-wire sorting network `net`,
    `635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m`,
    i.e., `S(2^m) ≥ 1.270894 * N * log₂ N - 16.729 * N` for `N = 2^m`. -/
theorem sort_lower_bound_pow2 (m : Nat) (net : Net (2 ^ m)) (hsort : Sorts (2 ^ m) net) :
    635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m :=
  sort_lower_bound_all_n (2 ^ m) m (Nat.le_refl _) net hsort

end ButterflyBarrierLB
