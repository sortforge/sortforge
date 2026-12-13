module

import SplitPriceLB

/-!
# Palomar Export Surface for `SplitPriceLB`

Zero-import-interface wrapper around `SplitPriceLB`, exposing the self-contained
comparator-network definitions (`CE`, `Net`, `CE.applyBool`, `applyNet`, `IsSorted`,
`Sorts`, `collisions`) and the three headline `1.4 n log₂ n` lower-bound theorems
verbatim against `proofs/palomar/SplitPriceLB/Challenge.lean`.
-/

@[expose] public section

namespace SplitPriceSort

/-- A directed comparator putting `min` on `lo` and `max` on `hi`. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

/-- A finite comparator network on `n` wires. -/
abbrev Net (n : Nat) := List (CE n)

/-- Action of a single comparator `c` on a Boolean wire vector `v : Fin n → Bool`. -/
def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

/-- Apply a comparator network sequentially from left to right. -/
def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

/-- A Boolean wire vector `v` is sorted (non-decreasing). -/
def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

/-- A comparator network `net` sorts all `2^n` Boolean input vectors on `n` wires. -/
def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

/-- Number of `0`-`1` cross-cut comparators (collisions) encountered on binary input `v`. -/
def collisions {n : Nat} : Net n → (Fin n → Bool) → Nat
  | [], _ => 0
  | c :: cs, v => (if v c.lo ≠ v c.hi then 1 else 0) + collisions cs (c.applyBool v)

private def toBNet {n : Nat} (net : Net n) : ButterflyBarrierLB.Net n :=
  net.map fun c => ⟨c.lo, c.hi⟩

private theorem toBNet_length {n : Nat} (net : Net n) : (toBNet net).length = net.length := by
  simp [toBNet]

private theorem applyNet_toBNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    ButterflyBarrierLB.applyNet (toBNet net) v = applyNet net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyBool v)

private theorem collisions_toBNet {n : Nat} (net : Net n) (v : Fin n → Bool) :
    ButterflyBarrierLB.collisions (toBNet net) v = collisions net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [toBNet, List.map_cons, ButterflyBarrierLB.collisions, collisions]
    exact congrArg _ (ih (c.applyBool v))

private theorem sorts_toBNet {n : Nat} {net : Net n} (h : Sorts n net) :
    ButterflyBarrierLB.Sorts n (toBNet net) := by
  intro v i j hij hi
  rw [applyNet_toBNet] at hi ⊢
  exact h v i j hij hi

/-- **Single-Pass Collision Theorem:** For all sufficiently large `n ≥ n₀` and every
    sorting network `net` on `n` wires, there exists a binary input `x` incurring at least
    `(7/5) * n` cross-cut (`0`-`1`) collisions. -/
theorem single_pass_1400 :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 7 * n ≤ 5 * collisions net x := by
  obtain ⟨n0, h⟩ := SplitPriceLB.single_pass_1400
  refine ⟨n0, fun n hn net hsort => ?_⟩
  obtain ⟨x, hx⟩ := h n hn (toBNet net) (sorts_toBNet hsort)
  exact ⟨x, by rwa [collisions_toBNet] at hx⟩

/-- **Headline Theorem 1 (All `n`, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `n, m : Nat` with
    `2 ^ m ≤ n` and every `n`-wire sorting network `net`,
    `7 * m * n ≤ 5 * net.length + C * n`, i.e., `|net| ≥ 1.4 * n * ⌊log₂ n⌋ - O(n)`. -/
theorem split_price_lower_bound_all_n :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      7 * m * n ≤ 5 * net.length + C * n := by
  obtain ⟨C, h⟩ := SplitPriceLB.split_price_lower_bound_all_n
  refine ⟨C, fun n m hmn net hsort => ?_⟩
  have h1 := h n m hmn (toBNet net) (sorts_toBNet hsort)
  rwa [toBNet_length] at h1

/-- **Headline Theorem 2 (Powers of two, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `m : Nat` and every
    `(2^m)`-wire sorting network `net`,
    `7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m`, i.e., `S(2^m) ≥ 1.4 * N * log₂ N - O(N)`. -/
theorem split_price_lower_bound_pow2 :
    ∃ C : Nat, ∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net →
      7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m := by
  obtain ⟨C, h⟩ := SplitPriceLB.split_price_lower_bound_pow2
  refine ⟨C, fun m net hsort => ?_⟩
  have h1 := h m (toBNet net) (sorts_toBNet hsort)
  rwa [toBNet_length] at h1

end SplitPriceSort

end
