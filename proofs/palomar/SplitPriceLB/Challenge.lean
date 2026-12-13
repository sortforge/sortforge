module

/-!
# Palomar Challenge: `SplitPriceLB`

Trusted statement surface for the unconditional `1.4 n log₂ n - O(n)` sorting-network
size lower bound (`proofs/SplitPriceSort.lean`, wrapping `proofs/SplitPriceLB.lean`).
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

/-- **Single-Pass Collision Theorem:** For all sufficiently large `n ≥ n₀` and every
    sorting network `net` on `n` wires, there exists a binary input `x` incurring at least
    `(7/5) * n` cross-cut (`0`-`1`) collisions. -/
theorem single_pass_1400 :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 7 * n ≤ 5 * collisions net x := by
  sorry

/-- **Headline Theorem 1 (All `n`, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `n, m : Nat` with
    `2 ^ m ≤ n` and every `n`-wire sorting network `net`,
    `7 * m * n ≤ 5 * net.length + C * n`, i.e., `|net| ≥ 1.4 * n * ⌊log₂ n⌋ - O(n)`. -/
theorem split_price_lower_bound_all_n :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      7 * m * n ≤ 5 * net.length + C * n := by
  sorry

/-- **Headline Theorem 2 (Powers of two, pure `Nat` statement):**
    There exists a universal constant `C : Nat` such that for every `m : Nat` and every
    `(2^m)`-wire sorting network `net`,
    `7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m`, i.e., `S(2^m) ≥ 1.4 * N * log₂ N - O(N)`. -/
theorem split_price_lower_bound_pow2 :
    ∃ C : Nat, ∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net →
      7 * m * 2 ^ m ≤ 5 * net.length + C * 2 ^ m := by
  sorry

end SplitPriceSort

end
