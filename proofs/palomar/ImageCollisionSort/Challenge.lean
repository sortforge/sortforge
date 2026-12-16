module

/-!
# Palomar Challenge: `ImageCollisionSort`

Trusted statement surface for the unconditional `6.927805 N log₂ N + O(N)` sorting-network
size upper bound for all `N ≥ 1` (`proofs/ImageCollisionSortExport.lean`, wrapping
`proofs/ImageCollisionSort.lean`, `proofs/ImageCollision.lean`, `proofs/ReserveLiftTransfer.lean`,
and `proofs/PolarSweep.lean`).

Zero external imports (pure core Lean 4.35.0, zero unproven hypotheses).
-/

@[expose] public section

namespace ImageCollisionSortExport

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w =>
    if w = a then (v a && v b)
    else if w = b then (v a || v b)
    else v w

/-- Apply a list of compare-exchange gates sequentially from left to right. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- A Boolean wire array `v` is sorted (non-decreasing) on `[0, N)`. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard sorting network on `N` wires: every gate satisfies `0 ≤ a < b < N`
    and the network sorts every Boolean input vector `v : Nat → Bool` on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
  ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- Fuel-bounded auxiliary for `⌈log₂ n⌉`. -/
def log2CeilAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2CeilAux fuel ((n + 1) / 2)

/-- Exact ceiling base-2 logarithm `⌈log₂ n⌉` (with `log2Ceil 0 = log2Ceil 1 = 0`). -/
def log2Ceil (n : Nat) : Nat := log2CeilAux n n

/-! ### Unconditional `6.927805 N log₂ N + O(N)` Sorting-Network Upper Bounds -/

/-- **Unconditional All-`N` Headline Theorem (`6.927805 N log₂ N + O(N)`):**
    There exists a universal constant `C : Nat` such that for every `N ≥ 1`, there exists
    a standard comparator sorting network `net` on `N` wires with
    `1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N` (zero unproven hypotheses). -/
theorem exists_unconditional_6927805_nlogn_sort :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N := by
  sorry

/-- **Unconditional Power-of-Two Corollary (`N = 2^m`):**
    There exists a universal constant `C : Nat` such that for every `m : Nat`, there exists
    a standard comparator sorting network `net` on `2^m` wires with
    `1000000 * net.length ≤ 6927805 * m * 2 ^ m + C * 2 ^ m`. -/
theorem exists_unconditional_6927805_pow2 :
    ∃ C : Nat, ∀ m : Nat,
      ∃ net : List (Nat × Nat),
        IsSortingNet (2 ^ m) net ∧
        1000000 * net.length ≤ 6927805 * m * 2 ^ m + C * 2 ^ m := by
  sorry

end ImageCollisionSortExport

end
