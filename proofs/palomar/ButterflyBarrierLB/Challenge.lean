module

/-!
# Palomar Challenge: `ButterflyBarrierLB`

Trusted statement surface for `ButterflyBarrierLB` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/ButterflyBarrierLB.lean` verbatim.

Zero external imports (pure core Lean 4.35.0). Establishes an unconditional
`1.270894 n log2 n - 18 n` comparator-count lower bound for all sorting networks
(for all `n ≥ 1`, and specialized to powers of two `N = 2^m`), strictly improving
the `(1.12 - o(1)) n log2 n` bound and `1.266435 n log2 n` butterfly barrier of
Kahalé–Leighton–Ma–Plaxton–Suel–Szemerédi (STOC 1995):
1. `sort_lower_bound_all_n`:
   `∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net → 635447 * m * n ≤ 500000 * net.length + 8364500 * n`.
2. `sort_lower_bound_pow2`:
   `∀ m : Nat, ∀ net : Net (2 ^ m), Sorts (2 ^ m) net → 635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m`.
-/

@[expose] public section

namespace ButterflyBarrierLB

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

/-- **Headline Theorem 1 (All `n ≥ 1`, pure `Nat` statement):**
    For every `n, m : Nat` with `2 ^ m ≤ n` and every `n`-wire sorting network `net`,
    `635447 * m * n ≤ 500000 * net.length + 8364500 * n`
    (equivalently `|net| ≥ 1.270894 * n * m - 16.729 * n`, and for `m = ⌊log₂ n⌋`,
    `|net| ≥ 1.270894 * n * log₂ n - 18 * n`). -/
theorem sort_lower_bound_all_n (n m : Nat) (hmn : 2 ^ m ≤ n) (net : Net n) (hsort : Sorts n net) :
    635447 * m * n ≤ 500000 * net.length + 8364500 * n := by
  sorry

/-- **Headline Theorem 2 (Powers of two, pure `Nat` statement):**
    For every `m : Nat` and every `(2^m)`-wire sorting network `net`,
    `635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m`
    (equivalently `|net| ≥ 1.270894 * N * log₂ N - 16.729 * N` for `N = 2^m`). -/
theorem sort_lower_bound_pow2 (m : Nat) (net : Net (2 ^ m)) (hsort : Sorts (2 ^ m) net) :
    635447 * m * 2 ^ m ≤ 500000 * net.length + 8364500 * 2 ^ m := by
  sorry

end ButterflyBarrierLB

end
