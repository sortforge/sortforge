module

import ImageCollisionSort

/-!
# Palomar Export Surface for `ImageCollisionSort`

Zero-import-interface wrapper around `ImageCollisionSort`, exposing the self-contained
comparator-network and `log2Ceil` definitions together with the unconditional
`6.927805 N log₂ N + O(N)` all-`N` and power-of-two sorting-network upper bounds
verbatim against `proofs/palomar/ImageCollisionSort/Challenge.lean`.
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

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = SubQuadraticSort.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (applyCE g.1 g.2 v)

private theorem isSortingNet_of_sqs {N : Nat} {net : List (Nat × Nat)}
    (h : SubQuadraticSort.IsSortingNet N net) : IsSortingNet N net :=
  ⟨h.1, fun v i j hij hj hi => by
    rw [applyCEs_eq] at hi ⊢
    exact h.2 v i j hij hj hi⟩

private theorem log2CeilAux_eq : ∀ fuel n, log2CeilAux fuel n = ReserveLiftCover.log2CeilAux fuel n
  | 0, _ => rfl
  | fuel + 1, n => by
    simp only [log2CeilAux, ReserveLiftCover.log2CeilAux, log2CeilAux_eq fuel]

private theorem log2Ceil_eq (n : Nat) : log2Ceil n = ReserveLiftCover.log2Ceil n :=
  log2CeilAux_eq n n

private theorem log2CeilAux_pow2 : ∀ fuel m, 2 ^ m ≤ fuel → log2CeilAux fuel (2 ^ m) = m
  | 0, m, hm => by
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    omega
  | fuel + 1, 0, _ => by
    simp [log2CeilAux]
  | fuel + 1, m + 1, hm => by
    have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hgt : ¬ (2 ^ (m + 1) ≤ 1) := by omega
    have hdiv : (2 ^ (m + 1) + 1) / 2 = 2 ^ m := by omega
    simp only [log2CeilAux, hgt, ↓reduceIte, hdiv]
    have ih := log2CeilAux_pow2 fuel m (by omega)
    omega

private theorem log2Ceil_pow2 (m : Nat) : log2Ceil (2 ^ m) = m :=
  log2CeilAux_pow2 (2 ^ m) m (Nat.le_refl _)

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
  rcases ImageCollisionSort.exists_unconditional_lt7_nlogn_sort with ⟨C, hC⟩
  refine ⟨C, fun N hN => ?_⟩
  rcases hC N hN with ⟨net, hs, hlen⟩
  exact ⟨net, isSortingNet_of_sqs hs, by rw [log2Ceil_eq]; exact hlen⟩

/-- **Unconditional Power-of-Two Corollary (`N = 2^m`):**
    There exists a universal constant `C : Nat` such that for every `m : Nat`, there exists
    a standard comparator sorting network `net` on `2^m` wires with
    `1000000 * net.length ≤ 6927805 * m * 2 ^ m + C * 2 ^ m`. -/
theorem exists_unconditional_6927805_pow2 :
    ∃ C : Nat, ∀ m : Nat,
      ∃ net : List (Nat × Nat),
        IsSortingNet (2 ^ m) net ∧
        1000000 * net.length ≤ 6927805 * m * 2 ^ m + C * 2 ^ m := by
  rcases exists_unconditional_6927805_nlogn_sort with ⟨C, hC⟩
  refine ⟨C, fun m => ?_⟩
  have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
  rcases hC (2 ^ m) hpos with ⟨net, hs, hlen⟩
  rw [log2Ceil_pow2] at hlen
  refine ⟨net, hs, ?_⟩
  have hcomm : 6927805 * 2 ^ m * m = 6927805 * m * 2 ^ m := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) m, ← Nat.mul_assoc]
  rwa [hcomm] at hlen

end ImageCollisionSortExport

end
