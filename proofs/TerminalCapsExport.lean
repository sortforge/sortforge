module

import TerminalCaps
import CornerLift

/-!
# Palomar Export Surface for `TerminalCaps`

Zero-import-interface wrapper around `TerminalCaps` and `CornerLift`, exposing the
four standard sorting-network definitions (`applyCE`, `applyCEs`, `IsSorted`,
`IsSortingNet`), all nine concrete power-of-two sorting-network upper bounds from
`N = 512` through `N = 524,288`, and the unconditional all-`2^m` asymptotic bound
`S(2^m) ≤ (1/4) m² 2^m - 0.414194365339 m 2^m + 65 · 2^m` verbatim against
`proofs/palomar/TerminalCaps/Challenge.lean`.
-/

@[expose] public section

namespace TerminalCapsExport

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w => if w = a then (v a && v b) else if w = b then (v a || v b) else v w

/-- Sequential evaluation of a comparator list on a Boolean wire array. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- Boolean sortedness on `[0, N)`: `false`s precede `true`s. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard comparator sorting network on `N` wires: every gate satisfies `a < b < N`
    and every Boolean input `v : Nat → Bool` is sorted on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧ ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = YoungCornerSort.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (applyCE g.1 g.2 v)

private theorem isSortingNet_of_ycs {N : Nat} {net : List (Nat × Nat)}
    (h : YoungCornerSort.IsSortingNet N net) : IsSortingNet N net :=
  ⟨h.1, fun v i j hij hj hi => by rw [applyCEs_eq] at hi ⊢; exact h.2 v i j hij hj hi⟩

/-! ### Concrete Power-of-Two Sorting-Network Records (`N = 512` to `524,288`) -/

theorem exists_sort512_9325 : ∃ net : List (Nat × Nat), IsSortingNet 512 net ∧ net.length = 9325 := by
  rcases TerminalCaps.exists_sort512_9325 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort1024_23091 : ∃ net : List (Nat × Nat), IsSortingNet 1024 net ∧ net.length = 23091 := by
  rcases TerminalCaps.exists_sort1024_23091 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort2048_56133 : ∃ net : List (Nat × Nat), IsSortingNet 2048 net ∧ net.length = 56133 := by
  rcases TerminalCaps.exists_sort2048_56133 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort4096_133571 : ∃ net : List (Nat × Nat), IsSortingNet 4096 net ∧ net.length = 133571 := by
  rcases TerminalCaps.exists_sort4096_133571 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort8192_316267 : ∃ net : List (Nat × Nat), IsSortingNet 8192 net ∧ net.length = 316267 := by
  rcases TerminalCaps.exists_sort8192_316267 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort65536_3860681 : ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3860681 := by
  rcases TerminalCaps.exists_sort65536_3860681 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort131072_8769427 : ∃ net : List (Nat × Nat), IsSortingNet 131072 net ∧ net.length = 8769427 := by
  rcases TerminalCaps.exists_sort131072_8769427 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort262144_19725605 : ∃ net : List (Nat × Nat), IsSortingNet 262144 net ∧ net.length = 19725605 := by
  rcases CornerLift.exists_sort262144_19725605 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort524288_44096051 : ∃ net : List (Nat × Nat), IsSortingNet 524288 net ∧ net.length = 44096051 := by
  rcases CornerLift.exists_sort524288_44096051 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

/-! ### Unconditional All-Power-of-Two Asymptotic Upper Bound -/

/-- For every `m ≥ 1`, there exists an explicit `2^m`-wire sorting network satisfying
    `S(2^m) ≤ (1/4) m² 2^m - (414194365339 / 10^12) m 2^m + 65 · 2^m`. -/
theorem terminalCaps_asymptotic_sharp :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * 1000000000000 * net.length + 4 * 414194365339 * m * 2 ^ m ≤
        1000000000000 * m * m * 2 ^ m + 260 * 1000000000000 * 2 ^ m := by
  intro m hm
  rcases TerminalCaps.terminalCaps_asymptotic_sharp m hm with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

end TerminalCapsExport

end
