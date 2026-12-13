module

/-!
# Palomar Challenge: `TerminalCaps`

Trusted statement surface for the constructive sorting-network upper bounds
`S(2^m) ≤ (1/4) m² 2^m - 0.414194365339 m 2^m + 65 · 2^m` and concrete power-of-two
records from `N = 512` through `N = 524,288` (`proofs/TerminalCapsExport.lean`,
wrapping `proofs/TerminalCaps.lean` and `proofs/CornerLift.lean`).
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

theorem exists_sort512_9325 :
    ∃ net : List (Nat × Nat), IsSortingNet 512 net ∧ net.length = 9325 := by
  sorry

theorem exists_sort1024_23091 :
    ∃ net : List (Nat × Nat), IsSortingNet 1024 net ∧ net.length = 23091 := by
  sorry

theorem exists_sort2048_56133 :
    ∃ net : List (Nat × Nat), IsSortingNet 2048 net ∧ net.length = 56133 := by
  sorry

theorem exists_sort4096_133571 :
    ∃ net : List (Nat × Nat), IsSortingNet 4096 net ∧ net.length = 133571 := by
  sorry

theorem exists_sort8192_316267 :
    ∃ net : List (Nat × Nat), IsSortingNet 8192 net ∧ net.length = 316267 := by
  sorry

theorem exists_sort65536_3860681 :
    ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3860681 := by
  sorry

theorem exists_sort131072_8769427 :
    ∃ net : List (Nat × Nat), IsSortingNet 131072 net ∧ net.length = 8769427 := by
  sorry

theorem exists_sort262144_19725605 :
    ∃ net : List (Nat × Nat), IsSortingNet 262144 net ∧ net.length = 19725605 := by
  sorry

theorem exists_sort524288_44096051 :
    ∃ net : List (Nat × Nat), IsSortingNet 524288 net ∧ net.length = 44096051 := by
  sorry

theorem terminalCaps_asymptotic_sharp :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * 1000000000000 * net.length + 4 * 414194365339 * m * 2 ^ m ≤
        1000000000000 * m * m * 2 ^ m + 260 * 1000000000000 * 2 ^ m := by
  sorry

end TerminalCapsExport

end
