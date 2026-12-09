module

/-!
# Machine-Checked Sorting Networks Beating Van Voorhis (1974): `S(256) ≤ 3,639` and `-617/1536 N log2 N`

Trusted statement surface for `YoungCornerSort` (Anton Totomanov, *Sortforge* Paper 1,
Zenodo DOI `10.5281/zenodo.24969641`). Pure core Lean 4, zero external dependencies,
matching `proofs/YoungCornerSort.lean`.
-/

@[expose] public section

namespace YoungCornerSort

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

/-- A column wire bijection partitioning `[0, 16 * m)` into 16 strictly increasing columns of length `m`. -/
def IsColBijection (m : Nat) (colWire : Nat → Nat → Nat) : Prop :=
  (∀ c r, c < 16 → r < m → colWire c r < 16 * m) ∧
  (∀ c r1 r2, c < 16 → r1 < r2 → r2 < m → colWire c r1 < colWire c r2) ∧
  (∀ c1 r1 c2 r2, c1 < 16 → r1 < m → c2 < 16 → r2 < m →
    colWire c1 r1 = colWire c2 r2 → c1 = c2 ∧ r1 = r2) ∧
  (∀ w, w < 16 * m → ∃ c r, c < 16 ∧ r < m ∧ colWire c r = w)

/-- A standard 16-way merging network on `16 * m` wires with column layout `colWire`:
    every gate satisfies `a < b < 16 * m`, and whenever each of the 16 input columns
    `r ↦ v (colWire c r)` is sorted, `applyCEs net v` is sorted on `[0, 16 * m)`. -/
def IsMerger16 (m : Nat) (colWire : Nat → Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  IsColBijection m colWire ∧
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 16 * m) ∧
  ∀ v : Nat → Bool,
    (∀ c r1 r2, c < 16 → r1 ≤ r2 → r2 < m → v (colWire c r1) = true → v (colWire c r2) = true) →
    IsSorted (16 * m) (applyCEs net v)

/-! ### Headline Theorems -/

/-- Explicit 60-comparator sorting network on 16 wires (all `2^16 = 65,536` Boolean inputs). -/
theorem exists_sort16_60 : ∃ net, IsSortingNet 16 net ∧ net.length = 60 := by
  sorry

/-- Explicit 2,679-comparator 16-way merger `M_16(16)` via 2D Young-diagram quarter-split
    and coupled-corner compression (`16 * 60 + 4 * 221 + 835 = 2,679`). -/
theorem exists_m16_16_2679 : ∃ colWire net, IsMerger16 16 colWire net ∧ net.length = 2679 := by
  sorry

/-- Unconditional upper bound `S(256) ≤ 3,639` across all `2^256` Boolean inputs,
    strictly below Van Voorhis's 1974 bound of `3,651`. -/
theorem exists_sort256_3639 : ∃ net, IsSortingNet 256 net ∧ net.length = 3639 := by
  sorry

/-- Recursive 16-way merger lifting step via promoted periodic cleanup `F(4, 16)`
    (`C = 16`, `sigma = 55`): `M_16(4 * r) ≤ 4 * M_16(r) + 256 * r - 55` for every `r ≥ 1`. -/
theorem exists_m16_pow4_step (r : Nat) (hr : 1 ≤ r) (colWire : Nat → Nat → Nat)
    (net : List (Nat × Nat)) (hm : IsMerger16 r colWire net) :
    ∃ colWire' net', IsMerger16 (4 * r) colWire' net' ∧ net'.length = 4 * net.length + 256 * r - 55 := by
  sorry

/-- Exact closed-form 16-way merger size on `m = 4^j` rows for every `j ≥ 2`:
    `24 * |net| = 1536 * j * 4^j + 919 * 4^j + 440`. -/
theorem exists_m16_pow4_exact (j : Nat) (hj : 2 ≤ j) :
    ∃ colWire net, IsMerger16 (4 ^ j) colWire net ∧
      24 * net.length = 1536 * j * 4 ^ j + 919 * 4 ^ j + 440 := by
  sorry

/-- Exact infinite sorting-network family on `N = 16^k` wires for every `k ≥ 2`, sorting
    all `2^(16^k)` Boolean inputs with exact integer-cleared comparator count
      `2304 * |net| + 3702 * k * 16^k + 2816 = 9216 * k^2 * 16^k + 3302 * 16^k`,
    equivalently `|net| = (1/4) N (log_2 N)^2 - (617/1536) N log_2 N + (1651/1152) N - 11/9`. -/
theorem exists_sort_pow16_exact (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (16 ^ k) net ∧
      2304 * net.length + 3702 * k * 16 ^ k + 2816 = 9216 * k ^ 2 * 16 ^ k + 3302 * 16 ^ k := by
  sorry

/-- Concrete `k = 3` instantiation: explicit `4,096`-input sorting network of size `133,581`. -/
theorem exists_sort4096_133581 : ∃ net, IsSortingNet 4096 net ∧ net.length = 133581 := by
  sorry

end YoungCornerSort

end
