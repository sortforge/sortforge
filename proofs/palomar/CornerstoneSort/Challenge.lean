module

/-!
# Palomar Challenge: `CornerstoneSort`

Trusted statement surface for `CornerstoneSort` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/CornerstoneSort.lean`.

Zero external imports (pure core Lean 4.35.0). Every sorting network and Young-diagram
merger is a list of standard-oriented compare-exchange gates `(a, b)` with `0 ≤ a < b < N`
acting on Boolean wire arrays `Nat → Bool`: sorting networks (`IsSortingNet`) sort all `2^N`
Boolean inputs, whereas Young-diagram mergers (`IsYoungMerger`) guarantee sorted output for
row-major Boolean inputs whose rows and columns are nondecreasing.
-/

@[expose] public section

namespace CornerstoneSort

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w =>
    if w = a then (v a && v b)
    else if w = b then (v a || v b)
    else v w

/-- Apply a list of compare-exchange gates sequentially from left to right. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | g :: gs, v => applyCEs gs (applyCE g.1 g.2 v)

/-- A Boolean wire array `v` is sorted (non-decreasing) on `[0, N)`. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard sorting network on `N` wires: every gate satisfies `0 ≤ a < b < N`
    and the network sorts every Boolean input vector `v : Nat → Bool` on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
  ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- A `rows × cols` Boolean matrix is a Young diagram (non-decreasing along both rows and columns). -/
def IsYoungDiagram (rows cols : Nat) (M : Nat → Nat → Bool) : Prop :=
  ∀ r1 r2 c1 c2, r1 ≤ r2 → r2 < rows → c1 ≤ c2 → c2 < cols →
    M r1 c1 = true → M r2 c2 = true

/-- A standard-form `[2^r, 2^r]` Young-diagram merger (`f`-network) on `4^r` row-major wires:
    every gate satisfies `0 ≤ a < b < 4^r`, and the network sorts every `2^r × 2^r` binary
    Young diagram laid out in row-major order `w ↦ M (w / 2^r) (w % 2^r)`. -/
def IsYoungMerger (r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 ^ r) ∧
  ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 ^ r) (2 ^ r) M →
    IsSorted (4 ^ r) (applyCEs net (fun w => M (w / 2 ^ r) (w % 2 ^ r)))

/-- Exact comparator-count recurrence `f_VV(r)` of Van Voorhis (1974) Constructions 2–6
    for `[2^r, 2^r]` Young-diagram mergers (`f_VV(1)=1, f_VV(2)=21, f_VV(3)=221, f_VV(4)=1731`). -/
def fVV : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 21
  | r + 1 => 4 * fVV r + (4 ^ (r + 1) - 2 ^ (r + 1)) / 2 +
      (r * 4 ^ (r + 1) - 5 * 2 ^ r - 2 * (r + 1) + 7)

/-- Exact comparator-count recurrence `sVV k` (`S_VV(4^(2^k))`) of Van Voorhis (1974)
    Constructions 1–6 with recurrence seed `sVV 1 = 60` (`sVV 2 = 3651, sVV 3 = 3873483`). -/
def sVV : Nat → Nat
  | 0 => 5
  | 1 => 60
  | k + 1 => 2 * 2 ^ (2 ^ (k + 1)) * sVV k + fVV (2 ^ (k + 1))

/-- Explicit 60-comparator standard sorting network on 16 wires (establishing `S(16) ≤ 60`
    across all `2^16 = 65,536` Boolean inputs). -/
theorem exists_sort16_60 : ∃ net, IsSortingNet 16 net ∧ net.length = 60 := by
  sorry

/-- Explicit row-major `16 × 16` Young-diagram merger of size `1,719` (`f(16, 16) ≤ 1,719`,
    beating Van Voorhis's `1,731` by `12` comparators). -/
theorem exists_young16_1719 : ∃ net, IsYoungMerger 4 net ∧ net.length = 1719 := by
  sorry

/-- Machine-checked upper bound `S(256) ≤ 3,639` across all `2^256` Boolean inputs,
    strictly beating Van Voorhis's 1974 bound `3,651` by `12` comparators. -/
theorem exists_sort256_3639 : ∃ net, IsSortingNet 256 net ∧ net.length = 3639 := by
  sorry

/-- Exact dense infinite sorting-network family on `N = 16^k` wires (`k ≥ 2`), unconditionally
    sorting all `2^(16^k)` Boolean inputs with integer-cleared comparator count
      `2304 * |net| + 3702 * k * 16^k + 2816 = 9216 * k^2 * 16^k + 3302 * 16^k`,
    equivalently `|net| = (1/4) N (log_2 N)^2 - (617/1536) N log_2 N + (1651/1152) N - 11/9`
    (`-617/1536 ≈ -0.401693`, improving Van Voorhis's `-0.395367`). -/
theorem exists_sort_pow16_exact (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (16 ^ k) net ∧
      2304 * net.length + 3702 * k * 16 ^ k + 2816 = 9216 * k ^ 2 * 16 ^ k + 3302 * 16 ^ k := by
  sorry

/-- Concrete `k = 3` instantiation of the dense `16^k` family: `S(4,096) ≤ 133,581`. -/
theorem exists_sort4096_133581 : ∃ net, IsSortingNet 4096 net ∧ net.length = 133581 := by
  sorry

/-- Unconditional infinite `[2^r, 2^r]` Young-diagram merger family (`r ≥ 4`) strictly beating
    `fVV r` by `(3 / 64) * 4^r` comparators (`64 * |net| + 3 * 4^r = 64 * fVV r`). -/
theorem exists_young_pow2_beats_vv (r : Nat) (hr : 4 ≤ r) :
    ∃ net, IsYoungMerger r net ∧ 64 * net.length + 3 * 4 ^ r = 64 * fVV r := by
  sorry

/-- Unconditional infinite sorting-network family on `N = 4^(2^k)` (`k ≥ 2`, `log_2 N = 2^(k+1)`)
    strictly beating Van Voorhis's `sVV k` by `((3 / 256) * log_2 N - 3 / 64) * N` comparators,
    i.e. `256 * |net| + (3 * 2^(k+1) - 12) * 4^(2^k) = 256 * sVV k`
    (lowering the asymptotic constant to `c = c_VV - 3/256 ≈ -0.407086`). -/
theorem exists_sort_4pow2k_beats_vv (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (4 ^ (2 ^ k)) net ∧
      256 * net.length + (3 * 2 ^ (k + 1) - 12) * 4 ^ (2 ^ k) = 256 * sVV k := by
  sorry

/-- Concrete `k = 3` instantiation of the `4^(2^k)` family: `S(65,536) ≤ 3,864,267`
    (`-9,216` comparators below Van Voorhis's `3,873,483`). -/
theorem exists_sort_65536_3864267 :
    ∃ net, IsSortingNet 65536 net ∧ net.length = 3864267 := by
  sorry

end CornerstoneSort

end
