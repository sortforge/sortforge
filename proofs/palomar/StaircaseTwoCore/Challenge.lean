module

/-!
# Palomar Challenge: `StaircaseTwoCore`

Trusted statement surface for `StaircaseTwoCore` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/StaircaseTwoCore.lean`.

Zero external imports (pure core Lean 4.35.0). Formalizes:
1. A complete proof of the quadratic parity-corner inequality (`youngQuarterSplit_parityCorner`,
   supplying a proof for the contrapositive obstruction stated without proof in Van Voorhis
   1974, p. 926, Conclusions (1)), the diagonal chain bound (`youngQuarterSplit_diagBound`),
   and the 2-core linear corner inequalities (`youngQuarterSplit_linearCorner`, Van Voorhis
   1974 Eqs. (9)–(10), derived here from the quadratic bound).
2. The exact Littlewood 2-core necessary-and-sufficient characterization
   (`youngQuarterSplit_reachable_iff`) of all reachable quadrant zero-count 4-tuples
   `R(2r, 2c)` arising from parity-split `2r × 2c` binary Young diagrams (`r, c ≥ 1`),
   combining parity-count ordering, quadrant capacity, linear skew, the diagonal chain bound,
   and the quadratic parity-corner bound.
3. Existence of standard-oriented comparator networks on `4 * d^2` wires sorting the
   4-quarter zero-count profile of every `2d × 2d` binary Young diagram across all
   power-of-two grids (`d = 4^m` in `exists_pruned_young2d_even` and `d = 2 * 4^m` in
   `exists_pruned_young2d_odd`) with the stated exact comparator counts. In the proof
   (`proofs/StaircaseTwoCore.lean`), these witnesses are constructed by analytic dead-gate
   pruning of periodic diagonal-clamp templates built from `PeriodicMerge`.
-/

@[expose] public section

namespace StaircaseTwoCore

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

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Number of `false` (zero) entries of `f` on `[0, n)`. -/
def countZeros1D (n : Nat) (f : Nat → Bool) : Nat :=
  sumRange (fun i => if f i = false then 1 else 0) n

/-- Number of `false` (zero) entries of an `R × C` Boolean matrix `M`. -/
def countZeros2D (R C : Nat) (M : Nat → Nat → Bool) : Nat :=
  sumRange (fun r => countZeros1D C (M r)) R

/-- A `rows × cols` Boolean matrix is a Young diagram (non-decreasing along both rows and columns). -/
def IsYoungDiagram (rows cols : Nat) (M : Nat → Nat → Bool) : Prop :=
  ∀ r1 r2 c1 c2, r1 ≤ r2 → r2 < rows → c1 ≤ c2 → c2 < cols →
    M r1 c1 = true → M r2 c2 = true

/-- Exact necessary-and-sufficient inequalities characterizing all reachable parity-quadrant
    zero-count 4-tuples `(z00, z01, z10, z11)` of `2r × 2c` binary Young diagrams:
    parity-count ordering (`z11 ≤ z01, z10 ≤ z00`), quadrant capacity (`z00 ≤ r * c`),
    the four linear skew bounds, the diagonal chain bound `z00 ≤ z11 + (r + c - 1)`, and
    the quadratic Littlewood 2-core bound `|Δ|(|Δ| - 1) ≤ 2 * min(z11, r * c - z00)`. -/
def IsValidQuadTuple (r c z00 z01 z10 z11 : Nat) : Prop :=
  z11 ≤ z01 ∧ z11 ≤ z10 ∧ z01 ≤ z00 ∧ z10 ≤ z00 ∧ z00 ≤ r * c ∧
  z00 ≤ z01 + r ∧ z10 ≤ z11 + r ∧ z00 ≤ z10 + c ∧ z01 ≤ z11 + c ∧
  z00 ≤ z11 + (r + c - 1) ∧
  let d := if z00 + z11 ≥ z01 + z10 then z00 + z11 - (z01 + z10) else z01 + z10 - (z00 + z11)
  d * (d - 1) ≤ 2 * z11 ∧ d * (d - 1) ≤ 2 * (r * c - z00)

/-- Column-interleaved Boolean wire array with `z c` leading zeros in column `c` (`0 ≤ c < g`). -/
def ProfileInit (g : Nat) (z : Nat → Nat) : Nat → Bool :=
  fun w => decide (z (w % g) ≤ w / g)

/-- Boolean wire array `v` is sorted on `[0, W)` with exact zero count `Z ≤ W`. -/
def IsSortedWithZeros (W Z : Nat) (v : Nat → Bool) : Prop :=
  Z ≤ W ∧ ∀ w, w < W → v w = decide (Z ≤ w)

/-- **Quadratic Parity-Corner Inequality (stated without proof in Van Voorhis 1974, p. 926,
    Conclusions (1); proved here):**
    For every `2r × 2c` binary Young diagram, `Δ = (z00 + z11) - (z01 + z10)` satisfies
    `|Δ|(|Δ| - 1) ≤ 2 * z11` and `|Δ|(|Δ| - 1) ≤ 2 * (r * c - z00)`. -/
theorem youngQuarterSplit_parityCorner (r c : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
    let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
    let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
    let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    let d := if z00 + z11 ≥ z01 + z10 then z00 + z11 - (z01 + z10) else z01 + z10 - (z00 + z11)
    d * (d - 1) ≤ 2 * z11 ∧ d * (d - 1) ≤ 2 * (r * c - z00) := by
  sorry

/-- **Diagonal Chain Bound:** For every `2r × 2c` binary Young diagram (`r, c ≥ 1`),
    `z00 ≤ z11 + (r + c - 1)`. -/
theorem youngQuarterSplit_diagBound (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    countZeros2D r c (fun i j => M (2 * i) (2 * j)) ≤
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) + (r + c - 1) := by
  sorry

/-- **2-Core Linear Corner Law:** For every `2r × 2c` binary Young diagram,
    `z00 ≤ z01 + z10 + 1` and `r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1`. -/
theorem youngQuarterSplit_linearCorner (r c : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
    let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
    let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
    let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    z00 ≤ z01 + z10 + 1 ∧ r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1 := by
  sorry

/-- **Exact Littlewood 2-Core Reachability IFF (`r, c ≥ 1`):**
    A 4-tuple `(z00, z01, z10, z11)` arises as the parity-quadrant zero-counts of some
    `2r × 2c` binary Young diagram if and only if `IsValidQuadTuple r c z00 z01 z10 z11`. -/
theorem youngQuarterSplit_reachable_iff (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (z00 z01 z10 z11 : Nat) :
    (∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z00 ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z01 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z10 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11)
    ↔ IsValidQuadTuple r c z00 z01 z10 z11 := by
  sorry

/-- **Four-Quarter Young-Diagram Merger Existence (Even Power-of-Two Grids `d = 4^m`):**
    For every `m : Nat` (`d = 4^m`), there exists a standard-oriented comparator network `net`
    on `4 * d^2` wires (`0 ≤ a < b < 4 * d^2`) of exact size
      `3 * |net| + (16 * d - 13) = 3 * ((8 * m + 2) * d^2)`
    that sorts the 4-quarter zero-count profile `ProfileInit 4 z` of every `2d × 2d` binary
    Young diagram `M` with exact zero count `sumRange z 4`. In `proofs/StaircaseTwoCore.lean`,
    this witness is constructed via analytic dead-gate pruning of a periodic diagonal-clamp
    template built from `PeriodicMerge.promotedF4Pow4`. -/
theorem exists_pruned_young2d_even (m : Nat) :
    let d := 4 ^ m
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 * (d * d)) ∧
      3 * net.length + (16 * d - 13) = 3 * ((8 * m + 2) * (d * d)) ∧
      ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 * d) (2 * d) M →
        let z : Nat → Nat := fun q =>
          if q = 0 then countZeros2D d d (fun i j => M (2 * i) (2 * j))
          else if q = 1 then countZeros2D d d (fun i j => M (2 * i + 1) (2 * j))
          else if q = 2 then countZeros2D d d (fun i j => M (2 * i) (2 * j + 1))
          else countZeros2D d d (fun i j => M (2 * i + 1) (2 * j + 1))
        IsSortedWithZeros (4 * (d * d)) (sumRange z 4) (applyCEs net (ProfileInit 4 z)) := by
  sorry

/-- **Four-Quarter Young-Diagram Merger Existence (Odd Power-of-Two Grids `d = 2 * 4^m`):**
    For every `m : Nat` (`d = 2 * 4^m`), there exists a standard-oriented comparator network
    `net` on `4 * d^2` wires (`0 ≤ a < b < 4 * d^2`) of exact size
      `3 * |net| + (16 * d - 11) = 3 * ((8 * m + 6) * d^2)`
    that sorts the 4-quarter zero-count profile `ProfileInit 4 z` of every `2d × 2d` binary
    Young diagram `M` with exact zero count `sumRange z 4`. In `proofs/StaircaseTwoCore.lean`,
    this witness is constructed via analytic dead-gate pruning of a periodic diagonal-clamp
    template built from `PeriodicMerge.promotedF4Odd`. -/
theorem exists_pruned_young2d_odd (m : Nat) :
    let d := 4 ^ m * 2
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 * (d * d)) ∧
      3 * net.length + (16 * d - 11) = 3 * ((8 * m + 6) * (d * d)) ∧
      ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 * d) (2 * d) M →
        let z : Nat → Nat := fun q =>
          if q = 0 then countZeros2D d d (fun i j => M (2 * i) (2 * j))
          else if q = 1 then countZeros2D d d (fun i j => M (2 * i + 1) (2 * j))
          else if q = 2 then countZeros2D d d (fun i j => M (2 * i) (2 * j + 1))
          else countZeros2D d d (fun i j => M (2 * i + 1) (2 * j + 1))
        IsSortedWithZeros (4 * (d * d)) (sumRange z 4) (applyCEs net (ProfileInit 4 z)) := by
  sorry

end StaircaseTwoCore

end
