module

import PeriodicMerge
import Young2Core

/-!
# `StaircaseTwoCore`: Littlewood 2-Core Exact Reachability & Power-of-Two Four-Quarter Mergers

Pure core Lean 4.35.0 Palomar entry module exposing the exact Littlewood 2-core geometry of
parity-split Young diagrams (`PeriodicMerge.youngQuarterSplit_parityCorner` and `Young2Core`)
and existence of power-of-two four-quarter Young-diagram mergers (constructed internally via
analytic dead-gate pruning of periodic diagonal-clamp templates) behind a minimal, zero-import
trusted statement surface (`proofs/palomar/StaircaseTwoCore/Challenge.lean`).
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
    zero-count 4-tuples `(z00, z01, z10, z11)` of `2r × 2c` binary Young diagrams. -/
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

end StaircaseTwoCore

end

namespace StaircaseTwoCore

private theorem applyCE_eq (a b : Nat) (v : Nat → Bool) :
    applyCE a b v = PeriodicMerge.applyCE a b v := rfl

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = PeriodicMerge.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (applyCE g.1 g.2 v)

private theorem sumRange_eq (f : Nat → Nat) : ∀ n, sumRange f n = PeriodicMerge.sumRange f n
  | 0 => rfl
  | n + 1 => by
    change sumRange f n + f n = PeriodicMerge.sumRange f n + f n
    rw [sumRange_eq f n]

private theorem countZeros1D_eq (n : Nat) (f : Nat → Bool) :
    countZeros1D n f = PeriodicMerge.countZeros1D n f :=
  sumRange_eq _ n

private theorem countZeros2D_eq (R C : Nat) (M : Nat → Nat → Bool) :
    countZeros2D R C M = PeriodicMerge.countZeros2D R C M := by
  unfold countZeros2D PeriodicMerge.countZeros2D
  rw [sumRange_eq]
  exact PeriodicMerge.sumRange_congr fun r _ => countZeros1D_eq C (M r)

private theorem instantiateOne_valid (R : Nat) (gt : PeriodicMerge.PGate)
    (hwf : gt.WellFormed 4) :
    ∀ g ∈ PeriodicMerge.instantiateOne 4 R gt, g.1 < g.2 ∧ g.2 < 4 * R := by
  intro g hg
  unfold PeriodicMerge.instantiateOne at hg
  rcases List.mem_filterMap.mp hg with ⟨k, _, hif⟩
  dsimp only at hif
  split at hif
  · rename_i hlt; cases hif; have hs := hwf.2; exact ⟨by omega, hlt⟩
  · cases hif

private theorem pruneCornerOne_valid (R : Nat) (gt : PeriodicMerge.PGate)
    (hwf : gt.WellFormed 4) :
    ∀ g ∈ Young2Core.pruneCornerOne R gt, g.1 < g.2 ∧ g.2 < 4 * R := by
  intro g hg
  unfold Young2Core.pruneCornerOne at hg
  dsimp only at hg
  split at hg
  · rcases List.mem_filterMap.mp hg with ⟨k, _, hif⟩
    split at hif
    · rename_i h; cases hif; omega
    · cases hif
  · split at hg
    · rename_i _ h1
      rcases List.mem_filterMap.mp hg with ⟨k, _, hif⟩
      split at hif
      · rename_i h; cases hif
        have hdm := Nat.div_add_mod (gt.u + gt.s) 4
        have hdel : gt.delta 4 = (gt.u + gt.s) / 4 := rfl
        have hhs := hwf.2
        omega
      · cases hif
    · split at hg
      · rename_i _ _ h2
        rcases List.mem_filterMap.mp hg with ⟨k, _, hif⟩
        split at hif
        · rename_i h; cases hif
          have hdm := Nat.div_add_mod (gt.u + gt.s) 4
          have hdel : gt.delta 4 = (gt.u + gt.s) / 4 := rfl
          have hhs := hwf.2
          omega
        · cases hif
      · exact instantiateOne_valid R gt hwf g hg

private theorem diagClampNetPruned_valid (d R : Nat) (hd : 0 < d)
    (f4 : List PeriodicMerge.PGate) (hwf : ∀ gt ∈ f4, gt.WellFormed 4) :
    ∀ g ∈ Young2Core.diagClampNetPruned d R f4, g.1 < g.2 ∧ g.2 < 4 * R := by
  intro g hg
  unfold Young2Core.diagClampNetPruned at hg
  rcases List.mem_append.mp hg with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact instantiateOne_valid R { u := 3, s := 4 * d - 3 } ⟨by show 3 < 4; omega, by show 0 < 4 * d - 3; omega⟩ g h1
    · exact instantiateOne_valid R { u := 1, s := 1 } ⟨by show 1 < 4; omega, by show 0 < 1; omega⟩ g h2
  · unfold Young2Core.pruneCornerNet at h3
    rcases List.mem_flatMap.mp h3 with ⟨gt, hgt, hmem⟩
    exact pruneCornerOne_valid R gt (hwf gt hgt) g hmem

@[expose] public section

theorem youngQuarterSplit_parityCorner (r c : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
    let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
    let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
    let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    let d := if z00 + z11 ≥ z01 + z10 then z00 + z11 - (z01 + z10) else z01 + z10 - (z00 + z11)
    d * (d - 1) ≤ 2 * z11 ∧ d * (d - 1) ≤ 2 * (r * c - z00) := by
  dsimp only
  simp only [countZeros2D_eq]
  exact PeriodicMerge.youngQuarterSplit_parityCorner r c M hY

theorem youngQuarterSplit_diagBound (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    countZeros2D r c (fun i j => M (2 * i) (2 * j)) ≤
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) + (r + c - 1) := by
  simp only [countZeros2D_eq]
  exact Young2Core.youngQuarterSplit_diagBound r c hr hc M hY

theorem youngQuarterSplit_linearCorner (r c : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
    let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
    let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
    let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    z00 ≤ z01 + z10 + 1 ∧ r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1 := by
  dsimp only
  simp only [countZeros2D_eq]
  exact Young2Core.youngQuarterSplit_linearCorner r c M hY

theorem youngQuarterSplit_reachable_iff (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (z00 z01 z10 z11 : Nat) :
    (∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z00 ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z01 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z10 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11)
    ↔ IsValidQuadTuple r c z00 z01 z10 z11 := by
  simp only [countZeros2D_eq]
  exact Young2Core.youngQuarterSplit_reachable_iff r c hr hc z00 z01 z10 z11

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
  dsimp only
  have hd_pos : 0 < 4 ^ m := Nat.one_le_pow m 4 (by omega)
  have hR : 4 ^ m ≤ 4 ^ m * 4 ^ m := Nat.le_mul_of_pos_right (4 ^ m) hd_pos
  refine ⟨Young2Core.diagClampNetPruned (4 ^ m) (4 ^ m * 4 ^ m) (PeriodicMerge.promotedF4Pow4 m),
    diagClampNetPruned_valid (4 ^ m) (4 ^ m * 4 ^ m) hd_pos _ (PeriodicMerge.promotedF4Pow4_wf m),
    (Young2Core.diagClampNetPruned_length_even m (4 ^ m * 4 ^ m) hR).2,
    fun M hY => ?_⟩
  have hs := Young2Core.diagClampNetPruned_sorts_young2d_even m M hY
  dsimp only at hs
  rw [applyCEs_eq, sumRange_eq]
  have hzeq : (fun q =>
      if q = 0 then countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i) (2 * j))
      else if q = 1 then countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i) (2 * j + 1))
      else countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i + 1) (2 * j + 1))) =
    (fun q =>
      if q = 0 then PeriodicMerge.countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i) (2 * j))
      else if q = 1 then PeriodicMerge.countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then PeriodicMerge.countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i) (2 * j + 1))
      else PeriodicMerge.countZeros2D (4 ^ m) (4 ^ m) (fun i j => M (2 * i + 1) (2 * j + 1))) := by
    funext q; simp only [countZeros2D_eq]
  rw [hzeq]
  exact hs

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
  dsimp only
  have h4m : 0 < 4 ^ m := Nat.one_le_pow m 4 (by omega)
  have hd_pos : 0 < 4 ^ m * 2 := by omega
  have hR : 4 ^ m * 2 ≤ (4 ^ m * 2) * (4 ^ m * 2) := Nat.le_mul_of_pos_right (4 ^ m * 2) hd_pos
  have hwf_odd : ∀ gt ∈ PeriodicMerge.promotedF4Odd m, gt.WellFormed 4 := fun gt hgt => by
    rcases List.mem_append.mp hgt with h1 | h2
    · exact PeriodicMerge.liftRowStride_wf 4 2 (by omega) _ (PeriodicMerge.promotedF4Pow4_wf m) gt h1
    · exact PeriodicMerge.f4_2_wf gt h2
  refine ⟨Young2Core.diagClampNetPruned (4 ^ m * 2) ((4 ^ m * 2) * (4 ^ m * 2)) (PeriodicMerge.promotedF4Odd m),
    diagClampNetPruned_valid (4 ^ m * 2) ((4 ^ m * 2) * (4 ^ m * 2)) hd_pos _ hwf_odd,
    (Young2Core.diagClampNetPruned_length_odd m ((4 ^ m * 2) * (4 ^ m * 2)) hR).2,
    fun M hY => ?_⟩
  have hs := Young2Core.diagClampNetPruned_sorts_young2d_odd m M hY
  dsimp only at hs
  rw [applyCEs_eq, sumRange_eq]
  have hzeq : (fun q =>
      if q = 0 then countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i) (2 * j))
      else if q = 1 then countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i) (2 * j + 1))
      else countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i + 1) (2 * j + 1))) =
    (fun q =>
      if q = 0 then PeriodicMerge.countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i) (2 * j))
      else if q = 1 then PeriodicMerge.countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then PeriodicMerge.countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i) (2 * j + 1))
      else PeriodicMerge.countZeros2D (4 ^ m * 2) (4 ^ m * 2) (fun i j => M (2 * i + 1) (2 * j + 1))) := by
    funext q; simp only [countZeros2D_eq]
  rw [hzeq]
  exact hs

end

#print axioms youngQuarterSplit_parityCorner
#print axioms youngQuarterSplit_diagBound
#print axioms youngQuarterSplit_linearCorner
#print axioms youngQuarterSplit_reachable_iff
#print axioms exists_pruned_young2d_even
#print axioms exists_pruned_young2d_odd

end StaircaseTwoCore
