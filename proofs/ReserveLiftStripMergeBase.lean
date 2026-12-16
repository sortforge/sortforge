module

public import ReserveLiftOddEven

/-!
# `ReserveLiftStripMergeBase`: Single-Element Insertion and Three-Part Parity Embeddings

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides linear-scan single-element insertion (`insertLeft`, `insertRight`), the split-sorted
predicate `IsSplitSorted`, and the three-part parity embeddings `embEven3`/`embOdd3` used by
`ReserveLiftStripMerge`.
-/

@[expose] public section

namespace ReserveLiftStripMerge

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftOddEven

/-! ### Section 1: Single-Element Linear-Scan Insertion -/

def insertLeft (q : Nat) : List (Nat × Nat) :=
  (List.range q).map fun j => (j, j + 1)

theorem insertLeft_length (q : Nat) : (insertLeft q).length = q := by simp [insertLeft]

theorem insertLeft_valid (q : Nat) : ∀ g ∈ insertLeft q, g.1 < g.2 ∧ g.2 < 1 + q := by
  intro g hg; rw [insertLeft, List.mem_map] at hg
  rcases hg with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; exact ⟨by omega, by omega⟩

theorem insertLeft_sorts (q : Nat) (v : Nat → Bool) (hs : IsSorted q (fun i => v (1 + i))) :
    IsSorted (1 + q) (applyCEs (insertLeft q) v) := by
  induction q generalizing v with
  | zero => intro i j hij hj hi; rwa [show i = j by omega] at hi
  | succ r ih =>
    have hstep : insertLeft (r + 1) = (0, 1) :: shiftNet 1 (insertLeft r) := by
      unfold insertLeft shiftNet; rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map]
      congr 1
    rw [hstep, applyCEs]
    let v1 := applyCE 0 1 v
    have hs1 : IsSorted r (fun i => v1 (1 + (1 + i))) := by
      intro i j hij hj hi; dsimp only at hi ⊢
      have hfr : ∀ k, v1 (1 + (1 + k)) = v (1 + (1 + k)) := fun k => by
        dsimp only [v1]; unfold applyCE; simp
      rw [hfr j]; rw [hfr i] at hi; exact hs (1 + i) (1 + j) (by omega) (by omega) hi
    have hrec := ih (fun i => v1 (1 + i)) hs1
    have hfr0 : applyCEs (shiftNet 1 (insertLeft r)) v1 0 = v1 0 :=
      applyCEs_frame _ _ 0 fun g hg => by
        unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; omega
    intro i j hij hj hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hfr0] at hi
      have hv01 : v 0 = true ∧ v 1 = true := by
        dsimp only [v1] at hi; unfold applyCE at hi; simpa using hi
      by_cases hj0 : j = 0
      · subst hj0; rw [hfr0]; dsimp only [v1]; unfold applyCE; simp [hv01]
      · have hv1_all : ∀ k, k < 1 + r → v1 (1 + k) = true := fun k hk => by
          dsimp only [v1]; unfold applyCE
          by_cases hk0 : k = 0
          · subst hk0; simp [hv01]
          · simp only [show 1 + k ≠ 0 by omega, show 1 + k ≠ 1 by omega, ↓reduceIte]
            exact hs 0 k (by omega) (by omega) hv01.2
        have h1 : applyCEs (shiftNet 1 (insertLeft r)) v1 j = applyCEs (insertLeft r) (fun k => v1 (1 + k)) (j - 1) := by
          rw [← applyCEs_shiftNet 1 (insertLeft r) v1 (j - 1), show 1 + (j - 1) = j by omega]
        rw [h1]
        have hcons := countOnesRange_applyCEs_conserved (start := 0) (len := 1 + r)
          (fun g hg => by have := insertLeft_valid r g hg; omega) (fun k => v1 (1 + k))
        have hall : countOnesRange 0 (1 + r) (fun k => v1 (1 + k)) = 1 + r := by
          unfold countOnesRange
          rw [sumFin_congr (g := fun _ => 1) fun k hk => by dsimp only; simp [hv1_all k hk], sumFin_const, Nat.mul_one]
        have hz0 : countZerosRange 0 (1 + r) (applyCEs (insertLeft r) (fun k => v1 (1 + k))) = 0 := by
          have := countOnesRange_add_zeros 0 (1 + r) (applyCEs (insertLeft r) (fun k => v1 (1 + k))); omega
        rw [isSorted_eq_decide hrec (j - 1) (by omega), hz0]; simp
    · have hi' : applyCEs (shiftNet 1 (insertLeft r)) v1 i = applyCEs (insertLeft r) (fun k => v1 (1 + k)) (i - 1) := by
        rw [← applyCEs_shiftNet 1 (insertLeft r) v1 (i - 1), show 1 + (i - 1) = i by omega]
      have hj' : applyCEs (shiftNet 1 (insertLeft r)) v1 j = applyCEs (insertLeft r) (fun k => v1 (1 + k)) (j - 1) := by
        rw [← applyCEs_shiftNet 1 (insertLeft r) v1 (j - 1), show 1 + (j - 1) = j by omega]
      rw [hj']; rw [hi'] at hi; exact hrec (i - 1) (j - 1) (by omega) (by omega) hi

def insertRight (q : Nat) : List (Nat × Nat) := revNet (q + 1) (insertLeft q)

theorem insertRight_length (q : Nat) : (insertRight q).length = q := by
  rw [insertRight, revNet_length, insertLeft_length]

theorem insertRight_valid (q : Nat) : ∀ g ∈ insertRight q, g.1 < g.2 ∧ g.2 < q + 1 :=
  revNet_valid (fun g hg => by have := insertLeft_valid q g hg; exact ⟨this.1, by omega⟩)

theorem insertRight_sorts (q : Nat) (v : Nat → Bool) (hs : IsSorted q v) :
    IsSorted (q + 1) (applyCEs (insertRight q) v) := by
  have hval : ∀ g ∈ insertLeft q, g.1 < g.2 ∧ g.2 < q + 1 := fun g hg => by
    have := insertLeft_valid q g hg; exact ⟨this.1, by omega⟩
  have hrev_s : IsSorted q (fun i => revVec (q + 1) v (1 + i)) := fun i j hij hj hi => by
    unfold revVec at hi ⊢; simp only [Bool.not_eq_true'] at hi ⊢
    cases hv : v (q + 1 - 1 - (1 + j))
    · rfl
    · have := hs (q + 1 - 1 - (1 + j)) (q + 1 - 1 - (1 + i)) (by omega) (by omega) hv
      rw [hi] at this; cases this
  have hsort := insertLeft_sorts q (revVec (q + 1) v) hrev_s
  intro i j hij hj hi
  rw [insertRight, applyCEs_revNet hval v i (by omega)] at hi
  rw [insertRight, applyCEs_revNet hval v j hj]
  simp only [Bool.not_eq_true'] at hi ⊢
  cases h : applyCEs (insertLeft q) (revVec (q + 1) v) (q + 1 - 1 - j)
  · rfl
  · have := hsort (q + 1 - 1 - j) (q + 1 - 1 - i) (by omega) (by omega) h
    rw [hi] at this; cases this

/-! ### Section 2: Three-Part Parity Embeddings -/

def IsSplitSorted (p1 q p2 : Nat) (v : Nat → Bool) : Prop :=
  IsSorted q (fun i => v (p1 + i)) ∧
  IsSorted (p1 + p2) (fun i => if i < p1 then v i else v (q + i))

def embEven3 (p1 q i : Nat) : Nat :=
  let p1E := (p1 + 1) / 2; let qE := (q + 1) / 2
  if i < p1E then 2 * i
  else if i < p1E + qE then p1 + 2 * (i - p1E)
  else p1 + q + (if p1 % 2 = 0 then 0 else 1) + 2 * (i - p1E - qE)

def embOdd3 (p1 q i : Nat) : Nat :=
  let p1O := p1 / 2; let qO := q / 2
  if i < p1O then 2 * i + 1
  else if i < p1O + qO then p1 + 1 + 2 * (i - p1O)
  else p1 + q + (if p1 % 2 = 0 then 1 else 0) + 2 * (i - p1O - qO)

theorem embEven3_spec (p1 q p2 : Nat) :
    let nE := (p1 + 1) / 2 + (q + 1) / 2 + (if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2)
    (∀ i j, i < j → j < nE → embEven3 p1 q i < embEven3 p1 q j) ∧
    (∀ i, i < nE → embEven3 p1 q i < p1 + q + p2) := by
  by_cases hp1 : p1 % 2 = 0 <;>
  · simp only [hp1, ↓reduceIte]; refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
    · unfold embEven3; simp only [hp1, ↓reduceIte]
      by_cases hi1 : i < (p1 + 1) / 2 <;> by_cases hj1 : j < (p1 + 1) / 2 <;>
        by_cases hi2 : i < (p1 + 1) / 2 + (q + 1) / 2 <;> by_cases hj2 : j < (p1 + 1) / 2 + (q + 1) / 2 <;>
        simp only [hi1, hj1, hi2, hj2, ↓reduceIte] <;> omega
    · unfold embEven3; simp only [hp1, ↓reduceIte]
      by_cases hi1 : i < (p1 + 1) / 2 <;> by_cases hi2 : i < (p1 + 1) / 2 + (q + 1) / 2 <;>
        simp only [hi1, hi2, ↓reduceIte] <;> omega

theorem embOdd3_spec (p1 q p2 : Nat) :
    let nO := p1 / 2 + q / 2 + (if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2)
    (∀ i j, i < j → j < nO → embOdd3 p1 q i < embOdd3 p1 q j) ∧
    (∀ i, i < nO → embOdd3 p1 q i < p1 + q + p2) := by
  by_cases hp1 : p1 % 2 = 0 <;>
  · simp only [hp1, ↓reduceIte]; refine ⟨fun i j hij hj => ?_, fun i hi => ?_⟩
    · unfold embOdd3; simp only [hp1, ↓reduceIte]
      by_cases hi1 : i < p1 / 2 <;> by_cases hj1 : j < p1 / 2 <;>
        by_cases hi2 : i < p1 / 2 + q / 2 <;> by_cases hj2 : j < p1 / 2 + q / 2 <;>
        simp only [hi1, hj1, hi2, hj2, ↓reduceIte] <;> omega
    · unfold embOdd3; simp only [hp1, ↓reduceIte]
      by_cases hi1 : i < p1 / 2 <;> by_cases hi2 : i < p1 / 2 + q / 2 <;>
        simp only [hi1, hi2, ↓reduceIte] <;> omega

theorem embEven3_disjoint_embOdd3 (p1 q i j : Nat) : embEven3 p1 q i ≠ embOdd3 p1 q j := by
  by_cases hp1 : p1 % 2 = 0 <;>
  · unfold embEven3 embOdd3; simp only [hp1, ↓reduceIte]
    by_cases hi1 : i < (p1 + 1) / 2 <;> by_cases hi2 : i < (p1 + 1) / 2 + (q + 1) / 2 <;>
      by_cases hj1 : j < p1 / 2 <;> by_cases hj2 : j < p1 / 2 + q / 2 <;>
      simp only [hi1, hi2, hj1, hj2, ↓reduceIte] <;> omega

theorem emb3_pairs {p1 q p2 : Nat} (hp : 1 ≤ p1 + p2) (hq : 1 ≤ q) :
    let nE := (p1 + 1) / 2 + (q + 1) / 2 + (if p1 % 2 = 0 then (p2 + 1) / 2 else p2 / 2)
    let nO := p1 / 2 + q / 2 + (if p1 % 2 = 0 then p2 / 2 else (p2 + 1) / 2)
    embEven3 p1 q 0 = 0 ∧
    (∀ j, j < (p1 + q + p2 - 1) / 2 →
      (embOdd3 p1 q j = 2 * j + 1 ∧ embEven3 p1 q (j + 1) = 2 * j + 2) ∨
      (embEven3 p1 q (j + 1) = 2 * j + 1 ∧ embOdd3 p1 q j = 2 * j + 2)) ∧
    ((p1 + q + p2) % 2 = 0 →
      (nE = nO → embOdd3 p1 q (nO - 1) = p1 + q + p2 - 1) ∧
      (nE = nO + 2 → embEven3 p1 q (nE - 1) = p1 + q + p2 - 1)) := by
  by_cases hp1 : p1 % 2 = 0 <;>
  · simp only [hp1, ↓reduceIte]
    refine ⟨by unfold embEven3; simp only [hp1, ↓reduceIte]; split <;> (try split) <;> omega,
            fun j hj => ?_, fun hev => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
    · unfold embOdd3 embEven3; dsimp only; simp only [hp1, ↓reduceIte]
      by_cases hj1 : j < p1 / 2
      · left; simp only [hj1, ↓reduceIte]
        by_cases ha : j + 1 < (p1 + 1) / 2
        · simp only [ha, ↓reduceIte]; exact ⟨trivial, by omega⟩
        · have hb : j + 1 < (p1 + 1) / 2 + (q + 1) / 2 := by omega
          simp only [ha, hb, ↓reduceIte]; exact ⟨trivial, by omega⟩
      · by_cases hj2 : j < p1 / 2 + q / 2
        · simp only [hj1, hj2, ↓reduceIte]
          by_cases ha : j + 1 < (p1 + 1) / 2 <;> by_cases hb : j + 1 < (p1 + 1) / 2 + (q + 1) / 2 <;>
            simp only [ha, hb, ↓reduceIte]
          all_goals first | (left; exact ⟨by omega, by omega⟩) | (right; exact ⟨by omega, by omega⟩)
        · simp only [hj1, hj2, ↓reduceIte]
          by_cases hq1 : q % 2 = 0
          · left
            by_cases ha : j + 1 < (p1 + 1) / 2 <;> by_cases hb : j + 1 < (p1 + 1) / 2 + (q + 1) / 2 <;>
              simp only [ha, hb, ↓reduceIte] <;> exact ⟨by omega, by omega⟩
          · right
            by_cases ha : j + 1 < (p1 + 1) / 2 <;> by_cases hb : j + 1 < (p1 + 1) / 2 + (q + 1) / 2 <;>
              simp only [ha, hb, ↓reduceIte] <;> exact ⟨by omega, by omega⟩
    · unfold embOdd3; dsimp only; simp only [hp1, ↓reduceIte]; split <;> (try split) <;> omega
    · unfold embEven3; dsimp only; simp only [hp1, ↓reduceIte]; split <;> (try split) <;> omega

end ReserveLiftStripMerge

end