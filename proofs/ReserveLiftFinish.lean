module

public import ReserveLiftFinishHelp
public import ReserveLiftBaseSort

/-!
# `ReserveLiftFinish`: Ordinary Exact Finish `F(b, 0)` and Lemma `strip` (`F_g(b, h)`)

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
1. Ordinary Exact Finish `F(b, 0)` on `M = numBlocks * 2 ^ b` and general `N ≥ 1` (via `pruneNet`),
   sorting any input with `cutError ≤ 2 ^ b` at cost `≤ numBlocks * (C_b + 2 * (b * 2 ^ b + 1))`.
2. Lemma `strip` (`F_g(b, h)`, `paper/reserve_lift.tex` Lemma 3) on `M = numBlocks * L`
   (`L = 2 ^ (b + h)`, `h ≥ 2`, `1 ≤ a ≤ 2 ^ b`) and general `N ≥ 1` (via `pruneNet`), sorting
   any input with `cutError ≤ a` at cost
   `≤ numBlocks * (C_L + 2 * (2 * a * (b + 1) + 1) + ((b + 1) * (L / 2) + (L - 2 * a)))`.
-/

@[expose] public section

namespace ReserveLiftFinish

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftOddEven
open ReserveLiftStripMerge ReserveLiftBaseSort

/-! ### Section 1: Ordinary Exact Finish `F(b, 0)` -/

def exactFinishBlock (b numBlocks : Nat) (sortB : List (Nat × Nat)) : List (Nat × Nat) :=
  tileNet (2 ^ b) sortB numBlocks ++ twoMergeSweep (2 ^ b) (oeMergePow2 b) numBlocks

theorem exactFinishBlock_valid {b numBlocks : Nat} {sortB : List (Nat × Nat)}
    (hsB : IsSortingNet (2 ^ b) sortB) :
    ∀ g ∈ exactFinishBlock b numBlocks sortB, g.1 < g.2 ∧ g.2 < numBlocks * 2 ^ b := fun g hg => by
  rw [exactFinishBlock, List.mem_append] at hg
  exact hg.elim (tileNet_valid hsB.1 numBlocks g)
    (twoMergeSweep_valid (by simpa [Nat.pow_succ, Nat.mul_comm] using oeMergePow2_valid b) numBlocks g)

theorem exactFinishBlock_length_le (b numBlocks : Nat) (sortB : List (Nat × Nat)) :
    (exactFinishBlock b numBlocks sortB).length ≤
      numBlocks * (sortB.length + 2 * (b * 2 ^ b + 1)) := by
  rw [exactFinishBlock, List.length_append, tileNet_length, twoMergeSweep_length, oeMergePow2_length]
  have hle : (numBlocks - 1) * (b * 2 ^ b + 1) ≤ numBlocks * (b * 2 ^ b + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h1 : numBlocks * (sortB.length + 2 * (b * 2 ^ b + 1)) =
      numBlocks * sortB.length + 2 * (numBlocks * (b * 2 ^ b + 1)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm numBlocks 2, Nat.mul_assoc]
  omega

theorem exactFinishBlock_sorts {b numBlocks : Nat} {sortB : List (Nat × Nat)}
    (hsB : IsSortingNet (2 ^ b) sortB) (v : Nat → Bool)
    (herr : cutError (numBlocks * 2 ^ b) v ≤ 2 ^ b) :
    IsSorted (numBlocks * 2 ^ b) (applyCEs (exactFinishBlock b numBlocks sortB) v) := by
  rw [exactFinishBlock, applyCEs_append]
  have hvalM : ∀ g ∈ oeMergePow2 b, g.1 < g.2 ∧ g.2 < 2 * 2 ^ b := by
    simpa [Nat.pow_succ, Nat.mul_comm] using oeMergePow2_valid b
  have hsortM : ∀ u : Nat → Bool, IsSorted (2 ^ b) u → IsSorted (2 ^ b) (fun i => u (2 ^ b + i)) →
      IsSorted (2 * 2 ^ b) (applyCEs (oeMergePow2 b) u) := fun u h1 h2 => by
    simpa [Nat.pow_succ, Nat.mul_comm] using oeMergePow2_sorts b u h1 h2
  refine twoMergeSweep_sorts hvalM hsortM numBlocks _ (fun j hj => ?_)
    (Nat.le_trans (cutError_applyCEs_le (tileNet_valid hsB.1 numBlocks) v) herr)
  intro x y hxy hy hx; dsimp only at hx ⊢
  rw [applyCEs_tileNet (2 ^ b) sortB hsB.1 numBlocks v j y hj hy]
  rw [applyCEs_tileNet (2 ^ b) sortB hsB.1 numBlocks v j x hj (by omega)] at hx
  exact hsB.2 _ x y hxy hy hx

def exactFinish (b N : Nat) (sortB : List (Nat × Nat)) : List (Nat × Nat) :=
  pruneNet N (exactFinishBlock b ((N + 2 ^ b - 1) / 2 ^ b) sortB)

theorem exactFinish_valid {b N : Nat} {sortB : List (Nat × Nat)} (hsB : IsSortingNet (2 ^ b) sortB) :
    ∀ g ∈ exactFinish b N sortB, g.1 < g.2 ∧ g.2 < N :=
  pruneNet_valid (fun g hg => (exactFinishBlock_valid hsB g hg).1)

theorem exactFinish_length_le (b N : Nat) (sortB : List (Nat × Nat)) :
    (exactFinish b N sortB).length ≤
      ((N + 2 ^ b - 1) / 2 ^ b) * (sortB.length + 2 * (b * 2 ^ b + 1)) :=
  Nat.le_trans (pruneNet_length_le N _) (exactFinishBlock_length_le b _ sortB)

theorem exactFinish_sorts {b N : Nat} {sortB : List (Nat × Nat)}
    (hsB : IsSortingNet (2 ^ b) sortB) (v : Nat → Bool) (herr : cutError N v ≤ 2 ^ b) :
    IsSorted N (applyCEs (exactFinish b N sortB) v) := by
  let B := 2 ^ b; let numBlocks := (N + B - 1) / B
  have hBpos : 0 < B := Nat.pow_pos (by omega)
  have hNM : N ≤ numBlocks * B := by
    have hdiv := Nat.div_add_mod (N + B - 1) B; have hmod := Nat.mod_lt (N + B - 1) hBpos
    dsimp only [numBlocks]; rw [Nat.mul_comm] at hdiv; omega
  have hpad : cutError (numBlocks * B) (fun w => if w < N then v w else true) ≤ B := by
    rw [cutError_pad_high hNM]; exact herr
  have hce0 := (cutError_zero_iff_sorted _ _).mpr (exactFinishBlock_sorts hsB _ hpad)
  exact (cutError_zero_iff_sorted N _).mp (by
    rw [exactFinish, cutError_pruneNet_eq hNM (exactFinishBlock_valid hsB) v, hce0])

theorem exists_exactFinish_F0_padded {b numBlocks C_b : Nat}
    (hsB : ∃ s, IsSortingNet (2 ^ b) s ∧ s.length ≤ C_b) :
    ∃ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < numBlocks * 2 ^ b) ∧
      net.length ≤ numBlocks * (C_b + 2 * (b * 2 ^ b + 1)) ∧
      ∀ v : Nat → Bool, cutError (numBlocks * 2 ^ b) v ≤ 2 ^ b → IsSorted (numBlocks * 2 ^ b) (applyCEs net v) := by
  rcases hsB with ⟨s, hs, hl⟩
  refine ⟨exactFinishBlock b numBlocks s, exactFinishBlock_valid hs, ?_, exactFinishBlock_sorts hs⟩
  exact Nat.le_trans (exactFinishBlock_length_le b numBlocks s) (Nat.mul_le_mul_left _ (by omega))

theorem exists_exactFinish_F0 {b N C_b : Nat}
    (hsB : ∃ s, IsSortingNet (2 ^ b) s ∧ s.length ≤ C_b) :
    ∃ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      net.length ≤ ((N + 2 ^ b - 1) / 2 ^ b) * (C_b + 2 * (b * 2 ^ b + 1)) ∧
      ∀ v : Nat → Bool, cutError N v ≤ 2 ^ b → IsSorted N (applyCEs net v) := by
  rcases hsB with ⟨s, hs, hl⟩
  refine ⟨exactFinish b N s, exactFinish_valid hs, ?_, exactFinish_sorts hs⟩
  exact Nat.le_trans (exactFinish_length_le b N s) (Nat.mul_le_mul_left _ (by omega))

/-! ### Section 2: Lemma `strip` (`F_g(b, h)`, `paper/reserve_lift.tex` Lemma 3) -/

def stripFinishBlock (b h a numBlocks : Nat) (sortL : List (Nat × Nat)) : List (Nat × Nat) :=
  let L := 2 ^ (b + h)
  tileNet L sortL numBlocks ++
  remapNet (endsEmb L a) (twoMergeSweep (2 * a) (oeMerge (2 * a)) numBlocks) ++
  tileNet L (stripMergeEnds b a L) numBlocks

private theorem two_a_le_L {b h a : Nat} (hh : 2 ≤ h) (hab : a ≤ 2 ^ b) : 2 * a ≤ 2 ^ (b + h) := by
  have h1 : 2 ^ b * 4 ≤ 2 ^ (b + h) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < 2) hh)
  omega

theorem stripFinishBlock_valid {b h a numBlocks : Nat} {sortL : List (Nat × Nat)}
    (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b) (hsL : IsSortingNet (2 ^ (b + h)) sortL) :
    ∀ g ∈ stripFinishBlock b h a numBlocks sortL, g.1 < g.2 ∧ g.2 < numBlocks * 2 ^ (b + h) := by
  have h2a := two_a_le_L hh hab
  intro g hg; rw [stripFinishBlock, List.mem_append, List.mem_append] at hg
  rcases hg with (h1 | h2) | h3
  · exact tileNet_valid hsL.1 numBlocks g h1
  · exact remapNet_valid (endsEmb_spec ha h2a).1 (endsEmb_spec ha h2a).2.1
      (twoMergeSweep_valid (oeMerge_valid (2 * a)) numBlocks) g h2
  · exact tileNet_valid (stripMergeEnds_valid h2a) numBlocks g h3

theorem stripFinishBlock_length_le {b h a numBlocks : Nat} (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b)
    (sortL : List (Nat × Nat)) :
    (stripFinishBlock b h a numBlocks sortL).length ≤
      numBlocks * (sortL.length + 2 * (2 * a * (b + 1) + 1) +
        ((b + 1) * (2 ^ (b + h) / 2) + (2 ^ (b + h) - 2 * a))) := by
  have h2a := two_a_le_L hh hab
  have hlog : log2Ceil (2 * a) ≤ b + 1 :=
    log2Ceil_le_of_le_pow2 (by omega) (by rw [Nat.pow_succ]; omega)
  have hoe : (oeMerge (2 * a)).length ≤ 2 * a * (b + 1) + 1 :=
    Nat.le_trans (oeMerge_length (2 * a) (by omega)) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog) 1)
  have hsw : (twoMergeSweep (2 * a) (oeMerge (2 * a)) numBlocks).length ≤ numBlocks * (2 * (2 * a * (b + 1) + 1)) := by
    rw [twoMergeSweep_length]
    have h1 := Nat.mul_le_mul (show numBlocks - 1 ≤ numBlocks by omega) hoe
    have h2 : numBlocks * (2 * (2 * a * (b + 1) + 1)) = 2 * (numBlocks * (2 * a * (b + 1) + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm numBlocks 2, Nat.mul_assoc]
    omega
  have hst := Nat.mul_le_mul_left numBlocks (stripMergeEnds_length_le (b := b) h2a)
  rw [stripFinishBlock, List.length_append, List.length_append, tileNet_length, remapNet_length, tileNet_length]
  rw [Nat.mul_add, Nat.mul_add]; omega

private theorem stripFinish_stage3_blks {b a L numBlocks : Nat} (h2a : 2 * a ≤ L) (hab : a ≤ 2 ^ b)
    {u1 u2 : Nat → Bool}
    (hu1_blk : ∀ j, j < numBlocks → IsSorted L (fun i => u1 (j * L + i)))
    (hu2_mid : ∀ j t, t < L - 2 * a → u2 (j * L + a + t) = u1 (j * L + a + t))
    (hu2_ends : IsSorted (numBlocks * (2 * a)) (fun i => u2 (endsEmb L a i))) :
    ∀ j, j < numBlocks →
      IsSorted L (fun i => applyCEs (tileNet L (stripMergeEnds b a L) numBlocks) u2 (j * L + i)) := fun j hj => by
  have hsplit : IsSplitSorted a (L - 2 * a) a (fun i => u2 (j * L + i)) := by
    refine ⟨fun x y hxy hy hx => ?_, fun x y hxy hy hx => ?_⟩
    · dsimp only at hx ⊢
      rw [← Nat.add_assoc, hu2_mid j y hy, Nat.add_assoc]
      rw [← Nat.add_assoc, hu2_mid j x (by omega), Nat.add_assoc] at hx
      exact hu1_blk j hj (a + x) (a + y) (by omega) (by omega) hx
    · have hrew : ∀ r, r < 2 * a → (if r < a then u2 (j * L + r) else u2 (j * L + (L - 2 * a + r))) =
          u2 (endsEmb L a (j * (2 * a) + r)) := fun r hr => by rw [endsEmb_block hr]; split <;> rfl
      have hlt : j * (2 * a) + y < numBlocks * (2 * a) := by
        have := Nat.mul_le_mul_right (2 * a) (show j + 1 ≤ numBlocks by omega); rw [Nat.add_one_mul j (2 * a)] at this; omega
      dsimp only at hx ⊢; rw [hrew y (by omega)]; rw [hrew x (by omega)] at hx
      exact hu2_ends (j * (2 * a) + x) (j * (2 * a) + y) (by omega) hlt hx
  intro x y hxy hy hx; dsimp only at hx ⊢
  rw [applyCEs_tileNet L (stripMergeEnds b a L) (stripMergeEnds_valid h2a) numBlocks u2 j y hj hy]
  rw [applyCEs_tileNet L (stripMergeEnds b a L) (stripMergeEnds_valid h2a) numBlocks u2 j x hj (by omega)] at hx
  exact stripMergeEnds_sorts h2a hab _ hsplit x y hxy hy hx

theorem stripFinishBlock_sorts {b h a numBlocks : Nat} {sortL : List (Nat × Nat)}
    (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b) (hsL : IsSortingNet (2 ^ (b + h)) sortL)
    (v : Nat → Bool) (herr : cutError (numBlocks * 2 ^ (b + h)) v ≤ a) :
    IsSorted (numBlocks * 2 ^ (b + h)) (applyCEs (stripFinishBlock b h a numBlocks sortL) v) := by
  let L := 2 ^ (b + h); have h2a : 2 * a ≤ L := two_a_le_L hh hab
  have hsp := endsEmb_spec (L := L) (a := a) (numBlocks := numBlocks) ha h2a
  have hsw_val := twoMergeSweep_valid (oeMerge_valid (2 * a)) numBlocks
  have hsw_in : ∀ g ∈ twoMergeSweep (2 * a) (oeMerge (2 * a)) numBlocks, g.1 < numBlocks * (2 * a) ∧ g.2 < numBlocks * (2 * a) :=
    fun g hg => by have := hsw_val g hg; omega
  have hinj : ∀ i j, i < numBlocks * (2 * a) → j < numBlocks * (2 * a) → endsEmb L a i = endsEmb L a j → i = j :=
    fun i j hi hj heq => Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with h | h; · have := hsp.1 i j h hj; omega
      · have := hsp.1 j i h hi; omega
  rw [stripFinishBlock, applyCEs_append, applyCEs_append]
  let u1 := applyCEs (tileNet L sortL numBlocks) v
  let u2 := applyCEs (remapNet (endsEmb L a) (twoMergeSweep (2 * a) (oeMerge (2 * a)) numBlocks)) u1
  let u3 := applyCEs (tileNet L (stripMergeEnds b a L) numBlocks) u2
  change IsSorted (numBlocks * L) u3
  have hu1_blk : ∀ j, j < numBlocks → IsSorted L (fun i => u1 (j * L + i)) := fun j hj x y hxy hy hx => by
    dsimp only [u1] at hx ⊢; rw [applyCEs_tileNet L sortL hsL.1 numBlocks v j y hj hy]
    rw [applyCEs_tileNet L sortL hsL.1 numBlocks v j x hj (by omega)] at hx; exact hsL.2 _ x y hxy hy hx
  have hu1_err : cutError (numBlocks * L) u1 ≤ a := Nat.le_trans (cutError_applyCEs_le (tileNet_valid hsL.1 numBlocks) v) herr
  have hrm := applyCEs_remapNet hinj hsw_in u1
  have hu2_mid : ∀ j t, t < L - 2 * a → u2 (j * L + a + t) = u1 (j * L + a + t) := fun j t ht =>
    hrm.2 _ fun i _ => hsp.2.2 i j t ht
  have hu2_ends_s : IsSorted (numBlocks * (2 * a)) (fun i => u2 (endsEmb L a i)) := by
    have hsw_s := twoMergeSweep_sorts (oeMerge_valid (2 * a)) (oeMerge_sorts (2 * a) (by omega)) numBlocks
      (fun i => u1 (endsEmb L a i)) (fun j hj x y hxy hy hx => by
        dsimp only at hx ⊢; rw [endsEmb_block hy]; rw [endsEmb_block (by omega)] at hx
        exact hu1_blk j hj _ _ (by split <;> split <;> omega) (by split <;> omega) hx)
      (Nat.le_trans (cutError_subseq_le hsp.1 hsp.2.1 u1) (by omega))
    intro x y hxy hy hx; dsimp only [u2] at hx ⊢
    rw [hrm.1 y hy]; rw [hrm.1 x (by omega)] at hx; exact hsw_s x y hxy hy hx
  have hu3_blk := stripFinish_stage3_blks h2a hab hu1_blk hu2_mid hu2_ends_s
  by_cases hzM : countZerosRange 0 (numBlocks * L) u1 = numBlocks * L
  · have hz2 : countZerosRange 0 (numBlocks * L) u2 = numBlocks * L :=
      (countZerosRange_applyCEs_conserved (N := numBlocks * L) (fun g hg => by have := remapNet_valid hsp.1 hsp.2.1 hsw_val g hg; omega) u1).trans hzM
    have hz3 : countZerosRange 0 (numBlocks * L) u3 = numBlocks * L :=
      (countZerosRange_applyCEs_conserved (N := numBlocks * L) (fun g hg => by have := tileNet_valid (stripMergeEnds_valid h2a) numBlocks g hg; omega) u2).trans hz2
    have ho3 : countOnesRange 0 (numBlocks * L) u3 = 0 := by have := countOnesRange_add_zeros 0 (numBlocks * L) u3; omega
    exact (cutError_zero_iff_sorted (numBlocks * L) u3).mp (Nat.eq_zero_of_le_zero (by have := cutError_le_ones (numBlocks * L) u3; omega))
  · have hzlt : countZerosRange 0 (numBlocks * L) u1 < numBlocks * L := by have := countZerosRange_le 0 (numBlocks * L) u1; omega
    have hsm := strip_mid_zeros h2a hu1_blk hu1_err hzlt
    let z := countZerosRange 0 (numBlocks * L) u1; let j0 := z / L; let r0 := z % L
    let c0 := countZerosRange (j0 * L + a) (L - 2 * a) u1
    have hLpos : 0 < L := Nat.pow_pos (by omega)
    have hz_eq : z = j0 * L + r0 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod z L).symm
    have hr0 : r0 < L := Nat.mod_lt z hLpos
    have hzEnds : countZerosRange 0 (numBlocks * (2 * a)) (fun i => u2 (endsEmb L a i)) = j0 * (2 * a) + (r0 - c0) := by
      have hcons := countZerosRange_applyCEs_conserved (N := numBlocks * (2 * a)) hsw_in (fun i => u1 (endsEmb L a i))
      have heq : countZerosRange 0 (numBlocks * (2 * a)) (fun i => u2 (endsEmb L a i)) =
          countZerosRange 0 (numBlocks * (2 * a)) (applyCEs (twoMergeSweep (2 * a) (oeMerge (2 * a)) numBlocks) (fun i => u1 (endsEmb L a i))) :=
        sumFin_congr fun i hi => by rw [Nat.zero_add]; exact congrArg (fun b => if b then 0 else 1) (hrm.1 i hi)
      have htot := countZeros_total_ends_mid h2a numBlocks u1
      have hmul : j0 * (L - 2 * a) + j0 * (2 * a) = j0 * L := by rw [← Nat.mul_add, Nat.sub_add_cancel h2a]
      have hsm4 : sumFin numBlocks (fun j => countZerosRange (j * L + a) (L - 2 * a) u1) = j0 * (L - 2 * a) + c0 := hsm.2.2.2
      have hsm3 : c0 ≤ r0 ∧ r0 ≤ c0 + 2 * a := hsm.2.2.1; omega
    refine isSorted_of_block_zeros (z := z) hu3_blk fun j hj => ?_
    have hcons3 : countZerosRange (j * L) L u3 = countZerosRange (j * L) L u2 := by
      have h1 := countZerosRange_applyCEs_conserved (N := L) (fun g hg => by have := stripMergeEnds_valid (b := b) h2a g hg; omega) (fun i => u2 (j * L + i))
      have hL' : countZerosRange 0 L (applyCEs (stripMergeEnds b a L) (fun i => u2 (j * L + i))) = countZerosRange (j * L) L u3 :=
        sumFin_congr fun i hi => by rw [Nat.zero_add]; exact congrArg (fun x => if x then 0 else 1) (applyCEs_tileNet L _ (stripMergeEnds_valid h2a) numBlocks u2 j i hj hi).symm
      have hR' : countZerosRange 0 L (fun i => u2 (j * L + i)) = countZerosRange (j * L) L u2 := sumFin_congr fun _ _ => by rw [Nat.zero_add]
      omega
    have hmid2 : countZerosRange (j * L + a) (L - 2 * a) u2 = countZerosRange (j * L + a) (L - 2 * a) u1 := sumFin_congr fun t ht => by rw [hu2_mid j t ht]
    have hsm3 : c0 ≤ r0 ∧ r0 ≤ c0 + 2 * a := hsm.2.2.1
    have hends_j := strip_ends_block_zeros hj (show r0 - c0 ≤ 2 * a by omega) hu2_ends_s hzEnds
    rw [hcons3, countZeros_block_ends_mid h2a j u2, hmid2, hends_j]
    have hja : (j + 1) * L = j * L + L := Nat.add_one_mul j L
    by_cases hj1 : j < j0
    · have hle := Nat.mul_le_mul_right L (show j + 1 ≤ j0 by omega); rw [Nat.add_one_mul j L] at hle
      have hl : countZerosRange (j * L + a) (L - 2 * a) u1 = L - 2 * a := hsm.1 j hj1; simp only [hj1, ↓reduceIte]; omega
    · by_cases hj2 : j = j0
      · subst hj2; simp only [hj1, ↓reduceIte]; omega
      · have hle := Nat.mul_le_mul_right L (show j0 + 1 ≤ j by omega); rw [Nat.add_one_mul j0 L] at hle
        have hr : countZerosRange (j * L + a) (L - 2 * a) u1 = 0 := hsm.2.1 j (by change j0 < j; omega) hj; simp only [hj1, hj2, ↓reduceIte]; omega

def stripFinish (b h a N : Nat) (sortL : List (Nat × Nat)) : List (Nat × Nat) :=
  let L := 2 ^ (b + h)
  pruneNet N (stripFinishBlock b h a ((N + L - 1) / L) sortL)

theorem stripFinish_valid {b h a N : Nat} {sortL : List (Nat × Nat)}
    (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b) (hsL : IsSortingNet (2 ^ (b + h)) sortL) :
    ∀ g ∈ stripFinish b h a N sortL, g.1 < g.2 ∧ g.2 < N :=
  pruneNet_valid (fun g hg => (stripFinishBlock_valid hh ha hab hsL g hg).1)

theorem stripFinish_length_le {b h a N : Nat} (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b)
    (sortL : List (Nat × Nat)) :
    (stripFinish b h a N sortL).length ≤
      ((N + 2 ^ (b + h) - 1) / 2 ^ (b + h)) *
        (sortL.length + 2 * (2 * a * (b + 1) + 1) + ((b + 1) * (2 ^ (b + h) / 2) + (2 ^ (b + h) - 2 * a))) :=
  Nat.le_trans (pruneNet_length_le N _) (stripFinishBlock_length_le hh ha hab sortL)

theorem stripFinish_sorts {b h a N : Nat} {sortL : List (Nat × Nat)}
    (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b) (hsL : IsSortingNet (2 ^ (b + h)) sortL)
    (v : Nat → Bool) (herr : cutError N v ≤ a) :
    IsSorted N (applyCEs (stripFinish b h a N sortL) v) := by
  let L := 2 ^ (b + h); let numBlocks := (N + L - 1) / L
  have hLpos : 0 < L := Nat.pow_pos (by omega)
  have hNM : N ≤ numBlocks * L := by
    have hdiv := Nat.div_add_mod (N + L - 1) L; have hmod := Nat.mod_lt (N + L - 1) hLpos
    dsimp only [numBlocks]; rw [Nat.mul_comm] at hdiv; omega
  have hpad : cutError (numBlocks * L) (fun w => if w < N then v w else true) ≤ a := by
    rw [cutError_pad_high hNM]; exact herr
  have hce0 := (cutError_zero_iff_sorted _ _).mpr (stripFinishBlock_sorts hh ha hab hsL _ hpad)
  exact (cutError_zero_iff_sorted N _).mp (by
    rw [stripFinish, cutError_pruneNet_eq hNM (stripFinishBlock_valid hh ha hab hsL) v, hce0])

theorem exists_stripFinish_Fg_padded {b h a numBlocks C_L : Nat} (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b)
    (hsL : ∃ s, IsSortingNet (2 ^ (b + h)) s ∧ s.length ≤ C_L) :
    ∃ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < numBlocks * 2 ^ (b + h)) ∧
      net.length ≤ numBlocks * (C_L + 2 * (2 * a * (b + 1) + 1) +
        ((b + 1) * (2 ^ (b + h) / 2) + (2 ^ (b + h) - 2 * a))) ∧
      ∀ v : Nat → Bool, cutError (numBlocks * 2 ^ (b + h)) v ≤ a →
        IsSorted (numBlocks * 2 ^ (b + h)) (applyCEs net v) := by
  rcases hsL with ⟨s, hs, hl⟩
  refine ⟨stripFinishBlock b h a numBlocks s, stripFinishBlock_valid hh ha hab hs, ?_, stripFinishBlock_sorts hh ha hab hs⟩
  exact Nat.le_trans (stripFinishBlock_length_le hh ha hab s) (Nat.mul_le_mul_left _ (by omega))

theorem exists_stripFinish_Fg {b h a N C_L : Nat} (hh : 2 ≤ h) (ha : 1 ≤ a) (hab : a ≤ 2 ^ b)
    (hsL : ∃ s, IsSortingNet (2 ^ (b + h)) s ∧ s.length ≤ C_L) :
    ∃ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      net.length ≤ ((N + 2 ^ (b + h) - 1) / 2 ^ (b + h)) *
        (C_L + 2 * (2 * a * (b + 1) + 1) + ((b + 1) * (2 ^ (b + h) / 2) + (2 ^ (b + h) - 2 * a))) ∧
      ∀ v : Nat → Bool, cutError N v ≤ a → IsSorted N (applyCEs net v) := by
  rcases hsL with ⟨s, hs, hl⟩
  refine ⟨stripFinish b h a N s, stripFinish_valid hh ha hab hs, ?_, stripFinish_sorts hh ha hab hs⟩
  exact Nat.le_trans (stripFinish_length_le hh ha hab s) (Nat.mul_le_mul_left _ (by omega))

end ReserveLiftFinish

end
