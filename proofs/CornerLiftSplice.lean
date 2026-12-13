module

public import PeriodicMerge
public import YoungCornerSort
public import BitSim
public import NetAlgebra
public import PGateDisjoint
public import B2Pair
public import CornerLiftCore
public import CornerLiftTransfer
public import CornerLiftCert
public import CornerLiftSpliceBits

/-!
# Soundness of `splice 64` and `splice 128` Certificates

Pure-core Lean 4.35 soundness proofs connecting `CornerLiftCert` (`decide +kernel`) to
`splice64_spec` and `splice128_spec`.
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge
open YoungCornerSort
open BitSim
open CornerLiftCert

theorem isSorted_of_checkSortedMaskedT (d len mask : Nat) (t : Tree Nat) (idx : Nat)
    (hm : Nat.testBit mask idx = true) (hc : checkSortedMaskedT d len mask t = true) :
    IsSorted len (fun w => Nat.testBit (Tree.get d t w) idx) := by
  have hstep : ∀ k s, checkSortedMaskedFrom d len mask t k s = true →
      ∀ i, s ≤ i → i < s + k → i + 1 < len →
        Nat.testBit (Tree.get d t i) idx = true → Nat.testBit (Tree.get d t (i + 1)) idx = true := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _ _; omega
    | succ m ih =>
      intro s hcs i hsi him hlt hi; simp only [checkSortedMaskedFrom] at hcs
      by_cases hs : s + 1 < len
      · simp only [hs, ↓reduceIte] at hcs
        by_cases hland : (((Tree.get d t s &&& mask) &&& Tree.get d t (s + 1)) == (Tree.get d t s &&& mask)) = true
        · simp only [hland, ↓reduceIte] at hcs
          by_cases his : i = s
          · subst his
            have htb := congrArg (fun x => Nat.testBit x idx) (beq_iff_eq.mp hland)
            rw [Nat.testBit_and, Nat.testBit_and, hi, hm] at htb; simpa using htb
          · exact ih (s + 1) hcs i (by omega) (by omega) hlt hi
        · simp only [hland] at hcs; cases hcs
      · omega
  intro i j hij hj hi
  have hrec : ∀ delta, i + delta < len → Nat.testBit (Tree.get d t (i + delta)) idx = true := by
    intro delta; induction delta with
    | zero => intro _; exact hi
    | succ m ih => intro hlt; exact hstep len 0 hc (i + m) (Nat.zero_le _) (by omega) (by omega) (ih (by omega))
  have h := hrec (j - i) (by omega); rwa [show i + (j - i) = j by omega] at h

theorem countZeros_quadVec (L A B C D : Nat) (hA : A ≤ L) (hB : B ≤ L) (hC : C ≤ L) (hD : D ≤ L) :
    countZeros (4 * L) (quadVec A B C D) = A + B + C + D := by
  have hrec : ∀ m, m ≤ L → countZeros (4 * m) (quadVec A B C D) = min A m + min B m + min C m + min D m := by
    intro m; induction m with
    | zero => intro _; simp [countZeros, countZeros1D, sumRange]
    | succ k ih =>
      intro hk; rw [show 4 * (k + 1) = 4 * k + 4 by omega]; unfold countZeros countZeros1D; simp only [sumRange]
      have hih := ih (by omega); unfold countZeros countZeros1D at hih; rw [hih]
      have hq : ∀ r, r < 4 → quadVec A B C D (4 * k + r) =
          decide ((if r = 0 then A else if r = 1 then B else if r = 2 then C else D) ≤ k) := fun r hr => by
        unfold quadVec ProfileInit; rw [show (4 * k + r) / 4 = k by omega, show (4 * k + r) % 4 = r by omega]
      have hq0 := hq 0 (by omega); simp only [Nat.add_zero] at hq0
      rw [hq0, hq 1 (by omega), hq 2 (by omega), hq 3 (by omega)]
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
        show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]
      by_cases ha : A ≤ k <;> by_cases hb : B ≤ k <;> by_cases hc : C ≤ k <;> by_cases hd : D ≤ k <;>
        simp only [ha, hb, hc, hd, decide_true, decide_false, ↓reduceIte, Bool.true_eq_false] <;> omega
  have h := hrec L (Nat.le_refl L)
  rw [Nat.min_eq_left hA, Nat.min_eq_left hB, Nat.min_eq_left hC, Nat.min_eq_left hD] at h; exact h

theorem splice_cert_sound (d L : Nat) (hL : L = 64 ∨ 128 ≤ L) (hpow : 4 * L = 2 ^ d)
    (hnonexc : checkSpliceNonExc d L = true)
    (hlow : checkSingleProfile d L 2 2 2 0 5 6 = true)
    (hhigh : checkSingleProfile d L L (L - 2) (L - 2) (L - 2) (4 * L - 7) (4 * L - 6) = true) :
    ∀ A B C D, InQPlus 8 L A B C D →
      if A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0 then
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
          if w = 5 then true else if w = 6 then false else decide (6 ≤ w)
      else if A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2 then
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
          if w = 4 * L - 7 then true else if w = 4 * L - 6 then false else decide (4 * L - 6 ≤ w)
      else
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w = decide (A + B + C + D ≤ w) := by
  have hsingle : ∀ A B C D j1 j2, checkSingleProfile d L A B C D j1 j2 = true →
      ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
        if w = j1 then true else if w = j2 then false else decide (A + B + C + D ≤ w) := by
    intro A B C D j1 j2 hchk w hw
    unfold checkSingleProfile at hchk
    have heq := beq_iff_eq.mp (List.all_eq_true.mp hchk w (List.mem_range.mpr hw))
    have hev := testBit_applyGatesT d (splice L) (fun g hg => by have := splice_valid L hL g hg; omega)
      (buildTree (fun w => let r := w / 4; let q := w % 4
        let z := if q == 0 then A else if q == 1 then B else if q == 2 then C else D
        if z ≤ r then 1 else 0) d 0) (buildTree_full _ d 0) (quadVec A B C D) 0 (fun x hx => by
        rw [buildTree_get _ d 0 x hx, Nat.zero_add]; unfold quadVec ProfileInit
        have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp only [h, beq_self_eq_true, ↓reduceIte,
          show (1 == 0) = false by decide, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
          show (3 == 0) = false by decide, show (3 == 1) = false by decide, show (3 == 2) = false by decide,
          Bool.false_eq_true, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
          show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega] <;>
          (split <;> simp_all)) w (by omega)
    rw [← hev, heq]; by_cases h1 : w = j1
    · simp [h1]
    · by_cases h2 : w = j2
      · simp [h2, show j2 ≠ j1 by omega]
      · simp only [h1, h2, beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        by_cases ht : A + B + C + D ≤ w <;> simp [ht]
  intro A B C D hP
  split
  · next h1 => rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; exact hsingle 2 2 2 0 5 6 hlow
  · next h1 =>
    split
    · next h2 =>
      rcases h2 with ⟨hA2, hB2, hC2, hD2⟩; rw [hA2, hB2, hC2, hD2]
      intro w hw; rw [hsingle L (L - 2) (L - 2) (L - 2) (4 * L - 7) (4 * L - 6) hhigh w hw]
      congr 1; congr 1; rw [decide_eq_decide]; omega
    · next h2 =>
      rcases hP with ⟨hDB, hBA, hDC, hCA, hAL, hAB8, hAC8, hBD8, hCD8, hloP, hhiP⟩
      rcases mem_shapes8 (A - D) (B - D) (C - D) hBD8 hCD8 (by omega) (by omega) with ⟨k, hk, hsk⟩
      let idx := k * (L + 1) + D
      have hinit : ∀ w, w < 2 ^ d → Nat.testBit (Tree.get d (buildSpliceTree d L) w) idx = quadVec A B C D w := fun w hw => by
        unfold buildSpliceTree; rw [buildTree_get _ d 0 w hw, Nat.zero_add]
        simp only [show w < 4 * L by omega, ↓reduceIte]
        have hsc_le : shapeCoord (w % 4) (shapes8[k]'hk) ≤ 16 := by
          rw [hsk]; unfold shapeCoord; dsimp only; split <;> (try split) <;> (try split) <;> omega
        have hwm := testBit_wireMask_eq (L + 1) (w / 4) (w % 4) k D (by omega) hk (by omega) hsc_le
        have htbl : (if w % 4 == 0 then posMaskTable (L + 1) 0
            else if w % 4 == 1 then posMaskTable (L + 1) 1
            else if w % 4 == 2 then posMaskTable (L + 1) 2 else posMaskTable (L + 1) 3) = posMaskTable (L + 1) (w % 4) := by
          have : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
        rw [htbl, hwm, hsk]; unfold quadVec ProfileInit shapeCoord; dsimp only
        have : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
        rcases this with h | h | h | h <;> simp [h, decide_eq_decide] <;> omega
      have hvm : Nat.testBit (validMask L) idx = true := by
        have h := testBit_validMask L k D hk (by omega); rw [hsk] at h; dsimp only at h; rw [h, decide_eq_true_eq]
        have hdiff : (if B - D + (C - D) ≤ A - D then A - D - (B - D) - (C - D) else B - D + (C - D) - (A - D)) =
            quadAbs A B C D := by unfold quadAbs; split <;> split <;> omega
        have hst : shapeTri (A - D) (B - D) (C - D) = tri (quadAbs A B C D) := by
          unfold shapeTri tri; dsimp only; rw [hdiff]
        rw [hst]
        have hc1 : ((A - D == 2) && (B - D == 2) && (C - D == 2)) = true → D ≠ 0 := fun heq => by
          simp only [Bool.and_eq_true, beq_iff_eq] at heq; omega
        have hc2 : ((A - D == 2) && (B - D == 0) && (C - D == 0)) = true → D ≠ L - 2 := fun heq => by
          simp only [Bool.and_eq_true, beq_iff_eq] at heq; omega
        constructor
        · split
          · next hne => have := hc1 hne; omega
          · split
            · omega
            · next hne => rcases hloP with ⟨rfl, himb⟩ | htr; { simp [beq_iff_eq] at hne; omega }; { exact htr }
        · split
          · next hne => have := hc2 hne; simp only [Bool.and_eq_true, beq_iff_eq] at hne; omega
          · split
            · omega
            · next hne => rcases hhiP with ⟨rfl, himb⟩ | htr; { simp [beq_iff_eq] at hne; omega }; { omega }
      have hev := testBit_applyGatesT d (splice L) (fun g hg => by have := splice_valid L hL g hg; omega)
        (buildSpliceTree d L) (buildTree_full _ d 0) (quadVec A B C D) idx hinit
      have hsort : IsSorted (4 * L) (YoungCornerSort.applyCEs (splice L) (quadVec A B C D)) := by
        have hs := isSorted_of_checkSortedMaskedT d (4 * L) (validMask L) _ idx hvm hnonexc
        intro i j hij hj hi; rw [← hev j (by omega)]; rw [← hev i (by omega)] at hi; exact hs i j hij hj hi
      have hcz := countZeros_applyCEs (4 * L) (splice L)
        (fun g hg => ⟨Nat.lt_trans (splice_valid L hL g hg).1 (splice_valid L hL g hg).2, (splice_valid L hL g hg).2⟩) (quadVec A B C D)
      rw [countZeros_quadVec L A B C D hAL (by omega) (by omega) (by omega)] at hcz
      intro w hw; rw [isSorted_iff_decide_countZeros (4 * L) _ hsort w hw, hcz]

theorem splice64_spec :
    ∀ A B C D, InQPlus 8 64 A B C D →
      if A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0 then
        ∀ w, w < 256 → YoungCornerSort.applyCEs (splice 64) (quadVec A B C D) w =
          if w = 5 then true else if w = 6 then false else decide (6 ≤ w)
      else if A = 64 ∧ B = 62 ∧ C = 62 ∧ D = 62 then
        ∀ w, w < 256 → YoungCornerSort.applyCEs (splice 64) (quadVec A B C D) w =
          if w = 249 then true else if w = 250 then false else decide (250 ≤ w)
      else
        ∀ w, w < 256 → YoungCornerSort.applyCEs (splice 64) (quadVec A B C D) w = decide (A + B + C + D ≤ w) :=
  splice_cert_sound 8 64 (Or.inl rfl) (by decide) splice64_nonexc_cert splice64_low_exc_cert splice64_high_exc_cert

theorem splice128_spec :
    ∀ A B C D, InQPlus 8 128 A B C D →
      if A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0 then
        ∀ w, w < 512 → YoungCornerSort.applyCEs (splice 128) (quadVec A B C D) w =
          if w = 5 then true else if w = 6 then false else decide (6 ≤ w)
      else if A = 128 ∧ B = 126 ∧ C = 126 ∧ D = 126 then
        ∀ w, w < 512 → YoungCornerSort.applyCEs (splice 128) (quadVec A B C D) w =
          if w = 505 then true else if w = 506 then false else decide (506 ≤ w)
      else
        ∀ w, w < 512 → YoungCornerSort.applyCEs (splice 128) (quadVec A B C D) w = decide (A + B + C + D ≤ w) :=
  splice_cert_sound 9 128 (Or.inr (Nat.le_refl 128)) (by decide) splice128_nonexc_cert splice128_low_exc_cert splice128_high_exc_cert

end CornerLift
