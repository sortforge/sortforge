module

public import ReserveLiftFinishBase

/-!
# `ReserveLiftFinishHelp`: Ends Embedding and Middle/Ends Zero Accounting for Lemma `strip`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides `endsEmb`, `countZeros_block_ends_mid`, `countZeros_total_ends_mid`, `strip_mid_zeros`,
and `strip_ends_block_zeros` used by `ReserveLiftFinish`.
-/

@[expose] public section

namespace ReserveLiftFinish

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftOddEven ReserveLiftStripMerge

/-! ### Section 1: Ends Embedding `endsEmb` -/

def endsEmb (L a idx : Nat) : Nat :=
  (idx / (2 * a)) * L + if idx % (2 * a) < a then idx % (2 * a) else L - 2 * a + idx % (2 * a)

theorem endsEmb_block {L a j r : Nat} (hr : r < 2 * a) :
    endsEmb L a (j * (2 * a) + r) = j * L + if r < a then r else L - 2 * a + r := by
  have hpos : 0 < 2 * a := by omega
  unfold endsEmb
  have hdiv : (j * (2 * a) + r) / (2 * a) = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmod : (j * (2 * a) + r) % (2 * a) = r := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]

theorem endsEmb_spec {L a numBlocks : Nat} (ha : 1 ≤ a) (h2a : 2 * a ≤ L) :
    (∀ i j, i < j → j < numBlocks * (2 * a) → endsEmb L a i < endsEmb L a j) ∧
    (∀ i, i < numBlocks * (2 * a) → endsEmb L a i < numBlocks * L) ∧
    (∀ i j t, t < L - 2 * a → endsEmb L a i ≠ j * L + a + t) := by
  have hpos : 0 < 2 * a := by omega
  refine ⟨fun i j hij _ => ?_, fun i hi => ?_, fun i j t ht heq => ?_⟩
  · unfold endsEmb
    have hmi := Nat.mod_lt i hpos; have hmj := Nat.mod_lt j hpos
    have hdi := Nat.div_add_mod i (2 * a); have hdj := Nat.div_add_mod j (2 * a)
    by_cases hq : i / (2 * a) = j / (2 * a)
    · rw [hq] at hdi ⊢; split <;> split <;> omega
    · have hlt : i / (2 * a) + 1 ≤ j / (2 * a) := by
        by_cases hgt : j / (2 * a) < i / (2 * a)
        · have hm := Nat.mul_le_mul_left (2 * a) (show j / (2 * a) + 1 ≤ i / (2 * a) by omega)
          rw [Nat.mul_add, Nat.mul_one] at hm; omega
        · omega
      have hmul := Nat.mul_le_mul_right L hlt; rw [Nat.add_one_mul] at hmul
      split <;> split <;> omega
  · unfold endsEmb; have hm := Nat.mod_lt i hpos
    have hq : i / (2 * a) + 1 ≤ numBlocks := by have := (Nat.div_lt_iff_lt_mul hpos).mpr hi; omega
    have hmul := Nat.mul_le_mul_right L hq; rw [Nat.add_one_mul] at hmul; split <;> omega
  · unfold endsEmb at heq; have hm := Nat.mod_lt i hpos
    by_cases hq : i / (2 * a) = j
    · rw [hq] at heq; split at heq <;> omega
    · by_cases hlt : i / (2 * a) < j
      · have hmul := Nat.mul_le_mul_right L (show i / (2 * a) + 1 ≤ j by omega)
        rw [Nat.add_one_mul] at hmul; split at heq <;> omega
      · have hmul := Nat.mul_le_mul_right L (show j + 1 ≤ i / (2 * a) by omega)
        rw [Nat.add_one_mul] at hmul; split at heq <;> omega

/-! ### Section 2: Middle-Block and Ends-Block Zero Accounting -/

theorem countZeros_block_ends_mid {L a : Nat} (h2a : 2 * a ≤ L) (j : Nat) (u : Nat → Bool) :
    countZerosRange (j * L) L u =
      countZerosRange (j * L + a) (L - 2 * a) u +
      countZerosRange (j * (2 * a)) (2 * a) (fun i => u (endsEmb L a i)) := by
  have h1 := countZerosRange_split (j * L) a (L - a) u
  have h2 := countZerosRange_split (j * L + a) (L - 2 * a) a u
  rw [show a + (L - a) = L by omega] at h1
  rw [show L - 2 * a + a = L - a by omega, show j * L + a + (L - 2 * a) = j * L + (L - a) by omega] at h2
  have he := countZerosRange_split (j * (2 * a)) a a (fun i => u (endsEmb L a i))
  rw [show a + a = 2 * a by omega] at he
  have hL : countZerosRange (j * (2 * a)) a (fun i => u (endsEmb L a i)) = countZerosRange (j * L) a u :=
    sumFin_congr fun i hi => congrArg (fun x => if u x then 0 else 1) (by rw [endsEmb_block (by omega)]; simp [hi])
  have hR : countZerosRange (j * (2 * a) + a) a (fun i => u (endsEmb L a i)) = countZerosRange (j * L + (L - a)) a u :=
    sumFin_congr fun i hi => congrArg (fun x => if u x then 0 else 1) (by
      rw [Nat.add_assoc, endsEmb_block (by omega)]; simp only [show ¬(a + i < a) by omega, ↓reduceIte]; omega)
  omega

theorem countZeros_total_ends_mid {L a : Nat} (h2a : 2 * a ≤ L) :
    ∀ numBlocks (u : Nat → Bool), countZerosRange 0 (numBlocks * L) u =
      sumFin numBlocks (fun j => countZerosRange (j * L + a) (L - 2 * a) u) +
      countZerosRange 0 (numBlocks * (2 * a)) (fun i => u (endsEmb L a i))
  | 0, _ => by simp [countZerosRange, sumFin]
  | k + 1, u => by
    have ih := countZeros_total_ends_mid h2a k u
    have h1 := countZerosRange_split 0 (k * L) L u; rw [Nat.zero_add, ← Nat.add_one_mul] at h1
    have h2 := countZerosRange_split 0 (k * (2 * a)) (2 * a) (fun i => u (endsEmb L a i))
    rw [Nat.zero_add, ← Nat.add_one_mul] at h2
    have hb := countZeros_block_ends_mid h2a k u; simp only [sumFin]; omega

private theorem countZerosRange_sorted_mid {L a : Nat} (h2a : 2 * a ≤ L) {w : Nat → Bool} (hs : IsSorted L w) :
    countZerosRange a (L - 2 * a) w = min (L - 2 * a) (countZerosRange 0 L w - a) := by
  let y := countZerosRange 0 L w
  have hcon : countZerosRange a (L - 2 * a) w = countZerosRange 0 (L - 2 * a) (fun i => decide (min (L - 2 * a) (y - a) ≤ i)) :=
    sumFin_congr fun i hi => by
      rw [Nat.zero_add, isSorted_eq_decide hs (a + i) (by omega)]
      change (if decide (y ≤ a + i) then 0 else 1) = if decide (min (L - 2 * a) (y - a) ≤ i) then 0 else 1
      by_cases h : y ≤ a + i <;> simp [h, show (min (L - 2 * a) (y - a) ≤ i) ↔ (y ≤ a + i) by omega]
  rw [hcon, countZerosRange_decide _ _ (Nat.min_le_left _ _)]

theorem strip_mid_zeros {L a numBlocks : Nat} (h2a : 2 * a ≤ L) {u1 : Nat → Bool}
    (hblk : ∀ j, j < numBlocks → IsSorted L (fun i => u1 (j * L + i)))
    (herr : cutError (numBlocks * L) u1 ≤ a) (hzlt : countZerosRange 0 (numBlocks * L) u1 < numBlocks * L) :
    let z := countZerosRange 0 (numBlocks * L) u1
    let j0 := z / L; let r0 := z % L; let c0 := countZerosRange (j0 * L + a) (L - 2 * a) u1
    (∀ j, j < j0 → countZerosRange (j * L + a) (L - 2 * a) u1 = L - 2 * a) ∧
    (∀ j, j0 < j → j < numBlocks → countZerosRange (j * L + a) (L - 2 * a) u1 = 0) ∧
    (c0 ≤ r0 ∧ r0 ≤ c0 + 2 * a) ∧
    sumFin numBlocks (fun j => countZerosRange (j * L + a) (L - 2 * a) u1) = j0 * (L - 2 * a) + c0 := by
  let M := numBlocks * L; let z := countZerosRange 0 M u1
  have hLpos : 0 < L := Nat.pos_of_ne_zero fun h => by subst h; simp at hzlt
  let j0 := z / L; let r0 := z % L; let c0 := countZerosRange (j0 * L + a) (L - 2 * a) u1
  have hj0 : j0 < numBlocks := (Nat.div_lt_iff_lt_mul hLpos).mpr hzlt
  have hr0 : r0 < L := Nat.mod_lt z hLpos
  have hz_eq : z = j0 * L + r0 := by rw [Nat.mul_comm]; exact (Nat.div_add_mod z L).symm
  have hmid : ∀ j, j < numBlocks → countZerosRange (j * L + a) (L - 2 * a) u1 =
      min (L - 2 * a) (countZerosRange (j * L) L u1 - a) := fun j hj => by
    have h := countZerosRange_sorted_mid h2a (hblk j hj)
    have hL : countZerosRange a (L - 2 * a) (fun i => u1 (j * L + i)) = countZerosRange (j * L + a) (L - 2 * a) u1 :=
      sumFin_congr fun _ _ => by rw [Nat.add_assoc]
    have hR : countZerosRange 0 L (fun i => u1 (j * L + i)) = countZerosRange (j * L) L u1 :=
      sumFin_congr fun _ _ => by rw [Nat.zero_add]
    omega
  have hleft : ∀ j, j < j0 → countZerosRange (j * L + a) (L - 2 * a) u1 = L - 2 * a := fun j hj => by
    have hle : (j + 1) * L ≤ j0 * L := Nat.mul_le_mul_right L (by omega)
    have h1 := countOnesRange_split 0 (j * L) L u1; rw [Nat.zero_add, ← Nat.add_one_mul] at h1
    have h2 := countOnesRange_split 0 ((j + 1) * L) (z - (j + 1) * L) u1; rw [Nat.add_sub_of_le (by omega)] at h2
    have h3 := countOnesRange_add_zeros (j * L) L u1; unfold cutError at herr
    have hm := hmid j (by omega); dsimp only [M, z] at h2 herr; omega
  have hright : ∀ j, j0 < j → j < numBlocks → countZerosRange (j * L + a) (L - 2 * a) u1 = 0 := fun j hj1 hj2 => by
    have hle1 : (j0 + 1) * L ≤ j * L := Nat.mul_le_mul_right L (by omega)
    have hle2 : (j + 1) * L ≤ M := Nat.mul_le_mul_right L (by omega)
    have hja : j0 * L + L = (j0 + 1) * L := by rw [Nat.add_one_mul]
    have hjb : j * L + L = (j + 1) * L := by rw [Nat.add_one_mul]
    have h1 := countZerosRange_split z (j * L - z) (M - j * L) u1
    rw [show j * L - z + (M - j * L) = M - z by omega, show z + (j * L - z) = j * L by omega] at h1
    have h2 := countZerosRange_split (j * L) L (M - (j + 1) * L) u1
    rw [hjb, show L + (M - (j + 1) * L) = M - j * L by omega] at h2
    rw [cutError_eq_suffix_zeros] at herr; have hm := hmid j hj2; dsimp only [M, z] at h1 h2 herr; omega
  have hc0_bd : c0 ≤ r0 ∧ r0 ≤ c0 + 2 * a := by
    have hja : j0 * L + L = (j0 + 1) * L := by rw [Nat.add_one_mul]
    have hle : (j0 + 1) * L ≤ M := Nat.mul_le_mul_right L (by omega)
    have hu : countOnesRange 0 (j0 * L) u1 ≤ a := by
      have hsp := countOnesRange_split 0 (j0 * L) r0 u1; rw [← hz_eq] at hsp
      unfold cutError at herr; dsimp only [M, z] at hsp herr; omega
    have hv : countZerosRange ((j0 + 1) * L) (M - (j0 + 1) * L) u1 ≤ a := by
      have hsp := countZerosRange_split z ((j0 + 1) * L - z) (M - (j0 + 1) * L) u1
      rw [show (j0 + 1) * L - z + (M - (j0 + 1) * L) = M - z by omega, show z + ((j0 + 1) * L - z) = (j0 + 1) * L by omega] at hsp
      rw [cutError_eq_suffix_zeros] at herr; dsimp only [M, z] at hsp herr ⊢; omega
    have hsp1 := countZerosRange_split 0 ((j0 + 1) * L) (M - (j0 + 1) * L) u1
    rw [Nat.zero_add, Nat.add_sub_of_le hle] at hsp1
    have hsp2 := countZerosRange_split 0 (j0 * L) L u1; rw [Nat.zero_add, hja] at hsp2
    have hadd := countOnesRange_add_zeros 0 (j0 * L) u1
    have hm := hmid j0 hj0; dsimp only [M, z, c0] at hsp1 hm hv hz_eq ⊢; omega
  refine ⟨hleft, hright, hc0_bd, ?_⟩
  have hsum : ∀ n, n ≤ numBlocks → sumFin n (fun j => countZerosRange (j * L + a) (L - 2 * a) u1) =
      if n ≤ j0 then n * (L - 2 * a) else j0 * (L - 2 * a) + c0 := by
    intro n; induction n with
    | zero => intro _; simp [sumFin]
    | succ k ih =>
      intro hk; simp only [sumFin]; rw [ih (by omega)]
      by_cases h1 : k < j0
      · rw [hleft k h1]; simp only [show k ≤ j0 by omega, show k + 1 ≤ j0 by omega, ↓reduceIte, Nat.add_one_mul]
      · by_cases h2 : k = j0
        · subst h2; simp only [Nat.le_refl, show ¬(j0 + 1 ≤ j0) by omega, ↓reduceIte]; rfl
        · rw [hright k (by omega) (by omega)]; simp only [show ¬(k ≤ j0) by omega, show ¬(k + 1 ≤ j0) by omega, ↓reduceIte, Nat.add_zero]
  have := hsum numBlocks (Nat.le_refl _); simp only [show ¬(numBlocks ≤ j0) by omega, ↓reduceIte] at this; exact this

theorem strip_ends_block_zeros {numBlocks A j0 d j : Nat} (hj : j < numBlocks) (hd : d ≤ A)
    {w : Nat → Bool} (hs : IsSorted (numBlocks * A) w) (hz : countZerosRange 0 (numBlocks * A) w = j0 * A + d) :
    countZerosRange (j * A) A w = if j < j0 then A else if j = j0 then d else 0 := by
  have hdec : ∀ i, i < A → w (j * A + i) = decide (countZerosRange 0 (numBlocks * A) w ≤ j * A + i) := fun i hi =>
    isSorted_eq_decide hs (j * A + i) (by
      have := Nat.mul_le_mul_right A (show j + 1 ≤ numBlocks by omega); rw [Nat.add_one_mul] at this; omega)
  by_cases hj1 : j < j0
  · simp only [hj1, ↓reduceIte]
    have hle := Nat.mul_le_mul_right A (show j + 1 ≤ j0 by omega); rw [Nat.add_one_mul] at hle
    rw [show countZerosRange (j * A) A w = sumFin A (fun _ => 1) from
      sumFin_congr fun i hi => by rw [hdec i hi, hz]; simp [show ¬(j0 * A + d ≤ j * A + i) by omega],
      sumFin_const, Nat.mul_one]
  · by_cases hj2 : j = j0
    · subst hj2; simp only [hj1, ↓reduceIte]
      have hc : countZerosRange (j * A) A w = countZerosRange 0 A (fun i => decide (d ≤ i)) :=
        sumFin_congr fun i hi => by
          rw [Nat.zero_add, hdec i hi, hz]
          by_cases h : d ≤ i <;> simp [h, show (j * A + d ≤ j * A + i) ↔ (d ≤ i) by omega]
      rw [hc, countZerosRange_decide A d hd]
    · simp only [hj1, hj2, ↓reduceIte]
      have hle := Nat.mul_le_mul_right A (show j0 + 1 ≤ j by omega); rw [Nat.add_one_mul] at hle
      rw [show countZerosRange (j * A) A w = sumFin A (fun _ => 0) from
        sumFin_congr fun i hi => by rw [hdec i hi, hz]; simp [show j0 * A + d ≤ j * A + i by omega],
        sumFin_const, Nat.mul_zero]

end ReserveLiftFinish

end
