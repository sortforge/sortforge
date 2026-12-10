module

public import WindowFinisher
public import SubQuadraticSortWrap

/-!
# SubQuadraticSortZigZag: Operational Soundness of Period-`R` `PL / SR` Zig-Zag & Multi-Zoom Recursion

Pure core Lean 4.35.0 (zero Mathlib, zero external dependencies, zero `sorry`, zero `native_decide`,
standard axioms only):
1. Clamped bi-infinite `Int`-indexed prefix-ones / suffix-zeros counts (`prefOnes`, `sufZeros`),
   exact global-sum identity, 180°-reversal duality (`revVec`), and `2×` zoom halving.
2. Outer block-sweep combinators (`zigBlocks`, `zagBlocks`, `oeOddBlocks`, `oeEvenBlocks`) with
   exact gate counts, standardness, and `revNet` duality.
3. Operational soundness of `verifyRzigRzagRow` (`verifyRzigRzag_sound`, using `revNet` duality so
   `Rzag` takes 10 lines!).
4. Operational soundness of `verifyZoomRow` (`verifyZoomRow_sound`, handling `.nop`, `.oeOdd`,
   `.oeEven`, `.zig`, `.zag`, and `zoomClampDual`).
5. General Period-`R` multi-zoom recursion (`exists_periodR_sort`) with leaf handoff to
   `WindowFinisher.final_zigzag_finisher_sorts` + `bitonicSort`!
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortZigZag

open HalverCore AlgebraicHalvers SubQuadraticSortCert SubQuadraticSortBase SubQuadraticSortWrap

private theorem countOnesRange_applyCEs_shift (off len : Nat) (net : List (Nat × Nat)) (v : Nat → Bool) :
    countOnesRange 0 len (applyCEs net (fun i => v (off + i))) =
      countOnesRange off len (applyCEs (shiftNet off net) v) := by
  apply sumFin_congr; intro k _
  have hsh := applyCEs_shift off net v k
  have hfn : (fun i => v (i + off)) = (fun i => v (off + i)) := by funext i; rw [Nat.add_comm]
  rw [hfn, Nat.add_comm k off] at hsh
  simp only [Nat.zero_add, hsh]

private theorem countOnesRange_applyCEs_right_all_true_2m {m : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * m) (v : Nat → Bool)
    (hR : ∀ w, m ≤ w → w < 2 * m → v w = true) :
    countOnesRange 0 m (applyCEs net v) = countOnesRange 0 m v :=
  countOnesRange_applyCEs_right_all_true (nL := m) (nR := m)
    (fun g hg => ⟨(hstd g hg).1, by have := (hstd g hg).2; omega⟩) v
    (fun w hw1 hw2 => hR w hw1 (by omega))

private theorem countOnesRange_all_true (off len : Nat) (v : Nat → Bool)
    (h : ∀ i, i < len → v (off + i) = true) : countOnesRange off len v = len := by
  unfold countOnesRange
  rw [sumFin_congr (g := fun _ => 1) (fun i hi => by rw [h i hi]; rfl), sumFin_const, Nat.mul_one]

/-! ### Section 1: Clamped Global Prefix-Ones / Suffix-Zeros & `HoldsPLSR` Invariant -/

def prefOnes (M m : Nat) (v : Nat → Bool) (j : Int) : Nat :=
  if j ≤ 0 then 0
  else if (M : Int) ≤ j then countOnesRange 0 (M * m) v + (j.toNat - M) * m
  else countOnesRange 0 (j.toNat * m) v

def sufZeros (M m : Nat) (v : Nat → Bool) (j : Int) : Nat :=
  if j ≤ 0 then countZerosRange 0 (M * m) v + (-j).toNat * m
  else if (M : Int) ≤ j then 0
  else countZerosRange (j.toNat * m) ((M - j.toNat) * m) v

theorem prefOnes_sufZeros_eq (M m : Nat) (v : Nat → Bool) (j : Int) :
    (prefOnes M m v j : Int) + (countZerosRange 0 (M * m) v : Int) =
      (sufZeros M m v j : Int) + j * (m : Int) := by
  have htot := countOnes_add_countZeros 0 (M * m) v
  unfold prefOnes sufZeros
  by_cases h1 : j ≤ 0
  · simp only [h1, ↓reduceIte]
    have hneg : ((-j).toNat : Int) = -j := Int.toNat_of_nonneg (by omega)
    have hmul : (((-j).toNat * m : Nat) : Int) = (-j) * (m : Int) := by
      rw [Int.natCast_mul, hneg]
    rw [Int.natCast_add, hmul, Int.neg_mul]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (M : Int) ≤ j
    · simp only [h2, ↓reduceIte]
      have hjM : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
      have hsub : ((j.toNat - M : Nat) : Int) = j - (M : Int) := by omega
      have hmul : (((j.toNat - M) * m : Nat) : Int) = (j - (M : Int)) * (m : Int) := by
        rw [Int.natCast_mul, hsub]
      have htotI : (countOnesRange 0 (M * m) v : Int) + (countZerosRange 0 (M * m) v : Int) = (M : Int) * (m : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) htot
        simpa only [Int.natCast_add, Int.natCast_mul] using this
      rw [Int.natCast_add, hmul]
      have hsm : (j - (M : Int)) * (m : Int) = j * (m : Int) - (M : Int) * (m : Int) := Int.sub_mul ..
      omega
    · simp only [h2, ↓reduceIte]
      have hj_nat : j.toNat < M := by omega
      have hj_eq : (j.toNat : Int) = j := Int.toNat_of_nonneg (by omega)
      have hspZ := countZerosRange_add 0 (j.toNat * m) ((M - j.toNat) * m) v
      have hlen : j.toNat * m + (M - j.toNat) * m = M * m := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hj_nat)]
      rw [Nat.zero_add, hlen] at hspZ
      have hpart := countOnes_add_countZeros 0 (j.toNat * m) v
      have hmul : ((j.toNat * m : Nat) : Int) = j * (m : Int) := by
        rw [Int.natCast_mul, hj_eq]
      omega

theorem prefOnes_mono (M m : Nat) (v : Nat → Bool) (j : Int) :
    prefOnes M m v j ≤ prefOnes M m v (j + 1) := by
  unfold prefOnes
  by_cases h1 : j ≤ 0 <;> simp only [h1, ↓reduceIte]
  · exact Nat.zero_le _
  · by_cases h2 : (M : Int) ≤ j <;> simp only [h2, ↓reduceIte]
    · have h3 : ¬ (j + 1 ≤ 0) := by omega
      have h4 : (M : Int) ≤ j + 1 := by omega
      simp only [h3, h4, ↓reduceIte]
      have : j.toNat - M ≤ (j + 1).toNat - M := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_right m this) _
    · have h3 : ¬ (j + 1 ≤ 0) := by omega
      simp only [h3, ↓reduceIte]
      by_cases h4 : (M : Int) ≤ j + 1 <;> simp only [h4, ↓reduceIte]
      · have hsp := countOnesRange_add 0 (j.toNat * m) ((M - j.toNat) * m) v
        have hlen : j.toNat * m + (M - j.toNat) * m = M * m := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        rw [Nat.zero_add, hlen] at hsp; omega
      · have hsp := countOnesRange_add 0 (j.toNat * m) m v
        have hlen : j.toNat * m + m = (j + 1).toNat * m := by
          rw [show (j + 1).toNat = j.toNat + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [Nat.zero_add, hlen] at hsp; omega

theorem prefOnes_step_le (M m : Nat) (v : Nat → Bool) (j : Int) :
    prefOnes M m v (j + 1) ≤ prefOnes M m v j + m := by
  unfold prefOnes
  by_cases h1 : j ≤ 0 <;> simp only [h1, ↓reduceIte]
  · by_cases h3 : j + 1 ≤ 0 <;> simp only [h3, ↓reduceIte]
    · exact Nat.zero_le _
    · by_cases h4 : (M : Int) ≤ j + 1 <;> simp only [h4, ↓reduceIte]
      · have hle : (j + 1).toNat = 1 := by omega
        by_cases hM0 : M = 0
        · subst hM0; simp [hle, countOnesRange, sumFin]
        · have hM1 : M = 1 := by omega
          subst hM1; simp only [hle, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.zero_add]
          exact countOnesRange_le 0 m v
      · have hle : (j + 1).toNat = 1 := by omega
        rw [hle, Nat.one_mul, Nat.zero_add]; exact countOnesRange_le 0 m v
  · by_cases h2 : (M : Int) ≤ j <;> simp only [h2, ↓reduceIte]
    · have h3 : ¬ (j + 1 ≤ 0) := by omega
      have h4 : (M : Int) ≤ j + 1 := by omega
      simp only [h3, h4, ↓reduceIte]
      have h1' : (j + 1).toNat - M = (j.toNat - M) + 1 := by omega
      rw [h1', Nat.add_mul, Nat.one_mul]; omega
    · have h3 : ¬ (j + 1 ≤ 0) := by omega
      simp only [h3, ↓reduceIte]
      by_cases h4 : (M : Int) ≤ j + 1 <;> simp only [h4, ↓reduceIte]
      · have h1' : (j + 1).toNat = M := by omega
        have h2' : j.toNat + 1 = M := by omega
        have hsp := countOnesRange_add 0 (j.toNat * m) m v
        have hlen : j.toNat * m + m = M * m := by rw [← h2', Nat.add_mul, Nat.one_mul]
        rw [Nat.zero_add, hlen] at hsp
        have hle := countOnesRange_le (j.toNat * m) m v
        rw [h1', Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega
      · have h2' : (j + 1).toNat = j.toNat + 1 := by omega
        have hsp := countOnesRange_add 0 (j.toNat * m) m v
        have hlen : j.toNat * m + m = (j + 1).toNat * m := by rw [h2', Nat.add_mul, Nat.one_mul]
        rw [Nat.zero_add, hlen] at hsp
        have hle := countOnesRange_le (j.toNat * m) m v
        omega

theorem sufZeros_mono (M m : Nat) (v : Nat → Bool) (j : Int) :
    sufZeros M m v (j + 1) ≤ sufZeros M m v j := by
  have e1 := prefOnes_sufZeros_eq M m v j
  have e2 := prefOnes_sufZeros_eq M m v (j + 1)
  have hp := prefOnes_step_le M m v j
  have hmul : (j + 1) * (m : Int) = j * (m : Int) + (m : Int) := by rw [Int.add_mul, Int.one_mul]
  omega

theorem sufZeros_step_le (M m : Nat) (v : Nat → Bool) (j : Int) :
    sufZeros M m v j ≤ sufZeros M m v (j + 1) + m := by
  have e1 := prefOnes_sufZeros_eq M m v j
  have e2 := prefOnes_sufZeros_eq M m v (j + 1)
  have hp := prefOnes_mono M m v j
  have hmul : (j + 1) * (m : Int) = j * (m : Int) + (m : Int) := by rw [Int.add_mul, Int.one_mul]
  omega

theorem prefOnes_revVec (M m : Nat) (v : Nat → Bool) (j : Int) :
    prefOnes M m (revVec (M * m) v) j = sufZeros M m v ((M : Int) - j) := by
  unfold prefOnes sufZeros
  by_cases h1 : j ≤ 0 <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : (M : Int) - j ≤ 0 <;> simp only [h2, ↓reduceIte]
    · have hM0 : M = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hM0; subst hj0; simp [countZerosRange, sumFin]
    · simp only [show (M : Int) ≤ (M : Int) - j by omega, ↓reduceIte]
  · by_cases h2 : (M : Int) ≤ j <;> simp only [h2, ↓reduceIte]
    · simp only [show (M : Int) - j ≤ 0 by omega, ↓reduceIte]
      have h1' : (-((M : Int) - j)).toNat = j.toNat - M := by omega
      rw [h1', countOnesRange_revVec (by omega) v, Nat.zero_add, Nat.sub_self]
    · simp only [show ¬ ((M : Int) - j ≤ 0) by omega, show ¬ ((M : Int) ≤ (M : Int) - j) by omega, ↓reduceIte]
      have h1' : ((M : Int) - j).toNat = M - j.toNat := by omega
      have h2' : M - (M - j.toNat) = j.toNat := by omega
      rw [h1', h2', countOnesRange_revVec (by
        rw [Nat.zero_add]; exact Nat.mul_le_mul_right m (by omega)) v, Nat.zero_add, ← Nat.sub_mul]

theorem sufZeros_revVec (M m : Nat) (v : Nat → Bool) (j : Int) :
    sufZeros M m (revVec (M * m) v) j = prefOnes M m v ((M : Int) - j) := by
  have h1 := prefOnes_revVec M m (revVec (M * m) v) ((M : Int) - j)
  have hinv : ∀ i, i < M * m → revVec (M * m) (revVec (M * m) v) i = v i := by
    intro i hi; simp [revVec, show M * m - 1 - (M * m - 1 - i) = i by omega]
  have heq : prefOnes M m (revVec (M * m) (revVec (M * m) v)) ((M : Int) - j) = prefOnes M m v ((M : Int) - j) := by
    unfold prefOnes
    by_cases h1' : (M : Int) - j ≤ 0 <;> simp only [h1', ↓reduceIte]
    by_cases h2' : (M : Int) ≤ (M : Int) - j <;> simp only [h2', ↓reduceIte]
    · congr 1; exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hinv i hi
    · exact countOnesRange_congr fun i hi => by
        rw [Nat.zero_add]; exact hinv i (by
          have : ((M : Int) - j).toNat * m ≤ M * m := Nat.mul_le_mul_right m (by omega); omega)
  rw [heq, show (M : Int) - ((M : Int) - j) = j by omega] at h1
  exact h1.symm

theorem prefOnes_zoom (M m : Nat) (v : Nat → Bool) (j : Int) :
    prefOnes (2 * M) m v (2 * j) = prefOnes M (2 * m) v j := by
  unfold prefOnes
  have hN : 2 * M * m = M * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  by_cases h1 : j ≤ 0
  · simp only [h1, show 2 * j ≤ 0 by omega, ↓reduceIte]
  · simp only [h1, show ¬ (2 * j ≤ 0) by omega, ↓reduceIte]
    by_cases h2 : (M : Int) ≤ j
    · simp only [h2, show ((2 * M : Nat) : Int) ≤ 2 * j by omega, ↓reduceIte]
      rw [hN]; congr 1
      have hsub : (2 * j).toNat - 2 * M = 2 * (j.toNat - M) := by omega
      rw [hsub]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp only [h2, show ¬ (((2 * M : Nat) : Int) ≤ 2 * j) by omega, ↓reduceIte]
      have hmul : (2 * j).toNat * m = j.toNat * (2 * m) := by
        have : (2 * j).toNat = 2 * j.toNat := by omega
        rw [this]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hmul]

theorem sufZeros_zoom (M m : Nat) (v : Nat → Bool) (j : Int) :
    sufZeros (2 * M) m v (2 * j) = sufZeros M (2 * m) v j := by
  have e1 := prefOnes_sufZeros_eq (2 * M) m v (2 * j)
  have e2 := prefOnes_sufZeros_eq M (2 * m) v j
  have hp := prefOnes_zoom M m v j
  have hN : 2 * M * m = M * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hN, hp] at e1
  have hmul : (2 * j) * (m : Int) = j * ((2 * m : Nat) : Int) := by
    rw [Int.natCast_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Row-level `PL / SR` invariant at block size `m` (`M` blocks, `0 < z < M * m`,
    `z = q * m + rem`, `0 ≤ rem ≤ m`, `flo * m ≤ rem * SC ≤ fhi * m`). -/
def HoldsListPLSR (M m : Nat) (v : Nat → Bool) (q : Int) (pl sr : List Nat) : Prop :=
  (∀ d, d < pl.length → prefOnes M m v (q - (d : Int)) * SC ≤ pl.getD d 0 * m) ∧
  (∀ d, d < sr.length → sufZeros M m v (q + 1 + (d : Int)) * SC ≤ sr.getD d 0 * m)

/-- Tree-level `PL / SR` invariant across all phase bins `fb < F`. -/
def HoldsTreePLSR (F H fdepth M m : Nat) (PL SR : QTree) (v : Nat → Bool) : Prop :=
  ∀ z, z = countZerosRange 0 (M * m) v → 0 < z → z < M * m →
    let q : Int := (z / m : Nat)
    let rem : Nat := z % m
    let fb : Nat := (rem * F) / m
    HoldsListPLSR M m v q (unpackRowList H (QTree.get fdepth PL fb)) (unpackRowList H (QTree.get fdepth SR fb))

/-! ### Section 2: `unpackRowList`, `checkListLeRow`, `listMinRight`, `listClampLeft`, `buildRzigP` -/

theorem unpackRowList_go_len (row n : Nat) : (unpackRowList.go row n).length = n := by
  induction n generalizing row with
  | zero => rfl
  | succ k ih => simp [unpackRowList.go, ih]

theorem unpackRowList_len (H row : Nat) : (unpackRowList H row).length = H + 1 :=
  unpackRowList_go_len row (H + 1)

theorem unpackRowList_go_getD (row n d : Nat) (hd : d < n) :
    (unpackRowList.go row n).getD d 0 = getCol BITS_V MASK_V row d := by
  induction n generalizing row d with
  | zero => omega
  | succ k ih =>
    unfold unpackRowList.go
    simp only [eagerReduce_eq]
    cases d with
    | zero => simp [getCol]
    | succ d' =>
      have h1 := ih (Nat.shiftRight row BITS_V) d' (by omega)
      have hshr : (row >>> BITS_V) >>> (d' * BITS_V) = row >>> ((d' + 1) * BITS_V) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add,
            show BITS_V + d' * BITS_V = (d' + 1) * BITS_V by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
      unfold getCol at h1 ⊢
      simp only [nat_shr_eq, nat_mul_eq] at h1 ⊢
      simpa [hshr] using h1

theorem unpackRowList_getD (H row d : Nat) (hd : d ≤ H) :
    (unpackRowList H row).getD d 0 = getCol BITS_V MASK_V row d :=
  unpackRowList_go_getD row (H + 1) d (by omega)

theorem checkListLeRow_go_sound (xs : List Nat) :
    ∀ row, checkListLeRow.go row xs = true →
      ∀ d, d < xs.length → xs.getD d 0 ≤ getCol BITS_V MASK_V row d := by
  induction xs with
  | nil => intro _ _ d hd; cases hd
  | cons v vs ih =>
    intro row hchk d hd
    unfold checkListLeRow.go at hchk
    simp only [eagerReduce_eq] at hchk
    cases hb : Nat.ble v (Nat.land row MASK_V)
    · rw [hb] at hchk; cases hchk
    · rw [hb] at hchk
      cases d with
      | zero => simpa [getCol] using Nat.ble_eq.mp hb
      | succ d' =>
        have h1 := ih (Nat.shiftRight row BITS_V) hchk d' (by simpa using hd)
        have hshr : (row >>> BITS_V) >>> (d' * BITS_V) = row >>> ((d' + 1) * BITS_V) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.div_div_eq_div_mul, ← Nat.pow_add,
              show BITS_V + d' * BITS_V = (d' + 1) * BITS_V by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
        unfold getCol at h1 ⊢
        simp only [nat_shr_eq, nat_mul_eq] at h1 ⊢
        simpa [hshr] using h1

theorem listMinRight_len (xs : List Nat) : (listMinRight xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      unfold listMinRight
      cases h : listMinRight (y :: ys) with
      | nil => simp [h] at ih
      | cons z zs => rw [h] at ih; simp [ih]

theorem listMinRight_sound {M m : Nat} {v : Nat → Bool} {base : Int} (xs : List Nat)
    (h : ∀ i, i < xs.length → prefOnes M m v (base + (i : Int)) * SC ≤ xs.getD i 0 * m) :
    ∀ i, i < (listMinRight xs).length →
      prefOnes M m v (base + (i : Int)) * SC ≤ (listMinRight xs).getD i 0 * m := by
  induction xs generalizing base with
  | nil => intro i hi; cases hi
  | cons x rest ih =>
    cases rest with
    | nil => exact h
    | cons y ys =>
      have htail : ∀ i, i < (y :: ys).length →
          prefOnes M m v ((base + 1) + (i : Int)) * SC ≤ (y :: ys).getD i 0 * m := by
        intro i hi
        have := h (i + 1) (by simpa using hi)
        have _heq : base + ((i + 1 : Nat) : Int) = (base + 1) + (i : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)
      have ih_t := ih (base := base + 1) htail
      unfold listMinRight
      cases hmr : listMinRight (y :: ys) with
      | nil =>
        have := listMinRight_len (y :: ys); rw [hmr] at this; cases this
      | cons z zs =>
        rw [hmr] at ih_t
        intro i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, eagerReduce_eq, natMin_eq_min]
          have h0 : prefOnes M m v (base + (0 : Nat)) * SC ≤ x * m := h 0 (by simp)
          have h1 : prefOnes M m v (base + (0 : Nat)) * SC ≤ z * m := by
            have hz := ih_t 0 (by simp)
            have hmo := prefOnes_mono M m v base
            have hle : prefOnes M m v (base + (0 : Nat)) * SC ≤ prefOnes M m v ((base + 1) + (0 : Nat)) * SC :=
              Nat.mul_le_mul_right SC (by simpa using hmo)
            exact Nat.le_trans hle hz
          by_cases hm' : x ≤ z
          · rw [Nat.min_eq_left hm']; exact h0
          · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h1
        | succ i' =>
          have hi' : i' < (z :: zs).length := by simpa using hi
          have := ih_t i' hi'
          have _heq : base + ((i' + 1 : Nat) : Int) = (base + 1) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)

theorem listClampLeft_go_len (prev : Nat) (xs : List Nat) :
    (listClampLeft.go prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons y ys ih => simp [listClampLeft.go, ih]

theorem listClampLeft_len (xs : List Nat) : (listClampLeft xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons x rest => simp [listClampLeft, listClampLeft_go_len]

theorem listClampLeft_sound {M m : Nat} {v : Nat → Bool} {base : Int} (xs : List Nat)
    (h : ∀ i, i < xs.length → prefOnes M m v (base + (i : Int)) * SC ≤ xs.getD i 0 * m) :
    ∀ i, i < (listClampLeft xs).length →
      prefOnes M m v (base + (i : Int)) * SC ≤ (listClampLeft xs).getD i 0 * m := by
  cases xs with
  | nil => intro i hi; cases hi
  | cons x rest =>
    have hgo : ∀ (b : Int) (prev : Nat) (ys : List Nat),
        prefOnes M m v (b - 1) * SC ≤ prev * m →
        (∀ i, i < ys.length → prefOnes M m v (b + (i : Int)) * SC ≤ ys.getD i 0 * m) →
        ∀ i, i < (listClampLeft.go prev ys).length →
          prefOnes M m v (b + (i : Int)) * SC ≤ (listClampLeft.go prev ys).getD i 0 * m := by
      intro b prev ys
      induction ys generalizing b prev with
      | nil => intro _ _ i hi; cases hi
      | cons y ys ih =>
        intro hprev hy i hi
        unfold listClampLeft.go at hi ⊢
        simp only [eagerReduce_eq, nat_add_eq, natMin_eq_min] at hi ⊢
        have hy' : prefOnes M m v (b + (0 : Nat)) * SC ≤ min y (prev + SC) * m := by
          have h1 : prefOnes M m v (b + (0 : Nat)) * SC ≤ y * m := hy 0 (by simp)
          have h2 : prefOnes M m v (b + (0 : Nat)) * SC ≤ (prev + SC) * m := by
            have hst := prefOnes_step_le M m v (b - 1)
            rw [show b - 1 + 1 = b by omega] at hst
            have : prefOnes M m v b * SC ≤ prefOnes M m v (b - 1) * SC + m * SC := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right SC hst
            rw [Nat.add_mul, Nat.mul_comm SC m]
            simpa using Nat.le_trans this (Nat.add_le_add_right hprev _)
          by_cases hm' : y ≤ prev + SC
          · rw [Nat.min_eq_left hm']; exact h1
          · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2
        cases i with
        | zero => exact hy'
        | succ i' =>
          have hnext := ih (b + 1) (min y (prev + SC)) (by simpa using hy')
            (fun k hk => by
              have := hy (k + 1) (by simpa using hk)
              have _heq : b + ((k + 1 : Nat) : Int) = (b + 1) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
            i' (by simpa using hi)
          have _heq : b + ((i' + 1 : Nat) : Int) = (b + 1) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hnext) | (rw [← _heq]; exact hnext)
    intro i hi
    unfold listClampLeft at hi ⊢
    cases i with
    | zero => exact h 0 (by simp)
    | succ i' =>
      have := hgo (base + 1) x rest (by simpa using h 0 (by simp))
        (fun k hk => by
          have := h (k + 1) (by simpa using hk)
          have _heq : base + ((k + 1 : Nat) : Int) = (base + 1) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        i' (by simpa using hi)
      have _heq : base + ((i' + 1 : Nat) : Int) = (base + 1) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)

theorem buildRzigP_right_len (flo d : Nat) (sr : List Nat) :
    (buildRzigP.buildRight flo d sr).length = sr.length := by
  induction sr generalizing d with
  | nil => rfl
  | cons _ _ ih => simp [buildRzigP.buildRight, ih]

theorem buildRzigP_right_getD (flo d : Nat) (sr : List Nat) (k : Nat) (hk : k < sr.length) :
    (buildRzigP.buildRight flo d sr).getD k 0 = (sr.getD k 0 + (d + k) * SC) - flo := by
  induction sr generalizing d k with
  | nil => cases hk
  | cons s ss ih =>
    cases k with
    | zero => simp [buildRzigP.buildRight, eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq]
    | succ k' =>
      have := ih (d + 1) k' (by simpa using hk)
      simpa [buildRzigP.buildRight, eagerReduce_eq, nat_add_eq, show d + 1 + k' = d + (k' + 1) by omega] using this

theorem buildRzigP_len (flo : Nat) (pl sr : List Nat) :
    (buildRzigP flo pl sr).length = pl.length + sr.length := by
  unfold buildRzigP
  rw [listClampLeft_len, listMinRight_len, List.length_append, List.length_reverse, buildRzigP_right_len]

theorem buildRzigP_sound {M m H flo : Nat} {v : Nat → Bool} {q : Int} {rem : Nat} {pl sr : List Nat}
    (hpl_len : pl.length = H + 1) (hsr_len : sr.length = H + 1)
    (hz : (countZerosRange 0 (M * m) v : Int) = q * (m : Int) + (rem : Int))
    (hflo : flo * m ≤ rem * SC)
    (hhold : HoldsListPLSR M m v q pl sr) :
    ∀ i, i < (buildRzigP flo pl sr).length →
      prefOnes M m v (q - (H : Int) + (i : Int)) * SC ≤ (buildRzigP flo pl sr).getD i 0 * m := by
  unfold buildRzigP
  apply listClampLeft_sound
  apply listMinRight_sound
  intro i hi
  rw [List.length_append, List.length_reverse, buildRzigP_right_len, hpl_len, hsr_len] at hi
  by_cases hleft : i < H + 1
  · have hget : (pl.reverse ++ buildRzigP.buildRight flo 1 sr).getD i 0 = pl.getD (H - i) 0 := by
      have h1 : i < pl.reverse.length := by rw [List.length_reverse, hpl_len]; exact hleft
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_reverse (by omega)]
      simp only [hpl_len, show H + 1 - 1 - i = H - i by omega, List.getD_eq_getElem?_getD]
    rw [hget]
    have h1' := hhold.1 (H - i) (by omega)
    rw [show q - (H : Int) + (i : Int) = q - ((H - i : Nat) : Int) by omega]; exact h1'
  · let d := i - (H + 1)
    have hd : d < H + 1 := by omega
    have hget : (pl.reverse ++ buildRzigP.buildRight flo 1 sr).getD i 0 = (sr.getD d 0 + (1 + d) * SC) - flo := by
      have h1 : pl.reverse.length ≤ i := by rw [List.length_reverse, hpl_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h1]
      have hlen : i - pl.reverse.length = d := by rw [List.length_reverse, hpl_len]
      rw [hlen, ← List.getD_eq_getElem?_getD]
      exact buildRzigP_right_getD flo 1 sr d (by omega)
    rw [hget]
    have hgs := prefOnes_sufZeros_eq M m v (q + 1 + (d : Int))
    rw [hz] at hgs
    have hmul : (q + 1 + (d : Int)) * (m : Int) = q * (m : Int) + ((1 + d : Nat) : Int) * (m : Int) := by
      simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    rw [hmul] at hgs
    have hnat : prefOnes M m v (q + 1 + (d : Int)) + rem = sufZeros M m v (q + 1 + (d : Int)) + (1 + d) * m := by
      omega
    have hsr := hhold.2 d (by omega)
    have hSC : prefOnes M m v (q + 1 + (d : Int)) * SC + rem * SC =
        sufZeros M m v (q + 1 + (d : Int)) * SC + (1 + d) * SC * m := by
      have := congrArg (· * SC) hnat
      rw [Nat.add_mul, Nat.add_mul] at this
      have e : (1 + d) * m * SC = (1 + d) * SC * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have hfin : prefOnes M m v (q + 1 + (d : Int)) * SC ≤ ((sr.getD d 0 + (1 + d) * SC) - flo) * m := by
      rw [Nat.sub_mul, Nat.add_mul]; omega
    rw [show q - (H : Int) + (i : Int) = q + 1 + (d : Int) by omega]; exact hfin

/-! ### Section 3: Outer Block-Sweep Combinators (`zigBlocks`, `zagBlocks`, `oeOddBlocks`, `oeEvenBlocks`) -/

def zigBlocksAux (m : Nat) (pairNet : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => zigBlocksAux m pairNet k ++ shiftNet (k * m) pairNet

def zigBlocks (M m : Nat) (pairNet : List (Nat × Nat)) : List (Nat × Nat) :=
  zigBlocksAux m pairNet (M - 1)

def zagBlocks (M m : Nat) (pairNet : List (Nat × Nat)) : List (Nat × Nat) :=
  revNet (M * m) (zigBlocks M m pairNet)

def oeOddBlocksAux (m : Nat) (pairNet : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => oeOddBlocksAux m pairNet k ++ shiftNet (2 * k * m) pairNet

def oeOddBlocks (M m : Nat) (pairNet : List (Nat × Nat)) : List (Nat × Nat) :=
  oeOddBlocksAux m pairNet (M / 2)

def oeEvenBlocksAux (m : Nat) (pairNet : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => oeEvenBlocksAux m pairNet k ++ shiftNet ((2 * k + 1) * m) pairNet

def oeEvenBlocks (M m : Nat) (pairNet : List (Nat × Nat)) : List (Nat × Nat) :=
  oeEvenBlocksAux m pairNet ((M - 1) / 2)

theorem zigBlocksAux_length (m : Nat) (pairNet : List (Nat × Nat)) (k : Nat) :
    (zigBlocksAux m pairNet k).length = k * pairNet.length := by
  induction k with
  | zero => simp [zigBlocksAux]
  | succ k ih => simp [zigBlocksAux, ih, shiftNet_length, Nat.add_mul, Nat.one_mul]

theorem zigBlocks_length (M m : Nat) (pairNet : List (Nat × Nat)) :
    (zigBlocks M m pairNet).length = (M - 1) * pairNet.length :=
  zigBlocksAux_length m pairNet (M - 1)

theorem zagBlocks_length (M m : Nat) (pairNet : List (Nat × Nat)) :
    (zagBlocks M m pairNet).length = (M - 1) * pairNet.length := by
  simp [zagBlocks, revNet_length, zigBlocks_length]

theorem oeOddBlocksAux_length (m : Nat) (pairNet : List (Nat × Nat)) (k : Nat) :
    (oeOddBlocksAux m pairNet k).length = k * pairNet.length := by
  induction k with
  | zero => simp [oeOddBlocksAux]
  | succ k ih => simp [oeOddBlocksAux, ih, shiftNet_length, Nat.add_mul, Nat.one_mul]

theorem oeOddBlocks_length (M m : Nat) (pairNet : List (Nat × Nat)) :
    (oeOddBlocks M m pairNet).length = (M / 2) * pairNet.length :=
  oeOddBlocksAux_length m pairNet (M / 2)

theorem oeEvenBlocksAux_length (m : Nat) (pairNet : List (Nat × Nat)) (k : Nat) :
    (oeEvenBlocksAux m pairNet k).length = k * pairNet.length := by
  induction k with
  | zero => simp [oeEvenBlocksAux]
  | succ k ih => simp [oeEvenBlocksAux, ih, shiftNet_length, Nat.add_mul, Nat.one_mul]

theorem oeEvenBlocks_length (M m : Nat) (pairNet : List (Nat × Nat)) :
    (oeEvenBlocks M m pairNet).length = ((M - 1) / 2) * pairNet.length :=
  oeEvenBlocksAux_length m pairNet ((M - 1) / 2)

theorem zigBlocksAux_valid (M m k : Nat) (hk : k ≤ M - 1) {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ zigBlocksAux m pairNet k, g.1 < g.2 ∧ g.2 < M * m := by
  induction k with
  | zero => intro _ h; cases h
  | succ r ih =>
    intro g hg
    simp only [zigBlocksAux, List.mem_append, shiftNet, List.mem_map] at hg
    rcases hg with h1 | ⟨g', hg', rfl⟩
    · exact ih (by omega) g h1
    · have h := hstd g' hg'
      have hle : (r + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul] at hle
      exact ⟨by omega, by omega⟩

theorem zigBlocks_valid (M m : Nat) {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ zigBlocks M m pairNet, g.1 < g.2 ∧ g.2 < M * m :=
  zigBlocksAux_valid M m (M - 1) (Nat.le_refl _) hstd

theorem zagBlocks_valid (M m : Nat) {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ zagBlocks M m pairNet, g.1 < g.2 ∧ g.2 < M * m :=
  revNet_valid (zigBlocks_valid M m hstd)

theorem oeOddBlocks_valid (M m : Nat) {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ oeOddBlocks M m pairNet, g.1 < g.2 ∧ g.2 < M * m := by
  have haux : ∀ k, 2 * k ≤ M → ∀ g ∈ oeOddBlocksAux m pairNet k, g.1 < g.2 ∧ g.2 < M * m := by
    intro k
    induction k with
    | zero => intro _ _ h; cases h
    | succ r ih =>
      intro hr g hg
      simp only [oeOddBlocksAux, List.mem_append, shiftNet, List.mem_map] at hg
      rcases hg with h1 | ⟨g', hg', rfl⟩
      · exact ih (by omega) g h1
      · have h := hstd g' hg'
        have hle : (2 * r + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul] at hle
        exact ⟨by omega, by omega⟩
  exact haux (M / 2) (by omega)

theorem oeEvenBlocks_valid (M m : Nat) {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ oeEvenBlocks M m pairNet, g.1 < g.2 ∧ g.2 < M * m := by
  have haux : ∀ k, 2 * k + 1 ≤ M → ∀ g ∈ oeEvenBlocksAux m pairNet k, g.1 < g.2 ∧ g.2 < M * m := by
    intro k
    induction k with
    | zero => intro _ _ h; cases h
    | succ r ih =>
      intro hr g hg
      simp only [oeEvenBlocksAux, List.mem_append, shiftNet, List.mem_map] at hg
      rcases hg with h1 | ⟨g', hg', rfl⟩
      · exact ih (by omega) g h1
      · have h := hstd g' hg'
        have hle : (2 * r + 1 + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul] at hle
        exact ⟨by omega, by omega⟩
  cases M with
  | zero => intro g hg; cases hg
  | succ M' => exact haux (M' / 2) (by omega)

/-- Any standard network on `M * m` wires preserves `countZerosRange 0 (M * m)` and never
    increases `prefOnes` or `sufZeros`! -/
theorem prefOnes_applyCEs_le {M m : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < M * m) (v : Nat → Bool) (j : Int) :
    prefOnes M m (applyCEs net v) j ≤ prefOnes M m v j := by
  have hrng : InRange (M * m) net := fun g hg => ⟨Nat.lt_trans (hstd g hg).1 (hstd g hg).2, (hstd g hg).2⟩
  unfold prefOnes
  split <;> try split
  · exact Nat.le_refl 0
  · rw [countOnesRange_applyCEs hrng v]; exact Nat.le_refl _
  · exact countOnesRange_applyCEs_le_prefix (off := 0) (len := M * m) (k := j.toNat * m)
      (Nat.mul_le_mul_right m (by omega))
      (fun g hg => ⟨Nat.zero_le _, (hstd g hg).1, by have := (hstd g hg).2; omega⟩) v

theorem sufZeros_applyCEs_le {M m : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < M * m) (v : Nat → Bool) (j : Int) :
    sufZeros M m (applyCEs net v) j ≤ sufZeros M m v j := by
  have hrng : InRange (M * m) net := fun g hg => ⟨Nat.lt_trans (hstd g hg).1 (hstd g hg).2, (hstd g hg).2⟩
  have e1 := prefOnes_sufZeros_eq M m (applyCEs net v) j
  have e2 := prefOnes_sufZeros_eq M m v j
  have hz := countZerosRange_applyCEs hrng v
  have hp := prefOnes_applyCEs_le hstd v j
  omega

/-! ### Section 4: Operational Soundness of `zigBlocks` (`rzigSweep` + `verifyRzigRzagRow`) -/

/-- Step-by-step state characterization of `zigBlocksAux m pairNet k`:
    - Wires `< k * m` are finalized after step `k` (never touched by later steps `≥ k`).
    - Wires `≥ (k + 1) * m` are completely untouched before step `k + 1`.
    - Total ones in `[0, (k + 1) * m)` is conserved by `zigBlocksAux m pairNet k`. -/
theorem zigBlocksAux_locality (M m : Nat) (pairNet : List (Nat × Nat))
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ k, k ≤ M - 1 → ∀ v : Nat → Bool,
      (∀ w, (k + 1) * m ≤ w → applyCEs (zigBlocksAux m pairNet k) v w = v w) ∧
      countOnesRange 0 ((k + 1) * m) (applyCEs (zigBlocksAux m pairNet k) v) =
        countOnesRange 0 ((k + 1) * m) v := by
  intro k
  induction k with
  | zero =>
    intro _ v; exact ⟨fun _ _ => rfl, rfl⟩
  | succ r ih =>
    intro hr v
    have hih := ih (by omega) v
    let v1 := applyCEs (zigBlocksAux m pairNet r) v
    have hshift_b : ∀ g ∈ shiftNet (r * m) pairNet,
        r * m ≤ g.1 ∧ g.1 < (r + 2) * m ∧ r * m ≤ g.2 ∧ g.2 < (r + 2) * m := by
      intro g hg; simp only [shiftNet, List.mem_map] at hg
      rcases hg with ⟨g', hg', rfl⟩; have h := hstd g' hg'
      rw [Nat.add_mul]; omega
    constructor
    · intro w hw
      have hw' : (r + 2) * m ≤ w := by simpa [show r + 1 + 1 = r + 2 by omega] using hw
      simp only [zigBlocksAux, applyCEs_append]
      rw [applyCEs_outside (fun g hg => ⟨by have := hshift_b g hg; omega, by have := hshift_b g hg; omega⟩) v1]
      exact hih.1 w (by have : (r + 1) * m ≤ (r + 2) * m := Nat.mul_le_mul_right m (by omega); omega)
    · simp only [zigBlocksAux, applyCEs_append]
      have htot := countOnesRange_applyCEs_inside (lo := 0) (len := (r + 2) * m)
        (fun g hg => ⟨Nat.zero_le _, by have := (hshift_b g hg).2.1; omega, Nat.zero_le _, by have := (hshift_b g hg).2.2.2; omega⟩) v1
      rw [show r + 1 + 1 = r + 2 by omega, htot]
      have hsp1 := countOnesRange_add 0 ((r + 1) * m) m v1
      have hsp2 := countOnesRange_add 0 ((r + 1) * m) m v
      have hlen : (r + 1) * m + m = (r + 2) * m := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      rw [Nat.zero_add, hlen] at hsp1 hsp2
      have hcongr : countOnesRange ((r + 1) * m) m v1 = countOnesRange ((r + 1) * m) m v :=
        countOnesRange_congr fun i _ => hih.1 ((r + 1) * m + i) (by omega)
      rw [hsp1, hsp2, hcongr, hih.2]

theorem zigBlocks_prefix_eq_aux (M m : Nat) (pairNet : List (Nat × Nat))
    (_hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m) (k : Nat) (hk : k ≤ M - 1) (v : Nat → Bool) :
    ∀ w, w < k * m → applyCEs (zigBlocks M m pairNet) v w = applyCEs (zigBlocksAux m pairNet k) v w := by
  have haux : ∀ n, k ≤ n → n ≤ M - 1 → ∀ w, w < k * m →
      applyCEs (zigBlocksAux m pairNet n) v w = applyCEs (zigBlocksAux m pairNet k) v w := by
    intro n
    induction n with
    | zero => intro h _ w hw; have hk0 : k = 0 := by omega
              subst hk0; rfl
    | succ r ih =>
      intro hkn hr w hw
      by_cases heq : k = r + 1
      · subst heq; rfl
      · simp only [zigBlocksAux, applyCEs_append]
        have hout : applyCEs (shiftNet (r * m) pairNet) (applyCEs (zigBlocksAux m pairNet r) v) w =
            applyCEs (zigBlocksAux m pairNet r) v w := by
          apply applyCEs_outside
          intro g hg; simp only [shiftNet, List.mem_map] at hg
          rcases hg with ⟨g', _, rfl⟩
          have : k * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
          exact ⟨by omega, by omega⟩
        rw [hout]; exact ih (by omega) (by omega) w hw
  exact haux (M - 1) hk (Nat.le_refl _)

/-- **Telescoping Contraction of `zigBlocks`:**
    If `pairNet` satisfies `ones(A ∪ B) * SC ≤ rtDn * m → ones(A_out) * SC ≤ dx * ones(B_in)`
    (proved via `firstMatching_min_ones` + `AttRec_2`), then for EVERY boundary `j : Int` with
    `prefOnes M m v (j + 1) * SC ≤ rtDn * m`, we have
    `prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j * SC ≤ dx * prefOnes M m v (j + 1)`! -/
theorem zigBlocks_tele_bound {M m rtDn dx : Nat} {pairNet : List (Nat × Nat)}
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m)
    (htele : ∀ u : Nat → Bool,
      countOnesRange 0 (2 * m) u * SC ≤ rtDn * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ dx * countOnesRange m m u)
    (v : Nat → Bool) (j : Int)
    (hrt : prefOnes M m v (j + 1) * SC ≤ rtDn * m) :
    prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j * SC ≤ dx * prefOnes M m v (j + 1) := by
  -- Prove by induction on `k ≤ M - 1`: `countOnesRange 0 (k * m) (applyCEs (zigBlocksAux m pairNet k) v) * SC ≤ dx * countOnesRange 0 ((k + 1) * m) v`
  -- whenever `countOnesRange 0 ((k + 1) * m) v * SC ≤ rtDn * m`!
  have hind : ∀ k, k ≤ M - 1 →
      countOnesRange 0 ((k + 1) * m) v * SC ≤ rtDn * m →
      countOnesRange 0 (k * m) (applyCEs (zigBlocksAux m pairNet k) v) * SC ≤
        dx * countOnesRange 0 ((k + 1) * m) v := by
    intro k
    induction k with
    | zero => intro _ _; simp [countOnesRange, sumFin]
    | succ r ih =>
      intro hr hrt_r
      let v1 := applyCEs (zigBlocksAux m pairNet r) v
      have hloc := zigBlocksAux_locality M m pairNet hstd r (by omega) v
      have hrt_prev : countOnesRange 0 ((r + 1) * m) v * SC ≤ rtDn * m := by
        have hsp := countOnesRange_add 0 ((r + 1) * m) m v
        rw [Nat.zero_add, show (r + 1) * m + m = (r + 2) * m by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega] at hsp
        rw [show r + 1 + 1 = r + 2 by omega] at hrt_r
        exact Nat.le_trans (Nat.mul_le_mul_right SC (by omega)) hrt_r
      have hih := ih (by omega) hrt_prev
      -- Step `r`: `shiftNet (r * m) pairNet` on `v1`!
      let v2 := applyCEs (shiftNet (r * m) pairNet) v1
      have hv2_eq : applyCEs (zigBlocksAux m pairNet (r + 1)) v = v2 := by
        simp [zigBlocksAux, applyCEs_append, v2, v1]
      have hv2_pre : countOnesRange 0 (r * m) v2 = countOnesRange 0 (r * m) v1 :=
        countOnesRange_applyCEs_outside (fun g hg => by
          simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v1
      let u : Nat → Bool := fun i => v1 (r * m + i)
      have hu_R : countOnesRange m m u = countOnesRange ((r + 1) * m) m v := by
        apply sumFin_congr; intro i _
        have heq : r * m + (m + i) = (r + 1) * m + i := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [u, v1, heq, hloc.1 ((r + 1) * m + i) (by omega)]
      have hu_tot_le : countOnesRange 0 (2 * m) u ≤ countOnesRange 0 ((r + 2) * m) v := by
        have hsp1 : countOnesRange 0 (2 * m) u = countOnesRange (r * m) m v1 + countOnesRange ((r + 1) * m) m v := by
          rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add, hu_R]
          congr 1; apply sumFin_congr; intro i _; simp [u]
        have hsp2 := countOnesRange_add 0 (r * m) m v1
        rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul], hloc.2] at hsp2
        have hsp3 := countOnesRange_add 0 ((r + 1) * m) m v
        rw [Nat.zero_add, show (r + 1) * m + m = (r + 2) * m by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega] at hsp3
        omega
      have hu_out : countOnesRange 0 m (applyCEs pairNet u) = countOnesRange (r * m) m v2 :=
        countOnesRange_applyCEs_shift (r * m) m pairNet v1
      have hrt_r' : countOnesRange 0 ((r + 2) * m) v * SC ≤ rtDn * m := by simpa [show r + 1 + 1 = r + 2 by omega] using hrt_r
      have hstep := htele u (Nat.le_trans (Nat.mul_le_mul_right SC hu_tot_le) hrt_r')
      rw [hu_out, hu_R] at hstep
      have hsp_v2 := countOnesRange_add 0 (r * m) m v2
      rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul], hv2_pre] at hsp_v2
      have hsp_v := countOnesRange_add 0 ((r + 1) * m) m v
      rw [Nat.zero_add, show (r + 1) * m + m = (r + 2) * m by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega] at hsp_v
      rw [hv2_eq, hsp_v2, Nat.add_mul, show r + 1 + 1 = r + 2 by omega, hsp_v, Nat.mul_add]
      exact Nat.add_le_add hih hstep
  -- Now dispatch on `j ≤ 0`, `0 < j < M`, and `M ≤ j`!
  by_cases hj0 : j ≤ 0
  · simp [prefOnes, hj0]
  · by_cases hjM : (M : Int) ≤ j
    · -- `j ≥ M`: `prefOnes (j + 1) = totalOnes + (j + 1 - M) * m ≥ m`, wait:
      -- `countOnesRange 0 (M * m) v + (j.toNat + 1 - M) * m` has `≥ m` ones, so `rtDn * m ≥ m * SC` (impossible if `rtDn < SC`)!
      -- Even without assuming `rtDn < SC`, prove directly using `countOnesRange_applyCEs_right_all_true`!
      -- Wait: if `j = M`, `prefOnes M (applyCEs zig v) = totalOnes`, while `prefOnes (M + 1) v = totalOnes + m`!
      -- Let's check: does `htele` on `u := fun i => if i < m then v1 ((M - 1) * m + i) else true` give `ones(B_{M-1}) * SC ≤ dx * m`?!
      -- YES!! Look! On `u`, `ones(A_out) = ones(A_in)` (by `countOnesRange_applyCEs_right_all_true`), and `ones(B_in) = m`,
      -- and `ones(A ∪ B) = ones(B_{M-1}) + m ≤ totalOnes + m = prefOnes (M + 1) v ≤ rtDn * m / SC`, so `htele u` gives `ones(B_{M-1}) * SC ≤ dx * m`!!
      -- And on `u_alltrue := fun _ => true`: `ones(A_out) = m`, `ones(B_in) = m`, `ones(A ∪ B) = 2 * m ≤ prefOnes (j + 1) v` (for `j > M`) -> `m * SC ≤ dx * m`!!
      -- Let's do that cleanly in 15 lines!
      have hM_step : countOnesRange 0 (M * m) (applyCEs (zigBlocks M m pairNet) v) * SC ≤
            dx * (countOnesRange 0 (M * m) v + m) := by
        cases hM0 : M with
        | zero => simp [countOnesRange, sumFin]
        | succ M' =>
          let v1 := applyCEs (zigBlocksAux m pairNet M') v
          have hv1_eq : applyCEs (zigBlocks (M' + 1) m pairNet) v = v1 := by simp [zigBlocks, v1]
          have hloc := zigBlocksAux_locality (M' + 1) m pairNet hstd M' (by omega) v
          have hrt_prev : countOnesRange 0 ((M' + 1) * m) v * SC ≤ rtDn * m := by
            have hle : countOnesRange 0 (M * m) v ≤ prefOnes M m v (j + 1) := by
              unfold prefOnes; simp only [show ¬ (j + 1 ≤ 0) by omega, show (M : Int) ≤ j + 1 by omega, ↓reduceIte]; omega
            rw [← hM0]; exact Nat.le_trans (Nat.mul_le_mul_right SC hle) hrt
          have hpre := hind M' (by omega) hrt_prev
          -- Last block `B_{M'}` against virtual all-`true` block `B_M`!
          let uLast : Nat → Bool := fun i => if i < m then v1 (M' * m + i) else true
          have huL_A : countOnesRange 0 m uLast = countOnesRange (M' * m) m v1 := by
            apply sumFin_congr; intro i hi; simp [uLast, hi]
          have huL_B : countOnesRange m m uLast = m :=
            countOnesRange_all_true m m uLast (fun i _ => by simp [uLast])
          have huL_tot : countOnesRange 0 (2 * m) uLast ≤ prefOnes (M' + 1) m v (j + 1) := by
            have h1 : countOnesRange 0 (2 * m) uLast = countOnesRange (M' * m) m v1 + m := by
              rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add, huL_A, huL_B]
            have h2 := countOnesRange_add 0 (M' * m) m v1
            rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul], hloc.2] at h2
            have h3 : countOnesRange 0 ((M' + 1) * m) v + m ≤ prefOnes (M' + 1) m v (j + 1) := by
              unfold prefOnes
              simp only [show ¬ (j + 1 ≤ 0) by omega, show ((M' + 1 : Nat) : Int) ≤ j + 1 by omega, ↓reduceIte]
              have hge1 : 1 ≤ (j + 1).toNat - (M' + 1) := by omega
              have := Nat.le_mul_of_pos_left m hge1; omega
            omega
          have huL_out : countOnesRange 0 m (applyCEs pairNet uLast) = countOnesRange (M' * m) m v1 := by
            rw [countOnesRange_applyCEs_right_all_true_2m hstd uLast (fun w hw _ => by simp [uLast, show ¬ (w < m) by omega]), huL_A]
          have hlast := htele uLast (Nat.le_trans (Nat.mul_le_mul_right SC huL_tot) (by rw [← hM0]; exact hrt))
          rw [huL_out, huL_B] at hlast
          have hsp_v1 := countOnesRange_add 0 (M' * m) m v1
          rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp_v1
          rw [hv1_eq, hsp_v1, Nat.add_mul, Nat.mul_add]
          exact Nat.add_le_add hpre hlast
      have h1 := hM_step
      unfold prefOnes
      simp only [show ¬ (j ≤ 0) by omega, show ¬ (j + 1 ≤ 0) by omega, hjM,
        show (M : Int) ≤ j + 1 by omega, ↓reduceIte]
      have hsub_eq : (j + 1).toNat - M = (j.toNat - M) + 1 := by omega
      rw [hsub_eq, show ((j.toNat - M) + 1) * m = (j.toNat - M) * m + m by rw [Nat.add_mul, Nat.one_mul]]
      by_cases hj_eq : j.toNat - M = 0
      · rw [hj_eq, Nat.zero_mul, Nat.add_zero, Nat.zero_add]; exact h1
      · -- Also need `m * SC ≤ dx * m` from `uTrue := fun _ => true` (valid since `2 * m ≤ prefOnes (j + 1)`)!
        have huT_tot : countOnesRange 0 (2 * m) (fun _ => true) ≤ prefOnes M m v (j + 1) := by
          have h2m : countOnesRange 0 (2 * m) (fun _ => true) = 2 * m :=
            countOnesRange_all_true 0 (2 * m) (fun _ => true) (fun _ _ => rfl)
          rw [h2m]; unfold prefOnes
          simp only [show ¬ (j + 1 ≤ 0) by omega, show (M : Int) ≤ j + 1 by omega, ↓reduceIte]
          have hge2 : 2 ≤ (j + 1).toNat - M := by omega
          have := Nat.mul_le_mul_right m hge2; omega
        have hmSC : m * SC ≤ dx * m := by
          have ht := htele (fun _ => true) (Nat.le_trans (Nat.mul_le_mul_right SC huT_tot) hrt)
          have hA : countOnesRange 0 m (applyCEs pairNet (fun _ => true)) = m := by
            rw [countOnesRange_applyCEs_right_all_true_2m hstd _ (fun _ _ _ => rfl)]
            exact countOnesRange_all_true 0 m (fun _ => true) (fun _ _ => rfl)
          have hB : countOnesRange m m (fun _ => true) = m :=
            countOnesRange_all_true m m (fun _ => true) (fun _ _ => rfl)
          rwa [hA, hB] at ht
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
        have hmul_ext : (j.toNat - M) * (m * SC) ≤ dx * ((j.toNat - M) * m) := by
          calc (j.toNat - M) * (m * SC) ≤ (j.toNat - M) * (dx * m) := Nat.mul_le_mul_left _ hmSC
            _ = dx * ((j.toNat - M) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [Nat.mul_add] at h1; omega
    · -- Interior `0 < j < M` (`1 ≤ j.toNat ≤ M - 1`)!
      have hj_pos : 1 ≤ j.toNat := by omega
      have hj_le : j.toNat ≤ M - 1 := by omega
      have hp_after : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j =
          countOnesRange 0 (j.toNat * m) (applyCEs (zigBlocksAux m pairNet j.toNat) v) := by
        unfold prefOnes
        simp only [hj0, hjM, ↓reduceIte]
        exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact zigBlocks_prefix_eq_aux M m pairNet hstd j.toNat hj_le v i hi
      have hp_next : prefOnes M m v (j + 1) = countOnesRange 0 ((j.toNat + 1) * m) v := by
        unfold prefOnes
        split <;> try split
        · omega
        · have hj1M : (j + 1).toNat = M := by omega
          rw [hj1M, Nat.sub_self, Nat.zero_mul, Nat.add_zero, show j.toNat + 1 = M by omega]
        · rw [show (j + 1).toNat = j.toNat + 1 by omega]
      rw [hp_after]
      rw [hp_next] at hrt ⊢
      exact hind j.toNat hj_le hrt

/-- **Single-Step Residual Bound of `zigBlocks` at any boundary `j : Int`:**
    Given upper bounds `ph` on `prefOnes_after (j - 1)`, `pi` on `prefOnes_before j`, and `pnext` on
    `prefOnes_before (j + 1)`, whenever `pairNet` satisfies `evalFn`, we get
    `prefOnes_after j * SC ≤ (ph + evalFn (pi - ph) (pnext - ph)) * m`! -/
theorem zigBlocks_step_eval {M m : Nat} {pairNet : List (Nat × Nat)} {evalFn : Nat → Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m)
    (heval : ∀ u : Nat → Bool, ∀ a t,
      countOnesRange 0 m u * SC ≤ a * m →
      countOnesRange 0 (2 * m) u * SC ≤ t * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ evalFn a t * m)
    (v : Nat → Bool) (j : Int) {ph pi pnext : Nat}
    (hph : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (j - 1) * SC ≤ ph * m)
    (hpi : prefOnes M m v j * SC ≤ pi * m)
    (hpnext : prefOnes M m v (j + 1) * SC ≤ pnext * m) :
    prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j * SC ≤
      (ph + evalFn (pi - ph) (pnext - ph)) * m := by
  by_cases hj0 : j ≤ 0
  · simp [prefOnes, hj0]
  · by_cases hjM : (M : Int) ≤ j
    · -- `j ≥ M`: virtual right block `B_j` is all-`true`!
      by_cases hj_eq : j = (M : Int)
      · rw [hj_eq] at hph hpi hpnext ⊢
        cases M with
        | zero => omega
        | succ M' =>
          let v1 := applyCEs (zigBlocksAux m pairNet M') v
          have hv1_eq : applyCEs (zigBlocks (M' + 1) m pairNet) v = v1 := by simp [zigBlocks, v1]
          have hloc := zigBlocksAux_locality (M' + 1) m pairNet hstd M' (by omega) v
          -- `uLast` = `(B_{M'} of v1, all-true)`!
          let uLast : Nat → Bool := fun i => if i < m then v1 (M' * m + i) else true
          have huL_A : countOnesRange 0 m uLast = countOnesRange (M' * m) m v1 := by
            apply sumFin_congr; intro i hi; simp [uLast, hi]
          have huL_B : countOnesRange m m uLast = m :=
            countOnesRange_all_true m m uLast (fun i _ => by simp [uLast])
          have huL_out : countOnesRange 0 m (applyCEs pairNet uLast) = countOnesRange (M' * m) m v1 := by
            rw [countOnesRange_applyCEs_right_all_true_2m hstd uLast (fun w hw _ => by simp [uLast, show ¬ (w < m) by omega]), huL_A]
          have ha1_eq : prefOnes (M' + 1) m (applyCEs (zigBlocks (M' + 1) m pairNet) v) (((M' + 1 : Nat) : Int) - 1) =
              countOnesRange 0 (M' * m) v1 := by
            rw [hv1_eq]; unfold prefOnes
            split <;> try split
            · have hM'0 : M' = 0 := by omega
              subst hM'0; simp [countOnesRange, sumFin]
            · omega
            · rw [show (((M' + 1 : Nat) : Int) - 1).toNat = M' by omega]
          have hsp_v1 : countOnesRange 0 (M' * m) v1 + countOnesRange 0 m uLast = countOnesRange 0 ((M' + 1) * m) v := by
            rw [huL_A, ← hloc.2]
            have h1 := countOnesRange_add 0 (M' * m) m v1
            rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at h1; exact h1.symm
          have hsp_tot : countOnesRange 0 (M' * m) v1 + countOnesRange 0 (m + m) uLast = prefOnes (M' + 1) m v (((M' + 1 : Nat) : Int) + 1) := by
            rw [countOnesRange_add, Nat.zero_add, huL_B]
            unfold prefOnes
            simp only [show ¬ ((((M' + 1 : Nat) : Int) + 1) ≤ 0) by omega,
              show ((M' + 1 : Nat) : Int) ≤ ((M' + 1 : Nat) : Int) + 1 by omega, ↓reduceIte]
            have hsub1 : (((M' + 1 : Nat) : Int) + 1).toNat - (M' + 1) = 1 := by omega
            rw [hsub1, Nat.one_mul, ← hsp_v1]; omega
          have hfin_eq : prefOnes (M' + 1) m (applyCEs (zigBlocks (M' + 1) m pairNet) v) ((M' + 1 : Nat) : Int) =
              countOnesRange 0 (M' * m) v1 + countOnesRange 0 m (applyCEs pairNet uLast) := by
            rw [huL_out, ← huL_A, hsp_v1]
            unfold prefOnes
            simp only [show ¬ (((M' + 1 : Nat) : Int) ≤ 0) by omega, Int.le_refl, ↓reduceIte]
            rw [Int.toNat_natCast, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            exact countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (zigBlocks_valid (M' + 1) m hstd g hg).1 (zigBlocks_valid (M' + 1) m hstd g hg).2, (zigBlocks_valid (M' + 1) m hstd g hg).2⟩) v
          rw [hfin_eq]
          have hpi' : (countOnesRange 0 (M' * m) v1 + countOnesRange 0 m uLast) * SC ≤ pi * m := by
            rw [hsp_v1]
            have hprefM : prefOnes (M' + 1) m v ((M' + 1 : Nat) : Int) = countOnesRange 0 ((M' + 1) * m) v := by
              unfold prefOnes; simp only [show ¬ (((M' + 1 : Nat) : Int) ≤ 0) by omega, Int.le_refl, ↓reduceIte]
              rw [Int.toNat_natCast, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            rw [← hprefM]; exact hpi
          exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
            (fun g hg => ⟨Nat.zero_le _, by have := hstd g hg; omega, Nat.zero_le _, by have := hstd g hg; omega⟩)
            uLast (by rw [← ha1_eq]; exact hph) hpi' (by rw [hsp_tot]; exact hpnext)
            (fun u huA huT => heval u (pi - ph) (pnext - ph) huA (by rwa [show m + m = 2 * m by omega] at huT))
      · -- `j > M`: both `B_{j-1}` and `B_j` are virtual all-`true`!
        let uTrue : Nat → Bool := fun _ => true
        have huT_A : countOnesRange 0 m uTrue = m := countOnesRange_all_true 0 m uTrue (fun _ _ => rfl)
        have huT_2m : countOnesRange 0 (m + m) uTrue = 2 * m := by
          rw [show m + m = 2 * m by omega]; exact countOnesRange_all_true 0 (2 * m) uTrue (fun _ _ => rfl)
        have huT_out : countOnesRange 0 m (applyCEs pairNet uTrue) = m := by
          rw [countOnesRange_applyCEs_right_all_true_2m hstd uTrue (fun _ _ _ => rfl), huT_A]
        have ha1_eq : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (j - 1) = prefOnes M m v (j - 1) := by
          unfold prefOnes
          by_cases h1 : j - 1 ≤ 0
          · simp [h1]
          · simp only [h1, show (M : Int) ≤ j - 1 by omega, ↓reduceIte]
            rw [countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (zigBlocks_valid M m hstd g hg).1 (zigBlocks_valid M m hstd g hg).2, (zigBlocks_valid M m hstd g hg).2⟩) v]
        have hstep1 : prefOnes M m v (j - 1) + m = prefOnes M m v j := by
          unfold prefOnes
          by_cases h1 : j - 1 ≤ 0
          · have hM0 : M = 0 := by omega
            have hj1 : j = 1 := by omega
            subst hM0 hj1; simp [countOnesRange, sumFin]
          · simp only [h1, show (M : Int) ≤ j - 1 by omega, show ¬ (j ≤ 0) by omega, hjM, ↓reduceIte]
            have hsub1 : j.toNat - M = ((j - 1).toNat - M) + 1 := by omega
            rw [hsub1, Nat.add_mul, Nat.one_mul]; omega
        have hstep2 : prefOnes M m v (j - 1) + 2 * m = prefOnes M m v (j + 1) := by
          unfold prefOnes
          by_cases h1 : j - 1 ≤ 0
          · have hM0 : M = 0 := by omega
            have hj1 : j = 1 := by omega
            subst hM0 hj1; simp [countOnesRange, sumFin]
          · simp only [h1, show (M : Int) ≤ j - 1 by omega,
              show ¬ (j + 1 ≤ 0) by omega, show (M : Int) ≤ j + 1 by omega, ↓reduceIte]
            have hsub2 : (j + 1).toNat - M = ((j - 1).toNat - M) + 2 := by omega
            rw [hsub2, Nat.add_mul]; omega
        have hfin_eq : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j =
            prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (j - 1) + countOnesRange 0 m (applyCEs pairNet uTrue) := by
          rw [huT_out, ha1_eq, hstep1]
          unfold prefOnes; simp only [show ¬ (j ≤ 0) by omega, hjM, ↓reduceIte]
          rw [countOnesRange_applyCEs (fun g hg => ⟨Nat.lt_trans (zigBlocks_valid M m hstd g hg).1 (zigBlocks_valid M m hstd g hg).2, (zigBlocks_valid M m hstd g hg).2⟩) v]
        rw [hfin_eq]
        exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
          (fun g hg => ⟨Nat.zero_le _, by have := hstd g hg; omega, Nat.zero_le _, by have := hstd g hg; omega⟩)
          uTrue hph (by rw [ha1_eq, huT_A, hstep1]; exact hpi)
          (by rw [ha1_eq, huT_2m, hstep2]; exact hpnext)
          (fun u huA huT => heval u (pi - ph) (pnext - ph) huA (by rwa [show m + m = 2 * m by omega] at huT))
    · -- Interior `1 ≤ j ≤ M - 1`: real step `r = j.toNat - 1` (`0 ≤ r ≤ M - 2`) on pair `(r, r + 1)`!
      let r := j.toNat - 1
      have hr : r + 1 ≤ M - 1 := by omega
      let v1 := applyCEs (zigBlocksAux m pairNet r) v
      let v2 := applyCEs (shiftNet (r * m) pairNet) v1
      have hv2_eq : applyCEs (zigBlocksAux m pairNet (r + 1)) v = v2 := by
        simp [zigBlocksAux, applyCEs_append, v2, v1]
      have hloc := zigBlocksAux_locality M m pairNet hstd r (by omega) v
      have ha1_eq : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (j - 1) = countOnesRange 0 (r * m) v1 := by
        unfold prefOnes
        split <;> try split
        · have hr0 : r = 0 := by omega
          rw [hr0]; simp [countOnesRange, sumFin]
        · omega
        · have hre : (j - 1).toNat = r := by omega
          rw [hre]
          exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact zigBlocks_prefix_eq_aux M m pairNet hstd r (by omega) v i hi
      have hfin_eq : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j =
          countOnesRange 0 (r * m) v1 + countOnesRange (r * m) m v2 := by
        have h1 : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) j = countOnesRange 0 ((r + 1) * m) v2 := by
          unfold prefOnes; simp only [hj0, hjM, ↓reduceIte]
          rw [show j.toNat = r + 1 by omega, ← hv2_eq]
          exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact zigBlocks_prefix_eq_aux M m pairNet hstd (r + 1) hr v i hi
        have hsp := countOnesRange_add 0 (r * m) m v2
        rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp
        have hout : countOnesRange 0 (r * m) v2 = countOnesRange 0 (r * m) v1 :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v1
        rw [h1, hsp, hout]
      have hpi_eq : countOnesRange 0 (r * m) v1 + countOnesRange (r * m) m v1 = prefOnes M m v j := by
        have hsp := countOnesRange_add 0 (r * m) m v1
        rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul], hloc.2] at hsp
        unfold prefOnes; simp only [hj0, hjM, ↓reduceIte, show j.toNat = r + 1 by omega]; exact hsp.symm
      have hpnext_eq : countOnesRange 0 (r * m) v1 + countOnesRange (r * m) (m + m) v1 = prefOnes M m v (j + 1) := by
        have hsp := countOnesRange_add 0 (r * m) (m + m) v1
        have hsp2 := countOnesRange_add 0 ((r + 1) * m) m v1
        have hlen1 : r * m + (m + m) = (r + 2) * m := by rw [Nat.add_mul]; omega
        have hlen2 : (r + 1) * m + m = (r + 2) * m := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
        rw [Nat.zero_add, hlen1] at hsp
        rw [Nat.zero_add, hlen2, hloc.2] at hsp2
        have hcongr : countOnesRange ((r + 1) * m) m v1 = countOnesRange ((r + 1) * m) m v :=
          countOnesRange_congr fun i _ => hloc.1 ((r + 1) * m + i) (by omega)
        have hspv := countOnesRange_add 0 ((r + 1) * m) m v
        rw [Nat.zero_add, hlen2] at hspv
        have hv_eq : countOnesRange 0 ((r + 2) * m) v = prefOnes M m v (j + 1) := by
          unfold prefOnes
          split <;> try split
          · omega
          · have hj1M : (j + 1).toNat = M := by omega
            simp only [hj1M, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
            rw [show r + 2 = M by omega]
          · rw [show (j + 1).toNat = r + 2 by omega]
        omega
      rw [hfin_eq]
      exact scaled_residual_drop_bound (off := r * m) (lenA := m) (lenB := m) hSCm
        (fun g hg => by
          simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
          have := hstd g' hg'; omega)
        v1 (by rw [← ha1_eq]; exact hph) (by rw [hpi_eq]; exact hpi) (by rw [hpnext_eq]; exact hpnext)
        (fun u huA huT => by
          let uS : Nat → Bool := fun i => u (r * m + i)
          have huS_A : countOnesRange 0 m uS = countOnesRange (r * m) m u := by apply sumFin_congr; intro i _; simp [uS]
          have huS_T : countOnesRange 0 (2 * m) uS = countOnesRange (r * m) (m + m) u := by
            rw [show 2 * m = m + m by omega]; apply sumFin_congr; intro i _; simp [uS]
          have huS_out : countOnesRange 0 m (applyCEs pairNet uS) = countOnesRange (r * m) m (applyCEs (shiftNet (r * m) pairNet) u) :=
            countOnesRange_applyCEs_shift (r * m) m pairNet u
          rw [← huS_out]
          exact heval uS (pi - ph) (pnext - ph) (by rw [huS_A]; exact huA) (by rw [huS_T]; exact huT))

/-- Soundness of `rzigSweep`: every entry of `pn` bounds `prefOnes_after (base + i)`! -/
theorem rzigSweep_sound {M m rtDn dx : Nat} {pairNet : List (Nat × Nat)} {evalFn : Nat → Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m)
    (htele : ∀ u : Nat → Bool,
      countOnesRange 0 (2 * m) u * SC ≤ rtDn * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ dx * countOnesRange m m u)
    (heval : ∀ u : Nat → Bool, ∀ a t,
      countOnesRange 0 m u * SC ≤ a * m →
      countOnesRange 0 (2 * m) u * SC ≤ t * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ evalFn a t * m)
    (v : Nat → Bool) (base : Int) (P pn : List Nat)
    (hsweep : rzigSweep rtDn dx evalFn P = some pn)
    (hP : ∀ i, i < P.length → prefOnes M m v (base + (i : Int)) * SC ≤ P.getD i 0 * m) :
    pn.length = P.length ∧
    ∀ i, i < pn.length →
      prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (base + (i : Int)) * SC ≤ pn.getD i 0 * m := by
  have hSC_pos : 0 < SC := by decide
  let vAfter := applyCEs (zigBlocks M m pairNet) v
  have hzig_std := zigBlocks_valid M m hstd
  have hmu_tele : ∀ (j : Int) (bound : Nat),
      prefOnes M m v (j + 1) * SC ≤ bound * m → bound ≤ rtDn →
      prefOnes M m vAfter j * SC ≤ muSC dx bound * m := by
    intro j bound hbd hrt
    have ht := zigBlocks_tele_bound hstd htele v j (Nat.le_trans hbd (Nat.mul_le_mul_right m hrt))
    apply Nat.le_of_mul_le_mul_right _ hSC_pos
    calc prefOnes M m vAfter j * SC * SC
        ≤ (dx * prefOnes M m v (j + 1)) * SC := Nat.mul_le_mul_right SC ht
      _ = dx * (prefOnes M m v (j + 1) * SC) := Nat.mul_assoc ..
      _ ≤ dx * (bound * m) := Nat.mul_le_mul_left dx hbd
      _ = (dx * bound) * m := (Nat.mul_assoc ..).symm
      _ ≤ (SC * muSC dx bound) * m := Nat.mul_le_mul_right m (muSC_spec dx bound)
      _ = muSC dx bound * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hgo : ∀ (b : Int) (prevPn : Nat) (tele : Bool) (xs : List Nat),
      prefOnes M m vAfter (b - 1) * SC ≤ prevPn * m →
      (∀ i, i < xs.length → prefOnes M m v (b + (i : Int)) * SC ≤ xs.getD i 0 * m) →
      (rzigSweep.go rtDn dx evalFn prevPn tele xs).length = xs.length ∧
      ∀ i, i < (rzigSweep.go rtDn dx evalFn prevPn tele xs).length →
        prefOnes M m vAfter (b + (i : Int)) * SC ≤ (rzigSweep.go rtDn dx evalFn prevPn tele xs).getD i 0 * m := by
    intro b prevPn tele xs
    induction xs generalizing b prevPn tele with
    | nil => intro _ _; exact ⟨rfl, fun _ h => by cases h⟩
    | cons pi rest ih =>
      cases rest with
      | nil =>
        intro _ hxs
        refine ⟨rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simpa [rzigSweep.go] using hi
        subst hi0
        have h1 := prefOnes_applyCEs_le hzig_std v (b + (0 : Nat))
        exact Nat.le_trans (Nat.mul_le_mul_right SC h1) (hxs 0 (by simp))
      | cons pnext more =>
        intro hprev hxs
        let ph := min prevPn pi
        let v0 := ph + evalFn (pi - ph) (pnext - ph)
        let teleNext := tele && Nat.ble pnext rtDn
        let val := match teleNext with | true => min v0 (muSC dx pnext) | false => v0
        let pni := min pi val
        have hgo_eq : rzigSweep.go rtDn dx evalFn prevPn tele (pi :: pnext :: more) =
            pni :: rzigSweep.go rtDn dx evalFn pni teleNext (pnext :: more) := by
          conv => lhs; rw [rzigSweep.go]
          dsimp only [eagerReduce, pni, val, teleNext, v0, ph]
          simp only [nat_add_eq, nat_sub_eq, natMin_eq_min]
          rfl
        rw [hgo_eq]
        have hpi : prefOnes M m v b * SC ≤ pi * m := by simpa using hxs 0 (by simp)
        have hpn : prefOnes M m v (b + 1) * SC ≤ pnext * m := by simpa using hxs 1 (by simp)
        have hph : prefOnes M m vAfter (b - 1) * SC ≤ ph * m := by
          have h2 : prefOnes M m vAfter (b - 1) * SC ≤ pi * m :=
            Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans (prefOnes_applyCEs_le hzig_std v (b - 1))
              (by have := prefOnes_mono M m v (b - 1); simpa [show b - 1 + 1 = b by omega] using this))) hpi
          dsimp only [ph]
          by_cases h : prevPn ≤ pi
          · rw [Nat.min_eq_left h]; exact hprev
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact h2
        have hv0 : prefOnes M m vAfter b * SC ≤ v0 * m :=
          zigBlocks_step_eval hSCm hstd heval v b hph hpi hpn
        have hval : prefOnes M m vAfter b * SC ≤ val * m := by
          dsimp only [val]
          cases htn : teleNext
          · exact hv0
          · dsimp only [teleNext] at htn
            rw [Bool.and_eq_true] at htn
            have ht := hmu_tele b pnext hpn (Nat.ble_eq.mp htn.2)
            by_cases h : v0 ≤ muSC dx pnext
            · rw [Nat.min_eq_left h]; exact hv0
            · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact ht
        have hpni : prefOnes M m vAfter b * SC ≤ pni * m := by
          have hle := Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v b)) hpi
          dsimp only [pni]
          by_cases h : pi ≤ val
          · rw [Nat.min_eq_left h]; exact hle
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hval
        have hrec := ih (b + 1) pni teleNext (by simpa using hpni) (fun k hk => by
          have := hxs (k + 1) (by simpa using hk)
          have _heq : b + ((k + 1 : Nat) : Int) = (b + 1) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        refine ⟨by simp [hrec.1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hpni
        | succ i' =>
          have := hrec.2 i' (by simpa using hi)
          have _heq : b + ((i' + 1 : Nat) : Int) = (b + 1) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)
  cases P with
  | nil => simp [rzigSweep] at hsweep
  | cons p0 rest =>
    cases rest with
    | nil =>
      simp only [rzigSweep] at hsweep
      cases hblt : Nat.blt rtDn p0
      · rw [hblt] at hsweep; dsimp only at hsweep; cases hsweep
        refine ⟨rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        exact Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v (base + (0 : Nat)))) (hP 0 (by simp))
      · rw [hblt] at hsweep; dsimp only at hsweep; cases hsweep
    | cons p1 more =>
      simp only [rzigSweep] at hsweep
      cases hblt : Nat.blt rtDn p0
      · rw [hblt] at hsweep; dsimp only at hsweep
        let tele0 := Nat.ble p1 rtDn
        let pn0 := match tele0 with
          | true => min p0 (muSC dx p1)
          | false =>
            let ph := min p0 (muSC dx p0)
            min p0 (ph + evalFn (p0 - ph) (p1 - ph))
        have hsweep' : pn = pn0 :: rzigSweep.go rtDn dx evalFn pn0 tele0 (p1 :: more) := by
          have h1 := Option.some.inj hsweep
          rw [← h1]
          dsimp only [eagerReduce, pn0, tele0]
          simp only [nat_add_eq, nat_sub_eq, natMin_eq_min]
          rfl
        rw [hsweep']
        have hp0_rt : p0 ≤ rtDn := blt_eq_false.mp hblt
        have hp0 : prefOnes M m v base * SC ≤ p0 * m := by simpa using hP 0 (by simp)
        have hp1 : prefOnes M m v (base + 1) * SC ≤ p1 * m := by simpa using hP 1 (by simp)
        have hpn0 : prefOnes M m vAfter base * SC ≤ pn0 * m := by
          have hle0 := Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v base)) hp0
          dsimp only [pn0]
          cases ht0 : tele0
          · have hph_tele := hmu_tele (base - 1) p0 (by rw [show base - 1 + 1 = base by omega]; exact hp0) hp0_rt
            have hph_le : prefOnes M m vAfter (base - 1) * SC ≤ min p0 (muSC dx p0) * m := by
              have h1 := Nat.le_trans (Nat.mul_le_mul_right SC (Nat.le_trans (prefOnes_applyCEs_le hzig_std v (base - 1))
                (by have := prefOnes_mono M m v (base - 1); rw [show base - 1 + 1 = base by omega] at this; exact this))) hp0
              by_cases h : p0 ≤ muSC dx p0
              · rw [Nat.min_eq_left h]; exact h1
              · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hph_tele
            have hv0 := zigBlocks_step_eval hSCm hstd heval v base hph_le hp0 hp1
            by_cases h : p0 ≤ min p0 (muSC dx p0) + evalFn (p0 - min p0 (muSC dx p0)) (p1 - min p0 (muSC dx p0))
            · rw [Nat.min_eq_left h]; exact hle0
            · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hv0
          · have ht := hmu_tele base p1 hp1 (Nat.ble_eq.mp ht0)
            by_cases h : p0 ≤ muSC dx p1
            · rw [Nat.min_eq_left h]; exact hle0
            · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact ht
        have hrec := hgo (base + 1) pn0 tele0 (p1 :: more) (by simpa using hpn0) (fun k hk => by
          have := hP (k + 1) (by simpa using hk)
          have _heq : base + ((k + 1 : Nat) : Int) = (base + 1) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        refine ⟨by simp [hrec.1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hpn0
        | succ i' =>
          have := hrec.2 i' (by simpa using hi)
          have _heq : base + ((i' + 1 : Nat) : Int) = (base + 1) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)
      · rw [hblt] at hsweep; dsimp only at hsweep; cases hsweep

theorem splitListAt_spec {α : Type} : ∀ n (xs : List α),
    let (l, r) := splitListAt n xs
    l = xs.take n ∧ r = xs.drop n := by
  intro n
  induction n with
  | zero => intro xs; simp [splitListAt]
  | succ k ih =>
    intro xs
    cases xs with
    | nil => simp [splitListAt]
    | cons x rest =>
      have h := ih rest
      simp only [splitListAt]
      exact ⟨by simp [h.1], by simp [h.2]⟩

theorem zipMinList_len (as bs : List Nat) : (zipMinList as bs).length = min as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [zipMinList]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipMinList]
    | cons b bs => simp [zipMinList, ih]

theorem zipMinList_getD (as bs : List Nat) (d : Nat) (h1 : d < as.length) (h2 : d < bs.length) :
    (zipMinList as bs).getD d 0 = min (as.getD d 0) (bs.getD d 0) := by
  induction as generalizing bs d with
  | nil => cases h1
  | cons a as ih =>
    cases bs with
    | nil => cases h2
    | cons b bs =>
      cases d with
      | zero => simp [zipMinList, eagerReduce_eq, natMin_eq_min]
      | succ d' => exact ih bs d' (by simpa using h1) (by simpa using h2)

theorem finishRzigRight_len (fhi d : Nat) (sr ps : List Nat) :
    (finishRzigRight fhi d sr ps).length = min sr.length ps.length := by
  induction sr generalizing d ps with
  | nil => simp [finishRzigRight]
  | cons s ss ih =>
    cases ps with
    | nil => simp [finishRzigRight]
    | cons p ps => simp [finishRzigRight, ih]

theorem finishRzigRight_getD (fhi d : Nat) (sr ps : List Nat) (k : Nat) (h1 : k < sr.length) (h2 : k < ps.length) :
    (finishRzigRight fhi d sr ps).getD k 0 = min (sr.getD k 0) (ps.getD k 0 - ((d + k) * SC - fhi)) := by
  induction sr generalizing d ps k with
  | nil => cases h1
  | cons s ss ih =>
    cases ps with
    | nil => cases h2
    | cons p ps =>
      cases k with
      | zero => simp [finishRzigRight, eagerReduce_eq, nat_sub_eq, nat_mul_eq, natMin_eq_min]
      | succ k' =>
        have := ih (d + 1) ps k' (by simpa using h1) (by simpa using h2)
        simpa [finishRzigRight, show d + 1 + k' = d + (k' + 1) by omega] using this

/-- Soundness of one `runRzigList` call (forward `zigBlocks M m pairNet`)! -/
theorem runRzigList_sound {M m H rtDn dx flo fhi : Nat}
    {pairNet : List (Nat × Nat)} {evalFn : Nat → Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m)
    (htele : ∀ u : Nat → Bool,
      countOnesRange 0 (2 * m) u * SC ≤ rtDn * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ dx * countOnesRange m m u)
    (heval : ∀ u : Nat → Bool, ∀ a t,
      countOnesRange 0 m u * SC ≤ a * m →
      countOnesRange 0 (2 * m) u * SC ≤ t * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ evalFn a t * m)
    {v : Nat → Bool} {q : Int} {rem : Nat} {pl sr pl' sr' : List Nat}
    (hpl_len : pl.length = H + 1) (hsr_len : sr.length = H + 1)
    (hz : (countZerosRange 0 (M * m) v : Int) = q * (m : Int) + (rem : Int))
    (hflo : flo * m ≤ rem * SC) (hfhi : rem * SC ≤ fhi * m) (hfhi_le : fhi ≤ SC)
    (hhold : HoldsListPLSR M m v q pl sr)
    (hrun : runRzigList H rtDn dx evalFn flo fhi pl sr = some (pl', sr')) :
    pl'.length = H + 1 ∧ sr'.length = H + 1 ∧
    HoldsListPLSR M m (applyCEs (zigBlocks M m pairNet) v) q pl' sr' := by
  unfold runRzigList at hrun
  cases hsweep : rzigSweep rtDn dx evalFn (buildRzigP flo pl sr) with
  | none => rw [hsweep] at hrun; cases hrun
  | some pn =>
    rw [hsweep] at hrun; dsimp only at hrun
    rw [nat_add_eq] at hrun
    have hsp := splitListAt_spec (H + 1) pn
    rw [show splitListAt (H + 1) pn = (pn.take (H + 1), pn.drop (H + 1)) from Prod.ext hsp.1 hsp.2] at hrun
    cases hrun
    have hP_len : (buildRzigP flo pl sr).length = 2 * H + 2 := by
      rw [buildRzigP_len, hpl_len, hsr_len]; omega
    have hsw := rzigSweep_sound hSCm hstd htele heval v (q - (H : Int)) (buildRzigP flo pl sr) pn hsweep
      (buildRzigP_sound hpl_len hsr_len hz hflo hhold)
    have hpn_len : pn.length = 2 * H + 2 := by rw [hsw.1, hP_len]
    have hzig_std := zigBlocks_valid M m hstd
    have hzig_rng : InRange (M * m) (zigBlocks M m pairNet) :=
      fun g hg => ⟨Nat.lt_trans (hzig_std g hg).1 (hzig_std g hg).2, (hzig_std g hg).2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [zipMinList_len, hpl_len, List.length_reverse, List.length_take, hpn_len]; omega
    · rw [finishRzigRight_len, hsr_len, List.length_drop, hpn_len]; omega
    · intro d hd
      rw [zipMinList_len, hpl_len, List.length_reverse, List.length_take, hpn_len] at hd
      have hdH : d < H + 1 := by omega
      rw [zipMinList_getD _ _ d (by omega) (by rw [List.length_reverse, List.length_take, hpn_len]; omega)]
      have h1 : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (q - (d : Int)) * SC ≤ pl.getD d 0 * m :=
        Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v _)) (hhold.1 d (by omega))
      have hrev_get : (pn.take (H + 1)).reverse.getD d 0 = pn.getD (H - d) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [List.length_take, hpn_len]; omega),
            List.length_take, hpn_len, Nat.min_eq_left (by omega), show H + 1 - 1 - d = H - d by omega,
            List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD]
      rw [hrev_get]
      have h2 := hsw.2 (H - d) (by omega)
      have hidx : q - (H : Int) + ((H - d : Nat) : Int) = q - (d : Int) := by omega
      rw [hidx] at h2
      by_cases hm' : pl.getD d 0 ≤ pn.getD (H - d) 0
      · rw [Nat.min_eq_left hm']; exact h1
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2
    · intro d hd
      rw [finishRzigRight_len, hsr_len, List.length_drop, hpn_len] at hd
      have hdH : d < H + 1 := by omega
      rw [finishRzigRight_getD _ _ _ _ d (by omega) (by rw [List.length_drop, hpn_len]; omega)]
      have h1 : sufZeros M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) * SC ≤ sr.getD d 0 * m :=
        Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzig_std v _)) (hhold.2 d (by omega))
      have hdrop_get : (pn.drop (H + 1)).getD d 0 = pn.getD (H + 1 + d) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      rw [hdrop_get]
      have h2_pref := hsw.2 (H + 1 + d) (by omega)
      have hidx : q - (H : Int) + ((H + 1 + d : Nat) : Int) = q + 1 + (d : Int) := by omega
      rw [hidx] at h2_pref
      have hgs := prefOnes_sufZeros_eq M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int))
      rw [countZerosRange_applyCEs hzig_rng v, hz] at hgs
      have hmul : (q + 1 + (d : Int)) * (m : Int) = q * (m : Int) + ((1 + d : Nat) : Int) * (m : Int) := by
        simp only [Int.natCast_add, Int.natCast_one]; rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
      rw [hmul] at hgs
      have hnat : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) + rem =
          sufZeros M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) + (1 + d) * m := by omega
      have hSC : prefOnes M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) * SC + rem * SC =
          sufZeros M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) * SC + (1 + d) * SC * m := by
        have := congrArg (· * SC) hnat
        rw [Nat.add_mul, Nat.add_mul] at this
        have e : (1 + d) * m * SC = (1 + d) * SC * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        omega
      have h2 : sufZeros M m (applyCEs (zigBlocks M m pairNet) v) (q + 1 + (d : Int)) * SC ≤
          (pn.getD (H + 1 + d) 0 - ((1 + d) * SC - fhi)) * m := by
        have hfhi_d : fhi * m ≤ (1 + d) * SC * m := by
          have : fhi ≤ (1 + d) * SC := Nat.le_trans hfhi_le (Nat.le_mul_of_pos_left SC (by omega))
          exact Nat.mul_le_mul_right m this
        rw [Nat.sub_mul, Nat.sub_mul]; omega
      by_cases hm' : sr.getD d 0 ≤ pn.getD (H + 1 + d) 0 - ((1 + d) * SC - fhi)
      · rw [Nat.min_eq_left hm']; exact h1
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2

/-- Fast, context-free extraction lemma for `verifyRzigRzagRow = true` (zero `SC` unfolding!). -/
theorem verifyRzigRzagRow_elim {F H fdepth rtDn dx : Nat} {evalFn : Nat → Nat → Nat}
    {inPL inSR outPL outSR : QTree} {fb : Nat}
    (h : verifyRzigRzagRow F H fdepth rtDn dx evalFn inPL inSR outPL outSR fb = true) :
    getCol BITS_V MASK_V (QTree.get fdepth inPL fb) H ≤ rtDn ∧
    getCol BITS_V MASK_V (QTree.get fdepth inSR fb) H ≤ rtDn ∧
    getCol BITS_V MASK_V (QTree.get fdepth inPL fb) 0 ≤ SC ∧
    getCol BITS_V MASK_V (QTree.get fdepth inSR fb) 0 ≤ SC ∧
    ∃ pl1 sr1 sr2 pl2,
      runRzigList H rtDn dx evalFn ((fb * SC) / F) (ceilDiv ((fb + 1) * SC) F)
        (unpackRowList H (QTree.get fdepth inPL fb)) (unpackRowList H (QTree.get fdepth inSR fb)) = some (pl1, sr1) ∧
      runRzigList H rtDn dx evalFn (SC - ceilDiv ((fb + 1) * SC) F) (SC - (fb * SC) / F) sr1 pl1 = some (sr2, pl2) ∧
      checkListLeRow (QTree.get fdepth outPL fb) pl2 = true ∧
      checkListLeRow (QTree.get fdepth outSR fb) sr2 = true := by
  unfold verifyRzigRzagRow at h
  dsimp only at h
  generalize hflo : eagerReduce (Nat.div (Nat.mul fb SC) F) = flo at h
  generalize hfhi : eagerReduce (ceilDiv (Nat.mul (Nat.add fb (nat_lit 1)) SC) F) = fhi at h
  generalize hplR : eagerReduce (QTree.get fdepth inPL fb) = plRow at h
  generalize hsrR : eagerReduce (QTree.get fdepth inSR fb) = srRow at h
  have hflo' : flo = (fb * SC) / F := by rw [← hflo, eagerReduce_eq]; rfl
  have hfhi' : fhi = ceilDiv ((fb + 1) * SC) F := by rw [← hfhi, eagerReduce_eq]; rfl
  have hplR' : plRow = QTree.get fdepth inPL fb := by rw [← hplR, eagerReduce_eq]
  have hsrR' : srRow = QTree.get fdepth inSR fb := by rw [← hsrR, eagerReduce_eq]
  cases hokB : Nat.ble (getCol BITS_V MASK_V plRow H) rtDn &&
      Nat.ble (getCol BITS_V MASK_V srRow H) rtDn &&
      Nat.ble (getCol BITS_V MASK_V plRow 0) SC &&
      Nat.ble (getCol BITS_V MASK_V srRow 0) SC
  · rw [hokB] at h; cases h
  · rw [hokB] at h; dsimp only at h
    simp only [Bool.and_eq_true] at hokB
    cases hrun1 : runRzigList H rtDn dx evalFn flo fhi (unpackRowList H plRow) (unpackRowList H srRow) with
    | none => rw [hrun1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨pl1, sr1⟩
      rw [hrun1] at h; dsimp only at h
      generalize hrlo : eagerReduce (Nat.sub SC fhi) = rlo at h
      generalize hrhi : eagerReduce (Nat.sub SC flo) = rhi at h
      have hrlo' : rlo = SC - fhi := by rw [← hrlo, eagerReduce_eq]; rfl
      have hrhi' : rhi = SC - flo := by rw [← hrhi, eagerReduce_eq]; rfl
      cases hrun2 : runRzigList H rtDn dx evalFn rlo rhi sr1 pl1 with
      | none => rw [hrun2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨sr2, pl2⟩
        rw [hrun2] at h; dsimp only at h
        simp only [Bool.and_eq_true, eagerReduce_eq] at h
        rw [hplR', hsrR'] at hokB hrun1
        rw [hflo', hfhi'] at hrun1
        rw [hfhi'] at hrlo'
        rw [hflo'] at hrhi'
        rw [hrlo', hrhi'] at hrun2
        exact ⟨Nat.ble_eq.mp hokB.1.1.1, Nat.ble_eq.mp hokB.1.1.2, Nat.ble_eq.mp hokB.1.2, Nat.ble_eq.mp hokB.2,
          pl1, sr1, sr2, pl2, hrun1, hrun2, h.1, h.2⟩

theorem verifyRzigRzag_sound {F H fdepth rtDn dx M m : Nat}
    {pairNet : List (Nat × Nat)} {evalFn : Nat → Nat → Nat}
    {inPL inSR outPL outSR : QTree}
    (hF : 0 < F) (hm : 0 < m) (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ pairNet, g.1 < g.2 ∧ g.2 < 2 * m)
    (htele : ∀ u : Nat → Bool,
      countOnesRange 0 (2 * m) u * SC ≤ rtDn * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ dx * countOnesRange m m u)
    (heval : ∀ u : Nat → Bool, ∀ a t,
      countOnesRange 0 m u * SC ≤ a * m →
      countOnesRange 0 (2 * m) u * SC ≤ t * m →
      countOnesRange 0 m (applyCEs pairNet u) * SC ≤ evalFn a t * m)
    (hver : ∀ fb, fb < F → verifyRzigRzagRow F H fdepth rtDn dx evalFn inPL inSR outPL outSR fb = true)
    (v : Nat → Bool)
    (hin : HoldsTreePLSR F H fdepth M m inPL inSR v) :
    HoldsTreePLSR F H fdepth M m outPL outSR (applyCEs (zigBlocks M m pairNet ++ zagBlocks M m pairNet) v) := by
  have hzig_std := zigBlocks_valid M m hstd
  have hzag_std := zagBlocks_valid M m hstd
  have hnet_std : ∀ g ∈ zigBlocks M m pairNet ++ zagBlocks M m pairNet, g.1 < g.2 ∧ g.2 < M * m := by
    intro g hg; simp only [List.mem_append] at hg; rcases hg with h | h; exact hzig_std g h; exact hzag_std g h
  have hnet_rng : InRange (M * m) (zigBlocks M m pairNet ++ zagBlocks M m pairNet) :=
    fun g hg => ⟨Nat.lt_trans (hnet_std g hg).1 (hnet_std g hg).2, (hnet_std g hg).2⟩
  intro z hz_after hz_pos hz_lt
  have hz : z = countZerosRange 0 (M * m) v := by rw [hz_after, countZerosRange_applyCEs hnet_rng v]
  let q : Int := (z / m : Nat)
  let rem : Nat := z % m
  let fb : Nat := (rem * F) / m
  have hrem_lt : rem < m := Nat.mod_lt z hm
  have hfb_lt : fb < F := by
    dsimp only [fb]; rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm F m]
    exact Nat.mul_lt_mul_of_pos_right hrem_lt hF
  have hz_eq : (countZerosRange 0 (M * m) v : Int) = q * (m : Int) + (rem : Int) := by
    rw [← hz]; have hdm := Nat.div_add_mod z m; rw [Nat.mul_comm m] at hdm
    have hdmI := congrArg (fun n : Nat => (n : Int)) hdm.symm
    simpa only [Int.natCast_add, Int.natCast_mul] using hdmI
  let flo := (fb * SC) / F
  let fhi := ceilDiv ((fb + 1) * SC) F
  have hflo : flo * m ≤ rem * SC := by
    have hfb_le : fb * m ≤ rem * F := by rw [Nat.mul_comm]; exact Nat.mul_div_le (rem * F) m
    apply Nat.le_of_mul_le_mul_right _ hF
    calc flo * m * F = (flo * F) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (fb * SC) * m := Nat.mul_le_mul_right m (Nat.div_mul_le_self ..)
      _ = (fb * m) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (rem * F) * SC := Nat.mul_le_mul_right SC hfb_le
      _ = rem * SC * F := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hfhi : rem * SC ≤ fhi * m := by
    have hfb_gt : rem * F < (fb + 1) * m := by
      have hdm := Nat.div_add_mod (rem * F) m
      have hmd := Nat.mod_lt (rem * F) hm
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m fb] at *; omega
    apply Nat.le_of_mul_le_mul_right _ hF
    calc rem * SC * F = (rem * F) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ ((fb + 1) * m) * SC := Nat.mul_le_mul_right SC (Nat.le_of_lt hfb_gt)
      _ = ((fb + 1) * SC) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (F * fhi) * m := Nat.mul_le_mul_right m (ceilDiv_spec hF)
      _ = fhi * m * F := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hfhi_le_SC : fhi ≤ SC := (ceilDiv_le_iff hF).mpr (Nat.mul_le_mul_right SC (by omega))
  rcases verifyRzigRzagRow_elim (hver fb hfb_lt) with ⟨_, _, _, _, pl1, sr1, sr2, pl2, hrun1, hrun2, hchkPL, hchkSR⟩
  -- Step 1 (`Rzig`):
  have hin_fb := hin z hz hz_pos hz_lt
  have h1 := runRzigList_sound hSCm hstd htele heval (unpackRowList_len H _) (unpackRowList_len H _)
    hz_eq hflo hfhi hfhi_le_SC hin_fb hrun1
  let v1 := applyCEs (zigBlocks M m pairNet) v
  -- Step 2 (`Rzag` via 180° `revNet` duality!):
  let v1R := revVec (M * m) v1
  let qR : Int := (M : Int) - 1 - q
  let remR : Nat := m - rem
  have hv1_z : (countZerosRange 0 (M * m) v1 : Int) = q * (m : Int) + (rem : Int) := by
    rw [countZerosRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hzig_std g hg).1 (hzig_std g hg).2, (hzig_std g hg).2⟩) v]; exact hz_eq
  have hv1R_z : (countZerosRange 0 (M * m) v1R : Int) = qR * (m : Int) + (remR : Int) := by
    have h1' : countZerosRange 0 (M * m) v1R = countOnesRange 0 (M * m) v1 := by
      rw [countZerosRange_revVec (by omega) v1]; simp
    have htot := countOnes_add_countZeros 0 (M * m) v1
    have hmul : qR * (m : Int) = (M : Int) * (m : Int) - (m : Int) - q * (m : Int) := by
      dsimp only [qR]; rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    omega
  have hrlo : (SC - fhi) * m ≤ remR * SC := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm SC m]; omega
  have hrhi : remR * SC ≤ (SC - flo) * m := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm SC m]; omega
  have h1_rev : HoldsListPLSR M m v1R qR sr1 pl1 := by
    constructor
    · intro d hd
      have := h1.2.2.2 d hd
      rw [prefOnes_revVec]
      have _heq : (M : Int) - (qR - (d : Int)) = q + 1 + (d : Int) := (by omega)
      rw [_heq]; exact this
    · intro d hd
      have := h1.2.2.1 d hd
      rw [sufZeros_revVec]
      have _heq : (M : Int) - (qR + 1 + (d : Int)) = q - (d : Int) := (by omega)
      rw [_heq]; exact this
  have h2 := runRzigList_sound hSCm hstd htele heval h1.2.1 h1.1 hv1R_z hrlo hrhi (Nat.sub_le SC flo) h1_rev hrun2
  -- Un-reverse `applyCEs (zigBlocks M m pairNet) v1R` back to `applyCEs (zagBlocks M m pairNet) v1`!
  let v2 := applyCEs (zagBlocks M m pairNet) v1
  have hv2_eq : applyCEs (zigBlocks M m pairNet ++ zagBlocks M m pairNet) v = v2 := by
    simp [v2, v1, applyCEs_append]
  have hv2_rev : ∀ i, i < M * m → v2 i = revVec (M * m) (applyCEs (zigBlocks M m pairNet) v1R) i :=
    fun i hi => applyCEs_revNet hzig_std v1 i hi
  have hpref_v2 : ∀ j : Int, prefOnes M m v2 j = sufZeros M m (applyCEs (zigBlocks M m pairNet) v1R) ((M : Int) - j) := by
    intro j
    rw [← prefOnes_revVec]
    unfold prefOnes
    split <;> try split
    · rfl
    · congr 1; exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hv2_rev i hi
    · exact countOnesRange_congr fun i hi => by
        rw [Nat.zero_add]
        exact hv2_rev i (by
          have : j.toNat * m ≤ M * m := Nat.mul_le_mul_right m (by omega); omega)
  have hsuf_v2 : ∀ j : Int, sufZeros M m v2 j = prefOnes M m (applyCEs (zigBlocks M m pairNet) v1R) ((M : Int) - j) := by
    intro j
    rw [← sufZeros_revVec]
    unfold sufZeros
    split <;> try split
    · congr 1; exact countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hv2_rev i hi
    · rfl
    · exact countZerosRange_congr fun i hi => hv2_rev _ (by
        have : j.toNat * m + (M - j.toNat) * m = M * m := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega)
  rw [hv2_eq]
  constructor
  · intro d hd
    rw [unpackRowList_len] at hd
    rw [unpackRowList_getD H _ d (by omega), hpref_v2]
    have hb := h2.2.2.2 d (by omega)
    have hle := checkListLeRow_go_sound pl2 _ hchkPL d (by omega)
    rw [show (M : Int) - (q - (d : Int)) = qR + 1 + (d : Int) by omega]
    exact Nat.le_trans hb (Nat.mul_le_mul_right m hle)
  · intro d hd
    rw [unpackRowList_len] at hd
    rw [unpackRowList_getD H _ d (by omega), hsuf_v2]
    have hb := h2.2.2.1 d (by omega)
    have hle := checkListLeRow_go_sound sr2 _ hchkSR d (by omega)
    rw [show (M : Int) - (q + 1 + (d : Int)) = qR - (d : Int) by omega]
    exact Nat.le_trans hb (Nat.mul_le_mul_right m hle)

/-! ### Section 5: Operational Soundness of `verifyZoomRow` (2× Refinement + Schedule Ops) -/

/-- State invariant for a list `ps : List (Nat × Nat)` starting at fine boundary `base : Int`. -/
def HoldsPS (M m : Nat) (v : Nat → Bool) (base : Int) (ps : List (Nat × Nat)) : Prop :=
  ∀ i, i < ps.length →
    prefOnes M m v (base + (i : Int)) * SC ≤ (ps.getD i (0, 0)).1 * m ∧
    sufZeros M m v (base + (i : Int)) * SC ≤ (ps.getD i (0, 0)).2 * m

theorem interpOddPS_len : ∀ ps : List (Nat × Nat), (interpOddPS ps).length = 2 * ps.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    have ih := interpOddPS_len (b :: rest)
    simp only [interpOddPS, List.length_cons] at ih ⊢
    omega

theorem interpOddPS_sound {M m : Nat} {v : Nat → Bool} :
    ∀ (base : Int) (ps : List (Nat × Nat)),
      (∀ i, i < ps.length →
        prefOnes M m v (base + 2 * (i : Int)) * SC ≤ (ps.getD i (0, 0)).1 * m ∧
        sufZeros M m v (base + 2 * (i : Int)) * SC ≤ (ps.getD i (0, 0)).2 * m) →
      HoldsPS M m v base (interpOddPS ps) := by
  intro base ps
  induction ps generalizing base with
  | nil => intro _ i hi; cases hi
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro h i hi
      have hi0 : i = 0 := by simpa [interpOddPS] using hi
      subst hi0; rw [interpOddPS]; simpa using h 0 (by simp)
    | cons b more =>
      intro h i hi
      have ha := h 0 (by simp)
      have hb := h 1 (by simp)
      have hrec := ih (base + 2) (fun k hk => by
        have := h (k + 1) (by simpa using hk)
        have _heq : base + 2 * ((k + 1 : Nat) : Int) = (base + 2) + 2 * (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
      rw [interpOddPS] at hi ⊢
      cases i with
      | zero => simpa using ha
      | succ i1 =>
        cases i1 with
        | zero =>
          simp only [List.getD_cons_succ, List.getD_cons_zero, eagerReduce_eq, nat_add_eq, natMin_eq_min]
          constructor
          · have h1 : prefOnes M m v (base + 1) * SC ≤ (a.1 + SC) * m := by
              have hst := prefOnes_step_le M m v base
              have : prefOnes M m v (base + 1) * SC ≤ prefOnes M m v base * SC + m * SC := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right SC hst
              rw [Nat.add_mul, Nat.mul_comm SC m]
              exact Nat.le_trans this (Nat.add_le_add_right (by simpa using ha.1) _)
            have h2 : prefOnes M m v (base + 1) * SC ≤ b.1 * m :=
              Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_mono M m v (base + 1))) (by have _heq : base + 1 + 1 = base + 2 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb.1) | (rw [← _heq]; exact hb.1))
            by_cases hm' : a.1 + SC ≤ b.1
            · rw [Nat.min_eq_left hm']; exact h1
            · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2
          · have h1 : sufZeros M m v (base + 1) * SC ≤ (b.2 + SC) * m := by
              have hst := sufZeros_step_le M m v (base + 1)
              have : sufZeros M m v (base + 1) * SC ≤ sufZeros M m v (base + 2) * SC + m * SC := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right SC (by have _heq : base + 1 + 1 = base + 2 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hst) | (rw [← _heq]; exact hst))
              rw [Nat.add_mul, Nat.mul_comm SC m]
              exact Nat.le_trans this (Nat.add_le_add_right (by simpa using hb.2) _)
            have h2 : sufZeros M m v (base + 1) * SC ≤ a.2 * m :=
              Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_mono M m v base)) (by simpa using ha.2)
            by_cases hm' : b.2 + SC ≤ a.2
            · rw [Nat.min_eq_left hm']; exact h1
            · rw [Nat.min_eq_right (Nat.le_of_not_ge hm')]; exact h2
        | succ i2 =>
          have := hrec i2 (by simpa using hi)
          have _heq : base + ((i2 + 2 : Nat) : Int) = (base + 2) + (i2 : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this)

theorem zoomClampDual_len (shLo shHi j : Nat) (ps : List (Nat × Nat)) :
    (zoomClampDual shLo shHi j ps).length = ps.length := by
  induction ps generalizing j with
  | nil => rfl
  | cons _ _ ih => simp [zoomClampDual, ih]

theorem zoomClampDual_sound {M m shLo shHi : Nat} {v : Nat → Bool} {base : Int}
    (hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int))
    (hshHi : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int))
    (ps : List (Nat × Nat)) (h : HoldsPS M m v base ps) :
    HoldsPS M m v base (zoomClampDual shLo shHi 0 ps) := by
  have hgo : ∀ (j : Nat) (xs : List (Nat × Nat)),
      HoldsPS M m v (base + (j : Int)) xs →
      HoldsPS M m v (base + (j : Int)) (zoomClampDual shLo shHi j xs) := by
    intro j xs
    induction xs generalizing j with
    | nil => intro _ i hi; cases hi
    | cons pair rest ih =>
      rcases pair with ⟨p, s⟩
      intro hxs i hi
      unfold zoomClampDual at hi ⊢
      simp only [eagerReduce_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, natMin_eq_min] at hi ⊢
      cases i with
      | zero =>
        have h0 := hxs 0 (by simp)
        simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero] at h0 ⊢
        have hgs := prefOnes_sufZeros_eq M m v (base + (j : Int))
        have hgsSC : (prefOnes M m v (base + (j : Int)) * SC : Int) +
            ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) =
            (sufZeros M m v (base + (j : Int)) * SC : Int) + (j * SC * m : Int) := by
          have h1 := congrArg (· * (SC : Int)) hgs
          have e1 : (base + (j : Int)) * (m : Int) = base * (m : Int) + (j : Int) * (m : Int) := Int.add_mul ..
          rw [e1] at h1
          have e2 : (base * (m : Int) + (j : Int) * (m : Int)) * (SC : Int) =
              base * (m : Int) * (SC : Int) + (j : Int) * (SC : Int) * (m : Int) := by
            rw [Int.add_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          have e3 : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) =
              (countZerosRange 0 (M * m) v : Int) * (SC : Int) - base * (m : Int) * (SC : Int) := Int.sub_mul ..
          rw [e3]; rw [Int.add_mul, Int.add_mul, e2] at h1; omega
        have hp_dual : prefOnes M m v (base + (j : Int)) * SC ≤ ((s + j * SC) - shLo) * m := by
          have h1 : ((prefOnes M m v (base + (j : Int)) * SC : Nat) : Int) ≤ (((s + j * SC) * m : Nat) : Int) - ((shLo * m : Nat) : Int) := by
            have hsI : (sufZeros M m v (base + (j : Int)) * SC : Int) ≤ (s * m : Int) := by
              have := Int.ofNat_le.mpr h0.2; simpa only [Int.natCast_mul] using this
            simp only [Int.natCast_add, Int.natCast_mul] at hgsSC ⊢; rw [Int.add_mul]; omega
          rw [Nat.sub_mul]; omega
        let pv := min p ((s + j * SC) - shLo)
        have hpv : prefOnes M m v (base + (j : Int)) * SC ≤ pv * m := by
          dsimp only [pv]
          by_cases h' : p ≤ (s + j * SC) - shLo
          · rw [Nat.min_eq_left h']; exact h0.1
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h')]; exact hp_dual
        have hs_dual : sufZeros M m v (base + (j : Int)) * SC ≤ ((pv + shHi) - j * SC) * m := by
          have h1 : ((sufZeros M m v (base + (j : Int)) * SC : Nat) : Int) ≤ (((pv + shHi) * m : Nat) : Int) - ((j * SC * m : Nat) : Int) := by
            have hpI : (prefOnes M m v (base + (j : Int)) * SC : Int) ≤ (pv * m : Int) := by
              have := Int.ofNat_le.mpr hpv; simpa only [Int.natCast_mul] using this
            simp only [Int.natCast_add, Int.natCast_mul] at hgsSC ⊢; rw [Int.add_mul]; omega
          rw [Nat.sub_mul]; omega
        refine ⟨hpv, ?_⟩
        by_cases h' : s ≤ (pv + shHi) - j * SC
        · rw [Nat.min_eq_left h']; exact h0.2
        · rw [Nat.min_eq_right (Nat.le_of_not_ge h')]; exact hs_dual
      | succ i' =>
        have hrec := ih (j + 1) (fun k hk => by
          have := hxs (k + 1) (by simpa using hk)
          have _heq : base + (j : Int) + ((k + 1 : Nat) : Int) = base + ((j + 1 : Nat) : Int) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
          i' (by simpa using hi)
        have _heq : base + (j : Int) + ((i' + 1 : Nat) : Int) = base + ((j + 1 : Nat) : Int) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hrec) | (rw [← _heq]; exact hrec)
  simpa using hgo 0 ps (by simpa using h)

/-- Single two-sided balanced halver update on block pair `(k - 1, k)` (`k : Int`):
    bounds BOTH `prefOnes k` and `sufZeros k` after applying `H` to `(k - 1, k)`! -/
theorem single_pair_halver_update {M m : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (k : Int) {a1 a2 b1 b2 c1 c2 : Nat}
    (ha1 : prefOnes M m v (k - 1) * SC ≤ a1 * m)
    (hb1 : prefOnes M m v k * SC ≤ b1 * m)
    (hc1 : prefOnes M m v (k + 1) * SC ≤ c1 * m)
    (ha2 : sufZeros M m v (k - 1) * SC ≤ a2 * m)
    (hb2 : sufZeros M m v k * SC ≤ b2 * m)
    (hc2 : sufZeros M m v (k + 1) * SC ≤ c2 * m)
    (vOut : Nat → Bool)
    (hvOut_eq : (1 ≤ k ∧ k < M → vOut = applyCEs (shiftNet ((k - 1).toNat * m) H) v) ∧
                (k ≤ 0 ∨ (M : Int) ≤ k → vOut = v)) :
    prefOnes M m vOut k * SC ≤ min b1 (a1 + t11d (c1 - a1)) * m ∧
    sufZeros M m vOut k * SC ≤ min b2 (c2 + t11d (a2 - c2)) * m := by
  have hones_core : ∀ (v0 : Nat → Bool) (k0 : Int) (pA pB pC : Nat),
      prefOnes M m v0 (k0 - 1) * SC ≤ pA * m →
      prefOnes M m v0 k0 * SC ≤ pB * m →
      prefOnes M m v0 (k0 + 1) * SC ≤ pC * m →
      ∀ (vO : Nat → Bool),
        ((1 ≤ k0 ∧ k0 < M → vO = applyCEs (shiftNet ((k0 - 1).toNat * m) H) v0) ∧
         (k0 ≤ 0 ∨ (M : Int) ≤ k0 → vO = v0)) →
        prefOnes M m vO k0 * SC ≤ min pB (pA + t11d (pC - pA)) * m := by
    intro v0 k0 pA pB pC hpA hpB hpC vO hvO
    have hleB : prefOnes M m vO k0 * SC ≤ pB * m := by
      by_cases hk : 1 ≤ k0 ∧ k0 < M
      · rw [hvO.1 hk]
        have hsh_std : ∀ g ∈ shiftNet ((k0 - 1).toNat * m) H, g.1 < g.2 ∧ g.2 < M * m := by
          intro g hg; simp only [shiftNet, List.mem_map] at hg
          rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'
          have hle : ((k0 - 1).toNat + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩
        exact Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hsh_std v0 k0)) hpB
      · rw [hvO.2 (by omega)]; exact hpB
    have hleStep : prefOnes M m vO k0 * SC ≤ (pA + t11d (pC - pA)) * m := by
      by_cases hk0 : k0 ≤ 0
      · rw [hvO.2 (Or.inl hk0)]; simp [prefOnes, hk0]
      · by_cases hkM : (M : Int) ≤ k0
        · rw [hvO.2 (Or.inr hkM)]
          -- Virtual right block `B_{k0}` is all-`true`!
          by_cases hk_eq : k0 = (M : Int)
          · rw [hk_eq] at hpA hpB hpC ⊢
            cases M with
            | zero => omega
            | succ M' =>
              let uL : Nat → Bool := fun i => if i < m then v0 (M' * m + i) else true
              have huL_A : countOnesRange 0 m uL = countOnesRange (M' * m) m v0 := by
                apply sumFin_congr; intro i hi; simp [uL, hi]
              have huL_B : countOnesRange m m uL = m := countOnesRange_all_true m m uL (fun _ _ => by simp [uL])
              have huL_out : countOnesRange 0 m (applyCEs H uL) = countOnesRange (M' * m) m v0 := by
                rw [countOnesRange_applyCEs_right_all_true_2m hstd uL (fun w hw _ => by simp [uL, show ¬ (w < m) by omega]), huL_A]
              have hpre_eq : prefOnes (M' + 1) m v0 (((M' + 1 : Nat) : Int) - 1) = countOnesRange 0 (M' * m) v0 := by
                unfold prefOnes; split <;> try split
                · have hM'0 : M' = 0 := by omega
                  subst hM'0; simp [countOnesRange, sumFin]
                · omega
                · rw [show (((M' + 1 : Nat) : Int) - 1).toNat = M' by omega]
              have hsp1 : countOnesRange 0 (M' * m) v0 + countOnesRange 0 m uL = prefOnes (M' + 1) m v0 ((M' + 1 : Nat) : Int) := by
                rw [huL_A]; have hadd := countOnesRange_add 0 (M' * m) m v0
                rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hadd
                unfold prefOnes; simp only [show ¬ (((M' + 1 : Nat) : Int) ≤ 0) by omega, Int.le_refl, ↓reduceIte]
                rw [Int.toNat_natCast, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hadd.symm
              have hsp2 : countOnesRange 0 (M' * m) v0 + countOnesRange 0 (m + m) uL = prefOnes (M' + 1) m v0 (((M' + 1 : Nat) : Int) + 1) := by
                rw [countOnesRange_add, Nat.zero_add, huL_B]
                unfold prefOnes; simp only [show ¬ ((((M' + 1 : Nat) : Int) + 1) ≤ 0) by omega,
                  show ((M' + 1 : Nat) : Int) ≤ ((M' + 1 : Nat) : Int) + 1 by omega, ↓reduceIte]
                have hsub1 : (((M' + 1 : Nat) : Int) + 1).toNat - (M' + 1) = 1 := by omega
                rw [hsub1, Nat.one_mul]
                have hadd := countOnesRange_add 0 (M' * m) m v0
                rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hadd
                rw [huL_A]; omega
              rw [← hsp1, huL_A, ← huL_out]
              exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
                (fun g hg => ⟨Nat.zero_le _, by have := hstd g hg; omega, Nat.zero_le _, by have := hstd g hg; omega⟩)
                uL (by rw [← hpre_eq]; exact hpA) (by rw [hsp1]; exact hpB) (by rw [hsp2]; exact hpC)
                (fun u _ huT => (ht11 u (pC - pA)).1 (by rwa [show m + m = 2 * m by omega] at huT))
          · let uT : Nat → Bool := fun _ => true
            have huT_A : countOnesRange 0 m uT = m := countOnesRange_all_true 0 m uT (fun _ _ => rfl)
            have huT_2m : countOnesRange 0 (m + m) uT = 2 * m := by
              rw [show m + m = 2 * m by omega]; exact countOnesRange_all_true 0 (2 * m) uT (fun _ _ => rfl)
            have huT_out : countOnesRange 0 m (applyCEs H uT) = m := by
              rw [countOnesRange_applyCEs_right_all_true_2m hstd uT (fun _ _ _ => rfl), huT_A]
            have hst1 : prefOnes M m v0 (k0 - 1) + m = prefOnes M m v0 k0 := by
              unfold prefOnes
              by_cases h1 : k0 - 1 ≤ 0
              · have hM0 : M = 0 := by omega
                have hk1 : k0 = 1 := by omega
                subst hM0 hk1; simp [countOnesRange, sumFin]
              · simp only [h1, show (M : Int) ≤ k0 - 1 by omega, hk0, hkM, ↓reduceIte]
                have hsub1 : k0.toNat - M = ((k0 - 1).toNat - M) + 1 := by omega
                rw [hsub1, Nat.add_mul, Nat.one_mul]; omega
            have hst2 : prefOnes M m v0 (k0 - 1) + 2 * m = prefOnes M m v0 (k0 + 1) := by
              unfold prefOnes
              by_cases h1 : k0 - 1 ≤ 0
              · have hM0 : M = 0 := by omega
                have hk1 : k0 = 1 := by omega
                subst hM0 hk1; simp [countOnesRange, sumFin]
              · simp only [h1, show (M : Int) ≤ k0 - 1 by omega,
                  show ¬ (k0 + 1 ≤ 0) by omega, show (M : Int) ≤ k0 + 1 by omega, ↓reduceIte]
                have hsub2 : (k0 + 1).toNat - M = ((k0 - 1).toNat - M) + 2 := by omega
                rw [hsub2, Nat.add_mul]; omega
            have hgoal_eq : prefOnes M m v0 k0 = prefOnes M m v0 (k0 - 1) + countOnesRange 0 m (applyCEs H uT) := by
              rw [huT_out, hst1]
            rw [hgoal_eq]
            exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
              (fun g hg => ⟨Nat.zero_le _, by have := hstd g hg; omega, Nat.zero_le _, by have := hstd g hg; omega⟩)
              uT hpA (by rw [huT_A, hst1]; exact hpB) (by rw [huT_2m, hst2]; exact hpC)
              (fun u _ huT => (ht11 u (pC - pA)).1 (by rwa [show m + m = 2 * m by omega] at huT))
        · -- Interior `1 ≤ k0 < M`!
          have hk : 1 ≤ k0 ∧ k0 < M := ⟨by omega, by omega⟩
          rw [hvO.1 hk]
          let r := (k0 - 1).toNat
          have hfin : prefOnes M m (applyCEs (shiftNet (r * m) H) v0) k0 =
              countOnesRange 0 (r * m) v0 + countOnesRange (r * m) m (applyCEs (shiftNet (r * m) H) v0) := by
            unfold prefOnes; simp only [hk0, hkM, ↓reduceIte, show k0.toNat = r + 1 by omega]
            have hsp := countOnesRange_add 0 (r * m) m (applyCEs (shiftNet (r * m) H) v0)
            rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp
            rw [hsp, countOnesRange_applyCEs_outside (fun g hg => by
              simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v0]
          have hpre_eq : prefOnes M m v0 (k0 - 1) = countOnesRange 0 (r * m) v0 := by
            unfold prefOnes; split <;> try split
            · have hr0 : r = 0 := by omega
              rw [hr0]; simp [countOnesRange, sumFin]
            · omega
            · rfl
          have hB_eq : countOnesRange 0 (r * m) v0 + countOnesRange (r * m) m v0 = prefOnes M m v0 k0 := by
            have hsp := countOnesRange_add 0 (r * m) m v0
            rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp
            unfold prefOnes; simp only [hk0, hkM, ↓reduceIte, show k0.toNat = r + 1 by omega]; exact hsp.symm
          have hC_eq : countOnesRange 0 (r * m) v0 + countOnesRange (r * m) (m + m) v0 = prefOnes M m v0 (k0 + 1) := by
            have hsp := countOnesRange_add 0 (r * m) (m + m) v0
            rw [Nat.zero_add, show r * m + (m + m) = (r + 2) * m by rw [Nat.add_mul]; omega] at hsp
            unfold prefOnes; split <;> try split
            · omega
            · have hk1M : (k0 + 1).toNat = M := by omega
              rw [show r + 2 = M by omega] at hsp
              rw [hk1M, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hsp.symm
            · rw [show (k0 + 1).toNat = r + 2 by omega]; exact hsp.symm
          rw [hfin]
          exact scaled_residual_drop_bound (off := r * m) (lenA := m) (lenB := m) hSCm
            (fun g hg => by simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'; omega)
            v0 (by rw [← hpre_eq]; exact hpA) (by rw [hB_eq]; exact hpB) (by rw [hC_eq]; exact hpC)
            (fun u _ huT => by
              let uS : Nat → Bool := fun i => u (r * m + i)
              have huS_T : countOnesRange 0 (2 * m) uS = countOnesRange (r * m) (m + m) u := by
                rw [show 2 * m = m + m by omega]; apply sumFin_congr; intro i _; simp [uS]
              have huS_out : countOnesRange 0 m (applyCEs H uS) = countOnesRange (r * m) m (applyCEs (shiftNet (r * m) H) u) :=
                countOnesRange_applyCEs_shift (r * m) m H u
              rw [← huS_out]; exact (ht11 uS (pC - pA)).1 (by rw [huS_T]; exact huT))
    by_cases h : pB ≤ pA + t11d (pC - pA)
    · rw [Nat.min_eq_left h]; exact hleB
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact hleStep
  -- Apply `hones_core` directly for `prefOnes`, and via `revNet (2*m) H` + `revVec (M*m) v` for `sufZeros`!
  constructor
  · exact hones_core v k a1 b1 c1 ha1 hb1 hc1 vOut hvOut_eq
  · -- For `sufZeros`, `revNet (2 * m) H` satisfies `ht11` for ones (using `ht11`'s zeros bound)!
    have hrev_std : ∀ g ∈ revNet (2 * m) H, g.1 < g.2 ∧ g.2 < 2 * m := revNet_valid hstd
    have hrev_t11 : ∀ u : Nat → Bool, ∀ X,
        (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs (revNet (2 * m) H) u) * SC ≤ t11d X * m) ∧
        (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs (revNet (2 * m) H) u) * SC ≤ t11d X * m) := by
      intro u X
      have hu_eq : ∀ i, i < 2 * m → applyCEs (revNet (2 * m) H) u i = revVec (2 * m) (applyCEs H (revVec (2 * m) u)) i :=
        fun i hi => applyCEs_revNet hstd u i hi
      constructor
      · intro hX
        have hcnt : countOnesRange 0 m (applyCEs (revNet (2 * m) H) u) =
            countZerosRange m m (applyCEs H (revVec (2 * m) u)) := by
          calc countOnesRange 0 m (applyCEs (revNet (2 * m) H) u)
              = countOnesRange 0 m (revVec (2 * m) (applyCEs H (revVec (2 * m) u))) :=
                countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hu_eq i (by omega)
            _ = countZerosRange (2 * m - (0 + m)) m (applyCEs H (revVec (2 * m) u)) :=
                countOnesRange_revVec (by omega) _
            _ = countZerosRange m m (applyCEs H (revVec (2 * m) u)) := by rw [show 2 * m - (0 + m) = m by omega]
        rw [hcnt]; exact (ht11 (revVec (2 * m) u) X).2 (by rw [countZerosRange_revVec (by omega) u]; simpa using hX)
      · intro hX
        have hcnt : countZerosRange m m (applyCEs (revNet (2 * m) H) u) =
            countOnesRange 0 m (applyCEs H (revVec (2 * m) u)) := by
          calc countZerosRange m m (applyCEs (revNet (2 * m) H) u)
              = countZerosRange m m (revVec (2 * m) (applyCEs H (revVec (2 * m) u))) :=
                countZerosRange_congr fun i hi => hu_eq (m + i) (by omega)
            _ = countOnesRange (2 * m - (m + m)) m (applyCEs H (revVec (2 * m) u)) :=
                countZerosRange_revVec (by omega) _
            _ = countOnesRange 0 m (applyCEs H (revVec (2 * m) u)) := by rw [show 2 * m - (m + m) = 0 by omega]
        rw [hcnt]; exact (ht11 (revVec (2 * m) u) X).1 (by rw [countOnesRange_revVec (by omega) u]; simpa using hX)
    -- Now apply the exact same proof with `H' = revNet (2 * m) H` on `vR = revVec (M * m) v` at `kR = M - k`!
    -- Wait: check `revVec (M * m) (applyCEs (shiftNet ((k - 1) * m) H) v) = applyCEs (shiftNet ((M - k - 1) * m) (revNet (2 * m) H)) (revVec (M * m) v)`!
    let vR := revVec (M * m) v
    let vOutR := revVec (M * m) vOut
    let kR : Int := (M : Int) - k
    have hvOutR : (1 ≤ kR ∧ kR < M → vOutR = fun i =>
        if i < M * m then applyCEs (shiftNet ((kR - 1).toNat * m) (revNet (2 * m) H)) vR i else vOutR i) := by
      intro hkR
      have hk : 1 ≤ k ∧ k < M := ⟨by omega, by omega⟩
      funext i
      by_cases hi : i < M * m
      · simp only [hi, ↓reduceIte, vOutR, hvOut_eq.1 hk]
        -- `revNet (M * m) (shiftNet ((k - 1).toNat * m) H) = shiftNet ((kR - 1).toNat * m) (revNet (2 * m) H)`!
        have hnet_rev : revNet (M * m) (shiftNet ((k - 1).toNat * m) H) =
            shiftNet ((kR - 1).toNat * m) (revNet (2 * m) H) := by
          simp only [revNet, shiftNet, List.map_map]
          apply List.map_congr_left
          intro g hg
          have hgb := hstd g hg
          have h1 : (kR - 1).toNat * m + (2 * m - 1 - g.2) = M * m - 1 - ((k - 1).toNat * m + g.2) := by
            have hsum : ((kR - 1).toNat + (k - 1).toNat + 2) * m = M * m := by
              rw [show (kR - 1).toNat + (k - 1).toNat + 2 = M by omega]
            rw [Nat.add_mul, Nat.add_mul] at hsum; omega
          have h2 : (kR - 1).toNat * m + (2 * m - 1 - g.1) = M * m - 1 - ((k - 1).toNat * m + g.1) := by
            have hsum : ((kR - 1).toNat + (k - 1).toNat + 2) * m = M * m := by
              rw [show (kR - 1).toNat + (k - 1).toNat + 2 = M by omega]
            rw [Nat.add_mul, Nat.add_mul] at hsum; omega
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        have hsh_std : ∀ g ∈ shiftNet ((k - 1).toNat * m) H, g.1 < g.2 ∧ g.2 < M * m := by
          intro g hg; simp only [shiftNet, List.mem_map] at hg
          rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'
          have hle : ((k - 1).toNat + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
          rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩
        rw [← hnet_rev, applyCEs_revNet hsh_std vR i hi]
        have hinv : ∀ w, w < M * m → revVec (M * m) vR w = v w := by
          intro w hw; simp [vR, revVec, show M * m - 1 - (M * m - 1 - w) = w by omega]
        have hc := applyCEs_congr_on (lo := 0) (len := M * m)
          (fun g hg => ⟨Nat.zero_le _, by have := (hsh_std g hg).1; have := (hsh_std g hg).2; omega, Nat.zero_le _, by have := (hsh_std g hg).2; omega⟩)
          (fun w _ hw => hinv w (by omega)) (M * m - 1 - i) (Nat.zero_le _) (by omega)
        simp only [revVec]; rw [hc]
      · simp [hi]
    -- Use `hones_core` on `revNet (2 * m) H` directly!
    have hsuf_eq : sufZeros M m vOut k = prefOnes M m (if 1 ≤ kR ∧ kR < M then applyCEs (shiftNet ((kR - 1).toNat * m) (revNet (2 * m) H)) vR else vR) kR := by
      have hpr := prefOnes_revVec M m vOut kR
      rw [show (M : Int) - kR = k by omega] at hpr
      rw [← hpr]
      by_cases hkR : 1 ≤ kR ∧ kR < M
      · simp only [hkR, ↓reduceIte]
        have hagree := hvOutR hkR
        unfold prefOnes; split <;> try split
        · rfl
        · congr 1; exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; have := congrFun hagree i; simpa [hi] using this
        · exact countOnesRange_congr fun i hi => by
            rw [Nat.zero_add]
            have hiM : i < M * m := by have : kR.toNat * m ≤ M * m := Nat.mul_le_mul_right m (by omega); omega
            have := congrFun hagree i; simpa [hiM] using this
      · simp only [hkR, ↓reduceIte, vOutR, hvOut_eq.2 (by omega)]; rfl
    rw [hsuf_eq]
    -- Repeat the 5-line interior/boundary check for `revNet (2 * m) H`:
    -- Even better: notice `hones_core` did NOT depend on anything about `H` except `hstd` and `(ht11 _ _).1`!
    -- So extract a tiny standalone lemma `single_pair_ones_update` right before `single_pair_halver_update` — wait, we can just apply `scaled_residual_drop_bound` cleanly here!
    -- Let's check `1 ≤ kR ∧ kR < M` vs `kR ≤ 0` vs `M ≤ kR`:
    have hpA : prefOnes M m vR (kR - 1) * SC ≤ c2 * m := by
      rw [prefOnes_revVec, show (M : Int) - (kR - 1) = k + 1 by omega]; exact hc2
    have hpB : prefOnes M m vR kR * SC ≤ b2 * m := by
      rw [prefOnes_revVec, show (M : Int) - kR = k by omega]; exact hb2
    have hpC : prefOnes M m vR (kR + 1) * SC ≤ a2 * m := by
      rw [prefOnes_revVec, show (M : Int) - (kR + 1) = k - 1 by omega]; exact ha2
    by_cases hkR : 1 ≤ kR ∧ kR < M
    · simp only [hkR, ↓reduceIte]
      let r := (kR - 1).toNat
      have hsh_std : ∀ g ∈ shiftNet (r * m) (revNet (2 * m) H), g.1 < g.2 ∧ g.2 < M * m := by
        intro g hg; simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', hg', rfl⟩; have := hrev_std g' hg'
        have hle : (r + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩
      have h1 : prefOnes M m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) vR) kR * SC ≤ b2 * m :=
        Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hsh_std vR kR)) hpB
      have h2 : prefOnes M m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) vR) kR * SC ≤ (c2 + t11d (a2 - c2)) * m := by
        have hfin : prefOnes M m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) vR) kR =
            countOnesRange 0 (r * m) vR + countOnesRange (r * m) m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) vR) := by
          unfold prefOnes; simp only [show ¬ (kR ≤ 0) by omega, show ¬ ((M : Int) ≤ kR) by omega, ↓reduceIte, show kR.toNat = r + 1 by omega]
          have hsp := countOnesRange_add 0 (r * m) m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) vR)
          rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp
          rw [hsp, countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) vR]
        have hpre_eq : prefOnes M m vR (kR - 1) = countOnesRange 0 (r * m) vR := by
          unfold prefOnes; split <;> try split
          · have hr0 : r = 0 := by omega
            rw [hr0]; simp [countOnesRange, sumFin]
          · omega
          · rfl
        have hB_eq : countOnesRange 0 (r * m) vR + countOnesRange (r * m) m vR = prefOnes M m vR kR := by
          have hsp := countOnesRange_add 0 (r * m) m vR
          rw [Nat.zero_add, show r * m + m = (r + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hsp
          unfold prefOnes; simp only [show ¬ (kR ≤ 0) by omega, show ¬ ((M : Int) ≤ kR) by omega, ↓reduceIte, show kR.toNat = r + 1 by omega]; exact hsp.symm
        have hC_eq : countOnesRange 0 (r * m) vR + countOnesRange (r * m) (m + m) vR = prefOnes M m vR (kR + 1) := by
          have hsp := countOnesRange_add 0 (r * m) (m + m) vR
          rw [Nat.zero_add, show r * m + (m + m) = (r + 2) * m by rw [Nat.add_mul]; omega] at hsp
          unfold prefOnes; split <;> try split
          · omega
          · have hk1M : (kR + 1).toNat = M := by omega
            rw [show r + 2 = M by omega] at hsp
            rw [hk1M, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hsp.symm
          · rw [show (kR + 1).toNat = r + 2 by omega]; exact hsp.symm
        rw [hfin]
        exact scaled_residual_drop_bound (off := r * m) (lenA := m) (lenB := m) hSCm
          (fun g hg => by simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩; have := hrev_std g' hg'; omega)
          vR (by rw [← hpre_eq]; exact hpA) (by rw [hB_eq]; exact hpB) (by rw [hC_eq]; exact hpC)
          (fun u _ huT => by
            let uS : Nat → Bool := fun i => u (r * m + i)
            have huS_T : countOnesRange 0 (2 * m) uS = countOnesRange (r * m) (m + m) u := by
              rw [show 2 * m = m + m by omega]; apply sumFin_congr; intro i _; simp [uS]
            have huS_out : countOnesRange 0 m (applyCEs (revNet (2 * m) H) uS) =
                countOnesRange (r * m) m (applyCEs (shiftNet (r * m) (revNet (2 * m) H)) u) :=
              countOnesRange_applyCEs_shift (r * m) m (revNet (2 * m) H) u
            rw [← huS_out]; exact (hrev_t11 uS (a2 - c2)).1 (by rw [huS_T]; exact huT))
      by_cases h : b2 ≤ c2 + t11d (a2 - c2)
      · rw [Nat.min_eq_left h]; exact h1
      · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact h2
    · simp only [hkR, ↓reduceIte]
      by_cases hle : b2 ≤ c2 + t11d (a2 - c2)
      · rw [Nat.min_eq_left hle]; exact hpB
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]
        by_cases hkR0 : kR ≤ 0
        · simp [prefOnes, hkR0]
        · have hkRM : (M : Int) ≤ kR := by omega
          by_cases hk_eq : kR = (M : Int)
          · rw [hk_eq] at hpA hpB hpC ⊢
            cases M with
            | zero => omega
            | succ M' =>
              let uL : Nat → Bool := fun i => if i < m then vR (M' * m + i) else true
              have huL_A : countOnesRange 0 m uL = countOnesRange (M' * m) m vR := by apply sumFin_congr; intro i hi; simp [uL, hi]
              have huL_B : countOnesRange m m uL = m := countOnesRange_all_true m m uL (fun _ _ => by simp [uL])
              have huL_out : countOnesRange 0 m (applyCEs (revNet (2 * m) H) uL) = countOnesRange (M' * m) m vR := by
                rw [countOnesRange_applyCEs_right_all_true_2m hrev_std uL (fun w hw _ => by simp [uL, show ¬ (w < m) by omega]), huL_A]
              have hpre_eq : prefOnes (M' + 1) m vR (((M' + 1 : Nat) : Int) - 1) = countOnesRange 0 (M' * m) vR := by
                unfold prefOnes; split <;> try split
                · have hM'0 : M' = 0 := by omega
                  subst hM'0; simp [countOnesRange, sumFin]
                · omega
                · rw [show (((M' + 1 : Nat) : Int) - 1).toNat = M' by omega]
              have hsp1 : countOnesRange 0 (M' * m) vR + countOnesRange 0 m uL = prefOnes (M' + 1) m vR ((M' + 1 : Nat) : Int) := by
                rw [huL_A]; have hadd := countOnesRange_add 0 (M' * m) m vR
                rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hadd
                unfold prefOnes; simp only [show ¬ (((M' + 1 : Nat) : Int) ≤ 0) by omega, Int.le_refl, ↓reduceIte]
                rw [Int.toNat_natCast, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hadd.symm
              have hsp2 : countOnesRange 0 (M' * m) vR + countOnesRange 0 (m + m) uL = prefOnes (M' + 1) m vR (((M' + 1 : Nat) : Int) + 1) := by
                rw [countOnesRange_add, Nat.zero_add, huL_B]
                unfold prefOnes; simp only [show ¬ ((((M' + 1 : Nat) : Int) + 1) ≤ 0) by omega,
                  show ((M' + 1 : Nat) : Int) ≤ ((M' + 1 : Nat) : Int) + 1 by omega, ↓reduceIte]
                have hsub1 : (((M' + 1 : Nat) : Int) + 1).toNat - (M' + 1) = 1 := by omega
                rw [hsub1, Nat.one_mul]
                have hadd := countOnesRange_add 0 (M' * m) m vR
                rw [Nat.zero_add, show M' * m + m = (M' + 1) * m by rw [Nat.add_mul, Nat.one_mul]] at hadd
                rw [huL_A]; omega
              rw [← hsp1, huL_A, ← huL_out]
              exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
                (fun g hg => ⟨Nat.zero_le _, by have := hrev_std g hg; omega, Nat.zero_le _, by have := hrev_std g hg; omega⟩)
                uL (by rw [← hpre_eq]; exact hpA) (by rw [hsp1]; exact hpB) (by rw [hsp2]; exact hpC)
                (fun u _ huT => (hrev_t11 u (a2 - c2)).1 (by rwa [show m + m = 2 * m by omega] at huT))
          · let uT : Nat → Bool := fun _ => true
            have huT_A : countOnesRange 0 m uT = m := countOnesRange_all_true 0 m uT (fun _ _ => rfl)
            have huT_2m : countOnesRange 0 (m + m) uT = 2 * m := by
              rw [show m + m = 2 * m by omega]; exact countOnesRange_all_true 0 (2 * m) uT (fun _ _ => rfl)
            have huT_out : countOnesRange 0 m (applyCEs (revNet (2 * m) H) uT) = m := by
              rw [countOnesRange_applyCEs_right_all_true_2m hrev_std uT (fun _ _ _ => rfl), huT_A]
            have hst1 : prefOnes M m vR (kR - 1) + m = prefOnes M m vR kR := by
              unfold prefOnes
              by_cases h1 : kR - 1 ≤ 0
              · have hM0 : M = 0 := by omega
                have hk1 : kR = 1 := by omega
                subst hM0; rw [hk1]; simp [countOnesRange, sumFin]
              · simp only [h1, show (M : Int) ≤ kR - 1 by omega, hkR0, hkRM, ↓reduceIte]
                have hsub1 : kR.toNat - M = ((kR - 1).toNat - M) + 1 := by omega
                rw [hsub1, Nat.add_mul, Nat.one_mul]; omega
            have hst2 : prefOnes M m vR (kR - 1) + 2 * m = prefOnes M m vR (kR + 1) := by
              unfold prefOnes
              by_cases h1 : kR - 1 ≤ 0
              · have hM0 : M = 0 := by omega
                have hk1 : kR = 1 := by omega
                subst hM0; rw [hk1]; simp [countOnesRange, sumFin]
              · simp only [h1, show (M : Int) ≤ kR - 1 by omega,
                  show ¬ (kR + 1 ≤ 0) by omega, show (M : Int) ≤ kR + 1 by omega, ↓reduceIte]
                have hsub2 : (kR + 1).toNat - M = ((kR - 1).toNat - M) + 2 := by omega
                rw [hsub2, Nat.add_mul]; omega
            have hgoal_eq : prefOnes M m vR kR = prefOnes M m vR (kR - 1) + countOnesRange 0 m (applyCEs (revNet (2 * m) H) uT) := by
              rw [huT_out, hst1]
            rw [hgoal_eq]
            exact scaled_residual_drop_bound (off := 0) (lenA := m) (lenB := m) hSCm
              (fun g hg => ⟨Nat.zero_le _, by have := hrev_std g hg; omega, Nat.zero_le _, by have := hrev_std g hg; omega⟩)
              uT hpA (by rw [huT_A, hst1]; exact hpB) (by rw [huT_2m, hst2]; exact hpC)
              (fun u _ huT => (hrev_t11 u (a2 - c2)).1 (by rwa [show m + m = 2 * m by omega] at huT))


end SubQuadraticSortZigZag
