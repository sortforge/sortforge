module

public import PeriodicMerge
public import YoungCornerSort

/-!
# Window Finishers for Bounded-Stray & Global-Sum Sorting Networks

Pure core Lean 4.35.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`)
providing two unconditional sorting-network finishers:

1. **General 2-Bag & 3-Bag Dirty-Window Brick Finishers** (`brickFinish_twoBag_sorts`,
   `brickFinish_threeBag_sorts`): for any block size `B ≥ 1` and `N = 2 * K * B`,
   - if all strays lie within 2 adjacent `B`-blocks, 2 alternating layers
     (`even Sort_{2B} ++ odd Merge(B, B)`) sort globally;
   - if all strays lie within 3 adjacent `B`-blocks (including arbitrary 3-bag
     windows around `⌊z / B⌋`), 3 alternating half-layers
     (`even Sort_{2B} ++ odd Merge(B, B) ++ even Merge(B, B)`) sort globally.
2. **1-Pass Final `Zig + Zag` Exact Finisher** (`final_zigzag_finisher_sorts`,
   `final_zigzag_finisher_of_twoBlock_sorts`): for `N = K * B₀` (`K ≥ 2`, `B₀ ≥ 1`),
   if some cut block `q < K` has `≤ B₀` total ones strictly left of `q` and `≤ B₀`
   total zeros strictly right of `q` (which holds automatically from the Global-Sum
   Zig-Zag invariant with `σ + θ ≤ 1`), then a single left-to-right `Zig` sweep
   followed by a single right-to-left `Zag` sweep of exact `Sort_{2 B₀}` unconditionally
   sorts all `N` wires.
3. **Concrete Instantiations** with `YoungCornerSort.exists_sort16_60` (`B₀ = 8`, `60` CEs)
   and `YoungCornerSort.exists_sort256_3639` (`B₀ = 128`, `3,639` CEs).
-/

@[expose] public section

namespace WindowFinisher

open YoungCornerSort

/-! ### Section 1: Range Counting, Shifted Sub-Networks, and Sorted-Preservation -/

/-- Number of `true` entries of `v` on the contiguous slice `[start, start + len)`. -/
def countOnesRange (start len : Nat) (v : Nat → Bool) : Nat :=
  PeriodicMerge.sumRange (fun i => if v (start + i) = true then 1 else 0) len

/-- Number of `false` entries of `v` on the contiguous slice `[start, start + len)`. -/
def countZerosRange (start len : Nat) (v : Nat → Bool) : Nat :=
  PeriodicMerge.sumRange (fun i => if v (start + i) = false then 1 else 0) len

/-- Shift every gate `(a, b)` of `net` by `+base`. -/
def shiftNet (base : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  relabelNet (fun i => base + i) net

theorem shiftNet_length (base : Nat) (net : List (Nat × Nat)) :
    (shiftNet base net).length = net.length :=
  relabelNet_length _ _

theorem countOnes_add_countZeros (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v + countZerosRange start len v = len := by
  unfold countOnesRange countZerosRange
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [PeriodicMerge.sumRange]
    cases v (start + m) <;> simp <;> omega

theorem countOnesRange_le (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v ≤ len := by
  have := countOnes_add_countZeros start len v; omega

theorem countZerosRange_le (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v ≤ len := by
  have := countOnes_add_countZeros start len v; omega

theorem countOnesRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countOnesRange start len u = countOnesRange start len v :=
  PeriodicMerge.sumRange_congr fun i hi => by rw [h i hi]

theorem countZerosRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countZerosRange start len u = countZerosRange start len v :=
  PeriodicMerge.sumRange_congr fun i hi => by rw [h i hi]

theorem countOnesRange_split (start a b : Nat) (v : Nat → Bool) :
    countOnesRange start (a + b) v =
      countOnesRange start a v + countOnesRange (start + a) b v := by
  unfold countOnesRange
  induction b with
  | zero => simp [PeriodicMerge.sumRange]
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega]
    simp only [PeriodicMerge.sumRange, ih, Nat.add_assoc]

theorem countZerosRange_split (start a b : Nat) (v : Nat → Bool) :
    countZerosRange start (a + b) v =
      countZerosRange start a v + countZerosRange (start + a) b v := by
  unfold countZerosRange
  induction b with
  | zero => simp [PeriodicMerge.sumRange]
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega]
    simp only [PeriodicMerge.sumRange, ih, Nat.add_assoc]

theorem countZerosRange_zero_eq (N : Nat) (v : Nat → Bool) :
    countZerosRange 0 N v = countZeros N v :=
  PeriodicMerge.sumRange_congr fun i _ => by simp

theorem countOnesRange_eq_zero_iff (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = 0 ↔ ∀ i, i < len → v (start + i) = false := by
  unfold countOnesRange
  induction len with
  | zero => exact ⟨(fun _ _ hi => nomatch hi), fun _ => rfl⟩
  | succ m ih =>
    simp only [PeriodicMerge.sumRange]
    constructor
    · intro h i hi
      have hm : (if v (start + m) = true then 1 else 0) = 0 := by omega
      have hrest : PeriodicMerge.sumRange (fun j => if v (start + j) = true then 1 else 0) m = 0 := by omega
      by_cases him : i < m
      · exact ih.mp hrest i him
      · have : i = m := by omega
        subst this
        cases hv : v (start + i)
        · rfl
        · simp [hv] at hm
    · intro hall
      have h1 : PeriodicMerge.sumRange (fun j => if v (start + j) = true then 1 else 0) m = 0 :=
        ih.mpr fun i hi => hall i (by omega)
      have h2 := hall m (by omega)
      simp [h1, h2]

theorem countZerosRange_eq_zero_iff (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = 0 ↔ ∀ i, i < len → v (start + i) = true := by
  unfold countZerosRange
  induction len with
  | zero => exact ⟨(fun _ _ hi => nomatch hi), fun _ => rfl⟩
  | succ m ih =>
    simp only [PeriodicMerge.sumRange]
    constructor
    · intro h i hi
      have hm : (if v (start + m) = false then 1 else 0) = 0 := by omega
      have hrest : PeriodicMerge.sumRange (fun j => if v (start + j) = false then 1 else 0) m = 0 := by omega
      by_cases him : i < m
      · exact ih.mp hrest i him
      · have : i = m := by omega
        subst this
        cases hv : v (start + i)
        · simp [hv] at hm
        · rfl
    · intro hall
      have h1 : PeriodicMerge.sumRange (fun j => if v (start + j) = false then 1 else 0) m = 0 :=
        ih.mpr fun i hi => hall i (by omega)
      have h2 := hall m (by omega)
      simp [h1, h2]

theorem countOnesRange_shift (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = countOnesRange 0 len (fun i => v (start + i)) :=
  PeriodicMerge.sumRange_congr fun i _ => by simp

theorem countZerosRange_shift (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = countZerosRange 0 len (fun i => v (start + i)) :=
  PeriodicMerge.sumRange_congr fun i _ => by simp

theorem applyCEs_shiftNet (base len : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < len ∧ g.2 < len) (v : Nat → Bool) :
    (∀ i, i < len → applyCEs (shiftNet base net) v (base + i) = applyCEs net (fun k => v (base + k)) i) ∧
    (∀ w, (w < base ∨ base + len ≤ w) → applyCEs (shiftNet base net) v w = v w) := by
  have hrel := applyCEs_relabel len (fun i => base + i) (fun _ _ _ _ h => by omega) net hb v
  refine ⟨hrel.1, fun w hw => hrel.2 w fun i hi heq => by omega⟩

theorem countZerosRange_shiftNet_pres (base len : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < len ∧ g.2 < len) (v : Nat → Bool) :
    countZerosRange base len (applyCEs (shiftNet base net) v) = countZerosRange base len v := by
  have h := (applyCEs_shiftNet base len net hb v).1
  have h1 : countZerosRange base len (applyCEs (shiftNet base net) v) =
      countZerosRange 0 len (applyCEs net (fun k => v (base + k))) := by
    unfold countZerosRange
    exact PeriodicMerge.sumRange_congr fun i hi => by rw [Nat.zero_add, h i hi]
  rw [h1, countZerosRange_zero_eq,
      countZeros_applyCEs len net hb (fun k => v (base + k)),
      ← countZerosRange_zero_eq, ← countZerosRange_shift]

theorem countOnesRange_shiftNet_pres (base len : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < len ∧ g.2 < len) (v : Nat → Bool) :
    countOnesRange base len (applyCEs (shiftNet base net) v) = countOnesRange base len v := by
  have h1 := countOnes_add_countZeros base len (applyCEs (shiftNet base net) v)
  have h2 := countOnes_add_countZeros base len v
  have hz := countZerosRange_shiftNet_pres base len net hb v
  omega

/-- Every standard comparator `(a, b)` with `a < b < N` preserves sortedness on `[0, N)`. -/
theorem applyCE_preserves_isSorted (N a b : Nat) (hab : a < b) (hb : b < N)
    (v : Nat → Bool) (hs : IsSorted N v) :
    IsSorted N (applyCE a b v) := by
  have hfix : ∀ w, w < N → applyCE a b v w = v w := by
    intro w hw
    unfold applyCE
    by_cases hwa : w = a
    · rw [hwa]
      cases hva : v a
      · simp
      · have hvb : v b = true := hs a b (Nat.le_of_lt hab) hb hva
        simp [hvb]
    · by_cases hwb : w = b
      · rw [hwb]
        have hba : b ≠ a := by omega
        simp only [hba, ↓reduceIte]
        cases hva : v a
        · simp
        · have hvb : v b = true := hs a b (Nat.le_of_lt hab) hb hva
          simp [hvb]
      · simp [hwa, hwb]
  intro i j hij hj hi
  rw [hfix j hj]
  rw [hfix i (by omega)] at hi
  exact hs i j hij hj hi

/-- Every standard comparator network on `N` wires leaves already-sorted vectors sorted. -/
theorem applyCEs_preserves_isSorted (N : Nat) (net : List (Nat × Nat))
    (hstd : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) (hs : IsSorted N v) :
    IsSorted N (applyCEs net v) := by
  induction net generalizing v with
  | nil => exact hs
  | cons g rest ih =>
    have hg := hstd g (List.mem_cons_self ..)
    exact ih (fun x hx => hstd x (List.mem_cons_of_mem _ hx))
      (applyCE g.1 g.2 v) (applyCE_preserves_isSorted N g.1 g.2 hg.1 hg.2 v hs)

/-- Exact characterization of `applyCEs (shiftNet base sortNet) v` on `[base, base + L)`:
    it equals `decide (z ≤ i)` where `z = countZerosRange base L v`. -/
theorem applyCEs_shiftNet_sorted (base L : Nat) (sortNet : List (Nat × Nat))
    (hs : IsSortingNet L sortNet) (v : Nat → Bool) :
    ∀ i, i < L → applyCEs (shiftNet base sortNet) v (base + i) =
      decide (countZerosRange base L v ≤ i) := by
  have hb : ∀ g ∈ sortNet, g.1 < L ∧ g.2 < L :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  intro i hi
  rw [(applyCEs_shiftNet base L sortNet hb v).1 i hi]
  have hsorted := isSorted_iff_decide_countZeros L _ (hs.2 (fun k => v (base + k))) i hi
  rw [countZeros_applyCEs L sortNet hb (fun k => v (base + k)),
      ← countZerosRange_zero_eq, ← countZerosRange_shift] at hsorted
  exact hsorted

/-- Exact zero-counts of the two `B`-halves after sorting `[base, base + 2*B)`. -/
theorem shiftNet_sort2B_halves (base B : Nat) (sortNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B) sortNet) (v : Nat → Bool) :
    let v' := applyCEs (shiftNet base sortNet) v
    let z := countZerosRange base (2 * B) v
    countZerosRange base B v' = min z B ∧
    countZerosRange (base + B) B v' = z - min z B ∧
    IsSorted B (fun i => v' (base + i)) ∧
    IsSorted B (fun i => v' (base + B + i)) ∧
    IsSorted (2 * B) (fun i => v' (base + i)) := by
  intro v' z
  have hval : ∀ i, i < 2 * B → v' (base + i) = decide (z ≤ i) :=
    applyCEs_shiftNet_sorted base (2 * B) sortNet hs v
  have hzle : z ≤ 2 * B := countZerosRange_le base (2 * B) v
  have hleft : countZerosRange base B v' = min z B := by
    unfold countZerosRange
    rw [PeriodicMerge.sumRange_congr (f2 := fun i => if i < min z B then 1 else 0) fun i hi => by
      rw [hval i (by omega)]
      by_cases h1 : z ≤ i
      · simp [h1, show ¬ (i < min z B) by omega]
      · simp [h1, show i < min z B by omega]]
    exact PeriodicMerge.sumRange_lt B (min z B) (Nat.min_le_right z B)
  have hright : countZerosRange (base + B) B v' = z - min z B := by
    have hsplit := countZerosRange_split base B B v'
    have htot : countZerosRange base (2 * B) v' = z := by
      have hb : ∀ g ∈ sortNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
        fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
      exact countZerosRange_shiftNet_pres base (2 * B) sortNet hb v
    rw [show 2 * B = B + B by omega] at htot
    omega
  refine ⟨hleft, hright, ?_, ?_, ?_⟩
  · intro i j hij hj hi
    dsimp only at hi ⊢
    rw [hval i (by omega)] at hi
    rw [hval j (by omega)]
    simp only [decide_eq_true_eq] at hi ⊢; omega
  · intro i j hij hj hi
    dsimp only at hi ⊢
    rw [show base + B + i = base + (B + i) by omega, hval (B + i) (by omega)] at hi
    rw [show base + B + j = base + (B + j) by omega, hval (B + j) (by omega)]
    simp only [decide_eq_true_eq] at hi ⊢; omega
  · intro i j hij hj hi
    dsimp only at hi ⊢
    rw [hval i (by omega)] at hi
    rw [hval j (by omega)]
    simp only [decide_eq_true_eq] at hi ⊢; omega

/-- Helper: if blocks `< c` are all `false`, `[c*B, (c+2)*B)` is sorted, and blocks `≥ c+2`
    are all `true`, then the entire array `[0, N)` is globally sorted. -/
private theorem isSorted_of_twoBlock_sorted (N B c : Nat) (v : Nat → Bool)
    (hL : ∀ w, w < c * B → v w = false)
    (hM : IsSorted (2 * B) (fun i => v (c * B + i)))
    (hR : ∀ w, (c + 2) * B ≤ w → w < N → v w = true) :
    IsSorted N v := by
  intro i j hij hj hi
  by_cases hi1 : i < c * B
  · rw [hL i hi1] at hi; exact nomatch hi
  · by_cases hj2 : (c + 2) * B ≤ j
    · exact hR j hj2 hj
    · have hmul : (c + 2) * B = c * B + 2 * B := by rw [Nat.add_mul]
      have hiM : i - c * B < 2 * B := by omega
      have hjM : j - c * B < 2 * B := by omega
      have h1 : v (c * B + (i - c * B)) = true := by rw [show c * B + (i - c * B) = i by omega]; exact hi
      have h2 := hM (i - c * B) (j - c * B) (by omega) hjM h1
      dsimp only at h2
      rwa [show c * B + (j - c * B) = j by omega] at h2

/-- Helper: if blocks `< c` are all `false`, `[c*B, (c+1)*B)` is sorted, and blocks `≥ c+1`
    are all `true`, then `[0, N)` is globally sorted. -/
private theorem isSorted_of_oneBlock_sorted (N B c : Nat) (v : Nat → Bool)
    (hL : ∀ w, w < c * B → v w = false)
    (hM : IsSorted B (fun i => v (c * B + i)))
    (hR : ∀ w, (c + 1) * B ≤ w → w < N → v w = true) :
    IsSorted N v := by
  intro i j hij hj hi
  by_cases hi1 : i < c * B
  · rw [hL i hi1] at hi; exact nomatch hi
  · by_cases hj2 : (c + 1) * B ≤ j
    · exact hR j hj2 hj
    · have hmul : (c + 1) * B = c * B + B := by rw [Nat.add_mul, Nat.one_mul]
      have h1 : v (c * B + (i - c * B)) = true := by rw [show c * B + (i - c * B) = i by omega]; exact hi
      have h2 := hM (i - c * B) (j - c * B) (by omega) (by omega) h1
      dsimp only at h2
      rwa [show c * B + (j - c * B) = j by omega] at h2

/-! ### Section 2: General 2-Bag and 3-Bag Dirty-Window Brick Finishers -/

/-- A standard `(B, B)` merging network: sorts `[0, 2*B)` whenever both halves `[0, B)`
    and `[B, 2*B)` are individually sorted. -/
def IsMergerB (B : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * B) ∧
  ∀ v : Nat → Bool, IsSorted B v → IsSorted B (fun i => v (B + i)) →
    IsSorted (2 * B) (applyCEs net v)

theorem isMergerB_of_isSortingNet (B : Nat) (net : List (Nat × Nat))
    (hs : IsSortingNet (2 * B) net) : IsMergerB B net :=
  ⟨hs.1, fun v _ _ => hs.2 v⟩

/-- Even-pair layer on `N = 2 * K * B` wires: applies `sub` to blocks `(2k, 2k+1)` for `k < K`. -/
def evenPairLayer (K B : Nat) (sub : List (Nat × Nat)) : List (Nat × Nat) :=
  mapCopies K (fun k i => 2 * k * B + i) sub

/-- Odd-pair layer on `N = 2 * K * B` wires: applies `sub` to blocks `(2k+1, 2k+2)` for `k < K - 1`. -/
def oddPairLayer (K B : Nat) (sub : List (Nat × Nat)) : List (Nat × Nat) :=
  mapCopies (K - 1) (fun k i => (2 * k + 1) * B + i) sub

/-- 2-layer brick finisher for a 2-bag dirty window (`dirty interval width ≤ B`). -/
def brickFinishTwoBag (K B : Nat) (sortNet mergeNet : List (Nat × Nat)) : List (Nat × Nat) :=
  evenPairLayer K B sortNet ++ oddPairLayer K B mergeNet

/-- 3-layer brick finisher for any general 3-bag dirty window (`even Sort_{2B} ++ odd Merge ++ even Merge`). -/
def brickFinishThreeBag (K B : Nat) (sortNet mergeNet : List (Nat × Nat)) : List (Nat × Nat) :=
  evenPairLayer K B sortNet ++ oddPairLayer K B mergeNet ++ evenPairLayer K B mergeNet

theorem brickFinishTwoBag_length (K B : Nat) (sortNet mergeNet : List (Nat × Nat)) :
    (brickFinishTwoBag K B sortNet mergeNet).length =
      K * sortNet.length + (K - 1) * mergeNet.length := by
  simp only [brickFinishTwoBag, evenPairLayer, oddPairLayer, List.length_append, mapCopies_length]

theorem brickFinishThreeBag_length (K B : Nat) (sortNet mergeNet : List (Nat × Nat)) :
    (brickFinishThreeBag K B sortNet mergeNet).length =
      K * sortNet.length + (K - 1) * mergeNet.length + K * mergeNet.length := by
  simp only [brickFinishThreeBag, evenPairLayer, oddPairLayer, List.length_append, mapCopies_length]

theorem evenPairLayer_valid (K B : Nat) (sub : List (Nat × Nat))
    (hsub : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 2 * B) :
    ∀ g ∈ evenPairLayer K B sub, g.1 < g.2 ∧ g.2 < 2 * K * B := by
  intro g hg
  rcases mapCopies_mem K (fun k i => 2 * k * B + i) sub g hg with ⟨k, hk, p, hp, rfl⟩
  have hpv := hsub p hp
  have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
  have h2 : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
  omega

theorem oddPairLayer_valid (K B : Nat) (sub : List (Nat × Nat))
    (hsub : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < 2 * B) :
    ∀ g ∈ oddPairLayer K B sub, g.1 < g.2 ∧ g.2 < 2 * K * B := by
  intro g hg
  rcases mapCopies_mem (K - 1) (fun k i => (2 * k + 1) * B + i) sub g hg with ⟨k, hk, p, hp, rfl⟩
  have hpv := hsub p hp
  have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
  have h2 : (2 * k + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
  omega

private theorem evenPairLayer_eval (K B : Nat) (sub : List (Nat × Nat))
    (hb : ∀ g ∈ sub, g.1 < 2 * B ∧ g.2 < 2 * B) (v : Nat → Bool) :
    ∀ k i, k < K → i < 2 * B →
      applyCEs (evenPairLayer K B sub) v (2 * k * B + i) =
        applyCEs sub (fun u => v (2 * k * B + u)) i := by
  have hinj : ∀ c1 i1 c2 i2, c1 < K → i1 < 2 * B → c2 < K → i2 < 2 * B →
      2 * c1 * B + i1 = 2 * c2 * B + i2 → c1 = c2 ∧ i1 = i2 := by
    intro c1 i1 c2 i2 _ hi1 _ hi2 heq
    have hc : c1 = c2 := by
      by_cases hlt : c1 < c2
      · have hle : 2 * (c1 + 1) * B ≤ 2 * c2 * B := Nat.mul_le_mul_right B (by omega)
        have hstep : 2 * (c1 + 1) * B = 2 * c1 * B + 2 * B := by
          rw [show 2 * (c1 + 1) = 2 * c1 + 2 by omega, Nat.add_mul]
        omega
      · by_cases hgt : c2 < c1
        · have hle : 2 * (c2 + 1) * B ≤ 2 * c1 * B := Nat.mul_le_mul_right B (by omega)
          have hstep : 2 * (c2 + 1) * B = 2 * c2 * B + 2 * B := by
            rw [show 2 * (c2 + 1) = 2 * c2 + 2 by omega, Nat.add_mul]
          omega
        · omega
    subst hc; exact ⟨rfl, by omega⟩
  exact (applyCEs_mapCopies K (2 * B) (fun k i => 2 * k * B + i) hinj sub hb v).1

private theorem oddPairLayer_eval (K B : Nat) (sub : List (Nat × Nat))
    (hb : ∀ g ∈ sub, g.1 < 2 * B ∧ g.2 < 2 * B) (v : Nat → Bool) :
    (∀ k i, k < K - 1 → i < 2 * B →
      applyCEs (oddPairLayer K B sub) v ((2 * k + 1) * B + i) =
        applyCEs sub (fun u => v ((2 * k + 1) * B + u)) i) ∧
    (∀ w, w < B → applyCEs (oddPairLayer K B sub) v w = v w) ∧
    (∀ w, (2 * K - 1) * B ≤ w → applyCEs (oddPairLayer K B sub) v w = v w) := by
  have hinj : ∀ c1 i1 c2 i2, c1 < K - 1 → i1 < 2 * B → c2 < K - 1 → i2 < 2 * B →
      (2 * c1 + 1) * B + i1 = (2 * c2 + 1) * B + i2 → c1 = c2 ∧ i1 = i2 := by
    intro c1 i1 c2 i2 _ hi1 _ hi2 heq
    have hc : c1 = c2 := by
      by_cases hlt : c1 < c2
      · have hle : (2 * c1 + 3) * B ≤ (2 * c2 + 1) * B := Nat.mul_le_mul_right B (by omega)
        have hstep : (2 * c1 + 3) * B = (2 * c1 + 1) * B + 2 * B := by rw [← Nat.add_mul]
        omega
      · by_cases hgt : c2 < c1
        · have hle : (2 * c2 + 3) * B ≤ (2 * c1 + 1) * B := Nat.mul_le_mul_right B (by omega)
          have hstep : (2 * c2 + 3) * B = (2 * c2 + 1) * B + 2 * B := by rw [← Nat.add_mul]
          omega
        · omega
    subst hc; exact ⟨rfl, by omega⟩
  have hmc := applyCEs_mapCopies (K - 1) (2 * B) (fun k i => (2 * k + 1) * B + i) hinj sub hb v
  refine ⟨hmc.1, ?_, ?_⟩
  · intro w hw
    apply hmc.2 w
    intro c i _ _ heq
    have : B ≤ (2 * c + 1) * B := Nat.le_mul_of_pos_left B (by omega)
    omega
  · intro w hw
    apply hmc.2 w
    intro c i hc hi heq
    have h1 : (2 * c + 1) * B + 2 * B = (2 * c + 3) * B := by rw [← Nat.add_mul]
    have h2 : (2 * c + 3) * B ≤ (2 * K - 1) * B := Nat.mul_le_mul_right B (by omega)
    omega

/-- Helper: if a standard network `sub` on `2*B` wires is applied to an all-`false` slice,
    the slice stays all-`false`. -/
private theorem applyCEs_all_false (L : Nat) (sub : List (Nat × Nat))
    (hstd : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < L) (v : Nat → Bool)
    (hf : ∀ i, i < L → v i = false) :
    ∀ i, i < L → applyCEs sub v i = false := by
  have hb : ∀ g ∈ sub, g.1 < L ∧ g.2 < L := fun g hg => ⟨Nat.lt_trans (hstd g hg).1 (hstd g hg).2, (hstd g hg).2⟩
  have hcz : countZeros L (applyCEs sub v) = L := by
    rw [countZeros_applyCEs L sub hb v, ← countZerosRange_zero_eq]
    have h1 : countOnesRange 0 L v = 0 := (countOnesRange_eq_zero_iff 0 L v).mpr fun i hi => by simpa using hf i hi
    have h2 := countOnes_add_countZeros 0 L v
    omega
  intro i hi
  have h1 : countOnesRange 0 L (applyCEs sub v) = 0 := by
    have := countOnes_add_countZeros 0 L (applyCEs sub v)
    rw [countZerosRange_zero_eq] at this; omega
  simpa using (countOnesRange_eq_zero_iff 0 L (applyCEs sub v)).mp h1 i hi

/-- Helper: if a standard network `sub` on `2*B` wires is applied to an all-`true` slice,
    the slice stays all-`true`. -/
private theorem applyCEs_all_true (L : Nat) (sub : List (Nat × Nat))
    (hstd : ∀ g ∈ sub, g.1 < g.2 ∧ g.2 < L) (v : Nat → Bool)
    (ht : ∀ i, i < L → v i = true) :
    ∀ i, i < L → applyCEs sub v i = true := by
  have hb : ∀ g ∈ sub, g.1 < L ∧ g.2 < L := fun g hg => ⟨Nat.lt_trans (hstd g hg).1 (hstd g hg).2, (hstd g hg).2⟩
  have hcz : countZeros L (applyCEs sub v) = 0 := by
    rw [countZeros_applyCEs L sub hb v, ← countZerosRange_zero_eq]
    exact (countZerosRange_eq_zero_iff 0 L v).mpr fun i hi => by simpa using ht i hi
  intro i hi
  rw [← countZerosRange_zero_eq] at hcz
  simpa using (countZerosRange_eq_zero_iff 0 L (applyCEs sub v)).mp hcz i hi

/-- Helper: when a `2*B` slice has `≥ B` zeros (e.g. left `B` wires are all `false`),
    a `2*B`-sorter leaves its left `B` wires all `false`. -/
private theorem applyCEs_sort2B_preserves_left_false (B : Nat) (sub : List (Nat × Nat))
    (hb : ∀ g ∈ sub, g.1 < 2 * B ∧ g.2 < 2 * B) (v : Nat → Bool)
    (hs : IsSorted (2 * B) (applyCEs sub v))
    (hL : ∀ i, i < B → v i = false) :
    ∀ i, i < B → applyCEs sub v i = false := by
  have hcz : B ≤ countZeros (2 * B) (applyCEs sub v) := by
    rw [countZeros_applyCEs (2 * B) sub hb v, ← countZerosRange_zero_eq,
        show 2 * B = B + B by omega, countZerosRange_split, Nat.zero_add]
    have h1 : countOnesRange 0 B v = 0 := (countOnesRange_eq_zero_iff 0 B v).mpr fun i hi => by simpa using hL i hi
    have h2 := countOnes_add_countZeros 0 B v
    omega
  intro i hi
  rw [isSorted_iff_decide_countZeros (2 * B) _ hs i (by omega)]
  simp [show ¬ (countZeros (2 * B) (applyCEs sub v) ≤ i) by omega]

/-- Helper: when a `2*B` slice has `≥ B` ones (e.g. right `B` wires are all `true`),
    a `2*B`-sorter leaves its right `B` wires all `true`. -/
private theorem applyCEs_sort2B_preserves_right_true (B : Nat) (sub : List (Nat × Nat))
    (hb : ∀ g ∈ sub, g.1 < 2 * B ∧ g.2 < 2 * B) (v : Nat → Bool)
    (hs : IsSorted (2 * B) (applyCEs sub v))
    (hR : ∀ i, i < B → v (B + i) = true) :
    ∀ i, i < B → applyCEs sub v (B + i) = true := by
  have hcz : countZeros (2 * B) (applyCEs sub v) ≤ B := by
    rw [countZeros_applyCEs (2 * B) sub hb v, ← countZerosRange_zero_eq,
        show 2 * B = B + B by omega, countZerosRange_split, Nat.zero_add]
    have h1 : countZerosRange B B v = 0 := (countZerosRange_eq_zero_iff B B v).mpr fun i hi => hR i hi
    have h2 := countZerosRange_le 0 B v
    omega
  intro i hi
  rw [isSorted_iff_decide_countZeros (2 * B) _ hs (B + i) (by omega)]
  simp [show countZeros (2 * B) (applyCEs sub v) ≤ B + i by omega]

/-- Helper: decompose any wire index `w < 2 * K * B` into an even pair `(k, r)` with
    `k < K`, `r < 2 * B`, and `w = 2 * k * B + r`. -/
private theorem decomp_evenPair {K B w : Nat} (hB : 0 < B) (hw : w < 2 * K * B) :
    ∃ k r, k < K ∧ r < 2 * B ∧ w = 2 * k * B + r := by
  have h2B : 0 < 2 * B := by omega
  refine ⟨w / (2 * B), w % (2 * B), ?_, Nat.mod_lt w h2B, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul h2B]
    rwa [show K * (2 * B) = 2 * K * B by rw [Nat.mul_left_comm, Nat.mul_assoc]]
  · have hdm := Nat.div_add_mod w (2 * B)
    rw [show 2 * B * (w / (2 * B)) = 2 * (w / (2 * B)) * B by rw [Nat.mul_right_comm]] at hdm
    omega

/-- Helper: decompose any wire index `w` with `B ≤ w < (2 * K - 1) * B` into an odd pair
    `(k, r)` with `k < K - 1`, `r < 2 * B`, and `w = (2 * k + 1) * B + r`. -/
private theorem decomp_oddPair {K B w : Nat} (hB : 0 < B) (hlo : B ≤ w) (hhi : w < (2 * K - 1) * B) :
    ∃ k r, k < K - 1 ∧ r < 2 * B ∧ w = (2 * k + 1) * B + r := by
  have h2B : 0 < 2 * B := by omega
  let w' := w - B
  have hw' : w' < 2 * (K - 1) * B := by
    have : (2 * K - 1) * B = B + 2 * (K - 1) * B := by
      cases K with
      | zero => omega
      | succ k' =>
        rw [show 2 * (k' + 1) - 1 = 1 + 2 * k' by omega, Nat.add_mul, Nat.one_mul,
            show k' + 1 - 1 = k' by omega]
    omega
  rcases decomp_evenPair hB hw' with ⟨k, r, hk, hr, heq⟩
  refine ⟨k, r, hk, hr, ?_⟩
  have : (2 * k + 1) * B = 2 * k * B + B := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Every `B`-block is sorted after `evenPairLayer K B sortNet`. -/
private theorem evenPairLayer_all_blocks_sorted (K B : Nat) (hB : 0 < B)
    (sortNet : List (Nat × Nat)) (hs : IsSortingNet (2 * B) sortNet) (v : Nat → Bool) :
    ∀ b, b < 2 * K → IsSorted B (fun i => applyCEs (evenPairLayer K B sortNet) v (b * B + i)) := by
  have hb : ∀ g ∈ sortNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  intro b hbk i j hij hj hi
  dsimp only at hi ⊢
  let k := b / 2
  have hk : k < K := by omega
  by_cases hev : b % 2 = 0
  · have hbe : b * B = 2 * k * B := by rw [show b = 2 * k by omega]
    rw [hbe] at hi ⊢
    rw [evenPairLayer_eval K B sortNet hb v k i hk (by omega)] at hi
    rw [evenPairLayer_eval K B sortNet hb v k j hk (by omega)]
    exact hs.2 _ i j hij (by omega) hi
  · have hbe : ∀ u, b * B + u = 2 * k * B + (B + u) := by
      intro u
      have : b = 2 * k + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hbe i, evenPairLayer_eval K B sortNet hb v k (B + i) hk (by omega)] at hi
    rw [hbe j, evenPairLayer_eval K B sortNet hb v k (B + j) hk (by omega)]
    exact hs.2 _ (B + i) (B + j) (by omega) (by omega) hi

/-- Every `B`-block stays sorted after `oddPairLayer K B mergeNet` if all `B`-blocks were sorted before. -/
private theorem oddPairLayer_preserves_blocks_sorted (K B : Nat) (hB : 0 < B)
    (mergeNet : List (Nat × Nat)) (hm : IsMergerB B mergeNet) (v : Nat → Bool)
    (hblk : ∀ b, b < 2 * K → IsSorted B (fun i => v (b * B + i))) :
    ∀ b, b < 2 * K → IsSorted B (fun i => applyCEs (oddPairLayer K B mergeNet) v (b * B + i)) := by
  have hb : ∀ g ∈ mergeNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hm.1 g hg).1 (hm.1 g hg).2, (hm.1 g hg).2⟩
  have ho := oddPairLayer_eval K B mergeNet hb v
  intro b hbk i j hij hj hi
  dsimp only at hi ⊢
  by_cases hb0 : b = 0
  · subst hb0
    rw [Nat.zero_mul, Nat.zero_add] at hi ⊢
    rw [ho.2.1 i (by omega)] at hi; rw [ho.2.1 j (by omega)]
    have h0 := hblk 0 hbk
    simp only [Nat.zero_mul, Nat.zero_add] at h0
    exact h0 i j hij hj hi
  · by_cases hblast : b = 2 * K - 1
    · subst hblast
      rw [ho.2.2 _ (Nat.le_add_right _ _)] at hi; rw [ho.2.2 _ (Nat.le_add_right _ _)]
      exact hblk (2 * K - 1) hbk i j hij hj hi
    · let k := (b - 1) / 2
      have hk : k < K - 1 := by omega
      have hsort_pair : IsSorted (2 * B) (applyCEs mergeNet (fun u => v ((2 * k + 1) * B + u))) := by
        apply hm.2
        · exact hblk (2 * k + 1) (by omega)
        · have h2 : ∀ u, (2 * k + 1) * B + (B + u) = (2 * k + 2) * B + u := by
            intro u
            have : (2 * k + 2) * B = (2 * k + 1) * B + B := by
              rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          intro x y hxy hy hx
          dsimp only at hx ⊢
          rw [h2 x] at hx; rw [h2 y]
          exact hblk (2 * k + 2) (by omega) x y hxy hy hx
      by_cases hodd : b % 2 = 1
      · have hbe : b * B = (2 * k + 1) * B := by rw [show b = 2 * k + 1 by omega]
        rw [hbe] at hi ⊢
        rw [ho.1 k i hk (by omega)] at hi; rw [ho.1 k j hk (by omega)]
        exact hsort_pair i j hij (by omega) hi
      · have hbe : ∀ u, b * B + u = (2 * k + 1) * B + (B + u) := by
          intro u
          have : b = (2 * k + 1) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        rw [hbe i, ho.1 k (B + i) hk (by omega)] at hi
        rw [hbe j, ho.1 k (B + j) hk (by omega)]
        exact hsort_pair (B + i) (B + j) (by omega) (by omega) hi

/-- **Theorem 1A (2-Bag Dirty-Window Finisher):**
    If all strays of `v` on `N = 2 * K * B` wires lie within 2 adjacent `B`-blocks
    `[c * B, (c + 2) * B)` (which covers every dirty interval of length `≤ B`), then
    2 alternating layers (`even Sort_{2B} ++ odd Merge(B, B)`) sort `[0, 2 * K * B)`. -/
theorem brickFinish_twoBag_sorts (K B : Nat) (hB : 0 < B)
    (sortNet mergeNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B) sortNet) (hm : IsMergerB B mergeNet)
    (v : Nat → Bool) (c : Nat)
    (hL : ∀ w, w < c * B → v w = false)
    (hR : ∀ w, (c + 2) * B ≤ w → w < 2 * K * B → v w = true) :
    IsSorted (2 * K * B) (applyCEs (brickFinishTwoBag K B sortNet mergeNet) v) := by
  have hbs : ∀ g ∈ sortNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  have hbm : ∀ g ∈ mergeNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hm.1 g hg).1 (hm.1 g hg).2, (hm.1 g hg).2⟩
  unfold brickFinishTwoBag
  rw [applyCEs_append]
  let v1 := applyCEs (evenPairLayer K B sortNet) v
  change IsSorted (2 * K * B) (applyCEs (oddPairLayer K B mergeNet) v1)
  have hv1_blk : ∀ b, b < 2 * K → IsSorted B (fun i => v1 (b * B + i)) :=
    evenPairLayer_all_blocks_sorted K B hB sortNet hs v
  by_cases hck : 2 * K ≤ c
  · -- Entire array is all `false`
    have hall : IsSorted (2 * K * B) v := by
      intro i j _ hj hi
      have hle : 2 * K * B ≤ c * B := Nat.mul_le_mul_right B hck
      rw [hL i (by omega)] at hi; exact nomatch hi
    exact applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1
      (applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B sortNet hs.1) v hall)
  · by_cases hev : c % 2 = 0
    · -- Even `c = 2q`: Layer 1 already sorts `(2q, 2q+1)` completely!
      let q := c / 2
      have hq : q < K := by omega
      have hcq : c = 2 * q := by omega
      have hv1_sorted : IsSorted (2 * K * B) v1 := by
        apply isSorted_of_twoBlock_sorted (2 * K * B) B c v1
        · intro w hw
          have hwK : w < 2 * K * B := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right B (by omega))
          rcases decomp_evenPair hB hwK with ⟨k, r, hk, hr, rfl⟩
          dsimp only [v1]
          rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
          have hkq : k < q := by
            apply Classical.byContradiction
            intro hge
            have : 2 * q * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
            rw [hcq] at hw; omega
          apply applyCEs_all_false (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have h2 : 2 * (k + 1) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
          exact hL (2 * k * B + u) (by omega)
        · intro i j hij hj hi
          dsimp only [v1] at hi ⊢
          rw [hcq, evenPairLayer_eval K B sortNet hbs v q i hq (by omega)] at hi
          rw [hcq, evenPairLayer_eval K B sortNet hbs v q j hq hj]
          exact hs.2 _ i j hij hj hi
        · intro w hw1 hw2
          rcases decomp_evenPair hB hw2 with ⟨k, r, hk, hr, rfl⟩
          dsimp only [v1]
          rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
          have hkq : q + 1 ≤ k := by
            apply Classical.byContradiction
            intro hlt
            have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
            have h2 : 2 * (k + 1) * B ≤ (c + 2) * B := Nat.mul_le_mul_right B (by omega)
            omega
          apply applyCEs_all_true (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have hlo : (c + 2) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have hhi : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
          exact hR (2 * k * B + u) (by omega) (by omega)
      exact applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1 hv1_sorted
    · -- Odd `c = 2q + 1`: Layer 1 keeps blocks `≤ 2q` all `false` and blocks `≥ 2q+3` all `true`,
      -- and sorts blocks `2q+1` and `2q+2`; Layer 2 merges `(2q+1, 2q+2)`!
      let q := c / 2
      have hcq : c = 2 * q + 1 := by omega
      have hq : q < K := by omega
      have hv1_L : ∀ w, w < c * B → v1 w = false := by
        intro w hw
        have hwK : w < 2 * K * B := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right B (by omega))
        rcases decomp_evenPair hB hwK with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        by_cases hkq : k < q
        · apply applyCEs_all_false (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have h2 : 2 * (k + 1) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
          exact hL (2 * k * B + u) (by omega)
        · have hkeq : k = q := by
            apply Classical.byContradiction
            intro hne
            have hge : (c + 1) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
            have : c * B ≤ (c + 1) * B := Nat.mul_le_mul_right B (by omega)
            omega
          subst hkeq
          have hrB : r < B := by
            have : c * B = 2 * q * B + B := by rw [hcq, Nat.add_mul, Nat.one_mul]
            omega
          apply applyCEs_sort2B_preserves_left_false B sortNet hbs (fun u => v (2 * q * B + u)) (hs.2 _) _ r hrB
          intro u hu
          have : c * B = 2 * q * B + B := by rw [hcq, Nat.add_mul, Nat.one_mul]
          exact hL (2 * q * B + u) (by omega)
      have hv1_R : ∀ w, (c + 2) * B ≤ w → w < 2 * K * B → v1 w = true := by
        intro w hw1 hw2
        rcases decomp_evenPair hB hw2 with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        by_cases hkq : q + 1 < k
        · apply applyCEs_all_true (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have hlo : (c + 2) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have hhi : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
          exact hR (2 * k * B + u) (by omega) (by omega)
        · have hkeq : k = q + 1 := by
            apply Classical.byContradiction
            intro hne
            have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
            have h2 : 2 * (k + 1) * B ≤ (c + 2) * B := Nat.mul_le_mul_right B (by omega)
            omega
          subst hkeq
          have hrB : B ≤ r := by
            have : (c + 2) * B = 2 * (q + 1) * B + B := by
              rw [show c + 2 = 2 * (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          have hres := applyCEs_sort2B_preserves_right_true B sortNet hbs (fun u => v (2 * (q + 1) * B + u)) (hs.2 _) (fun u hu => by
            have hlo : (c + 2) * B = 2 * (q + 1) * B + B := by
              rw [show c + 2 = 2 * (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have hhi : 2 * (q + 1) * B + 2 * B = 2 * (q + 2) * B := by
              rw [show 2 * (q + 2) = 2 * (q + 1) + 2 by omega, Nat.add_mul]
            have hhi2 : 2 * (q + 2) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
            exact hR (2 * (q + 1) * B + (B + u)) (by omega) (by omega)) (r - B) (by omega)
          rwa [show B + (r - B) = r by omega] at hres
      by_cases hqlast : q = K - 1
      · -- `c = 2K - 1`: only the last block `2K - 1` was dirty, and it is already sorted by `hv1_blk`!
        have hv1_sorted : IsSorted (2 * K * B) v1 := by
          apply isSorted_of_oneBlock_sorted (2 * K * B) B c v1 hv1_L (hv1_blk c (by omega))
          intro w hw1 hw2
          have : 2 * K * B ≤ (c + 1) * B := Nat.mul_le_mul_right B (by omega)
          omega
        exact applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1 hv1_sorted
      · -- `q < K - 1`: odd pair `q` merges blocks `(2q+1, 2q+2)` cleanly!
        have hq' : q < K - 1 := by omega
        have ho := oddPairLayer_eval K B mergeNet hbm v1
        apply isSorted_of_twoBlock_sorted (2 * K * B) B c (applyCEs (oddPairLayer K B mergeNet) v1)
        · intro w hw
          by_cases hwB : w < B
          · rw [ho.2.1 w hwB]; exact hv1_L w hw
          · have hhi : w < (2 * K - 1) * B := by
              have : c * B ≤ (2 * K - 1) * B := Nat.mul_le_mul_right B (by omega)
              omega
            rcases decomp_oddPair hB (by omega) hhi with ⟨k, r, hk, hr, rfl⟩
            rw [ho.1 k r hk hr]
            have hkq : k < q := by
              apply Classical.byContradiction
              intro hge
              have : c * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
              omega
            apply applyCEs_all_false (2 * B) mergeNet hm.1 _ _ r hr
            intro u hu
            have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
            have h2 : (2 * k + 3) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
            exact hv1_L ((2 * k + 1) * B + u) (by omega)
        · intro i j hij hj hi
          dsimp only at hi ⊢
          rw [hcq, ho.1 q i hq' (by omega)] at hi
          rw [hcq, ho.1 q j hq' hj]
          have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) := by
            apply hm.2
            · exact hv1_blk (2 * q + 1) (by omega)
            · intro x y hxy hy hx
              dsimp only at hx ⊢
              have h2 : ∀ u, (2 * q + 1) * B + (B + u) = (2 * q + 2) * B + u := by
                intro u
                have : (2 * q + 2) * B = (2 * q + 1) * B + B := by
                  rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                omega
              rw [h2 x] at hx; rw [h2 y]
              exact hv1_blk (2 * q + 2) (by omega) x y hxy hy hx
          exact hmerge i j hij hj hi
        · intro w hw1 hw2
          by_cases hwtop : (2 * K - 1) * B ≤ w
          · rw [ho.2.2 w hwtop]; exact hv1_R w hw1 hw2
          · have hlo : B ≤ w := by
              have : B ≤ (c + 2) * B := Nat.le_mul_of_pos_left B (by omega)
              omega
            rcases decomp_oddPair hB hlo (Nat.lt_of_not_ge hwtop) with ⟨k, r, hk, hr, rfl⟩
            rw [ho.1 k r hk hr]
            have hkq : q + 1 ≤ k := by
              apply Classical.byContradiction
              intro hlt
              have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
              have h2 : (2 * k + 3) * B ≤ (c + 2) * B := Nat.mul_le_mul_right B (by omega)
              omega
            apply applyCEs_all_true (2 * B) mergeNet hm.1 _ _ r hr
            intro u hu
            have h1 : (c + 2) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
            have h2 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
            have h3 : (2 * k + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
            exact hv1_R ((2 * k + 1) * B + u) (by omega) (by omega)

/-- **Theorem 1B (General 3-Bag Dirty-Window Finisher):**
    For any `B ≥ 1` and `N = 2 * K * B`, if all strays of `v` lie within at most 3 adjacent
    `B`-blocks `[c * B, (c + 3) * B)`, then 3 alternating half-layers
    (`even Sort_{2B} ++ odd Merge(B, B) ++ even Merge(B, B)`) unconditionally sort `[0, 2 * K * B)`. -/
theorem brickFinish_threeBag_sorts (K B : Nat) (hB : 0 < B)
    (sortNet mergeNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B) sortNet) (hm : IsMergerB B mergeNet)
    (v : Nat → Bool) (c : Nat)
    (hL : ∀ w, w < c * B → v w = false)
    (hR : ∀ w, (c + 3) * B ≤ w → w < 2 * K * B → v w = true) :
    IsSorted (2 * K * B) (applyCEs (brickFinishThreeBag K B sortNet mergeNet) v) := by
  have hbs : ∀ g ∈ sortNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  have hbm : ∀ g ∈ mergeNet, g.1 < 2 * B ∧ g.2 < 2 * B :=
    fun g hg => ⟨Nat.lt_trans (hm.1 g hg).1 (hm.1 g hg).2, (hm.1 g hg).2⟩
  unfold brickFinishThreeBag
  rw [applyCEs_append, applyCEs_append]
  let v1 := applyCEs (evenPairLayer K B sortNet) v
  let v2 := applyCEs (oddPairLayer K B mergeNet) v1
  change IsSorted (2 * K * B) (applyCEs (evenPairLayer K B mergeNet) v2)
  have hv1_blk : ∀ b, b < 2 * K → IsSorted B (fun i => v1 (b * B + i)) :=
    evenPairLayer_all_blocks_sorted K B hB sortNet hs v
  have hv2_blk : ∀ b, b < 2 * K → IsSorted B (fun i => v2 (b * B + i)) :=
    oddPairLayer_preserves_blocks_sorted K B hB mergeNet hm v1 hv1_blk
  -- Helper: finish from a 2-bag window `[2p*B, (2p+2)*B)` on `v2` using Layer 3 (`evenPairLayer`)!
  have finish_even2 : ∀ p : Nat, (∀ w, w < 2 * p * B → v2 w = false) →
      (∀ w, (2 * p + 2) * B ≤ w → w < 2 * K * B → v2 w = true) →
      IsSorted (2 * K * B) (applyCEs (evenPairLayer K B mergeNet) v2) := by
    intro p h2L h2R
    by_cases hpK : K ≤ p
    · have hall : IsSorted (2 * K * B) v2 := by
        intro i j _ hj hi
        have : 2 * K * B ≤ 2 * p * B := Nat.mul_le_mul_right B (by omega)
        rw [h2L i (by omega)] at hi; exact nomatch hi
      exact applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B mergeNet hm.1) v2 hall
    · apply isSorted_of_twoBlock_sorted (2 * K * B) B (2 * p) (applyCEs (evenPairLayer K B mergeNet) v2)
      · intro w hw
        have hwK : w < 2 * K * B := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right B (by omega))
        rcases decomp_evenPair hB hwK with ⟨k, r, hk, hr, rfl⟩
        rw [evenPairLayer_eval K B mergeNet hbm v2 k r hk hr]
        have hkp : k < p := by
          apply Classical.byContradiction
          intro hge
          have : 2 * p * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
          omega
        apply applyCEs_all_false (2 * B) mergeNet hm.1 _ _ r hr
        intro u hu
        have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
        have h2 : 2 * (k + 1) * B ≤ 2 * p * B := Nat.mul_le_mul_right B (by omega)
        exact h2L (2 * k * B + u) (by omega)
      · intro i j hij hj hi
        dsimp only at hi ⊢
        rw [evenPairLayer_eval K B mergeNet hbm v2 p i (by omega) (by omega)] at hi
        rw [evenPairLayer_eval K B mergeNet hbm v2 p j (by omega) hj]
        have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v2 (2 * p * B + u))) := by
          apply hm.2
          · exact hv2_blk (2 * p) (by omega)
          · intro x y hxy hy hx
            dsimp only at hx ⊢
            have h2 : ∀ u, 2 * p * B + (B + u) = (2 * p + 1) * B + u := by
              intro u
              have : (2 * p + 1) * B = 2 * p * B + B := by rw [Nat.add_mul, Nat.one_mul]
              omega
            rw [h2 x] at hx; rw [h2 y]
            exact hv2_blk (2 * p + 1) (by omega) x y hxy hy hx
        exact hmerge i j hij hj hi
      · intro w hw1 hw2
        rcases decomp_evenPair hB hw2 with ⟨k, r, hk, hr, rfl⟩
        rw [evenPairLayer_eval K B mergeNet hbm v2 k r hk hr]
        have hkp : p + 1 ≤ k := by
          apply Classical.byContradiction
          intro hlt
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have h2 : 2 * (k + 1) * B ≤ (2 * p + 2) * B := Nat.mul_le_mul_right B (by omega)
          omega
        apply applyCEs_all_true (2 * B) mergeNet hm.1 _ _ r hr
        intro u hu
        have h1 : (2 * p + 2) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
        have h2 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
        have h3 : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
        exact h2R (2 * k * B + u) (by omega) (by omega)
  -- Helper: finish from a 2-bag window `[c'*B, (c'+2)*B)` on `v1` using Layer 2 + Layer 3!
  -- Actually, if `v1` has 2-bag window `[(2p+1)*B, (2p+3)*B)`, Layer 2 ALREADY sorts `v1`, and Layer 3 preserves!
  have finish_odd2_from_v1 : ∀ p : Nat, (∀ w, w < (2 * p + 1) * B → v1 w = false) →
      (∀ w, (2 * p + 3) * B ≤ w → w < 2 * K * B → v1 w = true) →
      IsSorted (2 * K * B) (applyCEs (evenPairLayer K B mergeNet) v2) := by
    intro p h1L h1R
    have hv2_sorted : IsSorted (2 * K * B) v2 := by
      by_cases hpK : K ≤ p
      · have hall : IsSorted (2 * K * B) v1 := by
          intro i j _ hj hi
          have : 2 * K * B ≤ (2 * p + 1) * B := Nat.mul_le_mul_right B (by omega)
          rw [h1L i (by omega)] at hi; exact nomatch hi
        exact applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1 hall
      · by_cases hplast : p = K - 1
        · have hall : IsSorted (2 * K * B) v1 := by
            apply isSorted_of_oneBlock_sorted (2 * K * B) B (2 * p + 1) v1 h1L (hv1_blk (2 * p + 1) (by omega))
            intro w hw1 hw2
            have : 2 * K * B ≤ (2 * p + 1 + 1) * B := Nat.mul_le_mul_right B (by omega)
            omega
          exact applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1 hall
        · have ho := oddPairLayer_eval K B mergeNet hbm v1
          apply isSorted_of_twoBlock_sorted (2 * K * B) B (2 * p + 1) v2
          · intro w hw
            dsimp only [v2]
            by_cases hwB : w < B
            · rw [ho.2.1 w hwB]; exact h1L w hw
            · have hhi : w < (2 * K - 1) * B := by
                have : (2 * p + 1) * B ≤ (2 * K - 1) * B := Nat.mul_le_mul_right B (by omega)
                omega
              rcases decomp_oddPair hB (by omega) hhi with ⟨k, r, hk, hr, rfl⟩
              rw [ho.1 k r hk hr]
              have hkp : k < p := by
                apply Classical.byContradiction
                intro hge
                have : (2 * p + 1) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
                omega
              apply applyCEs_all_false (2 * B) mergeNet hm.1 _ _ r hr
              intro u hu
              have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
              have h2 : (2 * k + 3) * B ≤ (2 * p + 1) * B := Nat.mul_le_mul_right B (by omega)
              exact h1L ((2 * k + 1) * B + u) (by omega)
          · intro i j hij hj hi
            dsimp only [v2] at hi ⊢
            rw [ho.1 p i (by omega) (by omega)] at hi
            rw [ho.1 p j (by omega) hj]
            have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * p + 1) * B + u))) := by
              apply hm.2
              · exact hv1_blk (2 * p + 1) (by omega)
              · intro x y hxy hy hx
                dsimp only at hx ⊢
                have h2 : ∀ u, (2 * p + 1) * B + (B + u) = (2 * p + 2) * B + u := by
                  intro u
                  have : (2 * p + 2) * B = (2 * p + 1) * B + B := by
                    rw [show 2 * p + 2 = (2 * p + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  omega
                rw [h2 x] at hx; rw [h2 y]
                exact hv1_blk (2 * p + 2) (by omega) x y hxy hy hx
            exact hmerge i j hij hj hi
          · intro w hw1 hw2
            dsimp only [v2]
            by_cases hwtop : (2 * K - 1) * B ≤ w
            · rw [ho.2.2 w hwtop]; exact h1R w hw1 hw2
            · have hlo : B ≤ w := by
                have : B ≤ (2 * p + 1 + 2) * B := Nat.le_mul_of_pos_left B (by omega)
                omega
              rcases decomp_oddPair hB hlo (Nat.lt_of_not_ge hwtop) with ⟨k, r, hk, hr, rfl⟩
              rw [ho.1 k r hk hr]
              have hkp : p + 1 ≤ k := by
                apply Classical.byContradiction
                intro hlt
                have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
                have h2 : (2 * k + 3) * B ≤ (2 * p + 1 + 2) * B := Nat.mul_le_mul_right B (by omega)
                omega
              apply applyCEs_all_true (2 * B) mergeNet hm.1 _ _ r hr
              intro u hu
              have h1 : (2 * p + 3) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
              have h2 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
              have h3 : (2 * k + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
              exact h1R ((2 * k + 1) * B + u) (by omega) (by omega)
    exact applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B mergeNet hm.1) v2 hv2_sorted

  by_cases hck : 2 * K ≤ c
  · have hall : IsSorted (2 * K * B) v := by
      intro i j _ hj hi
      have : 2 * K * B ≤ c * B := Nat.mul_le_mul_right B hck
      rw [hL i (by omega)] at hi; exact nomatch hi
    exact applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B mergeNet hm.1) v2
      (applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1
        (applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B sortNet hs.1) v hall))
  · by_cases hev : c % 2 = 0
    · -- Case 1: `c = 2 * q` (dirty blocks `2q, 2q+1, 2q+2`)
      let q := c / 2
      have hcq : c = 2 * q := by omega
      have hq : q < K := by omega
      -- After Layer 1: blocks `< 2q` all `false`, blocks `≥ 2q+3` all `true`.
      have hv1_L : ∀ w, w < 2 * q * B → v1 w = false := by
        intro w hw
        have hwK : w < 2 * K * B := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right B (by omega))
        rcases decomp_evenPair hB hwK with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        have hkq : k < q := by
          apply Classical.byContradiction
          intro hge
          have : 2 * q * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
          omega
        apply applyCEs_all_false (2 * B) sortNet hs.1 _ _ r hr
        intro u hu
        have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
        have h2 : 2 * (k + 1) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
        exact hL (2 * k * B + u) (by omega)
      have hv1_R : ∀ w, (2 * q + 3) * B ≤ w → w < 2 * K * B → v1 w = true := by
        intro w hw1 hw2
        rcases decomp_evenPair hB hw2 with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        by_cases hkq : q + 1 < k
        · apply applyCEs_all_true (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have hlo : (c + 3) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have hhi : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
          exact hR (2 * k * B + u) (by omega) (by omega)
        · have hkeq : k = q + 1 := by
            apply Classical.byContradiction
            intro hne
            have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
            have h2 : 2 * (k + 1) * B ≤ (2 * q + 3) * B := Nat.mul_le_mul_right B (by omega)
            omega
          subst hkeq
          have hrB : B ≤ r := by
            have : (2 * q + 3) * B = 2 * (q + 1) * B + B := by
              rw [show 2 * q + 3 = 2 * (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          have hres := applyCEs_sort2B_preserves_right_true B sortNet hbs (fun u => v (2 * (q + 1) * B + u)) (hs.2 _) (fun u hu => by
            have hlo : (c + 3) * B = 2 * (q + 1) * B + B := by
              rw [show c + 3 = 2 * (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have hhi : 2 * (q + 1) * B + 2 * B = 2 * (q + 2) * B := by
              rw [show 2 * (q + 2) = 2 * (q + 1) + 2 by omega, Nat.add_mul]
            have hhi2 : 2 * (q + 2) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
            exact hR (2 * (q + 1) * B + (B + u)) (by omega) (by omega)) (r - B) (by omega)
          rwa [show B + (r - B) = r by omega] at hres
      -- Split on zero count `z01` of even pair `(2q, 2q+1)`:
      let z01 := countZerosRange (2 * q * B) (2 * B) v
      have hv1_pair : ∀ r, r < 2 * B → v1 (2 * q * B + r) = decide (z01 ≤ r) := by
        intro r hr
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v q r hq hr]
        have h := isSorted_iff_decide_countZeros (2 * B) _ (hs.2 (fun u => v (2 * q * B + u))) r hr
        rw [countZeros_applyCEs (2 * B) sortNet hbs _, ← countZerosRange_zero_eq, ← countZerosRange_shift] at h
        exact h
      by_cases hz : B ≤ z01
      · -- Subcase 1a: block `2q` is all `false` in `v1` -> 2-bag window `[2q+1, 2q+3)`!
        apply finish_odd2_from_v1 q _ hv1_R
        intro w hw
        by_cases hw2 : w < 2 * q * B
        · exact hv1_L w hw2
        · have hr : w - 2 * q * B < B := by
            have : (2 * q + 1) * B = 2 * q * B + B := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have h1 := hv1_pair (w - 2 * q * B) (by omega)
          rw [show 2 * q * B + (w - 2 * q * B) = w by omega] at h1
          rw [h1]; simp [show ¬ (z01 ≤ w - 2 * q * B) by omega]
      · -- Subcase 1b: `z01 < B` -> block `2q+1` is all `true` in `v1`!
        -- So Layer 2 makes block `2q+2` all `true` (and preserves blocks `< 2q` all `false`) -> even 2-bag `[2q, 2q+2)` on `v2`!
        have hv1_b1 : ∀ i, i < B → v1 ((2 * q + 1) * B + i) = true := by
          intro i hi
          have h1 := hv1_pair (B + i) (by omega)
          rw [show 2 * q * B + (B + i) = (2 * q + 1) * B + i by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]] at h1
          rw [h1]; simp [show z01 ≤ B + i by omega]
        have ho := oddPairLayer_eval K B mergeNet hbm v1
        apply finish_even2 q
        · -- `w < 2 * q * B -> v2 w = false`
          intro w hw
          dsimp only [v2]
          by_cases hwB : w < B
          · rw [ho.2.1 w hwB]; exact hv1_L w hw
          · have hhi : w < (2 * K - 1) * B := by
              have : 2 * q * B ≤ (2 * K - 1) * B := Nat.mul_le_mul_right B (by omega)
              omega
            rcases decomp_oddPair hB (by omega) hhi with ⟨k, r, hk, hr, rfl⟩
            rw [ho.1 k r hk hr]
            by_cases hkq : k + 1 < q
            · apply applyCEs_all_false (2 * B) mergeNet hm.1 _ _ r hr
              intro u hu
              have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
              have h2 : (2 * k + 3) * B ≤ 2 * q * B := Nat.mul_le_mul_right B (by omega)
              exact hv1_L ((2 * k + 1) * B + u) (by omega)
            · have hkeq : k + 1 = q := by
                apply Classical.byContradiction
                intro hne
                have : 2 * q * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
                omega
              have hrB : r < B := by
                have : 2 * q * B = (2 * k + 1) * B + B := by
                  rw [show 2 * q = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                omega
              have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * k + 1) * B + u))) := by
                apply hm.2
                · exact hv1_blk (2 * k + 1) (by omega)
                · intro x y hxy hy hx
                  dsimp only at hx ⊢
                  have h2 : ∀ u, (2 * k + 1) * B + (B + u) = (2 * k + 2) * B + u := by
                    intro u
                    have : (2 * k + 2) * B = (2 * k + 1) * B + B := by
                      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega
                  rw [h2 x] at hx; rw [h2 y]
                  exact hv1_blk (2 * k + 2) (by omega) x y hxy hy hx
              apply applyCEs_sort2B_preserves_left_false B mergeNet hbm _ hmerge _ r hrB
              intro u hu
              have : 2 * q * B = (2 * k + 1) * B + B := by
                rw [show 2 * q = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
              exact hv1_L ((2 * k + 1) * B + u) (by omega)
        · -- `(2 * q + 2) * B ≤ w -> w < 2 * K * B -> v2 w = true`
          intro w hw1 hw2
          dsimp only [v2]
          by_cases hwtop : (2 * K - 1) * B ≤ w
          · rw [ho.2.2 w hwtop]
            have : (2 * q + 3) * B ≤ (2 * K - 1) * B := by
              -- Wait: if `q = K - 1`, then `(2q+2)*B = 2KB > w`, contradiction!
              have : q + 1 < K := by
                apply Classical.byContradiction
                intro hge
                have : 2 * K * B ≤ (2 * q + 2) * B := Nat.mul_le_mul_right B (by omega)
                omega
              exact Nat.mul_le_mul_right B (by omega)
            exact hv1_R w (by omega) hw2
          · have hlo : B ≤ w := by
              have : B ≤ (2 * q + 2) * B := Nat.le_mul_of_pos_left B (by omega)
              omega
            rcases decomp_oddPair hB hlo (Nat.lt_of_not_ge hwtop) with ⟨k, r, hk, hr, rfl⟩
            rw [ho.1 k r hk hr]
            by_cases hkq : q < k
            · apply applyCEs_all_true (2 * B) mergeNet hm.1 _ _ r hr
              intro u hu
              have h1 : (2 * q + 3) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
              have h2 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
              have h3 : (2 * k + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
              exact hv1_R ((2 * k + 1) * B + u) (by omega) (by omega)
            · have hkeq : k = q := by
                apply Classical.byContradiction
                intro hne
                have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
                have h2 : (2 * k + 3) * B ≤ (2 * q + 2) * B := Nat.mul_le_mul_right B (by omega)
                omega
              subst hkeq
              have hrB : B ≤ r := by
                have : (2 * q + 2) * B = (2 * q + 1) * B + B := by
                  rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                omega
              -- Odd pair `q` has left half `(2q+1)` all `true`, so after merging its right half `(2q+2)` is all `true`!
              have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) := by
                apply hm.2
                · exact hv1_blk (2 * q + 1) (by omega)
                · intro x y hxy hy hx
                  dsimp only at hx ⊢
                  have h2 : ∀ u, (2 * q + 1) * B + (B + u) = (2 * q + 2) * B + u := by
                    intro u
                    have : (2 * q + 2) * B = (2 * q + 1) * B + B := by
                      rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                    omega
                  rw [h2 x] at hx; rw [h2 y]
                  exact hv1_blk (2 * q + 2) (by omega) x y hxy hy hx
              have hcz : countZeros (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) ≤ B := by
                rw [countZeros_applyCEs (2 * B) mergeNet hbm _, ← countZerosRange_zero_eq,
                    show 2 * B = B + B by omega, countZerosRange_split, Nat.zero_add]
                have h1 : countZerosRange 0 B (fun u => v1 ((2 * q + 1) * B + u)) = 0 :=
                  (countZerosRange_eq_zero_iff 0 B _).mpr fun i hi => by simpa using hv1_b1 i hi
                have h2 := countZerosRange_le B B (fun u => v1 ((2 * q + 1) * B + u))
                omega
              rw [isSorted_iff_decide_countZeros (2 * B) _ hmerge r hr]
              simp [show countZeros (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) ≤ r by omega]
    · -- Case 2: `c = 2 * q + 1` (dirty blocks `2q+1, 2q+2, 2q+3`)
      let q := c / 2
      have hcq : c = 2 * q + 1 := by omega
      have hq : q < K := by omega
      -- After Layer 1: blocks `≤ 2q` all `false`, blocks `≥ 2q+4` all `true`.
      have hv1_L : ∀ w, w < (2 * q + 1) * B → v1 w = false := by
        intro w hw
        have hwK : w < 2 * K * B := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right B (by omega))
        rcases decomp_evenPair hB hwK with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        by_cases hkq : k < q
        · apply applyCEs_all_false (2 * B) sortNet hs.1 _ _ r hr
          intro u hu
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have h2 : 2 * (k + 1) * B ≤ c * B := Nat.mul_le_mul_right B (by omega)
          exact hL (2 * k * B + u) (by omega)
        · have hkeq : k = q := by
            apply Classical.byContradiction
            intro hne
            have : (2 * q + 1) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
            omega
          subst hkeq
          have hrB : r < B := by
            have : (2 * q + 1) * B = 2 * q * B + B := by rw [Nat.add_mul, Nat.one_mul]
            omega
          apply applyCEs_sort2B_preserves_left_false B sortNet hbs _ (hs.2 _) _ r hrB
          intro u hu
          have : c * B = 2 * q * B + B := by rw [hcq, Nat.add_mul, Nat.one_mul]
          exact hL (2 * q * B + u) (by omega)
      have hv1_R : ∀ w, (2 * q + 4) * B ≤ w → w < 2 * K * B → v1 w = true := by
        intro w hw1 hw2
        rcases decomp_evenPair hB hw2 with ⟨k, r, hk, hr, rfl⟩
        dsimp only [v1]
        rw [evenPairLayer_eval K B sortNet hbs v k r hk hr]
        have hkq : q + 2 ≤ k := by
          apply Classical.byContradiction
          intro hlt
          have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
          have h2 : 2 * (k + 1) * B ≤ (2 * q + 4) * B := Nat.mul_le_mul_right B (by omega)
          omega
        apply applyCEs_all_true (2 * B) sortNet hs.1 _ _ r hr
        intro u hu
        have hlo : (c + 3) * B ≤ 2 * k * B := Nat.mul_le_mul_right B (by omega)
        have h1 : 2 * k * B + 2 * B = 2 * (k + 1) * B := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.add_mul]
        have hhi : 2 * (k + 1) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
        exact hR (2 * k * B + u) (by omega) (by omega)
      by_cases hq1 : q + 1 < K
      · -- Even pair `(2q+2, 2q+3)` exists! Split on its zero count `z23`:
        let z23 := countZerosRange (2 * (q + 1) * B) (2 * B) v
        have hv1_pair : ∀ r, r < 2 * B → v1 (2 * (q + 1) * B + r) = decide (z23 ≤ r) := by
          intro r hr
          dsimp only [v1]
          rw [evenPairLayer_eval K B sortNet hbs v (q + 1) r hq1 hr]
          have h := isSorted_iff_decide_countZeros (2 * B) _ (hs.2 (fun u => v (2 * (q + 1) * B + u))) r hr
          rw [countZeros_applyCEs (2 * B) sortNet hbs _, ← countZerosRange_zero_eq, ← countZerosRange_shift] at h
          exact h
        by_cases hz : z23 ≤ B
        · -- Subcase 2a: block `2q+3` is all `true` in `v1` -> odd 2-bag `[2q+1, 2q+3)` on `v1`!
          apply finish_odd2_from_v1 q hv1_L
          intro w hw1 hw2
          by_cases hw3 : (2 * q + 4) * B ≤ w
          · exact hv1_R w hw3 hw2
          · have hr1 : B ≤ w - 2 * (q + 1) * B := by
              have : (2 * q + 3) * B = 2 * (q + 1) * B + B := by
                rw [show 2 * q + 3 = 2 * (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
              omega
            have hr2 : w - 2 * (q + 1) * B < 2 * B := by
              have : (2 * q + 4) * B = 2 * (q + 1) * B + 2 * B := by
                rw [show 2 * q + 4 = 2 * (q + 1) + 2 by omega, Nat.add_mul]
              omega
            have h1 := hv1_pair (w - 2 * (q + 1) * B) hr2
            rw [show 2 * (q + 1) * B + (w - 2 * (q + 1) * B) = w by omega] at h1
            rw [h1]; simp [show z23 ≤ w - 2 * (q + 1) * B by omega]
        · -- Subcase 2b: `B < z23` -> block `2q+2` is all `false` in `v1`!
          -- So Layer 2 makes block `2q+1` all `false` (and keeps blocks `≥ 2q+4` all `true`) -> even 2-bag `[2q+2, 2q+4)` on `v2`!
          have hv1_b2 : ∀ i, i < B → v1 ((2 * q + 2) * B + i) = false := by
            intro i hi
            have h1 := hv1_pair i (by omega)
            rw [show 2 * (q + 1) = 2 * q + 2 by omega] at h1
            rw [h1]; simp [show ¬ (z23 ≤ i) by omega]
          have ho := oddPairLayer_eval K B mergeNet hbm v1
          apply finish_even2 (q + 1)
          · -- `w < 2 * (q + 1) * B -> v2 w = false`
            intro w hw
            dsimp only [v2]
            by_cases hwB : w < B
            · rw [ho.2.1 w hwB]
              have : B ≤ (2 * q + 1) * B := Nat.le_mul_of_pos_left B (by omega)
              exact hv1_L w (by omega)
            · have hhi : w < (2 * K - 1) * B := by
                have : 2 * (q + 1) * B ≤ (2 * K - 1) * B := by
                  -- Wait: if `q + 1 = K - 1`, then `(2q+2)*B = (2K-2)*B < (2K-1)*B`!
                  exact Nat.mul_le_mul_right B (by omega)
                omega
              rcases decomp_oddPair hB (by omega) hhi with ⟨k, r, hk, hr, rfl⟩
              rw [ho.1 k r hk hr]
              by_cases hkq : k < q
              · apply applyCEs_all_false (2 * B) mergeNet hm.1 _ _ r hr
                intro u hu
                have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
                have h2 : (2 * k + 3) * B ≤ (2 * q + 1) * B := Nat.mul_le_mul_right B (by omega)
                exact hv1_L ((2 * k + 1) * B + u) (by omega)
              · have hkeq : k = q := by
                  apply Classical.byContradiction
                  intro hne
                  have : 2 * (q + 1) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
                  omega
                subst hkeq
                have hrB : r < B := by
                  have : 2 * (q + 1) * B = (2 * q + 1) * B + B := by
                    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  omega
                have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) := by
                  apply hm.2
                  · exact hv1_blk (2 * q + 1) (by omega)
                  · intro x y hxy hy hx
                    dsimp only at hx ⊢
                    have h2 : ∀ u, (2 * q + 1) * B + (B + u) = (2 * q + 2) * B + u := by
                      intro u
                      have : (2 * q + 2) * B = (2 * q + 1) * B + B := by
                        rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                      omega
                    rw [h2 x] at hx; rw [h2 y]
                    exact hv1_blk (2 * q + 2) (by omega) x y hxy hy hx
                have hcz : B ≤ countZeros (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) := by
                  rw [countZeros_applyCEs (2 * B) mergeNet hbm _, ← countZerosRange_zero_eq,
                      show 2 * B = B + B by omega, countZerosRange_split, Nat.zero_add]
                  have h1 : countOnesRange B B (fun u => v1 ((2 * q + 1) * B + u)) = 0 :=
                    (countOnesRange_eq_zero_iff B B _).mpr fun i hi => by
                      have heq2 : (2 * q + 1) * B + (B + i) = (2 * q + 2) * B + i := by
                        have : (2 * q + 2) * B = (2 * q + 1) * B + B := by
                          rw [show 2 * q + 2 = (2 * q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                        omega
                      rw [heq2]
                      exact hv1_b2 i hi
                  have h2 := countOnes_add_countZeros B B (fun u => v1 ((2 * q + 1) * B + u))
                  omega
                rw [isSorted_iff_decide_countZeros (2 * B) _ hmerge r (by omega)]
                simp [show ¬ (countZeros (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * q + 1) * B + u))) ≤ r) by omega]
          · -- `(2*(q+1)+2)*B ≤ w -> w < 2*K*B -> v2 w = true`
            intro w hw1 hw2
            dsimp only [v2]
            by_cases hwtop : (2 * K - 1) * B ≤ w
            · rw [ho.2.2 w hwtop]
              exact hv1_R w (by
                have : (2 * q + 4) * B = (2 * (q + 1) + 2) * B := by rw [show 2 * q + 4 = 2 * (q + 1) + 2 by omega]
                omega) hw2
            · have hlo : B ≤ w := by
                have : B ≤ (2 * (q + 1) + 2) * B := Nat.le_mul_of_pos_left B (by omega)
                omega
              rcases decomp_oddPair hB hlo (Nat.lt_of_not_ge hwtop) with ⟨k, r, hk, hr, rfl⟩
              rw [ho.1 k r hk hr]
              by_cases hkq : q + 1 < k
              · apply applyCEs_all_true (2 * B) mergeNet hm.1 _ _ r hr
                intro u hu
                have h1 : (2 * q + 4) * B ≤ (2 * k + 1) * B := Nat.mul_le_mul_right B (by omega)
                have h2 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
                have h3 : (2 * k + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
                exact hv1_R ((2 * k + 1) * B + u) (by omega) (by omega)
              · have hkeq : k = q + 1 := by
                  apply Classical.byContradiction
                  intro hne
                  have h1 : (2 * k + 1) * B + 2 * B = (2 * k + 3) * B := by rw [← Nat.add_mul]
                  have h2 : (2 * k + 3) * B ≤ (2 * (q + 1) + 2) * B := Nat.mul_le_mul_right B (by omega)
                  omega
                subst hkeq
                have hrB : B ≤ r := by
                  have : (2 * (q + 1) + 2) * B = (2 * (q + 1) + 1) * B + B := by
                    rw [show 2 * (q + 1) + 2 = (2 * (q + 1) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  omega
                have hmerge : IsSorted (2 * B) (applyCEs mergeNet (fun u => v1 ((2 * (q + 1) + 1) * B + u))) := by
                  apply hm.2
                  · exact hv1_blk (2 * (q + 1) + 1) (by omega)
                  · intro x y hxy hy hx
                    dsimp only at hx ⊢
                    have h2 : ∀ u, (2 * (q + 1) + 1) * B + (B + u) = (2 * (q + 1) + 2) * B + u := by
                      intro u
                      have : (2 * (q + 1) + 2) * B = (2 * (q + 1) + 1) * B + B := by
                        rw [show 2 * (q + 1) + 2 = (2 * (q + 1) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                      omega
                    rw [h2 x] at hx; rw [h2 y]
                    exact hv1_blk (2 * (q + 1) + 2) (by omega) x y hxy hy hx
                have hres := applyCEs_sort2B_preserves_right_true B mergeNet hbm _ hmerge (fun u hu => by
                  have h1 : (2 * q + 4) * B = (2 * (q + 1) + 1) * B + B := by
                    rw [show 2 * q + 4 = (2 * (q + 1) + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
                  have h2 : (2 * (q + 1) + 1) * B + 2 * B = (2 * (q + 1) + 3) * B := by rw [← Nat.add_mul]
                  have h3 : (2 * (q + 1) + 3) * B ≤ 2 * K * B := Nat.mul_le_mul_right B (by omega)
                  exact hv1_R ((2 * (q + 1) + 1) * B + (B + u)) (by omega) (by omega)) (r - B) (by omega)
                rwa [show B + (r - B) = r by omega] at hres
      · -- `q = K - 1`: only block `2K - 1` is dirty in `v1`, already sorted!
        have hv1_sorted : IsSorted (2 * K * B) v1 := by
          apply isSorted_of_oneBlock_sorted (2 * K * B) B (2 * q + 1) v1 hv1_L (hv1_blk (2 * q + 1) (by omega))
          intro w hw1 hw2
          have : 2 * K * B ≤ (2 * q + 1 + 1) * B := Nat.mul_le_mul_right B (by omega)
          omega
        exact applyCEs_preserves_isSorted (2 * K * B) _ (evenPairLayer_valid K B mergeNet hm.1) v2
          (applyCEs_preserves_isSorted (2 * K * B) _ (oddPairLayer_valid K B mergeNet hm.1) v1 hv1_sorted)

/-- Corollary: if all strays of `v` are confined to the 3 adjacent `B`-blocks around `b* = z / B`,
    then `brickFinishThreeBag` unconditionally sorts `v`. -/
theorem brickFinish_threeBag_around_zeroCut_sorts (K B : Nat) (hB : 0 < B)
    (sortNet mergeNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B) sortNet) (hm : IsMergerB B mergeNet)
    (v : Nat → Bool)
    (hL : ∀ w, w < (countZerosRange 0 (2 * K * B) v / B - 1) * B → v w = false)
    (hR : ∀ w, (countZerosRange 0 (2 * K * B) v / B + 2) * B ≤ w → w < 2 * K * B → v w = true) :
    IsSorted (2 * K * B) (applyCEs (brickFinishThreeBag K B sortNet mergeNet) v) := by
  let b := countZerosRange 0 (2 * K * B) v / B
  by_cases hb0 : b = 0
  · apply brickFinish_threeBag_sorts K B hB sortNet mergeNet hs hm v 0
    · intro w hw; omega
    · intro w hw1 hw2
      have hle : (b + 2) * B ≤ (0 + 3) * B := Nat.mul_le_mul_right B (by omega)
      have hw' : (countZerosRange 0 (2 * K * B) v / B + 2) * B ≤ w := Nat.le_trans hle hw1
      exact hR w hw' hw2
  · apply brickFinish_threeBag_sorts K B hB sortNet mergeNet hs hm v (b - 1)
    · exact hL
    · intro w hw1 hw2
      have hbpos : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have heq : (b - 1 + 3) * B = (b + 2) * B := congrArg (· * B) (by omega)
      rw [heq] at hw1
      exact hR w hw1 hw2

/-! ### Section 3: 1-Pass Final `Zig + Zag` Exact Finisher (`Sort_{2 B₀}`) -/

/-- Left-to-right `Zig` sweep of `sortNet` across adjacent block pairs `(i, i + 1)`
    for `i = 0, 1, ..., n - 1` (acting on `[0, (n + 1) * B₀)`). -/
def zigPairs (B0 : Nat) (sortNet : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => zigPairs B0 sortNet n ++ shiftNet (n * B0) sortNet

/-- Right-to-left `Zag` sweep of `sortNet` across adjacent block pairs `(i, i + 1)`
    for `i = n - 1` down to `0`. -/
def zagPairs (B0 : Nat) (sortNet : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => shiftNet (n * B0) sortNet ++ zagPairs B0 sortNet n

/-- Full `Zig` sweep over `K` blocks of size `B₀` (`K - 1` adjacent `Sort_{2 B₀}` calls). -/
def zigSweep (K B0 : Nat) (sortNet : List (Nat × Nat)) : List (Nat × Nat) :=
  zigPairs B0 sortNet (K - 1)

/-- Full `Zag` sweep over `K` blocks of size `B₀` (`K - 1` adjacent `Sort_{2 B₀}` calls). -/
def zagSweep (K B0 : Nat) (sortNet : List (Nat × Nat)) : List (Nat × Nat) :=
  zagPairs B0 sortNet (K - 1)

/-- 1-pass final `Zig + Zag` exact finisher on `K * B₀` wires. -/
def finalZigZagFinisher (K B0 : Nat) (sortNet : List (Nat × Nat)) : List (Nat × Nat) :=
  zigSweep K B0 sortNet ++ zagSweep K B0 sortNet

theorem zigPairs_length (B0 : Nat) (sortNet : List (Nat × Nat)) (n : Nat) :
    (zigPairs B0 sortNet n).length = n * sortNet.length := by
  induction n with
  | zero => simp [zigPairs]
  | succ m ih => simp [zigPairs, ih, shiftNet_length, Nat.succ_mul]

theorem zagPairs_length (B0 : Nat) (sortNet : List (Nat × Nat)) (n : Nat) :
    (zagPairs B0 sortNet n).length = n * sortNet.length := by
  induction n with
  | zero => simp [zagPairs]
  | succ m ih => simp [zagPairs, ih, shiftNet_length, Nat.succ_mul, Nat.add_comm]

theorem finalZigZagFinisher_length (K B0 : Nat) (sortNet : List (Nat × Nat)) :
    (finalZigZagFinisher K B0 sortNet).length = 2 * (K - 1) * sortNet.length := by
  simp only [finalZigZagFinisher, zigSweep, zagSweep, List.length_append, zigPairs_length, zagPairs_length]
  rw [show 2 * (K - 1) = (K - 1) + (K - 1) by omega, Nat.add_mul]

theorem zigPairs_valid (K B0 n : Nat) (hn : n ≤ K - 1) (sortNet : List (Nat × Nat))
    (hstd : ∀ g ∈ sortNet, g.1 < g.2 ∧ g.2 < 2 * B0) :
    ∀ g ∈ zigPairs B0 sortNet n, g.1 < g.2 ∧ g.2 < K * B0 := by
  induction n with
  | zero => intro g hg; nomatch hg
  | succ m ih =>
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact ih (by omega) g h1
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      have hpv := hstd p hp
      have h1 : m * B0 + 2 * B0 = (m + 2) * B0 := by rw [← Nat.add_mul]
      have h2 : (m + 2) * B0 ≤ K * B0 := Nat.mul_le_mul_right B0 (by omega)
      dsimp only; omega

theorem zagPairs_valid (K B0 n : Nat) (hn : n ≤ K - 1) (sortNet : List (Nat × Nat))
    (hstd : ∀ g ∈ sortNet, g.1 < g.2 ∧ g.2 < 2 * B0) :
    ∀ g ∈ zagPairs B0 sortNet n, g.1 < g.2 ∧ g.2 < K * B0 := by
  induction n with
  | zero => intro g hg; nomatch hg
  | succ m ih =>
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      have hpv := hstd p hp
      have h1 : m * B0 + 2 * B0 = (m + 2) * B0 := by rw [← Nat.add_mul]
      have h2 : (m + 2) * B0 ≤ K * B0 := Nat.mul_le_mul_right B0 (by omega)
      dsimp only; omega
    · exact ih (by omega) g h2

theorem finalZigZagFinisher_valid (K B0 : Nat) (sortNet : List (Nat × Nat))
    (hstd : ∀ g ∈ sortNet, g.1 < g.2 ∧ g.2 < 2 * B0) :
    ∀ g ∈ finalZigZagFinisher K B0 sortNet, g.1 < g.2 ∧ g.2 < K * B0 := by
  intro g hg
  rcases List.mem_append.mp hg with h1 | h2
  · exact zigPairs_valid K B0 (K - 1) (Nat.le_refl _) sortNet hstd g h1
  · exact zagPairs_valid K B0 (K - 1) (Nat.le_refl _) sortNet hstd g h2

/-- Range of consecutive `Zig` pairs starting at block `a` for `len` steps:
    `shiftNet (a * B0) ++ ... ++ shiftNet ((a + len - 1) * B0)`. -/
private def zigRange (B0 : Nat) (sortNet : List (Nat × Nat)) (a : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 => zigRange B0 sortNet a len ++ shiftNet ((a + len) * B0) sortNet

/-- Range of consecutive `Zag` pairs from `(a + len - 1)` down to `a`. -/
private def zagRange (B0 : Nat) (sortNet : List (Nat × Nat)) (a : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 => shiftNet ((a + len) * B0) sortNet ++ zagRange B0 sortNet a len

private theorem zigRange_zero_eq (B0 : Nat) (sortNet : List (Nat × Nat)) (n : Nat) :
    zigRange B0 sortNet 0 n = zigPairs B0 sortNet n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [zigRange, zigPairs, ih]

private theorem zagRange_zero_eq (B0 : Nat) (sortNet : List (Nat × Nat)) (n : Nat) :
    zagRange B0 sortNet 0 n = zagPairs B0 sortNet n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [zagRange, zagPairs, ih]

private theorem zigRange_split (B0 : Nat) (sortNet : List (Nat × Nat)) (a m n : Nat) :
    zigRange B0 sortNet a (m + n) = zigRange B0 sortNet a m ++ zigRange B0 sortNet (a + m) n := by
  induction n with
  | zero => simp [zigRange]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [zigRange, ih, List.append_assoc, Nat.add_assoc]

private theorem zagRange_split (B0 : Nat) (sortNet : List (Nat × Nat)) (a m n : Nat) :
    zagRange B0 sortNet a (m + n) = zagRange B0 sortNet (a + m) n ++ zagRange B0 sortNet a m := by
  induction n with
  | zero => simp [zagRange]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [zagRange, ih, List.append_assoc, Nat.add_assoc]

private theorem zigRange_bounds (B0 a len : Nat) (sortNet : List (Nat × Nat))
    (hb : ∀ g ∈ sortNet, g.1 < 2 * B0 ∧ g.2 < 2 * B0) :
    ∀ g ∈ zigRange B0 sortNet a len,
      a * B0 ≤ g.1 ∧ g.1 < (a + len + 1) * B0 ∧ a * B0 ≤ g.2 ∧ g.2 < (a + len + 1) * B0 := by
  induction len with
  | zero => intro g hg; nomatch hg
  | succ k ih =>
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · have hp := ih g h1
      have hle : (a + k + 1) * B0 ≤ (a + (k + 1) + 1) * B0 := Nat.mul_le_mul_right B0 (by omega)
      omega
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      have hpv := hb p hp
      have hlo : a * B0 ≤ (a + k) * B0 := Nat.mul_le_mul_right B0 (by omega)
      have hhi : (a + k) * B0 + 2 * B0 = (a + (k + 1) + 1) * B0 := by
        rw [← Nat.add_mul, show a + k + 2 = a + (k + 1) + 1 by omega]
      dsimp only; omega

private theorem zagRange_bounds (B0 a len : Nat) (sortNet : List (Nat × Nat))
    (hb : ∀ g ∈ sortNet, g.1 < 2 * B0 ∧ g.2 < 2 * B0) :
    ∀ g ∈ zagRange B0 sortNet a len,
      a * B0 ≤ g.1 ∧ g.1 < (a + len + 1) * B0 ∧ a * B0 ≤ g.2 ∧ g.2 < (a + len + 1) * B0 := by
  induction len with
  | zero => intro g hg; nomatch hg
  | succ k ih =>
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
      have hpv := hb p hp
      have hlo : a * B0 ≤ (a + k) * B0 := Nat.mul_le_mul_right B0 (by omega)
      have hhi : (a + k) * B0 + 2 * B0 = (a + (k + 1) + 1) * B0 := by
        rw [← Nat.add_mul, show a + k + 2 = a + (k + 1) + 1 by omega]
      dsimp only; omega
    · have hp := ih g h2
      have hle : (a + k + 1) * B0 ≤ (a + (k + 1) + 1) * B0 := Nat.mul_le_mul_right B0 (by omega)
      omega

private theorem applyCEs_outside_range (lo hi : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < hi ∧ lo ≤ g.2 ∧ g.2 < hi) (v : Nat → Bool) :
    ∀ w, (w < lo ∨ hi ≤ w) → applyCEs net v w = v w := by
  induction net generalizing v with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro w hw
    have hg := hb g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) _ w hw]
    unfold applyCE
    have h1 : w ≠ g.1 := by omega
    have h2 : w ≠ g.2 := by omega
    simp [h1, h2]

private theorem countZerosRange_range_pres (lo len : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, lo ≤ g.1 ∧ g.1 < lo + len ∧ lo ≤ g.2 ∧ g.2 < lo + len) (v : Nat → Bool) :
    countZerosRange lo len (applyCEs net v) = countZerosRange lo len v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    -- Relate `applyCE g.1 g.2 v` on `[lo, lo + len)` to `applyCE (g.1 - lo) (g.2 - lo)` on `[0, len)`
    have hstep : ∀ i, i < len → applyCE g.1 g.2 v (lo + i) =
        applyCE (g.1 - lo) (g.2 - lo) (fun k => v (lo + k)) i := by
      intro i hi; unfold applyCE; dsimp only
      have h1 : (lo + i = g.1) ↔ (i = g.1 - lo) := by omega
      have h2 : (lo + i = g.2) ↔ (i = g.2 - lo) := by omega
      rw [show lo + (g.1 - lo) = g.1 by omega, show lo + (g.2 - lo) = g.2 by omega]
      by_cases ha : lo + i = g.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true (h1.mp ha))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false fun h => ha (h1.mpr h))]
        by_cases hbb : lo + i = g.2
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbb), ite_eq_left_of_eq_true _ _ (eq_true (h2.mp hbb))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbb), ite_eq_right_of_eq_false _ _ (eq_false fun h => hbb (h2.mpr h))]
    have hcongr : countZerosRange lo len (applyCE g.1 g.2 v) =
        countZerosRange 0 len (applyCE (g.1 - lo) (g.2 - lo) (fun k => v (lo + k))) := by
      unfold countZerosRange
      exact PeriodicMerge.sumRange_congr fun i hi => by rw [Nat.zero_add, hstep i hi]
    rw [hcongr, countZerosRange_zero_eq,
        countZeros_applyCE len (g.1 - lo) (g.2 - lo) (by omega) (by omega),
        ← countZerosRange_zero_eq, ← countZerosRange_shift]

/-- **Core Lemma 1 (Zig Prefix Sweep):** If `countOnesRange 0 (m * B0) v ≤ B0`, then
    running `zigPairs B0 sortNet (m - 1)` leaves blocks `0 .. m - 2` ALL `false`,
    concentrates all `O` ones into block `m - 1`, and leaves wires `≥ m * B0` untouched. -/
private theorem zigPairs_prefix_sweep (B0 : Nat) (sortNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B0) sortNet) :
    ∀ (m : Nat) (v : Nat → Bool), 1 ≤ m → countOnesRange 0 (m * B0) v ≤ B0 →
      let v' := applyCEs (zigPairs B0 sortNet (m - 1)) v
      (∀ w, w < (m - 1) * B0 → v' w = false) ∧
      countOnesRange ((m - 1) * B0) B0 v' = countOnesRange 0 (m * B0) v ∧
      (∀ w, m * B0 ≤ w → v' w = v w) := by
  have hb : ∀ g ∈ sortNet, g.1 < 2 * B0 ∧ g.2 < 2 * B0 :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ k ih =>
    intro v _ hones
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, zigPairs, applyCEs, Nat.zero_mul, Nat.one_mul]
      exact ⟨(fun _ hw => nomatch hw), trivial, fun _ _ => trivial⟩
    | succ r =>
      -- `m = r + 2`, so `m - 1 = r + 1`. Split `zigPairs (r + 1) = zigPairs r ++ shiftNet (r * B0) sortNet`!
      have hr1 : 1 ≤ r + 1 := by omega
      have hsplit : countOnesRange 0 ((r + 2) * B0) v =
          countOnesRange 0 ((r + 1) * B0) v + countOnesRange ((r + 1) * B0) B0 v := by
        rw [show (r + 2) * B0 = (r + 1) * B0 + B0 by rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul],
            countOnesRange_split, Nat.zero_add]
      have hih := ih v hr1 (by change countOnesRange 0 ((r + 2) * B0) v ≤ B0 at hones; omega)
      simp only [show r + 1 + 1 - 1 = r + 1 by omega, zigPairs, applyCEs_append]
      let v1 := applyCEs (zigPairs B0 sortNet r) v
      let v2 := applyCEs (shiftNet (r * B0) sortNet) v1
      have hstep := applyCEs_shiftNet (r * B0) (2 * B0) sortNet hb v1
      -- Total ones in `[r * B0, (r + 2) * B0)` on `v1` equals `countOnesRange 0 ((r + 2) * B0) v ≤ B0`!
      have hv1_r1 : countOnesRange ((r + 1) * B0) B0 v1 = countOnesRange ((r + 1) * B0) B0 v :=
        countOnesRange_congr fun i _ => hih.2.2 _ (Nat.le_add_right _ _)
      have hv1_pair_ones : countOnesRange (r * B0) (2 * B0) v1 = countOnesRange 0 ((r + 2) * B0) v := by
        rw [show 2 * B0 = B0 + B0 by omega, countOnesRange_split,
            show r * B0 + B0 = (r + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
        have h1 : countOnesRange (r * B0) B0 v1 = countOnesRange 0 ((r + 1) * B0) v := hih.2.1
        omega
      have hv1_pair_zeros : B0 ≤ countZerosRange (r * B0) (2 * B0) v1 := by
        have := countOnes_add_countZeros (r * B0) (2 * B0) v1
        change countOnesRange 0 ((r + 2) * B0) v ≤ B0 at hones
        omega
      have hv2_sorted := applyCEs_shiftNet_sorted (r * B0) (2 * B0) sortNet hs v1
      have hv2_pair_ones : countOnesRange (r * B0) (2 * B0) v2 = countOnesRange 0 ((r + 2) * B0) v := by
        dsimp only [v2]
        rw [countOnesRange_shiftNet_pres (r * B0) (2 * B0) sortNet hb v1, hv1_pair_ones]
      have hv2_r_false : ∀ i, i < B0 → v2 (r * B0 + i) = false := by
        intro i hi
        dsimp only [v2]
        rw [hv2_sorted i (by omega)]
        simp [show ¬ (countZerosRange (r * B0) (2 * B0) v1 ≤ i) by omega]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        by_cases hwr : w < r * B0
        · rw [hstep.2 w (Or.inl hwr)]; exact hih.1 w hwr
        · have hi : w - r * B0 < B0 := by
            have : (r + 1) * B0 = r * B0 + B0 := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have := hv2_r_false (w - r * B0) hi
          rwa [show r * B0 + (w - r * B0) = w by omega] at this
      · have hzero : countOnesRange (r * B0) B0 v2 = 0 :=
          (countOnesRange_eq_zero_iff (r * B0) B0 v2).mpr hv2_r_false
        rw [show 2 * B0 = B0 + B0 by omega, countOnesRange_split,
            show r * B0 + B0 = (r + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]] at hv2_pair_ones
        change countOnesRange ((r + 1) * B0) B0 v2 = countOnesRange 0 ((r + 2) * B0) v
        omega
      · intro w hw
        change (r + 2) * B0 ≤ w at hw
        have hhi : r * B0 + 2 * B0 ≤ w := by
          have : r * B0 + 2 * B0 = (r + 2) * B0 := by rw [← Nat.add_mul]
          omega
        rw [hstep.2 w (Or.inr hhi)]
        have : (r + 1) * B0 ≤ (r + 2) * B0 := Nat.mul_le_mul_right B0 (by omega)
        exact hih.2.2 w (by omega)

/-- **Core Lemma 2 (Zag Suffix Sweep):** If `countZerosRange (a * B0) (m * B0) v ≤ B0` (`m ≥ 1`),
    then running `zagRange B0 sortNet a (m - 1)` leaves blocks `a + 1 .. a + m - 1` ALL `true`,
    keeps block `a` sorted (if `m ≥ 2`), and leaves wires outside `[a * B0, (a + m) * B0)` untouched. -/
private theorem zagRange_suffix_sweep (B0 : Nat) (sortNet : List (Nat × Nat))
    (hs : IsSortingNet (2 * B0) sortNet) :
    ∀ (m a : Nat) (v : Nat → Bool), 1 ≤ m → countZerosRange (a * B0) (m * B0) v ≤ B0 →
      let v' := applyCEs (zagRange B0 sortNet a (m - 1)) v
      (∀ w, (a + 1) * B0 ≤ w → w < (a + m) * B0 → v' w = true) ∧
      countZerosRange (a * B0) B0 v' = countZerosRange (a * B0) (m * B0) v ∧
      (2 ≤ m → IsSorted B0 (fun i => v' (a * B0 + i))) ∧
      (∀ w, (w < a * B0 ∨ (a + m) * B0 ≤ w) → v' w = v w) := by
  have hb : ∀ g ∈ sortNet, g.1 < 2 * B0 ∧ g.2 < 2 * B0 :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro a v _ hzeros
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, zagRange, applyCEs, Nat.one_mul]
      exact ⟨(fun _ h1 h2 => by omega), trivial, (fun h => by omega), fun _ _ => trivial⟩
    | succ r =>
      -- `m = r + 2`, `m - 1 = r + 1`. Split `zagRange a (r + 1) = zagRange (a + 1) r ++ shiftNet (a * B0) sortNet`!
      have hsplit_net : zagRange B0 sortNet a (r + 1) =
          zagRange B0 sortNet (a + 1) r ++ shiftNet (a * B0) sortNet := by
        have h := zagRange_split B0 sortNet a 1 r
        rw [show 1 + r = r + 1 by omega] at h
        simpa [zagRange] using h
      have hsplit_z : countZerosRange (a * B0) ((r + 2) * B0) v =
          countZerosRange (a * B0) B0 v + countZerosRange ((a + 1) * B0) ((r + 1) * B0) v := by
        rw [show (r + 2) * B0 = B0 + (r + 1) * B0 by rw [show r + 2 = 1 + (r + 1) by omega, Nat.add_mul, Nat.one_mul],
            countZerosRange_split, show a * B0 + B0 = (a + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
      have hih := ih (a + 1) v (by omega) (by change countZerosRange (a * B0) ((r + 2) * B0) v ≤ B0 at hzeros; omega)
      simp only [show r + 1 + 1 - 1 = r + 1 by omega, hsplit_net, applyCEs_append]
      let v1 := applyCEs (zagRange B0 sortNet (a + 1) r) v
      let v2 := applyCEs (shiftNet (a * B0) sortNet) v1
      have hstep := applyCEs_shiftNet (a * B0) (2 * B0) sortNet hb v1
      have hv1_a : countZerosRange (a * B0) B0 v1 = countZerosRange (a * B0) B0 v :=
        countZerosRange_congr fun i hi => hih.2.2.2 (a * B0 + i) (Or.inl (by
          have : (a + 1) * B0 = a * B0 + B0 := by rw [Nat.add_mul, Nat.one_mul]
          omega))
      have hv1_pair_z : countZerosRange (a * B0) (2 * B0) v1 = countZerosRange (a * B0) ((r + 2) * B0) v := by
        rw [show 2 * B0 = B0 + B0 by omega, countZerosRange_split,
            show a * B0 + B0 = (a + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
        have h1 : countZerosRange ((a + 1) * B0) B0 v1 = countZerosRange ((a + 1) * B0) ((r + 1) * B0) v := hih.2.1
        omega
      have hv2_sorted := applyCEs_shiftNet_sorted (a * B0) (2 * B0) sortNet hs v1
      have hv2_pair_z : countZerosRange (a * B0) (2 * B0) v2 = countZerosRange (a * B0) ((r + 2) * B0) v := by
        dsimp only [v2]
        rw [countZerosRange_shiftNet_pres (a * B0) (2 * B0) sortNet hb v1, hv1_pair_z]
      have hv2_a1_true : ∀ i, i < B0 → v2 ((a + 1) * B0 + i) = true := by
        intro i hi
        dsimp only [v2]
        rw [show (a + 1) * B0 + i = a * B0 + (B0 + i) by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]]
        rw [hv2_sorted (B0 + i) (by omega)]
        change countZerosRange (a * B0) ((r + 2) * B0) v ≤ B0 at hzeros
        simp [show countZerosRange (a * B0) (2 * B0) v1 ≤ B0 + i by omega]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w hw1 hw2
        change w < (a + (r + 2)) * B0 at hw2
        by_cases hwa2 : w < (a + 2) * B0
        · have hi : w - (a + 1) * B0 < B0 := by
            have : (a + 2) * B0 = (a + 1) * B0 + B0 := by rw [show a + 2 = (a + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          have := hv2_a1_true (w - (a + 1) * B0) hi
          rwa [show (a + 1) * B0 + (w - (a + 1) * B0) = w by omega] at this
        · have hhi : a * B0 + 2 * B0 ≤ w := by
            have : a * B0 + 2 * B0 = (a + 2) * B0 := by rw [← Nat.add_mul]
            omega
          rw [hstep.2 w (Or.inr hhi)]
          exact hih.1 w (by
            have : (a + 1 + 1) * B0 = (a + 2) * B0 := by rw [show a + 1 + 1 = a + 2 by omega]
            omega) (by
            have : (a + 1 + (r + 1)) * B0 = (a + (r + 2)) * B0 := by rw [show a + 1 + (r + 1) = a + (r + 2) by omega]
            omega)
      · have hzero : countZerosRange ((a + 1) * B0) B0 v2 = 0 :=
          (countZerosRange_eq_zero_iff ((a + 1) * B0) B0 v2).mpr hv2_a1_true
        rw [show 2 * B0 = B0 + B0 by omega, countZerosRange_split,
            show a * B0 + B0 = (a + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]] at hv2_pair_z
        change countZerosRange (a * B0) B0 v2 = countZerosRange (a * B0) ((r + 2) * B0) v
        omega
      · intro _ i j hij hj hi
        dsimp only at hi ⊢
        rw [hv2_sorted i (by omega)] at hi
        rw [hv2_sorted j (by omega)]
        simp only [decide_eq_true_eq] at hi ⊢; omega
      · intro w hw
        rcases hw with hlo | hhi
        · rw [hstep.2 w (Or.inl hlo)]
          have : a * B0 ≤ (a + 1) * B0 := Nat.mul_le_mul_right B0 (by omega)
          exact hih.2.2.2 w (Or.inl (by omega))
        · change (a + (r + 2)) * B0 ≤ w at hhi
          have hhi1 : a * B0 + 2 * B0 ≤ w := by
            have : a * B0 + 2 * B0 = (a + 2) * B0 := by rw [← Nat.add_mul]
            have : (a + 2) * B0 ≤ (a + (r + 2)) * B0 := Nat.mul_le_mul_right B0 (by omega)
            omega
          rw [hstep.2 w (Or.inr hhi1)]
          exact hih.2.2.2 w (Or.inr (by
            have : (a + 1 + (r + 1)) * B0 = (a + (r + 2)) * B0 := by rw [show a + 1 + (r + 1) = a + (r + 2) by omega]
            omega))

/-- **Theorem 2A (Final 1-Pass `Zig + Zag` Exact Finisher):**
    Suppose `N = K * B₀` (`K ≥ 2`, `B₀ ≥ 1`) and `v` has a block index `q < K` such that:
    - total ones strictly left of block `q` (`[0, q * B₀)`) is `≤ B₀`, and
    - total zeros strictly right of block `q` (`[(q + 1) * B₀, K * B₀)`) is `≤ B₀`.
    Then ONE `Zig` sweep followed by ONE `Zag` sweep of exact `Sort_{2 B₀}` unconditionally
    sorts all `K * B₀` wires! -/
theorem final_zigzag_finisher_sorts (K B0 : Nat) (hK : 2 ≤ K) (_hB : 0 < B0)
    (sortNet : List (Nat × Nat)) (hs : IsSortingNet (2 * B0) sortNet)
    (v : Nat → Bool) (q : Nat) (hq : q < K)
    (hL : countOnesRange 0 (q * B0) v ≤ B0)
    (hR : countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) v ≤ B0) :
    IsSorted (K * B0) (applyCEs (finalZigZagFinisher K B0 sortNet) v) := by
  have hb : ∀ g ∈ sortNet, g.1 < 2 * B0 ∧ g.2 < 2 * B0 :=
    fun g hg => ⟨Nat.lt_trans (hs.1 g hg).1 (hs.1 g hg).2, (hs.1 g hg).2⟩
  unfold finalZigZagFinisher zigSweep zagSweep
  rw [applyCEs_append]
  -- Case 1: `q = K - 1` (then `Z_right = 0`, so `Zig` alone already sorts the entire array!)
  by_cases hqlast : q = K - 1
  · subst hqlast
    have hzig_split : zigPairs B0 sortNet (K - 1) =
        zigPairs B0 sortNet (K - 2) ++ shiftNet ((K - 2) * B0) sortNet := by
      cases K with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => omega
        | succ r => rfl
    rw [hzig_split, applyCEs_append]
    have hpref := zigPairs_prefix_sweep B0 sortNet hs (K - 1) v (by omega) hL
    have hpre_eq : K - 1 - 1 = K - 2 := by omega
    rw [hpre_eq] at hpref
    let v1 := applyCEs (zigPairs B0 sortNet (K - 2)) v
    let v2 := applyCEs (shiftNet ((K - 2) * B0) sortNet) v1
    have hv2_sorted : IsSorted (K * B0) v2 := by
      apply isSorted_of_twoBlock_sorted (K * B0) B0 (K - 2) v2
      · intro w hw
        have hstep := applyCEs_shiftNet ((K - 2) * B0) (2 * B0) sortNet hb v1
        dsimp only [v2]
        rw [hstep.2 w (Or.inl hw)]
        exact hpref.1 w hw
      · exact (shiftNet_sort2B_halves ((K - 2) * B0) B0 sortNet hs v1).2.2.2.2
      · intro w hw1 hw2
        have : (K - 2 + 2) * B0 = K * B0 := by rw [show K - 2 + 2 = K by omega]
        omega
    exact applyCEs_preserves_isSorted (K * B0) _ (zagPairs_valid K B0 (K - 1) (Nat.le_refl _) sortNet hs.1) v2 hv2_sorted
  · -- Case 2: `q < K - 1`
    have hq1 : q + 1 < K := by omega
    -- Subcase 2A: `q = 0` (then `O_left = 0`, `Zig` starts directly at pair `0`!)
    -- Subcase 2B: `q ≥ 1` (split `Zig` at `q - 1`, `q - 1` step, then `q .. K - 2`).
    -- We unify both via a helper: after `Zig`, EITHER
    --   (A) blocks `< q` are all `false`, and total zeros in `[(q + 1) * B0, K * B0)` is `≤ B0`, OR
    --   (B) `q ≥ 1`, blocks `< q - 1` are all `false`, block `q - 1` is sorted, and total zeros in `[q * B0, K * B0)` is `≤ B0`!
    -- Even better, let's establish (A) or (B) directly!
    let vZig := applyCEs (zigPairs B0 sortNet (K - 1)) v
    -- Helper to finish `Zag` from State (A): blocks `< q` all `false`, `countZerosRange ((q+1)*B0) ((K-(q+1))*B0) vZig ≤ B0`!
    have finish_A : (∀ w, w < q * B0 → vZig w = false) →
        countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) vZig ≤ B0 →
        IsSorted (K * B0) (applyCEs (zagPairs B0 sortNet (K - 1)) vZig) := by
      intro hA_L hA_R
      -- Split `zagPairs (K - 1)` into:
      --   (1) `zagRange (q + 1) (K - 1 - (q + 1))`  [sweeps blocks `q + 1 .. K - 1`],
      --   (2) `shiftNet (q * B0) sortNet`           [sorts `(q, q + 1)`],
      --   (3) `zagPairs q`                           [preserves already globally sorted vector]!
      have hzag_split : zagPairs B0 sortNet (K - 1) =
          zagRange B0 sortNet (q + 1) (K - 1 - (q + 1)) ++ shiftNet (q * B0) sortNet ++ zagPairs B0 sortNet q := by
        rw [← zagRange_zero_eq, ← zagRange_zero_eq]
        have h1 := zagRange_split B0 sortNet 0 (q + 1) (K - 1 - (q + 1))
        rw [show q + 1 + (K - 1 - (q + 1)) = K - 1 by omega, Nat.zero_add] at h1
        rw [h1]
        have h2 := zagRange_split B0 sortNet 0 q 1
        rw [Nat.zero_add] at h2
        rw [h2]; simp [zagRange, List.append_assoc]
      rw [hzag_split, applyCEs_append, applyCEs_append]
      let u1 := applyCEs (zagRange B0 sortNet (q + 1) (K - 1 - (q + 1))) vZig
      let u2 := applyCEs (shiftNet (q * B0) sortNet) u1
      have hsuf := zagRange_suffix_sweep B0 sortNet hs (K - (q + 1)) (q + 1) vZig (by omega) hA_R
      have heq_m : K - (q + 1) - 1 = K - 1 - (q + 1) := by omega
      rw [heq_m] at hsuf
      have hu2_sorted : IsSorted (K * B0) u2 := by
        apply isSorted_of_twoBlock_sorted (K * B0) B0 q u2
        · intro w hw
          have hstep := applyCEs_shiftNet (q * B0) (2 * B0) sortNet hb u1
          dsimp only [u2]
          rw [hstep.2 w (Or.inl hw)]
          have hle : q * B0 ≤ (q + 1) * B0 := Nat.mul_le_mul_right B0 (by omega)
          dsimp only [u1]
          rw [hsuf.2.2.2 w (Or.inl (by omega))]
          exact hA_L w hw
        · exact (shiftNet_sort2B_halves (q * B0) B0 sortNet hs u1).2.2.2.2
        · intro w hw1 hw2
          have hstep := applyCEs_shiftNet (q * B0) (2 * B0) sortNet hb u1
          have hhi : q * B0 + 2 * B0 ≤ w := by
            have : q * B0 + 2 * B0 = (q + 2) * B0 := by rw [← Nat.add_mul]
            omega
          dsimp only [u2]
          rw [hstep.2 w (Or.inr hhi)]
          exact hsuf.1 w (by
            have : (q + 1 + 1) * B0 = (q + 2) * B0 := by rw [show q + 1 + 1 = q + 2 by omega]
            omega) (by
            have : (q + 1 + (K - (q + 1))) * B0 = K * B0 := by rw [show q + 1 + (K - (q + 1)) = K by omega]
            omega)
      exact applyCEs_preserves_isSorted (K * B0) _ (zagPairs_valid K B0 q (by omega) sortNet hs.1) u2 hu2_sorted

    -- Helper to finish `Zag` from State (B): `1 ≤ q`, blocks `< q - 1` all `false`,
    -- `countZerosRange (q * B0) ((K - q) * B0) vZig ≤ B0`!
    have finish_B : 1 ≤ q → (∀ w, w < (q - 1) * B0 → vZig w = false) →
        countZerosRange (q * B0) ((K - q) * B0) vZig ≤ B0 →
        IsSorted (K * B0) (applyCEs (zagPairs B0 sortNet (K - 1)) vZig) := by
      intro hqpos hB_L hB_R
      have hzag_split : zagPairs B0 sortNet (K - 1) =
          zagRange B0 sortNet q (K - 1 - q) ++ shiftNet ((q - 1) * B0) sortNet ++ zagPairs B0 sortNet (q - 1) := by
        rw [← zagRange_zero_eq, ← zagRange_zero_eq]
        have h1 := zagRange_split B0 sortNet 0 q (K - 1 - q)
        rw [show q + (K - 1 - q) = K - 1 by omega, Nat.zero_add] at h1
        rw [h1]
        have h2 := zagRange_split B0 sortNet 0 (q - 1) 1
        rw [show q - 1 + 1 = q by omega, Nat.zero_add] at h2
        rw [h2]; simp [zagRange, List.append_assoc]
      rw [hzag_split, applyCEs_append, applyCEs_append]
      let u1 := applyCEs (zagRange B0 sortNet q (K - 1 - q)) vZig
      let u2 := applyCEs (shiftNet ((q - 1) * B0) sortNet) u1
      have hsuf := zagRange_suffix_sweep B0 sortNet hs (K - q) q vZig (by omega) hB_R
      have heq_m : K - q - 1 = K - 1 - q := by omega
      rw [heq_m] at hsuf
      have hu2_sorted : IsSorted (K * B0) u2 := by
        apply isSorted_of_twoBlock_sorted (K * B0) B0 (q - 1) u2
        · intro w hw
          have hstep := applyCEs_shiftNet ((q - 1) * B0) (2 * B0) sortNet hb u1
          dsimp only [u2]
          rw [hstep.2 w (Or.inl hw)]
          have hle : (q - 1) * B0 ≤ q * B0 := Nat.mul_le_mul_right B0 (by omega)
          dsimp only [u1]
          rw [hsuf.2.2.2 w (Or.inl (by omega))]
          exact hB_L w hw
        · exact (shiftNet_sort2B_halves ((q - 1) * B0) B0 sortNet hs u1).2.2.2.2
        · intro w hw1 hw2
          have hstep := applyCEs_shiftNet ((q - 1) * B0) (2 * B0) sortNet hb u1
          have hhi : (q - 1) * B0 + 2 * B0 ≤ w := by
            have : (q - 1) * B0 + 2 * B0 = (q - 1 + 2) * B0 := by rw [← Nat.add_mul]
            omega
          dsimp only [u2]
          rw [hstep.2 w (Or.inr hhi)]
          exact hsuf.1 w (by
            have : (q + 1) * B0 = (q - 1 + 2) * B0 := by rw [show q + 1 = q - 1 + 2 by omega]
            omega) (by
            have : (q + (K - q)) * B0 = K * B0 := by rw [show q + (K - q) = K by omega]
            omega)
      exact applyCEs_preserves_isSorted (K * B0) _ (zagPairs_valid K B0 (q - 1) (by omega) sortNet hs.1) u2 hu2_sorted

    -- Helper for Part 1b of `Zig`: running `zigRange q (K - 1 - q)` on any `w0` keeps
    -- wires `< q * B0` unchanged AND cannot increase `countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0)`!
    have part1b_monotone : ∀ w0 : Nat → Bool,
        let w1 := applyCEs (zigRange B0 sortNet q (K - 1 - q)) w0
        (∀ w, w < q * B0 → w1 w = w0 w) ∧
        countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w1 ≤
          countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w0 ∧
        countZerosRange (q * B0) ((K - q) * B0) w1 = countZerosRange (q * B0) ((K - q) * B0) w0 := by
      intro w0
      have hsplit1b : zigRange B0 sortNet q (K - 1 - q) =
          shiftNet (q * B0) sortNet ++ zigRange B0 sortNet (q + 1) (K - 1 - (q + 1)) := by
        have h := zigRange_split B0 sortNet q 1 (K - 1 - (q + 1))
        rw [show 1 + (K - 1 - (q + 1)) = K - 1 - q by omega] at h
        simpa [zigRange] using h
      let w1 := applyCEs (zigRange B0 sortNet q (K - 1 - q)) w0
      have hw1_eq : w1 = applyCEs (zigRange B0 sortNet (q + 1) (K - 1 - (q + 1)))
          (applyCEs (shiftNet (q * B0) sortNet) w0) := by
        simp only [w1, hsplit1b, applyCEs_append]
      have htot_b : ∀ g ∈ zigRange B0 sortNet q (K - 1 - q),
          q * B0 ≤ g.1 ∧ g.1 < q * B0 + (K - q) * B0 ∧
          q * B0 ≤ g.2 ∧ g.2 < q * B0 + (K - q) * B0 := by
        intro g hg
        have h := zigRange_bounds B0 q (K - 1 - q) sortNet hb g hg
        have heq : (q + (K - 1 - q) + 1) * B0 = q * B0 + (K - q) * B0 := by
          rw [← Nat.add_mul, show q + (K - 1 - q) + 1 = q + (K - q) by omega]
        omega
      have htot_eq : countZerosRange (q * B0) ((K - q) * B0) w1 =
          countZerosRange (q * B0) ((K - q) * B0) w0 :=
        countZerosRange_range_pres (q * B0) ((K - q) * B0) _ htot_b w0
      have hrest_b : ∀ g ∈ zigRange B0 sortNet (q + 1) (K - 1 - (q + 1)),
          (q + 1) * B0 ≤ g.1 ∧ g.1 < (q + 1) * B0 + (K - (q + 1)) * B0 ∧
          (q + 1) * B0 ≤ g.2 ∧ g.2 < (q + 1) * B0 + (K - (q + 1)) * B0 := by
        intro g hg
        have h := zigRange_bounds B0 (q + 1) (K - 1 - (q + 1)) sortNet hb g hg
        have heq : (q + 1 + (K - 1 - (q + 1)) + 1) * B0 = (q + 1) * B0 + (K - (q + 1)) * B0 := by
          rw [← Nat.add_mul, show q + 1 + (K - 1 - (q + 1)) + 1 = q + 1 + (K - (q + 1)) by omega]
        omega
      -- Block `q` is untouched by `zigRange (q + 1) ...`
      have hq_after : countZerosRange (q * B0) B0 w1 =
          countZerosRange (q * B0) B0 (applyCEs (shiftNet (q * B0) sortNet) w0) := by
        rw [hw1_eq]
        apply countZerosRange_congr
        intro i hi
        apply applyCEs_outside_range ((q + 1) * B0) ((q + 1) * B0 + (K - (q + 1)) * B0) _ hrest_b
        left
        have : (q + 1) * B0 = q * B0 + B0 := by rw [Nat.add_mul, Nat.one_mul]
        omega
      -- And `shiftNet (q * B0) sortNet` can only increase `countZerosRange (q * B0) B0`!
      have hq_inc : countZerosRange (q * B0) B0 w0 ≤
          countZerosRange (q * B0) B0 (applyCEs (shiftNet (q * B0) sortNet) w0) := by
        have hh := (shiftNet_sort2B_halves (q * B0) B0 sortNet hs w0).1
        rw [hh]
        have hsplit := countZerosRange_split (q * B0) B0 B0 w0
        have hle1 : countZerosRange (q * B0) B0 w0 ≤ B0 := countZerosRange_le _ _ _
        have hle2 : countZerosRange (q * B0) B0 w0 ≤ countZerosRange (q * B0) (2 * B0) w0 := by
          rw [show 2 * B0 = B0 + B0 by omega, hsplit]; omega
        omega
      have hsplit_w0 : countZerosRange (q * B0) ((K - q) * B0) w0 =
          countZerosRange (q * B0) B0 w0 + countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w0 := by
        rw [show (K - q) * B0 = B0 + (K - (q + 1)) * B0 by
              rw [show K - q = 1 + (K - (q + 1)) by omega, Nat.add_mul, Nat.one_mul],
            countZerosRange_split, show q * B0 + B0 = (q + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
      have hsplit_w1 : countZerosRange (q * B0) ((K - q) * B0) w1 =
          countZerosRange (q * B0) B0 w1 + countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w1 := by
        rw [show (K - q) * B0 = B0 + (K - (q + 1)) * B0 by
              rw [show K - q = 1 + (K - (q + 1)) by omega, Nat.add_mul, Nat.one_mul],
            countZerosRange_split, show q * B0 + B0 = (q + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
      refine ⟨?_, ?_, htot_eq⟩
      · intro w hw
        exact applyCEs_outside_range (q * B0) (q * B0 + (K - q) * B0) _ htot_b w0 w (Or.inl hw)
      · change countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w1 ≤
            countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) w0
        omega

    -- Now split on `q = 0` vs `q ≥ 1`!
    by_cases hq0 : q = 0
    · subst hq0
      have h1b := part1b_monotone v
      have hvZig_eq : vZig = applyCEs (zigRange B0 sortNet 0 (K - 1 - 0)) v := by
        simp [vZig, zigRange_zero_eq]
      rw [← hvZig_eq] at h1b
      apply finish_A
      · intro w hw; omega
      · exact Nat.le_trans h1b.2.1 hR
    · -- `1 ≤ q < K - 1`
      have hzig_split : zigPairs B0 sortNet (K - 1) =
          zigPairs B0 sortNet (q - 1) ++ shiftNet ((q - 1) * B0) sortNet ++ zigRange B0 sortNet q (K - 1 - q) := by
        rw [← zigRange_zero_eq, ← zigRange_zero_eq]
        have h1 := zigRange_split B0 sortNet 0 q (K - 1 - q)
        rw [show q + (K - 1 - q) = K - 1 by omega, Nat.zero_add] at h1
        rw [h1]
        have h2 := zigRange_split B0 sortNet 0 (q - 1) 1
        rw [show q - 1 + 1 = q by omega, Nat.zero_add] at h2
        rw [h2]; simp [zigRange, List.append_assoc]
      have hpref := zigPairs_prefix_sweep B0 sortNet hs q v (by omega) hL
      let v1 := applyCEs (zigPairs B0 sortNet (q - 1)) v
      let v2 := applyCEs (shiftNet ((q - 1) * B0) sortNet) v1
      have hvZig_eq : vZig = applyCEs (zigRange B0 sortNet q (K - 1 - q)) v2 := by
        simp only [vZig, v2, v1, hzig_split, applyCEs_append]
      have h1b := part1b_monotone v2
      rw [← hvZig_eq] at h1b
      have hstep := applyCEs_shiftNet ((q - 1) * B0) (2 * B0) sortNet hb v1
      have hv2_halves := shiftNet_sort2B_halves ((q - 1) * B0) B0 sortNet hs v1
      -- Right of `q` is untouched in `v2`:
      have hv2_R_eq : countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) v2 =
          countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) v := by
        apply countZerosRange_congr
        intro i _
        have hhi : (q - 1) * B0 + 2 * B0 ≤ (q + 1) * B0 + i := by
          have : (q - 1) * B0 + 2 * B0 = (q + 1) * B0 := by
            rw [← Nat.add_mul, show q - 1 + 2 = q + 1 by omega]
          omega
        dsimp only [v2]
        rw [hstep.2 _ (Or.inr hhi)]
        have : q * B0 ≤ (q + 1) * B0 := Nat.mul_le_mul_right B0 (by omega)
        exact hpref.2.2 _ (by omega)
      -- Split on whether `zPair := countZerosRange ((q - 1) * B0) (2 * B0) v1` is `≥ B0` or `< B0`!
      by_cases hz : B0 ≤ countZerosRange ((q - 1) * B0) (2 * B0) v1
      · -- Subcase A: block `q - 1` becomes ALL `false` in `v2`, so blocks `< q` are ALL `false` in `vZig`!
        apply finish_A
        · intro w hw
          rw [h1b.1 w hw]
          by_cases hw1 : w < (q - 1) * B0
          · dsimp only [v2]; rw [hstep.2 w (Or.inl hw1)]; exact hpref.1 w hw1
          · have hi : w - (q - 1) * B0 < B0 := by
              have : (q - 1) * B0 + B0 = q * B0 := by
                rw [← Nat.succ_mul, show (q - 1).succ = q by omega]
              omega
            have h1 := applyCEs_shiftNet_sorted ((q - 1) * B0) (2 * B0) sortNet hs v1 (w - (q - 1) * B0) (by omega)
            rw [show (q - 1) * B0 + (w - (q - 1) * B0) = w by omega] at h1
            dsimp only [v2]
            rw [h1]; simp [show ¬ (countZerosRange ((q - 1) * B0) (2 * B0) v1 ≤ w - (q - 1) * B0) by omega]
        · exact Nat.le_trans h1b.2.1 (by rw [hv2_R_eq]; exact hR)
      · -- Subcase B: `zPair < B0`, so block `q` becomes ALL `true` (`0` zeros!) in `v2`!
        -- Therefore `countZerosRange (q * B0) ((K - q) * B0) v2 = Z_right ≤ B0`!
        apply finish_B (by omega)
        · intro w hw
          have hle : (q - 1) * B0 ≤ q * B0 := Nat.mul_le_mul_right B0 (by omega)
          rw [h1b.1 w (by omega)]
          dsimp only [v2]
          rw [hstep.2 w (Or.inl hw)]
          exact hpref.1 w hw
        · rw [h1b.2.2]
          have hsplit_v2 : countZerosRange (q * B0) ((K - q) * B0) v2 =
              countZerosRange (q * B0) B0 v2 + countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) v2 := by
            rw [show (K - q) * B0 = B0 + (K - (q + 1)) * B0 by
                  rw [show K - q = 1 + (K - (q + 1)) by omega, Nat.add_mul, Nat.one_mul],
                countZerosRange_split, show q * B0 + B0 = (q + 1) * B0 by rw [Nat.add_mul, Nat.one_mul]]
          have hq_zero : countZerosRange (q * B0) B0 v2 = 0 := by
            have h2 := hv2_halves.2.1
            rw [show (q - 1) * B0 + B0 = q * B0 by
              rw [← Nat.succ_mul, show (q - 1).succ = q by omega]] at h2
            change countZerosRange (q * B0) B0 v2 = _ at h2
            omega
          omega

/-- **Theorem 2B (Global-Sum Two-Block Zig-Zag Finisher Corollary):**
    Directly matches the Global-Sum Conservation Zig-Zag invariant at bottom block size `B₀`:
    if active pair `(m0, m0 + 1)` (`m0 + 1 < K`) satisfies `S_left < B₀` and `S_right < B₀`
    together with the active-block error bound (`zeros(m0 + 1) + S_right ≤ B₀` OR
    `S_left + ones(m0) ≤ B₀`, which holds automatically whenever `σ + θ ≤ 1`),
    then `finalZigZagFinisher K B₀ sortNet` sorts `[0, K * B₀)` unconditionally. -/
theorem final_zigzag_finisher_of_twoBlock_sorts (K B0 : Nat) (hK : 2 ≤ K) (hB : 0 < B0)
    (sortNet : List (Nat × Nat)) (hs : IsSortingNet (2 * B0) sortNet)
    (v : Nat → Bool) (m0 : Nat) (hm0 : m0 + 1 < K)
    (hL : countOnesRange 0 (m0 * B0) v ≤ B0)
    (hR : countZerosRange ((m0 + 2) * B0) ((K - (m0 + 2)) * B0) v ≤ B0)
    (hMid : countZerosRange ((m0 + 1) * B0) B0 v +
              countZerosRange ((m0 + 2) * B0) ((K - (m0 + 2)) * B0) v ≤ B0 ∨
            countOnesRange 0 (m0 * B0) v + countOnesRange (m0 * B0) B0 v ≤ B0) :
    IsSorted (K * B0) (applyCEs (finalZigZagFinisher K B0 sortNet) v) := by
  rcases hMid with h1 | h2
  · apply final_zigzag_finisher_sorts K B0 hK hB sortNet hs v m0 (by omega) hL
    rw [show (K - (m0 + 1)) * B0 = B0 + (K - (m0 + 2)) * B0 by
          rw [show K - (m0 + 1) = 1 + (K - (m0 + 2)) by omega, Nat.add_mul, Nat.one_mul],
        countZerosRange_split, show (m0 + 1) * B0 + B0 = (m0 + 2) * B0 by
          rw [← Nat.succ_mul, show m0 + 1 + 1 = m0 + 2 by omega]]
    exact h1
  · apply final_zigzag_finisher_sorts K B0 hK hB sortNet hs v (m0 + 1) hm0 _ hR
    rw [show (m0 + 1) * B0 = m0 * B0 + B0 by rw [Nat.add_mul, Nat.one_mul],
        countOnesRange_split, Nat.zero_add]
    exact h2

/-! ### Section 4: Concrete Instantiations with `YoungCornerSort` (`B₀ = 8` and `B₀ = 128`) -/

/-- Instantiation of the 1-pass final `Zig + Zag` finisher at `B₀ = 8` using
    `YoungCornerSort.exists_sort16_60` (`60` CEs per `Sort_16`, total `120 * (K - 1)` CEs). -/
theorem exists_final_zigzag_finisher_B8 (K : Nat) (hK : 2 ≤ K) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < K * 8) ∧
      net.length = 120 * (K - 1) ∧
      ∀ v : Nat → Bool, ∀ q < K,
        countOnesRange 0 (q * 8) v ≤ 8 →
        countZerosRange ((q + 1) * 8) ((K - (q + 1)) * 8) v ≤ 8 →
        IsSorted (K * 8) (applyCEs net v) := by
  rcases exists_sort16_60 with ⟨s16, hs16, hlen16⟩
  refine ⟨finalZigZagFinisher K 8 s16,
    finalZigZagFinisher_valid K 8 s16 hs16.1,
    by rw [finalZigZagFinisher_length, hlen16]; omega,
    fun v q hq hL hR => final_zigzag_finisher_sorts K 8 hK (by omega) s16 hs16 v q hq hL hR⟩

/-- Instantiation of the 1-pass final `Zig + Zag` finisher at `B₀ = 128` using
    `YoungCornerSort.exists_sort256_3639` (`3,639` CEs per `Sort_256`, total `7,278 * (K - 1)` CEs). -/
theorem exists_final_zigzag_finisher_B128 (K : Nat) (hK : 2 ≤ K) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < K * 128) ∧
      net.length = 7278 * (K - 1) ∧
      ∀ v : Nat → Bool, ∀ q < K,
        countOnesRange 0 (q * 128) v ≤ 128 →
        countZerosRange ((q + 1) * 128) ((K - (q + 1)) * 128) v ≤ 128 →
        IsSorted (K * 128) (applyCEs net v) := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hlen256⟩
  refine ⟨finalZigZagFinisher K 128 s256,
    finalZigZagFinisher_valid K 128 s256 hs256.1,
    by rw [finalZigZagFinisher_length, hlen256]; omega,
    fun v q hq hL hR => final_zigzag_finisher_sorts K 128 hK (by omega) s256 hs256 v q hq hL hR⟩

/-- Instantiation of the 3-bag dirty-window brick finisher at `B = 8` using
    `YoungCornerSort.exists_sort16_60` (total `60 * (3 * K - 1)` CEs on `16 * K` wires). -/
theorem exists_brickFinish_threeBag_B8 (K : Nat) (hK : 1 ≤ K) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * K * 8) ∧
      net.length = 60 * (3 * K - 1) ∧
      ∀ v : Nat → Bool, ∀ c : Nat,
        (∀ w, w < c * 8 → v w = false) →
        (∀ w, (c + 3) * 8 ≤ w → w < 2 * K * 8 → v w = true) →
        IsSorted (2 * K * 8) (applyCEs net v) := by
  rcases exists_sort16_60 with ⟨s16, hs16, hlen16⟩
  refine ⟨brickFinishThreeBag K 8 s16 s16, ?_, ?_, fun v c hL hR =>
    brickFinish_threeBag_sorts K 8 (by omega) s16 s16 hs16 (isMergerB_of_isSortingNet 8 s16 hs16) v c hL hR⟩
  · intro g hg
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact evenPairLayer_valid K 8 s16 hs16.1 g h1
      · exact oddPairLayer_valid K 8 s16 hs16.1 g h2
    · exact evenPairLayer_valid K 8 s16 hs16.1 g h3
  · rw [brickFinishThreeBag_length, hlen16]; omega

/-- Instantiation of the 3-bag dirty-window brick finisher at `B = 128` using
    `YoungCornerSort.exists_sort256_3639` (total `3,639 * (3 * K - 1)` CEs on `256 * K` wires). -/
theorem exists_brickFinish_threeBag_B128 (K : Nat) (hK : 1 ≤ K) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * K * 128) ∧
      net.length = 3639 * (3 * K - 1) ∧
      ∀ v : Nat → Bool, ∀ c : Nat,
        (∀ w, w < c * 128 → v w = false) →
        (∀ w, (c + 3) * 128 ≤ w → w < 2 * K * 128 → v w = true) →
        IsSorted (2 * K * 128) (applyCEs net v) := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hlen256⟩
  refine ⟨brickFinishThreeBag K 128 s256 s256, ?_, ?_, fun v c hL hR =>
    brickFinish_threeBag_sorts K 128 (by omega) s256 s256 hs256 (isMergerB_of_isSortingNet 128 s256 hs256) v c hL hR⟩
  · intro g hg
    rcases List.mem_append.mp hg with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact evenPairLayer_valid K 128 s256 hs256.1 g h1
      · exact oddPairLayer_valid K 128 s256 hs256.1 g h2
    · exact evenPairLayer_valid K 128 s256 hs256.1 g h3
  · rw [brickFinishThreeBag_length, hlen256]; omega

#print axioms brickFinish_twoBag_sorts
#print axioms brickFinish_threeBag_sorts
#print axioms brickFinish_threeBag_around_zeroCut_sorts
#print axioms final_zigzag_finisher_sorts
#print axioms final_zigzag_finisher_of_twoBlock_sorts
#print axioms exists_final_zigzag_finisher_B8
#print axioms exists_final_zigzag_finisher_B128
#print axioms exists_brickFinish_threeBag_B8
#print axioms exists_brickFinish_threeBag_B128

end WindowFinisher
