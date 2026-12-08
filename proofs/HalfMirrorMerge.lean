/-
  Machine-checked Lean 4 formalization of the Half-Mirror Pure-XOR Multi-Way Top-K Merge Theorem:

    1. Bitwise XOR Identities (`xor_pow2_lo`, `xor_pow2_hi`, `xor_pow2_sub_one`):
         Exact arithmetic characterization of `i ^^^ 2^j` (intra-block power-of-2 pairing)
         and `i ^^^ (2^s - 1)` (half-mirror pairing `q * 2^s + r ↦ q * 2^s + (2^s - 1 - r)`).
    2. Core Half-Mirror Lemma (`halfMirror_topK_bitonic`):
         For any two sorted Boolean runs of length `K` paired by a SINGLE Pure-XOR half-mirror
         layer `mask = 2^s - 1`, the upper `K`-block receives:
           - the exact `Top-K` weight `min K (wt(A) + wt(B))`, AND
           - a bitonic sequence of length `K`!
    3. Bitonic Cleanup Lemma (`bitonicCleanup_sorts`):
         For EVERY `b : Nat` (`K = 2^b`) and EVERY `K`-aligned block `[m * K, (m + 1) * K)`,
         the `b` descending power-of-2 Pure-XOR layers `[2^(b-1), ..., 2, 1]` sort any
         bitonic sequence of length `K` into ascending order while preserving exact weight!
    4. Main Multi-Way Unordered Top-K Theorem (`halfMirrorUnordered_correct`,
         `halfMirrorUnordered_length`):
         For ALL `a ≥ 1` (`M = 2^a` sorted runs) and ALL `b ≥ 0` (`K = 2^b` run length),
         `halfMirrorUnordered a b` solves `M × K → Top-K` (in the top `K` wires) in EXACT depth:
           `(a - 1) * b + a = (log₂ M - 1) · log₂ K + log₂ M`
         Pure-XOR shuffles, leaving the top `K` wires bitonic!
    5. Main Multi-Way Sorted Top-K Theorem (`halfMirrorSorted_correct`,
         `halfMirrorSorted_length`):
         Appending `bitonicCleanup b` solves `M × K → SortedTop-K` in EXACT depth:
           `a * (b + 1) = log₂ M · (log₂ K + 1)`
         Pure-XOR shuffles!
    6. Hardware Schedule Verification (`stream_schedules_exact`):
         Matches `4×8` (`[31, 4, 2, 1, 15]`, D=5), `8×4` (`[31, 2, 1, 15, 2, 1, 7]`, D=7),
         and `4×16` (`[63, 8, 4, 2, 1, 31]`, D=6) in `records/stream/`.

  Zero external dependencies (pure core Lean 4), zero `sorry`.
-/

namespace HalfMirrorMerge

/-! ### Part 1: Bitwise XOR Arithmetic Lemmas (Pure Core Lean 4) -/

/-- Test-bit of `q * 2^s + r` for `r < 2^s`: low bits `k < s` come from `r`,
    high bits `k ≥ s` come from `q`. -/
theorem testBit_mul_pow2_add (q r s k : Nat) (hr : r < 2 ^ s) :
    (q * 2 ^ s + r).testBit k =
      if k < s then r.testBit k else q.testBit (k - s) := by
  induction s generalizing q r k with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    simp
  | succ s' ih =>
    have hr_div : r / 2 < 2 ^ s' := by
      rw [Nat.pow_succ] at hr
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    cases k with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      have hrew : q * 2 ^ (s' + 1) + r = 2 * (q * 2 ^ s') + r := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
      rw [hrew, Nat.mul_add_mod]
    | succ k' =>
      have hdiv : (q * 2 ^ (s' + 1) + r) / 2 = q * 2 ^ s' + r / 2 := by
        have hrew : q * 2 ^ (s' + 1) + r = 2 * (q * 2 ^ s') + r := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ s') 2, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        rw [hrew, Nat.mul_add_div (by omega)]
      rw [Nat.testBit_succ, hdiv, ih q (r / 2) k' hr_div]
      by_cases hlt : k' < s'
      · have hlt' : k' + 1 < s' + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, Nat.testBit_succ]
      · have hlt' : ¬ (k' + 1 < s' + 1) := by omega
        have hsub : k' + 1 - (s' + 1) = k' - s' := by omega
        simp only [hlt, hlt', ↓reduceIte, hsub]

/-- Test-bit of `2^s - 1` is `decide (k < s)`. -/
theorem testBit_pow2_sub_one (s k : Nat) :
    (2 ^ s - 1).testBit k = decide (k < s) := by
  induction s generalizing k with
  | zero => simp
  | succ s' ih =>
    have hpos : 1 ≤ 2 ^ s' := Nat.one_le_pow s' 2 (by omega)
    have hrew : 2 ^ (s' + 1) - 1 = 2 * (2 ^ s' - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    cases k with
    | zero =>
      rw [hrew, Nat.testBit_zero, Nat.mul_add_mod]
      simp
    | succ k' =>
      rw [Nat.testBit_succ, hrew, Nat.mul_add_div (by omega)]
      simp only [Nat.div_eq_of_lt (by omega : 1 < 2), Nat.add_zero, ih k']
      by_cases h : k' < s'
      · simp [h, show k' + 1 < s' + 1 by omega]
      · simp [h, show ¬ (k' + 1 < s' + 1) by omega]

/-- Complementing a `< 2^s` value flips every bit `k < s` and is `false` for `k ≥ s`. -/
theorem testBit_pow2_sub_one_sub (s r k : Nat) (hr : r < 2 ^ s) :
    (2 ^ s - 1 - r).testBit k = if k < s then !(r.testBit k) else false := by
  induction s generalizing r k with
  | zero =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp
  | succ s' ih =>
    have hr_div : r / 2 < 2 ^ s' := by
      rw [Nat.pow_succ] at hr
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    have hr_dm : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
    have hrm : r % 2 < 2 := Nat.mod_lt r (by omega)
    have hpos : 1 ≤ 2 ^ s' := Nat.one_le_pow s' 2 (by omega)
    have hrew : 2 ^ (s' + 1) - 1 - r = 2 * (2 ^ s' - 1 - r / 2) + (1 - r % 2) := by
      rw [Nat.pow_succ]; omega
    cases k with
    | zero =>
      rw [hrew, Nat.testBit_zero, Nat.mul_add_mod, Nat.testBit_zero]
      simp only [Nat.zero_lt_succ, ↓reduceIte]
      have hcases : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    | succ k' =>
      rw [Nat.testBit_succ, hrew, Nat.mul_add_div (by omega)]
      have hdiv0 : (1 - r % 2) / 2 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0, Nat.add_zero, ih (r / 2) k' hr_div]
      by_cases hlt : k' < s'
      · have hlt' : k' + 1 < s' + 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, Nat.testBit_succ]
      · have hlt' : ¬ (k' + 1 < s' + 1) := by omega
        simp only [hlt, hlt', ↓reduceIte]

/-- **Bitwise Identity 1 (Half-Mirror Pairing):**
    For any `q, r, s` with `r < 2^s`:
      `(q * 2^s + r) ^^^ (2^s - 1) = q * 2^s + (2^s - 1 - r)`! -/
theorem xor_pow2_sub_one (q r s : Nat) (hr : r < 2 ^ s) :
    (q * 2 ^ s + r) ^^^ (2 ^ s - 1) = q * 2 ^ s + (2 ^ s - 1 - r) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_mul_pow2_add q r s k hr, testBit_pow2_sub_one s k,
      testBit_mul_pow2_add q (2 ^ s - 1 - r) s k (by omega)]
  by_cases hlt : k < s
  · simp only [hlt, ↓reduceIte, decide_true, Bool.xor_true]
    rw [testBit_pow2_sub_one_sub s r k hr]
    simp [hlt]
  · simp [hlt]

/-- **Bitwise Identity 2 (Power-of-2 Pairing — Low Half):**
    For any `q, r, j` with `r < 2^j`:
      `(q * 2^(j + 1) + r) ^^^ 2^j = q * 2^(j + 1) + 2^j + r`! -/
theorem xor_pow2_lo (q r j : Nat) (hr : r < 2 ^ j) :
    (q * 2 ^ (j + 1) + r) ^^^ (2 ^ j) = q * 2 ^ (j + 1) + 2 ^ j + r := by
  have h1 : q * 2 ^ (j + 1) + r = (2 * q) * 2 ^ j + r := by
    rw [Nat.pow_succ]; rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
  have h2 : q * 2 ^ (j + 1) + 2 ^ j + r = (2 * q + 1) * 2 ^ j + r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_mul_pow2_add (2 * q) r j k hr,
      testBit_mul_pow2_add (2 * q + 1) r j k hr, Nat.testBit_two_pow]
  by_cases hlt : k < j
  · have hne : j ≠ k := by omega
    simp [hlt, hne]
  · by_cases heq : j = k
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero, decide_true]
      have h0 : (2 * q) % 2 = 0 := by omega
      have h1' : (2 * q + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have hgt : j < k := by omega
      have hsub : k - j = (k - j - 1) + 1 := by omega
      simp only [hlt, ↓reduceIte, heq, decide_false, Bool.xor_false]
      rw [hsub, Nat.testBit_succ, Nat.testBit_succ]
      have hd1 : (2 * q) / 2 = q := by omega
      have hd2 : (2 * q + 1) / 2 = q := by omega
      rw [hd1, hd2]

/-- **Bitwise Identity 3 (Power-of-2 Pairing — High Half):**
    For any `q, r, j` with `r < 2^j`:
      `(q * 2^(j + 1) + 2^j + r) ^^^ 2^j = q * 2^(j + 1) + r`! -/
theorem xor_pow2_hi (q r j : Nat) (hr : r < 2 ^ j) :
    (q * 2 ^ (j + 1) + 2 ^ j + r) ^^^ (2 ^ j) = q * 2 ^ (j + 1) + r := by
  rw [← xor_pow2_lo q r j hr, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ### Part 2: Pure-XOR Layers, Slice Weights, Sorted & Bitonic Predicates -/

/-- A standard Pure-XOR compare-exchange layer with XOR mask `mask`:
    pairs every wire `i` with `i ^^^ mask`, putting `min` on the smaller index and
    `max` on the larger index! -/
def xorLayer (mask : Nat) (v : Nat → Bool) (i : Nat) : Bool :=
  let p := i ^^^ mask
  if i < p then v i && v p
  else if p < i then v p || v i
  else v i

/-- Apply a list of Pure-XOR layers sequentially. -/
def applyXorNet : List Nat → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | m :: ms, v => applyXorNet ms (xorLayer m v)

theorem applyXorNet_append (n1 n2 : List Nat) (v : Nat → Bool) :
    applyXorNet (n1 ++ n2) v = applyXorNet n2 (applyXorNet n1 v) := by
  induction n1 generalizing v with
  | nil => rfl
  | cons m ms ih => simp only [List.cons_append, applyXorNet, ih]

/-- Hamming weight (count of `true`s) of `v` on `[base, base + len)`. -/
def weightSlice (base len : Nat) (v : Nat → Bool) : Nat :=
  match len with
  | 0 => 0
  | n + 1 => weightSlice base n v + if v (base + n) then 1 else 0

theorem weightSlice_congr (base len : Nat) (u v : Nat → Bool)
    (h : ∀ i, i < len → u (base + i) = v (base + i)) :
    weightSlice base len u = weightSlice base len v := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [weightSlice]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem weightSlice_le (base len : Nat) (v : Nat → Bool) :
    weightSlice base len v ≤ len := by
  induction len with
  | zero => simp [weightSlice]
  | succ n ih =>
    simp only [weightSlice]
    cases v (base + n) <;> simp <;> omega

theorem weightSlice_add (base len1 len2 : Nat) (v : Nat → Bool) :
    weightSlice base (len1 + len2) v =
    weightSlice base len1 v + weightSlice (base + len1) len2 v := by
  induction len2 with
  | zero => simp [weightSlice]
  | succ n ih =>
    have h1 : len1 + (n + 1) = (len1 + n) + 1 := by omega
    have h2 : base + (len1 + n) = base + len1 + n := by omega
    rw [h1]
    simp only [weightSlice]
    rw [ih, h2]
    omega

theorem weightSlice_all_false (base len : Nat) (v : Nat → Bool)
    (h : ∀ i, i < len → v (base + i) = false) :
    weightSlice base len v = 0 := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [weightSlice, h n (Nat.lt_succ_self n)]
    simpa using ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem weightSlice_all_true (base len : Nat) (v : Nat → Bool)
    (h : ∀ i, i < len → v (base + i) = true) :
    weightSlice base len v = len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [weightSlice, h n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rfl

/-- Weight of a single `1`-interval `decide (l ≤ i ∧ i < r)` on `[0, len)` is `r - l`! -/
theorem weightSlice_ones_interval (base len l r : Nat) (hlr : l ≤ r) (hr : r ≤ len)
    (v : Nat → Bool) (hv : ∀ i, i < len → v (base + i) = decide (l ≤ i ∧ i < r)) :
    weightSlice base len v = r - l := by
  induction len generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp [weightSlice]
  | succ n ih =>
    simp only [weightSlice]
    by_cases hrn : r ≤ n
    · have hv_n : v (base + n) = false := by
        rw [hv n (Nat.lt_succ_self n)]; exact decide_eq_false (by omega)
      rw [hv_n]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih r hlr hrn (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    · have hreq : r = n + 1 := by omega
      subst hreq
      by_cases hln : l ≤ n
      · have hv_n : v (base + n) = true := by
          rw [hv n (Nat.lt_succ_self n)]; exact decide_eq_true (by omega)
        rw [hv_n]
        simp only [↓reduceIte]
        have hprev : weightSlice base n v = n - l := by
          apply ih n hln (Nat.le_refl n)
          intro i hi
          rw [hv i (Nat.lt_succ_of_lt hi)]
          by_cases hli : l ≤ i
          · simp [hli, hi, show i < n + 1 by omega]
          · simp [hli]
        omega
      · have hleq : l = n + 1 := by omega
        subst hleq
        have hall : weightSlice base (n + 1) v = 0 := by
          apply weightSlice_all_false
          intro i hi
          rw [hv i hi]
          exact decide_eq_false (by omega)
        simp only [weightSlice] at hall
        omega

/-- Weight of a single `0`-interval `decide (¬ (l ≤ i ∧ i < r))` on `[0, len)` is `len - (r - l)`! -/
theorem weightSlice_zeros_interval (base len l r : Nat) (hlr : l ≤ r) (hr : r ≤ len)
    (v : Nat → Bool) (hv : ∀ i, i < len → v (base + i) = decide (¬ (l ≤ i ∧ i < r))) :
    weightSlice base len v = len - (r - l) := by
  -- Complementing every bit turns `0`-interval into `1`-interval and sums to `len`!
  have hcomp : ∀ n, weightSlice base n v + weightSlice base n (fun x => !(v x)) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      simp only [weightSlice]
      have hstep : (if v (base + m) = true then 1 else 0) +
          (if (!v (base + m)) = true then 1 else 0) = 1 := by
        cases v (base + m) <;> rfl
      omega
  have h1 : weightSlice base len (fun x => !(v x)) = r - l := by
    apply weightSlice_ones_interval base len l r hlr hr (fun x => !(v x))
    intro i hi
    rw [hv i hi]
    by_cases h : l ≤ i ∧ i < r <;> simp [h]
  have hsum := hcomp len
  omega

/-- Ascending sorted Boolean slice `[base, base + len)` with threshold `z ≤ len`:
    `false` on `[0, z)`, `true` on `[z, len)`. -/
def IsSortedSlice (base len : Nat) (v : Nat → Bool) : Prop :=
  ∃ z, z ≤ len ∧ ∀ i, i < len → v (base + i) = decide (z ≤ i)

/-- Weight of a sorted slice with threshold `z` is `len - z`! -/
theorem weightSlice_of_sorted (base len z : Nat) (hz : z ≤ len) (v : Nat → Bool)
    (hv : ∀ i, i < len → v (base + i) = decide (z ≤ i)) :
    weightSlice base len v = len - z := by
  have h1 : weightSlice base len v = len - z := by
    apply weightSlice_ones_interval base len z len hz (Nat.le_refl len) v
    intro i hi
    rw [hv i hi]
    by_cases h : z ≤ i <;> simp [h, hi]
  exact h1

/-- Boolean bitonic slice `[base, base + len)`:
    either a single contiguous block of `1`s (`0* 1* 0*`) or a single contiguous block
    of `0`s (`1* 0* 1*`). -/
def IsBitonicSlice (base len : Nat) (v : Nat → Bool) : Prop :=
  (∃ l r, l ≤ r ∧ r ≤ len ∧ ∀ i, i < len → v (base + i) = decide (l ≤ i ∧ i < r)) ∨
  (∃ l r, l ≤ r ∧ r ≤ len ∧ ∀ i, i < len → v (base + i) = decide (¬ (l ≤ i ∧ i < r)))

/-! ### Part 3: Core Half-Mirror Lemma (Single XOR Layer → Exact Top-K + Bitonic!) -/

/-- **CORE HALF-MIRROR LEMMA:**
    Given two ascending sorted Boolean runs `A` on `[baseA, baseA + K)` and `B` on
    `[baseB, baseB + K)` inside a `2^s`-aligned block (`baseA < baseB`, `K = 2^b`,
    `baseA = q * 2^s + rA`, `baseB = q * 2^s + (2^s - K - rA)` so that
    `(baseB + j) ^^^ (2^s - 1) = baseA + (K - 1 - j)` for all `j < K`):
    After ONE Pure-XOR layer `xorLayer (2^s - 1)`, the upper block `[baseB, baseB + K)` holds:
      1. Exact `Top-K` weight: `min K (weightSlice baseA K v + weightSlice baseB K v)`, AND
      2. `IsBitonicSlice baseB K (xorLayer (2^s - 1) v)`! -/
theorem halfMirror_block_topK_bitonic (s K baseA baseB : Nat) (v : Nat → Bool)
    (hpair : ∀ j, j < K → (baseB + j) ^^^ (2 ^ s - 1) = baseA + (K - 1 - j) ∧
                          baseA + (K - 1 - j) < baseB + j)
    (hA : IsSortedSlice baseA K v) (hB : IsSortedSlice baseB K v) :
    weightSlice baseB K (xorLayer (2 ^ s - 1) v) =
      min K (weightSlice baseA K v + weightSlice baseB K v) ∧
    IsBitonicSlice baseB K (xorLayer (2 ^ s - 1) v) := by
  obtain ⟨a0, ha0_le, ha0⟩ := hA
  obtain ⟨b0, hb0_le, hb0⟩ := hB
  have hwA : weightSlice baseA K v = K - a0 := weightSlice_of_sorted baseA K a0 ha0_le v ha0
  have hwB : weightSlice baseB K v = K - b0 := weightSlice_of_sorted baseB K b0 hb0_le v hb0
  -- Pointwise formula on `[baseB, baseB + K)`:
  have hpt : ∀ j, j < K →
      xorLayer (2 ^ s - 1) v (baseB + j) = (decide (a0 ≤ K - 1 - j) || decide (b0 ≤ j)) := by
    intro j hj
    obtain ⟨hxp, hlt⟩ := hpair j hj
    unfold xorLayer
    rw [hxp]
    have hnot : ¬ (baseB + j < baseA + (K - 1 - j)) := by omega
    simp only [hnot, hlt, ↓reduceIte]
    rw [ha0 (K - 1 - j) (by omega), hb0 j hj]
  by_cases hsat : b0 ≤ K - a0
  · -- Total 1s ≥ K: EVERY output lane in `[baseB, baseB + K)` is `true`!
    have hall : ∀ j, j < K → xorLayer (2 ^ s - 1) v (baseB + j) = true := by
      intro j hj
      rw [hpt j hj]
      by_cases h : b0 ≤ j
      · simp [h]
      · have h1 : a0 ≤ K - 1 - j := by omega
        simp [h1]
    constructor
    · rw [weightSlice_all_true baseB K _ hall, hwA, hwB]
      omega
    · right
      refine ⟨0, 0, Nat.le_refl 0, Nat.zero_le K, ?_⟩
      intro j hj
      rw [hall j hj]
      simp
  · -- Total 1s < K: exact contiguous `0`-block `[K - a0, b0)`!
    have hform : ∀ j, j < K →
        xorLayer (2 ^ s - 1) v (baseB + j) = decide (¬ (K - a0 ≤ j ∧ j < b0)) := by
      intro j hj
      rw [hpt j hj]
      by_cases h1 : K - a0 ≤ j ∧ j < b0
      · have ha : ¬ (a0 ≤ K - 1 - j) := by omega
        have hb : ¬ (b0 ≤ j) := by omega
        simp [h1, ha, hb]
      · rw [decide_eq_true h1]
        by_cases hb : b0 ≤ j
        · simp [hb]
        · have ha : a0 ≤ K - 1 - j := by omega
          simp [ha]
    constructor
    · rw [weightSlice_zeros_interval baseB K (K - a0) b0 (by omega) hb0_le _ hform, hwA, hwB]
      omega
    · right
      exact ⟨K - a0, b0, by omega, hb0_le, hform⟩

/-! ### Part 4: Bitonic Cleanup Lemma (`[2^(b-1), ..., 1]` Sorts Any Bitonic Block of Size `2^b`) -/

/-- The `b`-layer Pure-XOR Bitonic cleanup schedule `[2^(b-1), ..., 2, 1]`. -/
def bitonicCleanup : Nat → List Nat
  | 0 => []
  | b + 1 => 2 ^ b :: bitonicCleanup b

theorem bitonicCleanup_length (b : Nat) : (bitonicCleanup b).length = b := by
  induction b with
  | zero => rfl
  | succ n ih => simp [bitonicCleanup, ih]

/-- Single Bitonic split step: `xorLayer (2^b)` on a `2^(b+1)`-aligned bitonic block
    `[q * 2^(b+1), (q + 1) * 2^(b+1))` splits it into two `2^b`-aligned bitonic halves
    `(lo, hi)` such that:
      1. Both `lo` and `hi` are bitonic of length `2^b`,
      2. Either `lo` is all-`false` OR `hi` is all-`true`,
      3. `weight(lo) + weight(hi) = weight(whole)`! -/
theorem bitonic_split_step (b q : Nat) (v : Nat → Bool)
    (hbit : IsBitonicSlice (q * 2 ^ (b + 1)) (2 ^ (b + 1)) v) :
    let H := 2 ^ b
    let base := q * 2 ^ (b + 1)
    let v' := xorLayer H v
    IsBitonicSlice base H v' ∧
    IsBitonicSlice (base + H) H v' ∧
    ((∀ i, i < H → v' (base + i) = false) ∨ (∀ i, i < H → v' (base + H + i) = true)) ∧
    weightSlice base (2 * H) v' = weightSlice base (2 * H) v := by
  let H := 2 ^ b
  let base := q * 2 ^ (b + 1)
  have h2H : 2 ^ (b + 1) = 2 * H := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlo : ∀ i, i < H → xorLayer H v (base + i) = (v (base + i) && v (base + H + i)) := by
    intro i hi
    unfold xorLayer
    have hxp : (base + i) ^^^ H = base + H + i := xor_pow2_lo q i b hi
    rw [hxp]
    have hlt : base + i < base + H + i := by
      have : 1 ≤ H := Nat.one_le_pow b 2 (by omega)
      omega
    simp [hlt]
  have hhi : ∀ i, i < H → xorLayer H v (base + H + i) = (v (base + i) || v (base + H + i)) := by
    intro i hi
    unfold xorLayer
    have hxp : (base + H + i) ^^^ H = base + i := xor_pow2_hi q i b hi
    rw [hxp]
    have hlt : base + i < base + H + i := by
      have : 1 ≤ H := Nat.one_le_pow b 2 (by omega)
      omega
    have hnot : ¬ (base + H + i < base + i) := by omega
    simp [hnot, hlt]
  -- Weight conservation holds unconditionally on `[base, base + 2*H)`!
  have hwt : weightSlice base (2 * H) (xorLayer H v) = weightSlice base (2 * H) v := by
    have h2 : 2 * H = H + H := by omega
    rw [h2, weightSlice_add, weightSlice_add]
    suffices ∀ m, m ≤ H →
        weightSlice base m (xorLayer H v) + weightSlice (base + H) m (xorLayer H v) =
        weightSlice base m v + weightSlice (base + H) m v by
      exact this H (Nat.le_refl H)
    intro m
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [weightSlice]
      rw [hlo n (by omega), hhi n (by omega)]
      have hih := ih (by omega)
      cases v (base + n) <;> cases v (base + H + n) <;> simp <;> omega
  -- Now split on the two bitonic shapes!
  rcases hbit with ⟨l, r, hlr, hr, hv⟩ | ⟨l, r, hlr, hr, hv⟩
  · -- Shape 1: single `1`-interval `[l, r)` inside `[0, 2*H)`.
    rw [h2H] at hr
    have hvL : ∀ i, i < H → v (base + i) = decide (l ≤ i ∧ i < r) := fun i hi => hv i (by omega)
    have hvH : ∀ i, i < H → v (base + H + i) = decide (l ≤ H + i ∧ H + i < r) := by
      intro i hi; rw [Nat.add_assoc]; exact hv (H + i) (by omega)
    by_cases hsmall : r - l ≤ H
    · -- `lo` is all-`false`, `hi` is bitonic!
      have hlo0 : ∀ i, i < H → xorLayer H v (base + i) = false := by
        intro i hi
        rw [hlo i hi, hvL i hi, hvH i hi]
        by_cases h1 : l ≤ i ∧ i < r
        · have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
          simp [h1, h2]
        · simp [h1]
      have hlo_bit : IsBitonicSlice base H (xorLayer H v) := by
        left; refine ⟨0, 0, Nat.le_refl 0, Nat.zero_le H, ?_⟩
        intro i hi; rw [hlo0 i hi]; simp
      have hhi_bit : IsBitonicSlice (base + H) H (xorLayer H v) := by
        by_cases hrH : r ≤ H
        · left; refine ⟨l, r, hlr, hrH, ?_⟩
          intro i hi
          rw [hhi i hi, hvL i hi, hvH i hi]
          have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
          simp [h2]
        · by_cases hlH : H ≤ l
          · left; refine ⟨l - H, r - H, by omega, by omega, ?_⟩
            intro i hi
            rw [hhi i hi, hvL i hi, hvH i hi]
            have h1 : ¬ (l ≤ i ∧ i < r) := by omega
            have hiff : (l ≤ H + i ∧ H + i < r) ↔ (l - H ≤ i ∧ i < r - H) := by omega
            by_cases h : l - H ≤ i ∧ i < r - H
            · simp [h1, h, hiff.mpr h]
            · rw [decide_eq_false h1, decide_eq_false (mt hiff.mp h), decide_eq_false h]; rfl
          · -- Straddles `H`: `l < H < r` and `r - H ≤ l`, so `hi` has `0`-interval `[r - H, l)`!
            right; refine ⟨r - H, l, by omega, by omega, ?_⟩
            intro i hi
            rw [hhi i hi, hvL i hi, hvH i hi]
            by_cases h : r - H ≤ i ∧ i < l
            · have h1 : ¬ (l ≤ i ∧ i < r) := by omega
              have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
              simp [h, h1, h2]
            · rw [decide_eq_true h]
              by_cases h1 : l ≤ i ∧ i < r
              · simp [h1]
              · have h2 : l ≤ H + i ∧ H + i < r := by omega
                simp [h2]
      exact ⟨hlo_bit, hhi_bit, Or.inl hlo0, hwt⟩
    · -- `r - l > H`: `hi` is all-`true`, `lo` has `1`-interval `[l, r - H)`!
      have hhi1 : ∀ i, i < H → xorLayer H v (base + H + i) = true := by
        intro i hi
        rw [hhi i hi, hvL i hi, hvH i hi]
        by_cases h1 : l ≤ i ∧ i < r
        · simp [h1]
        · have h2 : l ≤ H + i ∧ H + i < r := by omega
          simp [h2]
      have hhi_bit : IsBitonicSlice (base + H) H (xorLayer H v) := by
        right; refine ⟨0, 0, Nat.le_refl 0, Nat.zero_le H, ?_⟩
        intro i hi; rw [hhi1 i hi]; simp
      have hlo_bit : IsBitonicSlice base H (xorLayer H v) := by
        left; refine ⟨l, r - H, by omega, by omega, ?_⟩
        intro i hi
        rw [hlo i hi, hvL i hi, hvH i hi]
        by_cases h : l ≤ i ∧ i < r - H
        · have h1 : l ≤ i ∧ i < r := by omega
          have h2 : l ≤ H + i ∧ H + i < r := by omega
          simp [h, h1, h2]
        · by_cases h1 : l ≤ i ∧ i < r
          · have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
            rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false h]; rfl
          · simp [h, h1]
      exact ⟨hlo_bit, hhi_bit, Or.inr hhi1, hwt⟩
  · -- Shape 2: single `0`-interval `[l, r)` inside `[0, 2*H)`.
    rw [h2H] at hr
    have hvL : ∀ i, i < H → v (base + i) = decide (¬ (l ≤ i ∧ i < r)) := fun i hi => hv i (by omega)
    have hvH : ∀ i, i < H → v (base + H + i) = decide (¬ (l ≤ H + i ∧ H + i < r)) := by
      intro i hi; rw [Nat.add_assoc]; exact hv (H + i) (by omega)
    by_cases hsmall : r - l ≤ H
    · -- `hi` is all-`true`, `lo` is bitonic!
      have hhi1 : ∀ i, i < H → xorLayer H v (base + H + i) = true := by
        intro i hi
        rw [hhi i hi, hvL i hi, hvH i hi]
        by_cases h1 : l ≤ i ∧ i < r
        · have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
          simp [h1, h2]
        · simp [h1]
      have hhi_bit : IsBitonicSlice (base + H) H (xorLayer H v) := by
        right; refine ⟨0, 0, Nat.le_refl 0, Nat.zero_le H, ?_⟩
        intro i hi; rw [hhi1 i hi]; simp
      have hlo_bit : IsBitonicSlice base H (xorLayer H v) := by
        by_cases hrH : r ≤ H
        · right; refine ⟨l, r, hlr, hrH, ?_⟩
          intro i hi
          rw [hlo i hi, hvL i hi, hvH i hi]
          have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
          simp [h2]
        · by_cases hlH : H ≤ l
          · right; refine ⟨l - H, r - H, by omega, by omega, ?_⟩
            intro i hi
            rw [hlo i hi, hvL i hi, hvH i hi]
            have h1 : ¬ (l ≤ i ∧ i < r) := by omega
            have hiff : (l ≤ H + i ∧ H + i < r) ↔ (l - H ≤ i ∧ i < r - H) := by omega
            by_cases h : l - H ≤ i ∧ i < r - H
            · simp [h1, h, hiff.mpr h]
            · rw [decide_eq_true h1, decide_eq_true (mt hiff.mp h), decide_eq_true h]; rfl
          · -- Straddles `H`: `l < H < r` and `r - H ≤ l`, so `lo` has `1`-interval `[r - H, l)`!
            left; refine ⟨r - H, l, by omega, by omega, ?_⟩
            intro i hi
            rw [hlo i hi, hvL i hi, hvH i hi]
            by_cases h : r - H ≤ i ∧ i < l
            · have h1 : ¬ (l ≤ i ∧ i < r) := by omega
              have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
              simp [h, h1, h2]
            · rw [decide_eq_false h]
              by_cases h1 : l ≤ i ∧ i < r
              · simp [h1]
              · have h2 : l ≤ H + i ∧ H + i < r := by omega
                simp [h2]
      exact ⟨hlo_bit, hhi_bit, Or.inr hhi1, hwt⟩
    · -- `r - l > H`: `lo` is all-`false`, `hi` has `0`-interval `[l, r - H)`!
      have hlo0 : ∀ i, i < H → xorLayer H v (base + i) = false := by
        intro i hi
        rw [hlo i hi, hvL i hi, hvH i hi]
        by_cases h1 : l ≤ i ∧ i < r
        · simp [h1]
        · have h2 : l ≤ H + i ∧ H + i < r := by omega
          simp [h2]
      have hlo_bit : IsBitonicSlice base H (xorLayer H v) := by
        left; refine ⟨0, 0, Nat.le_refl 0, Nat.zero_le H, ?_⟩
        intro i hi; rw [hlo0 i hi]; simp
      have hhi_bit : IsBitonicSlice (base + H) H (xorLayer H v) := by
        right; refine ⟨l, r - H, by omega, by omega, ?_⟩
        intro i hi
        rw [hhi i hi, hvL i hi, hvH i hi]
        by_cases h : l ≤ i ∧ i < r - H
        · have h1 : l ≤ i ∧ i < r := by omega
          have h2 : l ≤ H + i ∧ H + i < r := by omega
          simp [h, h1, h2]
        · rw [decide_eq_true h]
          by_cases h1 : l ≤ i ∧ i < r
          · have h2 : ¬ (l ≤ H + i ∧ H + i < r) := by omega
            simp [h1, h2]
          · simp [h1]
      exact ⟨hlo_bit, hhi_bit, Or.inl hlo0, hwt⟩

/-- **BITONIC CLEANUP THEOREM:**
    For EVERY `b : Nat`, EVERY block index `q : Nat`, and EVERY bitonic Boolean slice
    on `[q * 2^b, (q + 1) * 2^b)`, applying `bitonicCleanup b` (`b` Pure-XOR layers)
    sorts that block in ascending order AND preserves its exact Hamming weight! -/
theorem bitonicCleanup_sorts (b : Nat) :
    ∀ (q : Nat) (v : Nat → Bool),
      IsBitonicSlice (q * 2 ^ b) (2 ^ b) v →
      IsSortedSlice (q * 2 ^ b) (2 ^ b) (applyXorNet (bitonicCleanup b) v) ∧
      weightSlice (q * 2 ^ b) (2 ^ b) (applyXorNet (bitonicCleanup b) v) =
        weightSlice (q * 2 ^ b) (2 ^ b) v := by
  induction b with
  | zero =>
    intro q v _
    simp only [bitonicCleanup, applyXorNet, Nat.pow_zero, Nat.mul_one]
    constructor
    · cases hq : v q
      · refine ⟨1, Nat.le_refl 1, ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        rw [hi0, Nat.add_zero, hq]; rfl
      · refine ⟨0, Nat.zero_le 1, ?_⟩
        intro i hi
        have hi0 : i = 0 := by omega
        rw [hi0, Nat.add_zero, hq]; rfl
    · trivial
  | succ b' ih =>
    intro q v hbit
    simp only [bitonicCleanup, applyXorNet]
    have hsplit := bitonic_split_step b' q v hbit
    dsimp only at hsplit
    obtain ⟨hlo_bit, hhi_bit, hclean, hwt1⟩ := hsplit
    have h2H : 2 ^ (b' + 1) = 2 * 2 ^ b' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hq_lo : q * 2 ^ (b' + 1) = (2 * q) * 2 ^ b' := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ b') 2, ← Nat.mul_assoc, Nat.mul_comm q 2]
    have hq_hi : q * 2 ^ (b' + 1) + 2 ^ b' = (2 * q + 1) * 2 ^ b' := by
      rw [Nat.add_mul, Nat.one_mul, ← hq_lo]
    rw [hq_lo] at hlo_bit
    rw [hq_hi] at hhi_bit
    have ⟨hlo_s, hlo_w⟩ := ih (2 * q) (xorLayer (2 ^ b') v) hlo_bit
    have ⟨hhi_s, hhi_w⟩ := ih (2 * q + 1) (xorLayer (2 ^ b') v) hhi_bit
    let out := applyXorNet (bitonicCleanup b') (xorLayer (2 ^ b') v)
    have hwt_full : weightSlice (q * 2 ^ (b' + 1)) (2 ^ (b' + 1)) out =
        weightSlice (q * 2 ^ (b' + 1)) (2 ^ (b' + 1)) v := by
      have hadd : 2 ^ (b' + 1) = 2 ^ b' + 2 ^ b' := by rw [Nat.pow_succ]; omega
      have hwt1' : weightSlice (q * 2 ^ (b' + 1)) (2 ^ b' + 2 ^ b') (xorLayer (2 ^ b') v) =
          weightSlice (q * 2 ^ (b' + 1)) (2 ^ b' + 2 ^ b') v := by
        have : 2 * 2 ^ b' = 2 ^ b' + 2 ^ b' := by omega
        rwa [this] at hwt1
      have h1 : weightSlice (q * 2 ^ (b' + 1)) (2 ^ b') out =
          weightSlice (q * 2 ^ (b' + 1)) (2 ^ b') (xorLayer (2 ^ b') v) := by
        rw [hq_lo]; exact hlo_w
      have h2 : weightSlice (q * 2 ^ (b' + 1) + 2 ^ b') (2 ^ b') out =
          weightSlice (q * 2 ^ (b' + 1) + 2 ^ b') (2 ^ b') (xorLayer (2 ^ b') v) := by
        rw [hq_hi]; exact hhi_w
      calc weightSlice (q * 2 ^ (b' + 1)) (2 ^ (b' + 1)) out
          = weightSlice (q * 2 ^ (b' + 1)) (2 ^ b' + 2 ^ b') out :=
              congrArg (fun n => weightSlice (q * 2 ^ (b' + 1)) n out) hadd
        _ = weightSlice (q * 2 ^ (b' + 1)) (2 ^ b') out +
            weightSlice (q * 2 ^ (b' + 1) + 2 ^ b') (2 ^ b') out := weightSlice_add _ _ _ out
        _ = weightSlice (q * 2 ^ (b' + 1)) (2 ^ b') (xorLayer (2 ^ b') v) +
            weightSlice (q * 2 ^ (b' + 1) + 2 ^ b') (2 ^ b') (xorLayer (2 ^ b') v) := by rw [h1, h2]
        _ = weightSlice (q * 2 ^ (b' + 1)) (2 ^ b' + 2 ^ b') (xorLayer (2 ^ b') v) :=
            (weightSlice_add _ _ _ _).symm
        _ = weightSlice (q * 2 ^ (b' + 1)) (2 ^ b' + 2 ^ b') v := hwt1'
        _ = weightSlice (q * 2 ^ (b' + 1)) (2 ^ (b' + 1)) v :=
              congrArg (fun n => weightSlice (q * 2 ^ (b' + 1)) n v) hadd.symm
    obtain ⟨zL, hzL_le, hzL⟩ := hlo_s
    obtain ⟨zH, hzH_le, hzH⟩ := hhi_s
    have hsorted : IsSortedSlice (q * 2 ^ (b' + 1)) (2 ^ (b' + 1)) out := by
      rcases hclean with hlo0 | hhi1
      · have hw0 : weightSlice ((2 * q) * 2 ^ b') (2 ^ b') out = 0 := by
          rw [hlo_w, ← hq_lo]
          exact weightSlice_all_false _ _ _ hlo0
        have hzL_eq : zL = 2 ^ b' := by
          have := weightSlice_of_sorted ((2 * q) * 2 ^ b') (2 ^ b') zL hzL_le out hzL
          omega
        refine ⟨2 ^ b' + zH, by omega, ?_⟩
        intro i hi
        by_cases hlt : i < 2 ^ b'
        · change applyXorNet (bitonicCleanup b') (xorLayer (2 ^ b') v) (q * 2 ^ (b' + 1) + i) = _
          rw [hq_lo, hzL i hlt, hzL_eq]
          simp [show ¬ (2 ^ b' ≤ i) by omega, show ¬ (2 ^ b' + zH ≤ i) by omega]
        · have hi' : i - 2 ^ b' < 2 ^ b' := by omega
          have hidx : q * 2 ^ (b' + 1) + i = (2 * q + 1) * 2 ^ b' + (i - 2 ^ b') := by
            rw [← hq_hi]; omega
          change applyXorNet (bitonicCleanup b') (xorLayer (2 ^ b') v) (q * 2 ^ (b' + 1) + i) = _
          rw [hidx, hzH (i - 2 ^ b') hi']
          by_cases hz : zH ≤ i - 2 ^ b'
          · simp [hz, show 2 ^ b' + zH ≤ i by omega]
          · simp [hz, show ¬ (2 ^ b' + zH ≤ i) by omega]
      · have hwH : weightSlice ((2 * q + 1) * 2 ^ b') (2 ^ b') out = 2 ^ b' := by
          rw [hhi_w, ← hq_hi]
          exact weightSlice_all_true _ _ _ hhi1
        have hzH_eq : zH = 0 := by
          have := weightSlice_of_sorted ((2 * q + 1) * 2 ^ b') (2 ^ b') zH hzH_le out hzH
          omega
        refine ⟨zL, by omega, ?_⟩
        intro i hi
        by_cases hlt : i < 2 ^ b'
        · change applyXorNet (bitonicCleanup b') (xorLayer (2 ^ b') v) (q * 2 ^ (b' + 1) + i) = _
          rw [hq_lo, hzL i hlt]
        · have hi' : i - 2 ^ b' < 2 ^ b' := by omega
          have hidx : q * 2 ^ (b' + 1) + i = (2 * q + 1) * 2 ^ b' + (i - 2 ^ b') := by
            rw [← hq_hi]; omega
          change applyXorNet (bitonicCleanup b') (xorLayer (2 ^ b') v) (q * 2 ^ (b' + 1) + i) = _
          rw [hidx, hzH (i - 2 ^ b') hi', hzH_eq]
          simp [show zL ≤ i by omega]
    exact ⟨hsorted, hwt_full⟩

/-! ### Part 5: Recursive Half-Mirror Multi-Way Top-K Merge (`M = 2^a`, `K = 2^b`) -/

/-- Pure-XOR schedule for unordered `M × K → Top-K` (`M = 2^a` sorted runs of length `K = 2^b`):
    - `a = 0`: `[]` (already 1 run)
    - `a = 1`: `[2^(b+1) - 1]` (1 half-mirror layer)
    - `a + 2`: `[2^(a+2+b) - 1] ++ bitonicCleanup b ++ halfMirrorUnordered (a + 1) b`! -/
def halfMirrorUnordered (a b : Nat) : List Nat :=
  match a with
  | 0 => []
  | 1 => [2 ^ (b + 1) - 1]
  | a' + 2 => (2 ^ (a' + 2 + b) - 1) :: (bitonicCleanup b ++ halfMirrorUnordered (a' + 1) b)

/-- Pure-XOR schedule for sorted `M × K → SortedTop-K`:
    unordered Half-Mirror merge followed by `bitonicCleanup b`! -/
def halfMirrorSorted (a b : Nat) : List Nat :=
  halfMirrorUnordered a b ++ bitonicCleanup b

/-- **EXACT DEPTH FORMULA 1 (Unordered `M × K → Top-K`):**
    For ALL `a ≥ 1, b ≥ 0`:
      `(halfMirrorUnordered a b).length = (a - 1) * b + a`! -/
theorem halfMirrorUnordered_length (a b : Nat) (ha : 1 ≤ a) :
    (halfMirrorUnordered a b).length = (a - 1) * b + a := by
  induction a with
  | zero => omega
  | succ a' ih =>
    cases a' with
    | zero =>
      simp [halfMirrorUnordered]
    | succ a'' =>
      simp only [halfMirrorUnordered, List.length_cons, List.length_append, bitonicCleanup_length]
      rw [ih (by omega)]
      have h1 : a'' + 1 - 1 = a'' := by omega
      have h2 : a'' + 2 - 1 = a'' + 1 := by omega
      rw [h1, h2, Nat.add_mul, Nat.one_mul]
      omega

/-- **EXACT DEPTH FORMULA 2 (Sorted `M × K → SortedTop-K`):**
    For ALL `a ≥ 1, b ≥ 0`:
      `(halfMirrorSorted a b).length = a * (b + 1)`! -/
theorem halfMirrorSorted_length (a b : Nat) (ha : 1 ≤ a) :
    (halfMirrorSorted a b).length = a * (b + 1) := by
  unfold halfMirrorSorted
  rw [List.length_append, halfMirrorUnordered_length a b ha, bitonicCleanup_length]
  cases a with
  | zero => omega
  | succ a' =>
    have : a' + 1 - 1 = a' := by omega
    rw [this, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

/-- Algebraic helper: taking `min K` over paired sums commutes with taking global `min K`! -/
private theorem min_sum_pair (K x y : Nat) :
    min K (min K x + min K y) = min K (x + y) := by
  omega

/-- Sum of `M = 2^a` block weights equals the full slice weight on `[base, base + 2^(a+b))`. -/
private theorem weightSlice_blocks_split (base a b : Nat) (v : Nat → Bool) :
    weightSlice base (2 ^ (a + 1 + b)) v =
    weightSlice base (2 ^ (a + b)) v + weightSlice (base + 2 ^ (a + b)) (2 ^ (a + b)) v := by
  have hpow : 2 ^ (a + 1 + b) = 2 ^ (a + b) + 2 ^ (a + b) := by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [hpow, weightSlice_add]

/-- Core Halving Step on a `2^(a+1+b)`-aligned segment `[Q * 2^(a+1+b), (Q + 1) * 2^(a+1+b))`:
    Given `2^(a+1)` ascending sorted `K`-blocks (`K = 2^b`), applying ONE Half-Mirror layer
    `mask = 2^(a+1+b) - 1` produces in the upper half `[Q * 2^(a+1+b) + 2^(a+b), (Q + 1) * 2^(a+1+b))`
    `2^a` bitonic `K`-blocks whose combined `min K` weight equals `min K` of the whole segment! -/
private theorem halfMirror_halve_step (a b Q : Nat) (v : Nat → Bool)
    (hblocks : ∀ m, m < 2 ^ (a + 1) →
      IsSortedSlice (Q * 2 ^ (a + 1 + b) + m * 2 ^ b) (2 ^ b) v) :
    let N := 2 ^ (a + 1 + b)
    let half := 2 ^ (a + b)
    let K := 2 ^ b
    let base := Q * N
    let v' := xorLayer (N - 1) v
    (∀ m, m < 2 ^ a → IsBitonicSlice (base + half + m * K) K v') ∧
    min K (weightSlice (base + half) half v') = min K (weightSlice base N v) := by
  let N := 2 ^ (a + 1 + b)
  let half := 2 ^ (a + b)
  let K := 2 ^ b
  let base := Q * N
  have hN_eq : N = 2 * half := by
    dsimp only [N, half]
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hhalf_eq : half = 2 ^ a * K := by
    dsimp only [half, K]; rw [Nat.pow_add]
  have hN_blocks : N = 2 ^ (a + 1) * K := by
    dsimp only [N, K]; rw [Nat.pow_add]
  -- For each upper block `m < 2^a` (global block index `2^a + m`), its half-mirror partner
  -- is lower block `2^a - 1 - m`!
  have hpair_block : ∀ m, m < 2 ^ a →
      let baseA := base + (2 ^ a - 1 - m) * K
      let baseB := base + half + m * K
      weightSlice baseB K (xorLayer (N - 1) v) =
        min K (weightSlice baseA K v + weightSlice baseB K v) ∧
      IsBitonicSlice baseB K (xorLayer (N - 1) v) := by
    intro m hm
    let baseA := base + (2 ^ a - 1 - m) * K
    let baseB := base + half + m * K
    apply halfMirror_block_topK_bitonic (a + 1 + b) K baseA baseB v
    · intro j hj
      have hposK : 1 ≤ K := Nat.one_le_pow b 2 (by omega)
      have hr_lt : half + m * K + j < N := by
        have h1 : (m + 1) * K ≤ 2 ^ a * K := Nat.mul_le_mul_right K (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hxp := xor_pow2_sub_one Q (half + m * K + j) (a + 1 + b) hr_lt
      have hidxB : baseB + j = Q * N + (half + m * K + j) := by dsimp only [baseB, base]; omega
      have hidxA : Q * N + (N - 1 - (half + m * K + j)) = baseA + (K - 1 - j) := by
        dsimp only [baseA, base]
        have hmul : (2 ^ a - 1 - m) * K + (m + 1) * K = 2 ^ a * K := by
          rw [← Nat.add_mul]
          have : 2 ^ a - 1 - m + (m + 1) = 2 ^ a := by omega
          rw [this]
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      rw [hidxB, hxp, hidxA]
      refine ⟨rfl, ?_⟩
      dsimp only [baseA, baseB]
      have h1 : (2 ^ a - 1 - m) * K + K ≤ 2 ^ a * K := by
        have : (2 ^ a - 1 - m + 1) * K ≤ 2 ^ a * K := Nat.mul_le_mul_right K (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        exact this
      omega
    · have hmA : 2 ^ a - 1 - m < 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
      exact hblocks (2 ^ a - 1 - m) hmA
    · have hmB : 2 ^ a + m < 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
      have hB := hblocks (2 ^ a + m) hmB
      have hrew : Q * 2 ^ (a + 1 + b) + (2 ^ a + m) * 2 ^ b = baseB := by
        dsimp only [baseB, base, half, K, N]
        rw [Nat.add_mul, ← Nat.pow_add]; omega
      rwa [hrew] at hB
  constructor
  · intro m hm; exact (hpair_block m hm).2
  · -- Prove `min K (weightSlice (base + half) half v') = min K (weightSlice base N v)`
    -- by summing over `t = 0 .. 2^a` paired blocks!
    rw [weightSlice_blocks_split base a b v]
    -- Show by induction on `t ≤ 2^a` that:
    -- `min K (weightSlice (base + half) (t * K) v') =
    --  min K (weightSlice (base + (2^a - t) * K) (t * K) v + weightSlice (base + half) (t * K) v)`!
    have hsum_t : ∀ t, t ≤ 2 ^ a →
        min K (weightSlice (base + half) (t * K) (xorLayer (N - 1) v)) =
        min K (weightSlice (base + (2 ^ a - t) * K) (t * K) v +
               weightSlice (base + half) (t * K) v) := by
      intro t
      induction t with
      | zero => intro _; simp [weightSlice]
      | succ t' iht =>
        intro ht
        have ht_lt : t' < 2 ^ a := by omega
        have hstep_mul : (t' + 1) * K = t' * K + K := by rw [Nat.add_mul, Nat.one_mul]
        have hstep_rev : (t' + 1) * K = K + t' * K := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hstep_mul, weightSlice_add (base + half) (t' * K) K (xorLayer (N - 1) v),
            weightSlice_add (base + half) (t' * K) K v]
        have hrev_base : base + (2 ^ a - (t' + 1)) * K + K = base + (2 ^ a - t') * K := by
          have : (2 ^ a - (t' + 1)) * K + K = (2 ^ a - t') * K := by
            have h1 : (2 ^ a - (t' + 1) + 1) * K = (2 ^ a - t') * K := by
              congr 1; omega
            rw [Nat.add_mul, Nat.one_mul] at h1
            exact h1
          omega
        have hA_split : weightSlice (base + (2 ^ a - (t' + 1)) * K) (t' * K + K) v =
            weightSlice (base + (2 ^ a - 1 - t') * K) K v +
            weightSlice (base + (2 ^ a - t') * K) (t' * K) v := by
          have hsub_eq : 2 ^ a - (t' + 1) = 2 ^ a - 1 - t' := by omega
          rw [show t' * K + K = K + t' * K by omega, weightSlice_add, hrev_base, hsub_eq]
        rw [hA_split]
        have hblk := (hpair_block t' ht_lt).1
        have hih := iht (by omega)
        -- Combine via `min_sum_pair`!
        calc min K (weightSlice (base + half) (t' * K) (xorLayer (N - 1) v) +
                    weightSlice (base + half + t' * K) K (xorLayer (N - 1) v))
            = min K (min K (weightSlice (base + half) (t' * K) (xorLayer (N - 1) v)) +
                     min K (weightSlice (base + half + t' * K) K (xorLayer (N - 1) v))) :=
                (min_sum_pair K _ _).symm
          _ = min K (min K (weightSlice (base + (2 ^ a - t') * K) (t' * K) v +
                            weightSlice (base + half) (t' * K) v) +
                     min K (min K (weightSlice (base + (2 ^ a - 1 - t') * K) K v +
                                   weightSlice (base + half + t' * K) K v))) := by
                rw [hih, hblk]
          _ = min K (min K (weightSlice (base + (2 ^ a - t') * K) (t' * K) v +
                            weightSlice (base + half) (t' * K) v) +
                     min K (weightSlice (base + (2 ^ a - 1 - t') * K) K v +
                            weightSlice (base + half + t' * K) K v)) := by
                have hmin_idem : ∀ x, min K (min K x) = min K x := fun x => by omega
                rw [hmin_idem]
          _ = min K ((weightSlice (base + (2 ^ a - t') * K) (t' * K) v +
                      weightSlice (base + half) (t' * K) v) +
                     (weightSlice (base + (2 ^ a - 1 - t') * K) K v +
                      weightSlice (base + half + t' * K) K v)) :=
                min_sum_pair K _ _
          _ = min K (weightSlice (base + (2 ^ a - 1 - t') * K) K v +
                     weightSlice (base + (2 ^ a - t') * K) (t' * K) v +
                     (weightSlice (base + half) (t' * K) v +
                      weightSlice (base + half + t' * K) K v)) := by
                congr 1; omega
    have hfull := hsum_t (2 ^ a) (Nat.le_refl _)
    simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hfull
    rw [← hhalf_eq] at hfull
    exact hfull

/-- Generalized inductive correctness of `halfMirrorUnordered a b` on ANY `2^(a+b)`-aligned
    segment `[Q * 2^(a+b), (Q + 1) * 2^(a+b))`! -/
theorem halfMirrorUnordered_aligned_correct (a b : Nat) (ha : 1 ≤ a) :
    ∀ (Q : Nat) (v : Nat → Bool),
      (∀ m, m < 2 ^ a → IsSortedSlice (Q * 2 ^ (a + b) + m * 2 ^ b) (2 ^ b) v) →
      let out := applyXorNet (halfMirrorUnordered a b) v
      let topBase := Q * 2 ^ (a + b) + (2 ^ a - 1) * 2 ^ b
      weightSlice topBase (2 ^ b) out = min (2 ^ b) (weightSlice (Q * 2 ^ (a + b)) (2 ^ (a + b)) v) ∧
      IsBitonicSlice topBase (2 ^ b) out := by
  induction a with
  | zero => omega
  | succ a' ih =>
    cases a' with
    | zero =>
      -- Base case `a = 1` (`M = 2` runs): single Half-Mirror layer `[2^(b+1) - 1]`!
      intro Q v hblocks
      simp only [halfMirrorUnordered, applyXorNet, Nat.zero_add, Nat.pow_one]
      have hstep := halfMirror_halve_step 0 b Q v (by simpa using hblocks)
      dsimp only at hstep
      obtain ⟨hbit, hwt⟩ := hstep
      have h2 : (2 - 1) * 2 ^ b = 2 ^ b := by simp
      have h4 : 0 + b = b := Nat.zero_add b
      have h5 : 0 + 1 + b = 1 + b := rfl
      have hbit0 := hbit 0 (by omega)
      simp only [h4, h5, Nat.zero_mul, Nat.add_zero] at hbit0 hwt
      have hmin_eq : min (2 ^ b) (weightSlice (Q * 2 ^ (1 + b) + 2 ^ b) (2 ^ b) (xorLayer (2 ^ (1 + b) - 1) v)) =
          weightSlice (Q * 2 ^ (1 + b) + 2 ^ b) (2 ^ b) (xorLayer (2 ^ (1 + b) - 1) v) :=
        Nat.min_eq_right (weightSlice_le _ _ _)
      rw [hmin_eq] at hwt
      rw [h2]
      have h1b : b + 1 = 1 + b := by omega
      rw [h1b]
      exact ⟨hwt, hbit0⟩
    | succ a'' =>
      -- Inductive step `a = a'' + 2`: halve → bitonicCleanup b → recurse on upper half (`2*Q + 1`)!
      intro Q v hblocks
      simp only [halfMirrorUnordered, applyXorNet, applyXorNet_append]
      have hstep := halfMirror_halve_step (a'' + 1) b Q v hblocks
      obtain ⟨hbit_all, hwt_half⟩ := hstep
      let v1 := xorLayer (2 ^ (a'' + 2 + b) - 1) v
      let v2 := applyXorNet (bitonicCleanup b) v1
      let Q' := 2 * Q + 1
      have hbase_eq : Q * 2 ^ (a'' + 2 + b) + 2 ^ (a'' + 1 + b) = Q' * 2 ^ (a'' + 1 + b) := by
        dsimp only [Q']
        have hpow : 2 ^ (a'' + 2 + b) = 2 * 2 ^ (a'' + 1 + b) := by
          have : a'' + 2 + b = (a'' + 1 + b) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm Q 2]
      -- Each of the `2^(a''+1)` blocks in the upper half is sorted by `bitonicCleanup b`
      -- while preserving its exact weight!
      have hv2_block : ∀ m, m < 2 ^ (a'' + 1) →
          IsSortedSlice (Q' * 2 ^ (a'' + 1 + b) + m * 2 ^ b) (2 ^ b) v2 ∧
          weightSlice (Q' * 2 ^ (a'' + 1 + b) + m * 2 ^ b) (2 ^ b) v2 =
          weightSlice (Q' * 2 ^ (a'' + 1 + b) + m * 2 ^ b) (2 ^ b) v1 := by
        intro m hm
        have halign : Q' * 2 ^ (a'' + 1 + b) + m * 2 ^ b =
            (Q' * 2 ^ (a'' + 1) + m) * 2 ^ b := by
          symm
          rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
        have hbit_m : IsBitonicSlice ((Q' * 2 ^ (a'' + 1) + m) * 2 ^ b) (2 ^ b) v1 := by
          rw [← halign, ← hbase_eq]
          exact hbit_all m hm
        have hres := bitonicCleanup_sorts b (Q' * 2 ^ (a'' + 1) + m) v1 hbit_m
        rwa [← halign] at hres
      -- Hence the total weight of the upper half `[Q' * 2^(a''+1+b), ...)` is preserved by `bitonicCleanup b`!
      have hv2_wt : weightSlice (Q' * 2 ^ (a'' + 1 + b)) (2 ^ (a'' + 1 + b)) v2 =
          weightSlice (Q' * 2 ^ (a'' + 1 + b)) (2 ^ (a'' + 1 + b)) v1 := by
        have hsum_t : ∀ t, t ≤ 2 ^ (a'' + 1) →
            weightSlice (Q' * 2 ^ (a'' + 1 + b)) (t * 2 ^ b) v2 =
            weightSlice (Q' * 2 ^ (a'' + 1 + b)) (t * 2 ^ b) v1 := by
          intro t
          induction t with
          | zero => intro _; simp [weightSlice]
          | succ t' iht =>
            intro ht
            have hmul : (t' + 1) * 2 ^ b = t' * 2 ^ b + 2 ^ b := by rw [Nat.add_mul, Nat.one_mul]
            rw [hmul, weightSlice_add, weightSlice_add, iht (by omega), (hv2_block t' (by omega)).2]
        have hpow : 2 ^ (a'' + 1 + b) = 2 ^ (a'' + 1) * 2 ^ b := Nat.pow_add 2 (a'' + 1) b
        simpa [← hpow] using hsum_t (2 ^ (a'' + 1)) (Nat.le_refl _)
      -- Now apply the inductive hypothesis to `halfMirrorUnordered (a'' + 1) b` on `Q'`!
      have hrec := ih (by omega) Q' v2 (fun m hm => (hv2_block m hm).1)
      have htop_eq : Q * 2 ^ (a'' + 2 + b) + (2 ^ (a'' + 2) - 1) * 2 ^ b =
          Q' * 2 ^ (a'' + 1 + b) + (2 ^ (a'' + 1) - 1) * 2 ^ b := by
        rw [← hbase_eq]
        have hpow1 : 2 ^ (a'' + 1 + b) = 2 ^ (a'' + 1) * 2 ^ b := Nat.pow_add 2 (a'' + 1) b
        have hpow2 : 2 ^ (a'' + 2) = 2 ^ (a'' + 1) + 2 ^ (a'' + 1) := by rw [Nat.pow_succ]; omega
        have hpos : 1 ≤ 2 ^ (a'' + 1) := Nat.one_le_pow (a'' + 1) 2 (by omega)
        have hsub : 2 ^ (a'' + 2) - 1 = 2 ^ (a'' + 1) + (2 ^ (a'' + 1) - 1) := by omega
        rw [hsub, Nat.add_mul, ← hpow1]
        omega
      rw [htop_eq]
      refine ⟨?_, hrec.2⟩
      rw [hrec.1, hv2_wt, ← hbase_eq, hwt_half]

/-- **MAIN THEOREM 1 (Half-Mirror Pure-XOR Multi-Way Unordered Top-K Merge):**
    For ALL `a ≥ 1` (`M = 2^a` sorted runs) and ALL `b ≥ 0` (`K = 2^b` run length),
    `halfMirrorUnordered a b` has exact depth `(a - 1) * b + a` Pure-XOR shuffles,
    places the exact global `Top-K` into the top `K` wires `[M * K - K, M * K)`,
    and leaves those top `K` wires bitonic! -/
theorem halfMirrorUnordered_correct (a b : Nat) (ha : 1 ≤ a) (v : Nat → Bool)
    (hruns : ∀ m, m < 2 ^ a → IsSortedSlice (m * 2 ^ b) (2 ^ b) v) :
    let out := applyXorNet (halfMirrorUnordered a b) v
    let topBase := (2 ^ a - 1) * 2 ^ b
    weightSlice topBase (2 ^ b) out = min (2 ^ b) (weightSlice 0 (2 ^ (a + b)) v) ∧
    IsBitonicSlice topBase (2 ^ b) out := by
  have h := halfMirrorUnordered_aligned_correct a b ha 0 v (by simpa using hruns)
  simpa using h

/-- **MAIN THEOREM 2 (Half-Mirror Pure-XOR Multi-Way Sorted Top-K Merge):**
    For ALL `a ≥ 1` (`M = 2^a` sorted runs) and ALL `b ≥ 0` (`K = 2^b` run length),
    `halfMirrorSorted a b` has exact depth `a * (b + 1)` Pure-XOR shuffles and outputs
    the exact global `Top-K` in ascending sorted order in the top `K` wires `[M * K - K, M * K)`! -/
theorem halfMirrorSorted_correct (a b : Nat) (ha : 1 ≤ a) (v : Nat → Bool)
    (hruns : ∀ m, m < 2 ^ a → IsSortedSlice (m * 2 ^ b) (2 ^ b) v) :
    let out := applyXorNet (halfMirrorSorted a b) v
    let topBase := (2 ^ a - 1) * 2 ^ b
    IsSortedSlice topBase (2 ^ b) out ∧
    weightSlice topBase (2 ^ b) out = min (2 ^ b) (weightSlice 0 (2 ^ (a + b)) v) := by
  obtain ⟨hwt, hbit⟩ := halfMirrorUnordered_correct a b ha v hruns
  unfold halfMirrorSorted
  rw [applyXorNet_append]
  have ⟨hsort, hwt2⟩ := bitonicCleanup_sorts b (2 ^ a - 1) (applyXorNet (halfMirrorUnordered a b) v) hbit
  exact ⟨hsort, hwt2.trans hwt⟩

/-- Exact kernel verification of the hardware schedules in `records/stream/`:
    `2×4`, `2×8`, `2×16`, `4×8` (5 shfl / 8 sorted), `8×4` (7 shfl / 9 sorted), `4×16` (6 shfl / 10 sorted). -/
theorem stream_schedules_exact :
    halfMirrorUnordered 1 2 = [7] ∧
    halfMirrorUnordered 1 3 = [15] ∧
    halfMirrorUnordered 1 4 = [31] ∧
    halfMirrorUnordered 2 3 = [31, 4, 2, 1, 15] ∧
    halfMirrorSorted 2 3 = [31, 4, 2, 1, 15, 4, 2, 1] ∧
    halfMirrorUnordered 3 2 = [31, 2, 1, 15, 2, 1, 7] ∧
    halfMirrorSorted 3 2 = [31, 2, 1, 15, 2, 1, 7, 2, 1] ∧
    halfMirrorUnordered 2 4 = [63, 8, 4, 2, 1, 31] ∧
    halfMirrorSorted 2 4 = [63, 8, 4, 2, 1, 31, 8, 4, 2, 1] := by
  decide

end HalfMirrorMerge

#print axioms HalfMirrorMerge.halfMirror_block_topK_bitonic
#print axioms HalfMirrorMerge.bitonicCleanup_sorts
#print axioms HalfMirrorMerge.halfMirrorUnordered_length
#print axioms HalfMirrorMerge.halfMirrorUnordered_correct
#print axioms HalfMirrorMerge.halfMirrorSorted_length
#print axioms HalfMirrorMerge.halfMirrorSorted_correct
