/-
  Machine-checked Lean 4 formalization of the Antipodal Mod-k 2-Way Merge Theorem:
    1. Exact Row-Alignment Identity (`antipodal_row_eq_div`):
         Decimating `A = [0..n1)` normally (`r = i % k`) and `B = [n1..n1+n2)` antipodally
         (`r = k - 1 - (j % k)`) maps EVERY global wire `x < n1 + n2` to row `x / k` in its
         column, so horizontal row `q` is ALWAYS the exact contiguous block
         `[q * k, min((q + 1) * k, n1 + n2))`.
    2. Core Spread-1 Collapse Lemma (`antipodal_spread_le_one`, `antipodal_col_zeros_bounds`):
         For ALL `k >= 2`, ALL sorted Boolean inputs `A` (zero-count `z1`) and `B`
         (zero-count `z2`), and EVERY column `r < k`, the post-recursion column
         zero-count `z(r)` satisfies
           `(z1 + z2) / k ≤ z(r) ≤ (z1 + z2) / k + 1`,
         so any two columns differ in zero-count (and 1-count) by AT MOST 1!
         By contrast, non-antipodal normal decimation has spread 2 (`normal_decimation_spread_two`).
    3. Single-Layer `Sort_k` Cleanup Theorem (`antipodal_step_sorts`):
         Because column zero-counts lie in `{Q, Q + 1}` with `Q = (z1 + z2) / k`, every row
         `q < Q` is all-0, every row `q > Q` is all-1, and row `Q` holds the exact remainder
         `(z1 + z2) % k` zeros. Hence a SINGLE parallel layer of `Sort_k` gates across rows
         sorts the entire `n1 + n2` output completely!
    4. End-to-End Recursive Correctness & Exact Depth Optimality
         (`antipodalMerge_correct`, `antipodalMergeDepth_le_iff`,
          `antipodalMergeDepth_eq_ceilLog`, `sortK_depth_lower_bound`):
         For ALL `k >= 2` and ALL `n1, n2`, recursive Antipodal Mod-k merge sorts all
         sorted Boolean inputs `(A, B)` in exact depth `ceilLog k (n1 + n2)` — matching
         the information-theoretic fan-in lower bound `n1 + n2 ≤ k^d`!
    5. Merge-Sort Depth Recurrence (`antipodalSortDepthPow2_eq_sum`):
         On `N = 2^m` wires, Antipodal Mod-k merge-sort achieves exact depth
         `∑_{j=1}^m ceilLog k (2^j)`.

  Zero external dependencies (pure core Lean 4), zero `sorry`.
-/

namespace AntipodalModK

/-! ### Part 1: Sorted Boolean Vectors, Zero-Counts, and Parallel `Sort_k` Layers -/

/-- The canonical ascending sorted Boolean vector with `z` leading `false`s (`0`s)
    followed by trailing `true`s (`1`s). -/
def sortedBool (z : Nat) (i : Nat) : Bool :=
  decide (z ≤ i)

/-- A Boolean vector `v` on `[0, n)` is sorted with `z` zeros iff `v i = sortedBool z i`
    for all `i < n`. -/
def IsSortedWithZeros (n z : Nat) (v : Nat → Bool) : Prop :=
  z ≤ n ∧ ∀ i, i < n → v i = sortedBool z i

/-- Count of `false`s (`0`s) of `v` on `[0, n)`. -/
def countZeros (n : Nat) (v : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => countZeros m v + if v m = false then 1 else 0

theorem countZeros_congr (n : Nat) (u v : Nat → Bool) (h : ∀ i, i < n → u i = v i) :
    countZeros n u = countZeros n v := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countZeros]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [h m (Nat.lt_succ_self m)]

theorem countZeros_le (n : Nat) (v : Nat → Bool) : countZeros n v ≤ n := by
  induction n with
  | zero => simp [countZeros]
  | succ m ih =>
    simp only [countZeros]
    split <;> omega

theorem countZeros_sortedBool (n z : Nat) (hz : z ≤ n) :
    countZeros n (sortedBool z) = z := by
  induction n generalizing z with
  | zero =>
    have : z = 0 := by omega
    subst this; rfl
  | succ m ih =>
    simp only [countZeros, sortedBool]
    by_cases hzm : z ≤ m
    · have h1 : decide (z ≤ m) = true := decide_eq_true hzm
      simp only [h1, Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
      exact ih z hzm
    · have hzeq : z = m + 1 := by omega
      subst hzeq
      have h1 : decide (m + 1 ≤ m) = false := decide_eq_false (by omega)
      simp only [h1, ↓reduceIte]
      have hall : countZeros m (sortedBool (m + 1)) = countZeros m (sortedBool m) := by
        apply countZeros_congr
        intro i hi
        simp only [sortedBool]
        have h1' : ¬ (m + 1 ≤ i) := by omega
        have h2' : ¬ (m ≤ i) := by omega
        simp [h1', h2']
      rw [hall, ih m (Nat.le_refl m)]

/-- Count of `false`s (`0`s) of `v` on a half-open slice `[start, start + len)`. -/
def countZerosSlice (start len : Nat) (v : Nat → Bool) : Nat :=
  countZeros len (fun i => v (start + i))

theorem countZerosSlice_all_false (start len : Nat) (v : Nat → Bool)
    (h : ∀ i, i < len → v (start + i) = false) :
    countZerosSlice start len v = len := by
  unfold countZerosSlice
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [countZeros]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [h m (Nat.lt_succ_self m)]

theorem countZerosSlice_all_true (start len : Nat) (v : Nat → Bool)
    (h : ∀ i, i < len → v (start + i) = true) :
    countZerosSlice start len v = 0 := by
  unfold countZerosSlice
  induction len with
  | zero => rfl
  | succ m ih =>
    simp only [countZeros]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    simp [h m (Nat.lt_succ_self m)]

/-- Splitting `countZeros (a + b) v` into `countZeros a v + countZerosSlice a b v`. -/
theorem countZeros_add (a b : Nat) (v : Nat → Bool) :
    countZeros (a + b) v = countZeros a v + countZerosSlice a b v := by
  induction b with
  | zero => simp [countZerosSlice, countZeros]
  | succ m ih =>
    have : a + (m + 1) = (a + m) + 1 := by omega
    rw [this]
    simp only [countZeros, countZerosSlice] at ih ⊢
    rw [ih]
    omega

/-! ### Part 2: Antipodal Mod-k Decimation & Core Spread-1 Collapse Lemma -/

/-- Normal decimation count: how many indices `i < m` satisfy `i % k = r`. -/
def colCountNormal (k m r : Nat) : Nat :=
  (m + k - 1 - r) / k

/-- Antipodal decimation count: how many indices `j < m` satisfy `(k - 1) - (j % k) = r`. -/
def colCountAntipodal (k m r : Nat) : Nat :=
  (m + r) / k

/-- Exact formula for `colCountNormal k m r` in terms of `m / k` and `m % k`. -/
theorem colCountNormal_eq (k m r : Nat) (hk : 2 ≤ k) (hr : r < k) :
    colCountNormal k m r = m / k + if r < m % k then 1 else 0 := by
  unfold colCountNormal
  have hdiv : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  have hmod : m % k < k := Nat.mod_lt m (by omega)
  have hrew : m + k - 1 - r = k * (m / k) + (m % k + k - 1 - r) := by omega
  rw [hrew, Nat.mul_add_div (by omega)]
  by_cases hlt : r < m % k
  · simp only [hlt, ↓reduceIte]
    have hq : (m % k + k - 1 - r) / k = 1 := by
      have hsub : m % k + k - 1 - r = k * 1 + (m % k - 1 - r) := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · simp only [hlt, ↓reduceIte, Nat.add_zero]
    have hq : (m % k + k - 1 - r) / k = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Exact formula for `colCountAntipodal k m r` in terms of `m / k` and `m % k`. -/
theorem colCountAntipodal_eq (k m r : Nat) (hk : 2 ≤ k) (hr : r < k) :
    colCountAntipodal k m r = m / k + if k ≤ m % k + r then 1 else 0 := by
  unfold colCountAntipodal
  have hdiv : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
  have hmod : m % k < k := Nat.mod_lt m (by omega)
  have hrew : m + r = k * (m / k) + (m % k + r) := by omega
  rw [hrew, Nat.mul_add_div (by omega)]
  by_cases hge : k ≤ m % k + r
  · simp only [hge, ↓reduceIte]
    have hq : (m % k + r) / k = 1 := by
      have hsub : m % k + r = k * 1 + (m % k + r - k) := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · simp only [hge, ↓reduceIte, Nat.add_zero]
    have hq : (m % k + r) / k = 0 := Nat.div_eq_of_lt (by omega)
    omega

/-- Total zero-count in merged column `r` under Antipodal Mod-k decimation of `(z1, z2)`. -/
def antipodalColZeros (k z1 z2 r : Nat) : Nat :=
  colCountNormal k z1 r + colCountAntipodal k z2 r

/-- **CORE LEMMA 1 (Exact Quotient Enclosure):**
    For ALL `k ≥ 2`, ALL `z1, z2 : Nat`, and EVERY column `r < k`,
      `(z1 + z2) / k ≤ antipodalColZeros k z1 z2 r ≤ (z1 + z2) / k + 1`! -/
theorem antipodal_col_zeros_bounds (k z1 z2 r : Nat) (hk : 2 ≤ k) (hr : r < k) :
    (z1 + z2) / k ≤ antipodalColZeros k z1 z2 r ∧
    antipodalColZeros k z1 z2 r ≤ (z1 + z2) / k + 1 := by
  unfold antipodalColZeros
  rw [colCountNormal_eq k z1 r hk hr, colCountAntipodal_eq k z2 r hk hr]
  have hd1 : z1 = k * (z1 / k) + z1 % k := (Nat.div_add_mod z1 k).symm
  have hd2 : z2 = k * (z2 / k) + z2 % k := (Nat.div_add_mod z2 k).symm
  have hm1 : z1 % k < k := Nat.mod_lt z1 (by omega)
  have hm2 : z2 % k < k := Nat.mod_lt z2 (by omega)
  have hsum : z1 + z2 = k * (z1 / k + z2 / k) + (z1 % k + z2 % k) := by
    rw [Nat.mul_add]; omega
  have hqsum : (z1 + z2) / k = z1 / k + z2 / k + (z1 % k + z2 % k) / k := by
    rw [hsum, Nat.mul_add_div (by omega)]
  rw [hqsum]
  by_cases hcarry : k ≤ z1 % k + z2 % k
  · have hq1 : (z1 % k + z2 % k) / k = 1 := by
      have hsub : z1 % k + z2 % k = k * 1 + (z1 % k + z2 % k - k) := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    rw [hq1]
    by_cases h1 : r < z1 % k <;> by_cases h2 : k ≤ z2 % k + r <;> simp [h1, h2] <;> omega
  · have hq0 : (z1 % k + z2 % k) / k = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq0]
    by_cases h1 : r < z1 % k <;> by_cases h2 : k ≤ z2 % k + r <;> simp [h1, h2] <;> omega

/-- **CORE LEMMA 2 (Spread-1 Collapse):**
    For ALL `k ≥ 2`, ALL `z1, z2 : Nat`, and ANY two columns `r1, r2 < k`,
    the merged zero-counts differ by AT MOST 1! -/
theorem antipodal_spread_le_one (k z1 z2 r1 r2 : Nat) (hk : 2 ≤ k)
    (hr1 : r1 < k) (hr2 : r2 < k) :
    antipodalColZeros k z1 z2 r1 ≤ antipodalColZeros k z1 z2 r2 + 1 ∧
    antipodalColZeros k z1 z2 r2 ≤ antipodalColZeros k z1 z2 r1 + 1 := by
  have ⟨h1l, h1u⟩ := antipodal_col_zeros_bounds k z1 z2 r1 hk hr1
  have ⟨h2l, h2u⟩ := antipodal_col_zeros_bounds k z1 z2 r2 hk hr2
  omega

/-- **Exact Upper Bound for Column Lengths:**
    Every merged column has length `≤ (n1 + n2 + k - 1) / k` (i.e., `⌈(n1 + n2) / k⌉`). -/
theorem antipodal_col_len_le_ceil (k n1 n2 r : Nat) (hk : 2 ≤ k) (hr : r < k) :
    antipodalColZeros k n1 n2 r ≤ (n1 + n2 + k - 1) / k := by
  have ⟨_, hu⟩ := antipodal_col_zeros_bounds k n1 n2 r hk hr
  by_cases hmod : (n1 + n2) % k = 0
  · unfold antipodalColZeros
    rw [colCountNormal_eq k n1 r hk hr, colCountAntipodal_eq k n2 r hk hr]
    have hm1 : n1 % k < k := Nat.mod_lt n1 (by omega)
    have hm2 : n2 % k < k := Nat.mod_lt n2 (by omega)
    have hd1 : n1 = k * (n1 / k) + n1 % k := (Nat.div_add_mod n1 k).symm
    have hd2 : n2 = k * (n2 / k) + n2 % k := (Nat.div_add_mod n2 k).symm
    have hsum : n1 + n2 = k * (n1 / k + n2 / k) + (n1 % k + n2 % k) := by
      rw [Nat.mul_add]; omega
    have hrem : (n1 % k + n2 % k) % k = 0 := by
      have : (n1 + n2) % k = (n1 % k + n2 % k) % k := by
        rw [hsum, Nat.mul_add_mod]
      omega
    have hceil : (n1 + n2 + k - 1) / k = (n1 + n2) / k := by
      have hmul : n1 + n2 = k * ((n1 + n2) / k) := by
        have := Nat.div_add_mod (n1 + n2) k
        rw [hmod, Nat.add_zero] at this
        exact this.symm
      have hrew : n1 + n2 + k - 1 = k * ((n1 + n2) / k) + (k - 1) := by omega
      have h0 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hrew, Nat.mul_add_div (by omega), h0, Nat.add_zero]
    rw [hceil, hsum, Nat.mul_add_div (by omega)]
    by_cases hz : n1 % k = 0
    · have hz2 : n2 % k = 0 := by
        rw [hz, Nat.zero_add] at hrem
        rw [Nat.mod_eq_of_lt hm2] at hrem
        exact hrem
      rw [hz, hz2]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.zero_add]
      have h1 : ¬ (k ≤ r) := by omega
      simp [h1]
    · have hsumk : n1 % k + n2 % k = k := by
        by_cases hlt : n1 % k + n2 % k < k
        · rw [Nat.mod_eq_of_lt hlt] at hrem; omega
        · have hsub : n1 % k + n2 % k = k * 1 + (n1 % k + n2 % k - k) := by omega
          rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hrem
          omega
      rw [hsumk, Nat.div_self (by omega)]
      by_cases h1 : r < n1 % k <;> by_cases h2 : k ≤ n2 % k + r <;> simp [h1, h2] <;> omega
  · have hceil : (n1 + n2) / k + 1 = (n1 + n2 + k - 1) / k := by
      have hdiv : n1 + n2 = k * ((n1 + n2) / k) + (n1 + n2) % k := (Nat.div_add_mod (n1 + n2) k).symm
      have hm : (n1 + n2) % k < k := Nat.mod_lt (n1 + n2) (by omega)
      have hrew : n1 + n2 + k - 1 = k * ((n1 + n2) / k + 1) + ((n1 + n2) % k - 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h0 : ((n1 + n2) % k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hrew, Nat.mul_add_div (by omega), h0, Nat.add_zero]
    omega

/-- **Contrast Theorem (Why Antipodal Decimation Is Necessary):**
    Non-antipodal normal decimation of BOTH `A` and `B` has spread 2 for EVERY `k ≥ 2`
    (witness: `z1 = 1, z2 = 1`, where column `0` receives 2 zeros and column `1` receives 0). -/
theorem normal_decimation_spread_two (k : Nat) (hk : 2 ≤ k) :
    (colCountNormal k 1 0 + colCountNormal k 1 0) -
    (colCountNormal k 1 1 + colCountNormal k 1 1) = 2 := by
  rw [colCountNormal_eq k 1 0 hk (by omega), colCountNormal_eq k 1 1 hk (by omega)]
  have hd : 1 / k = 0 := Nat.div_eq_of_lt (by omega)
  have hm : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  rw [hd, hm]
  simp

/-! ### Part 3: The Exact Row-Alignment Identity (`row(x) = x / k`) & Single-Layer Cleanup -/

/-- Antipodal column assignment for global wire `x < n1 + n2` when `A = [0..n1)` and `B = [n1..n1+n2)`. -/
def antipodalCol (k n1 x : Nat) : Nat :=
  if x < n1 then x % k else k - 1 - ((x - n1) % k)

/-- Position (row index) of global wire `x` inside its antipodal column `antipodalCol k n1 x`. -/
def antipodalRow (k n1 x : Nat) : Nat :=
  if x < n1 then x / k
  else colCountNormal k n1 (antipodalCol k n1 x) + (x - n1) / k

theorem antipodalCol_lt (k n1 x : Nat) (hk : 2 ≤ k) : antipodalCol k n1 x < k := by
  unfold antipodalCol
  split
  · exact Nat.mod_lt x (by omega)
  · have : (x - n1) % k < k := Nat.mod_lt (x - n1) (by omega)
    omega

/-- **EXACT ROW-ALIGNMENT IDENTITY:**
    For EVERY `k ≥ 2`, EVERY `n1`, and EVERY global wire `x`, the position of wire `x`
    inside its antipodal column is EXACTLY `x / k`! -/
theorem antipodal_row_eq_div (k n1 x : Nat) (hk : 2 ≤ k) :
    antipodalRow k n1 x = x / k := by
  unfold antipodalRow
  split
  · rfl
  · rename_i hge
    unfold antipodalCol colCountNormal
    simp only [hge, ↓reduceIte]
    have hm : (x - n1) % k < k := Nat.mod_lt (x - n1) (by omega)
    have hsub : n1 + k - 1 - (k - 1 - (x - n1) % k) = n1 + (x - n1) % k := by omega
    rw [hsub]
    have hx : x = k * ((x - n1) / k) + (n1 + (x - n1) % k) := by
      have := Nat.div_add_mod (x - n1) k
      omega
    have hdiv : x / k = (x - n1) / k + (n1 + (x - n1) % k) / k :=
      calc x / k = (k * ((x - n1) / k) + (n1 + (x - n1) % k)) / k := congrArg (· / k) hx
        _ = (x - n1) / k + (n1 + (x - n1) % k) / k := Nat.mul_add_div (by omega) _ _
    omega

/-- Inside every horizontal row `q`, the map `x ↦ antipodalCol k n1 x` is INJECTIVE
    on `[q * k, (q + 1) * k)` (hence a bijection onto `Fin k` for full rows!). -/
theorem antipodalCol_inj_on_row (k n1 x y : Nat) (hk : 2 ≤ k)
    (hrow : x / k = y / k) (hcol : antipodalCol k n1 x = antipodalCol k n1 y) :
    x = y := by
  have hx := Nat.div_add_mod x k
  have hy := Nat.div_add_mod y k
  unfold antipodalCol at hcol
  by_cases h1 : x < n1 <;> by_cases h2 : y < n1
  · simp only [h1, h2, ↓reduceIte] at hcol
    rw [hrow] at hx
    omega
  · simp only [h1, h2, ↓reduceIte] at hcol
    have hm1 : x % k < k := Nat.mod_lt x (by omega)
    have hrow_y : colCountNormal k n1 (k - 1 - (y - n1) % k) + (y - n1) / k = y / k := by
      have := antipodal_row_eq_div k n1 y hk
      unfold antipodalRow antipodalCol at this
      simp only [h2, ↓reduceIte] at this
      exact this
    rw [← hcol, colCountNormal_eq k n1 (x % k) hk hm1] at hrow_y
    have hn1_ge : x / k ≤ n1 / k := Nat.div_le_div_right (Nat.le_of_lt h1)
    by_cases hlt : x % k < n1 % k
    · simp only [hlt, ↓reduceIte] at hrow_y
      have hge_y : n1 / k + 1 ≤ y / k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hrow_y)
      omega
    · simp only [hlt, ↓reduceIte, Nat.add_zero] at hrow_y
      have hge_y : n1 / k ≤ y / k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hrow_y)
      have : x / k < n1 / k := by
        have hd := Nat.div_add_mod n1 k
        by_cases heq : x / k = n1 / k
        · rw [heq] at hx; omega
        · omega
      omega
  · simp only [h1, h2, ↓reduceIte] at hcol
    have hm1 : y % k < k := Nat.mod_lt y (by omega)
    have hrow_x : colCountNormal k n1 (k - 1 - (x - n1) % k) + (x - n1) / k = x / k := by
      have := antipodal_row_eq_div k n1 x hk
      unfold antipodalRow antipodalCol at this
      simp only [h1, ↓reduceIte] at this
      exact this
    rw [hcol, colCountNormal_eq k n1 (y % k) hk hm1] at hrow_x
    have hn1_ge : y / k ≤ n1 / k := Nat.div_le_div_right (Nat.le_of_lt h2)
    by_cases hlt : y % k < n1 % k
    · simp only [hlt, ↓reduceIte] at hrow_x
      have hge_x : n1 / k + 1 ≤ x / k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hrow_x)
      omega
    · simp only [hlt, ↓reduceIte, Nat.add_zero] at hrow_x
      have hge_x : n1 / k ≤ x / k := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hrow_x)
      have : y / k < n1 / k := by
        have hd := Nat.div_add_mod n1 k
        by_cases heq : y / k = n1 / k
        · rw [heq] at hy; omega
        · omega
      omega
  · simp only [h1, h2, ↓reduceIte] at hcol
    have hm1 : (x - n1) % k < k := Nat.mod_lt (x - n1) (by omega)
    have hm2 : (y - n1) % k < k := Nat.mod_lt (y - n1) (by omega)
    have hmeq : (x - n1) % k = (y - n1) % k := by omega
    have hrx := antipodal_row_eq_div k n1 x hk
    have hry := antipodal_row_eq_div k n1 y hk
    unfold antipodalRow antipodalCol at hrx hry
    simp only [h1, h2, ↓reduceIte, hmeq] at hrx hry
    have hdiv_eq : (x - n1) / k = (y - n1) / k := by omega
    have hx' := Nat.div_add_mod (x - n1) k
    have hy' := Nat.div_add_mod (y - n1) k
    rw [hdiv_eq, hmeq] at hx'
    omega

/-- The post-recursion Boolean vector before the single `Sort_k` cleanup layer:
    every column `r = antipodalCol k n1 x` is sorted with `antipodalColZeros k z1 z2 r` zeros,
    and wire `x` sits at row `x / k` in that column! -/
def postRecursionVec (k n1 z1 z2 : Nat) (x : Nat) : Bool :=
  sortedBool (antipodalColZeros k z1 z2 (antipodalCol k n1 x)) (x / k)

/-- Helper: flipping ONE wire `w < N` from `true` to `false` increases `countZeros N` by 1. -/
private theorem countZeros_flip_one (N w : Nat) (u v : Nat → Bool) (hw : w < N)
    (hu : u w = true) (hv : v w = false) (hne : ∀ i, i < N → i ≠ w → u i = v i) :
    countZeros N v = countZeros N u + 1 := by
  induction N with
  | zero => omega
  | succ M ih =>
    simp only [countZeros]
    by_cases hwm : w = M
    · rw [hwm] at hu hv hne
      have hprev : countZeros M v = countZeros M u :=
        countZeros_congr M v u (fun i hi => (hne i (Nat.lt_succ_of_lt hi) (by omega)).symm)
      rw [hprev]
      simp [hu, hv]
    · have hw' : w < M := by omega
      have hstep := ih hw' (fun i hi hneq => hne i (Nat.lt_succ_of_lt hi) hneq)
      have hM : u M = v M := hne M (Nat.lt_succ_self M) (by omega)
      rw [hstep]
      simp [hM]
      split <;> omega

/-- Helper: given `r0 < k` and `q0 < colCountNormal k n1 r0 + colCountAntipodal k n2 r0`,
    construct the unique wire `w < n1 + n2` in column `r0` at row `q0`. -/
private theorem exists_wire_at_col_row (k n1 n2 r0 q0 : Nat) (hk : 2 ≤ k) (hr0 : r0 < k)
    (hq0 : q0 < colCountNormal k n1 r0 + colCountAntipodal k n2 r0) :
    ∃ w, w < n1 + n2 ∧ antipodalCol k n1 w = r0 ∧ w / k = q0 := by
  by_cases hqA : q0 < colCountNormal k n1 r0
  · refine ⟨k * q0 + r0, ?_, ?_, ?_⟩
    · unfold colCountNormal at hqA
      have h1 : k * (q0 + 1) ≤ n1 + k - 1 - r0 := by
        have hdm := Nat.mul_div_le (n1 + k - 1 - r0) k
        have hle : q0 + 1 ≤ (n1 + k - 1 - r0) / k := hqA
        exact Nat.le_trans (Nat.mul_le_mul_left k hle) hdm
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · have hw_n1 : k * q0 + r0 < n1 := by
        unfold colCountNormal at hqA
        have h1 : k * (q0 + 1) ≤ n1 + k - 1 - r0 := by
          have hdm := Nat.mul_div_le (n1 + k - 1 - r0) k
          exact Nat.le_trans (Nat.mul_le_mul_left k (show q0 + 1 ≤ (n1 + k - 1 - r0) / k from hqA)) hdm
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      unfold antipodalCol
      simp only [hw_n1, ↓reduceIte]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
    · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr0]
      omega
  · let qB := q0 - colCountNormal k n1 r0
    let w := n1 + k * qB + (k - 1 - r0)
    have hqB : qB < colCountAntipodal k n2 r0 := by omega
    have hge : ¬ (w < n1) := by omega
    have hcol : antipodalCol k n1 w = r0 := by
      unfold antipodalCol
      simp only [hge, ↓reduceIte]
      have hsub : w - n1 = k * qB + (k - 1 - r0) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨w, ?_, hcol, ?_⟩
    · unfold colCountAntipodal at hqB
      have h1 : k * (qB + 1) ≤ n2 + r0 := by
        have hdm := Nat.mul_div_le (n2 + r0) k
        exact Nat.le_trans (Nat.mul_le_mul_left k (show qB + 1 ≤ (n2 + r0) / k from hqB)) hdm
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · rw [← antipodal_row_eq_div k n1 w hk]
      unfold antipodalRow
      simp only [hge, ↓reduceIte, hcol]
      have hsub : w - n1 = k * qB + (k - 1 - r0) := by omega
      rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      omega

/-- Exact conservation of zeros across all `k` columns:
    `countZeros (n1 + n2) (postRecursionVec k n1 z1 z2) = z1 + z2`. -/
theorem countZeros_postRecursionVec (k n1 n2 z1 z2 : Nat) (hk : 2 ≤ k)
    (hz1 : z1 ≤ n1) (hz2 : z2 ≤ n2) :
    countZeros (n1 + n2) (postRecursionVec k n1 z1 z2) = z1 + z2 := by
  have hbase : countZeros (n1 + n2) (postRecursionVec k n1 0 0) = 0 := by
    have hall : ∀ i, i < n1 + n2 → postRecursionVec k n1 0 0 i = true := by
      intro i _
      unfold postRecursionVec sortedBool antipodalColZeros colCountNormal colCountAntipodal
      have hr : antipodalCol k n1 i < k := antipodalCol_lt k n1 i hk
      have h1 : (0 + k - 1 - antipodalCol k n1 i) / k = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (0 + antipodalCol k n1 i) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1, h2]
      simp
    have := countZerosSlice_all_true 0 (n1 + n2) (postRecursionVec k n1 0 0)
      (fun i hi => by simpa using hall i hi)
    simpa [countZerosSlice] using this
  have hinc1 : ∀ (a b : Nat), a < n1 → b ≤ n2 →
      countZeros (n1 + n2) (postRecursionVec k n1 (a + 1) b) =
      countZeros (n1 + n2) (postRecursionVec k n1 a b) + 1 := by
    intro a b ha hb
    let r0 := a % k
    have hr0 : r0 < k := Nat.mod_lt a (by omega)
    let q0 := antipodalColZeros k a b r0
    have hnorm_r0 : colCountNormal k (a + 1) r0 = colCountNormal k a r0 + 1 := by
      unfold colCountNormal
      have hd : a = k * (a / k) + r0 := (Nat.div_add_mod a k).symm
      have h1 : a + k - 1 - r0 = k * (a / k) + (k - 1) := by omega
      have h2 : a + 1 + k - 1 - r0 = k * (a / k + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hz1 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      have hz2 : 0 / k = 0 := Nat.zero_div k
      rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
    have hnorm_ne : ∀ r, r < k → r ≠ r0 → colCountNormal k (a + 1) r = colCountNormal k a r := by
      intro r hr hne
      unfold colCountNormal
      have hd : a = k * (a / k) + r0 := (Nat.div_add_mod a k).symm
      by_cases hlt : r < r0
      · have h1 : a + k - 1 - r = k * (a / k + 1) + (r0 - 1 - r) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : a + 1 + k - 1 - r = k * (a / k + 1) + (r0 - r) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hz1 : (r0 - 1 - r) / k = 0 := Nat.div_eq_of_lt (by omega)
        have hz2 : (r0 - r) / k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
      · have h1 : a + k - 1 - r = k * (a / k) + (r0 + k - 1 - r) := by omega
        have h2 : a + 1 + k - 1 - r = k * (a / k) + (r0 + k - r) := by omega
        have hz1 : (r0 + k - 1 - r) / k = 0 := Nat.div_eq_of_lt (by omega)
        have hz2 : (r0 + k - r) / k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
    have hq0_lt : q0 < colCountNormal k n1 r0 + colCountAntipodal k n2 r0 := by
      have hLA : colCountNormal k a r0 + 1 ≤ colCountNormal k n1 r0 := by
        rw [← hnorm_r0]; unfold colCountNormal; exact Nat.div_le_div_right (by omega)
      have hLB : colCountAntipodal k b r0 ≤ colCountAntipodal k n2 r0 := by
        unfold colCountAntipodal; exact Nat.div_le_div_right (by omega)
      dsimp only [q0, antipodalColZeros]; omega
    obtain ⟨w, hw_lt, hw_col, hw_div⟩ := exists_wire_at_col_row k n1 n2 r0 q0 hk hr0 hq0_lt
    apply countZeros_flip_one (n1 + n2) w (postRecursionVec k n1 a b) (postRecursionVec k n1 (a + 1) b) hw_lt
    · unfold postRecursionVec sortedBool; rw [hw_col, hw_div]; exact decide_eq_true (Nat.le_refl q0)
    · unfold postRecursionVec sortedBool; rw [hw_col, hw_div]
      have hqinc : antipodalColZeros k (a + 1) b r0 = q0 + 1 := by
        dsimp only [q0]; unfold antipodalColZeros; rw [hnorm_r0]; omega
      rw [hqinc]; exact decide_eq_false (by omega)
    · intro i hi hneq
      unfold postRecursionVec sortedBool
      by_cases hci : antipodalCol k n1 i = r0
      · rw [hci]
        have hdi : i / k ≠ q0 := by
          intro heq; apply hneq
          exact antipodalCol_inj_on_row k n1 i w hk (by rw [heq, hw_div]) (by rw [hci, hw_col])
        have hinc : antipodalColZeros k (a + 1) b r0 = q0 + 1 := by
          dsimp only [q0]; unfold antipodalColZeros; rw [hnorm_r0]; omega
        rw [hinc]
        change decide (q0 ≤ i / k) = decide (q0 + 1 ≤ i / k)
        by_cases hle : q0 ≤ i / k
        · simp [hle, show q0 + 1 ≤ i / k by omega]
        · simp [hle, show ¬ (q0 + 1 ≤ i / k) by omega]
      · have hsame : antipodalColZeros k (a + 1) b (antipodalCol k n1 i) =
            antipodalColZeros k a b (antipodalCol k n1 i) := by
          unfold antipodalColZeros; rw [hnorm_ne _ (antipodalCol_lt k n1 i hk) hci]
        rw [hsame]
  have hinc2 : ∀ (a b : Nat), a ≤ n1 → b < n2 →
      countZeros (n1 + n2) (postRecursionVec k n1 a (b + 1)) =
      countZeros (n1 + n2) (postRecursionVec k n1 a b) + 1 := by
    intro a b ha hb
    let r0 := k - 1 - (b % k)
    have hbmod : b % k < k := Nat.mod_lt b (by omega)
    have hr0 : r0 < k := by omega
    let q0 := antipodalColZeros k a b r0
    have hanti_r0 : colCountAntipodal k (b + 1) r0 = colCountAntipodal k b r0 + 1 := by
      unfold colCountAntipodal
      have hd : b = k * (b / k) + b % k := (Nat.div_add_mod b k).symm
      have h1 : b + r0 = k * (b / k) + (k - 1) := by omega
      have h2 : b + 1 + r0 = k * (b / k + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hz1 : (k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      have hz2 : 0 / k = 0 := Nat.zero_div k
      rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
    have hanti_ne : ∀ r, r < k → r ≠ r0 → colCountAntipodal k (b + 1) r = colCountAntipodal k b r := by
      intro r hr hne
      unfold colCountAntipodal
      have hd : b = k * (b / k) + b % k := (Nat.div_add_mod b k).symm
      by_cases hlt : r < r0
      · have h1 : b + r = k * (b / k) + (b % k + r) := by omega
        have h2 : b + 1 + r = k * (b / k) + (b % k + 1 + r) := by omega
        have hz1 : (b % k + r) / k = 0 := Nat.div_eq_of_lt (by omega)
        have hz2 : (b % k + 1 + r) / k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
      · have h1 : b + r = k * (b / k + 1) + (b % k + r - k) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have h2 : b + 1 + r = k * (b / k + 1) + (b % k + 1 + r - k) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hz1 : (b % k + r - k) / k = 0 := Nat.div_eq_of_lt (by omega)
        have hz2 : (b % k + 1 + r - k) / k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hz1, hz2]
    have hq0_lt : q0 < colCountNormal k n1 r0 + colCountAntipodal k n2 r0 := by
      have hLA : colCountNormal k a r0 ≤ colCountNormal k n1 r0 := by
        unfold colCountNormal; exact Nat.div_le_div_right (by omega)
      have hLB : colCountAntipodal k b r0 + 1 ≤ colCountAntipodal k n2 r0 := by
        rw [← hanti_r0]; unfold colCountAntipodal; exact Nat.div_le_div_right (by omega)
      dsimp only [q0, antipodalColZeros]; omega
    obtain ⟨w, hw_lt, hw_col, hw_div⟩ := exists_wire_at_col_row k n1 n2 r0 q0 hk hr0 hq0_lt
    apply countZeros_flip_one (n1 + n2) w (postRecursionVec k n1 a b) (postRecursionVec k n1 a (b + 1)) hw_lt
    · unfold postRecursionVec sortedBool; rw [hw_col, hw_div]; exact decide_eq_true (Nat.le_refl q0)
    · unfold postRecursionVec sortedBool; rw [hw_col, hw_div]
      have hqinc : antipodalColZeros k a (b + 1) r0 = q0 + 1 := by
        dsimp only [q0]; unfold antipodalColZeros; rw [hanti_r0]; omega
      rw [hqinc]; exact decide_eq_false (by omega)
    · intro i hi hneq
      unfold postRecursionVec sortedBool
      by_cases hci : antipodalCol k n1 i = r0
      · rw [hci]
        have hdi : i / k ≠ q0 := by
          intro heq; apply hneq
          exact antipodalCol_inj_on_row k n1 i w hk (by rw [heq, hw_div]) (by rw [hci, hw_col])
        have hinc : antipodalColZeros k a (b + 1) r0 = q0 + 1 := by
          dsimp only [q0]; unfold antipodalColZeros; rw [hanti_r0]; omega
        rw [hinc]
        change decide (q0 ≤ i / k) = decide (q0 + 1 ≤ i / k)
        by_cases hle : q0 ≤ i / k
        · simp [hle, show q0 + 1 ≤ i / k by omega]
        · simp [hle, show ¬ (q0 + 1 ≤ i / k) by omega]
      · have hsame : antipodalColZeros k a (b + 1) (antipodalCol k n1 i) =
            antipodalColZeros k a b (antipodalCol k n1 i) := by
          unfold antipodalColZeros; rw [hanti_ne _ (antipodalCol_lt k n1 i hk) hci]
        rw [hsame]
  have hstep1 : ∀ a, a ≤ n1 → countZeros (n1 + n2) (postRecursionVec k n1 a 0) = a := by
    intro a
    induction a with
    | zero => intro _; exact hbase
    | succ m ih => intro hm; rw [hinc1 m 0 (by omega) (Nat.zero_le n2), ih (by omega)]
  have hstep2 : ∀ b, b ≤ n2 → countZeros (n1 + n2) (postRecursionVec k n1 z1 b) = z1 + b := by
    intro b
    induction b with
    | zero => intro _; simpa using hstep1 z1 hz1
    | succ m ih => intro hm; rw [hinc2 z1 m hz1 (by omega), ih (by omega)]; omega
  exact hstep2 z2 hz2

/-- The single parallel row-cleanup layer of `Sort_k` gates:
    sorts each contiguous row block `[q * k, min((q + 1) * k, N))` of size `≤ k` in parallel! -/
def rowCleanupLayer (k N : Nat) (v : Nat → Bool) (x : Nat) : Bool :=
  if x < N then
    let q := x / k
    let start := q * k
    let len := min k (N - start)
    let z := countZerosSlice start len v
    decide (z ≤ x - start)
  else
    v x

/-- **MAIN CLEANUP THEOREM (Single-Layer `Sort_k` Completeness):**
    For ALL `k ≥ 2`, ALL `n1, n2`, and ALL sorted Boolean inputs with `z1 ≤ n1, z2 ≤ n2`,
    applying the SINGLE parallel `Sort_k` row-cleanup layer to `postRecursionVec k n1 z1 z2`
    yields the EXACT globally sorted output `sortedBool (z1 + z2)` on `[0, n1 + n2)`! -/
theorem antipodal_step_sorts (k n1 n2 z1 z2 : Nat) (hk : 2 ≤ k)
    (hz1 : z1 ≤ n1) (hz2 : z2 ≤ n2) :
    IsSortedWithZeros (n1 + n2) (z1 + z2)
      (rowCleanupLayer k (n1 + n2) (postRecursionVec k n1 z1 z2)) := by
  refine ⟨by omega, ?_⟩
  let v := postRecursionVec k n1 z1 z2
  have hZ_div : z1 + z2 = ((z1 + z2) / k) * k + (z1 + z2) % k := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (z1 + z2) k).symm
  have hR_lt : (z1 + z2) % k < k := Nat.mod_lt (z1 + z2) (by omega)
  have hbelow : ∀ x, x / k < (z1 + z2) / k → v x = false := by
    intro x hlt
    unfold v postRecursionVec sortedBool
    have ⟨hlo, _⟩ := antipodal_col_zeros_bounds k z1 z2 (antipodalCol k n1 x) hk
      (antipodalCol_lt k n1 x hk)
    exact decide_eq_false (by omega)
  have habove : ∀ x, (z1 + z2) / k < x / k → v x = true := by
    intro x hgt
    unfold v postRecursionVec sortedBool
    have ⟨_, hhi⟩ := antipodal_col_zeros_bounds k z1 z2 (antipodalCol k n1 x) hk
      (antipodalCol_lt k n1 x hk)
    exact decide_eq_true (by omega)
  have hrowQ : ((z1 + z2) / k) * k < n1 + n2 →
      countZerosSlice (((z1 + z2) / k) * k) (min k (n1 + n2 - ((z1 + z2) / k) * k)) v =
      (z1 + z2) % k := by
    intro hQk_lt
    let Q := (z1 + z2) / k
    let lenQ := min k (n1 + n2 - Q * k)
    have hQk_lt' : Q * k < n1 + n2 := hQk_lt
    have hlenQ_le : lenQ ≤ n1 + n2 - Q * k := Nat.min_le_right _ _
    have htot : countZeros (n1 + n2) v = z1 + z2 :=
      countZeros_postRecursionVec k n1 n2 z1 z2 hk hz1 hz2
    have hsumN : Q * k + lenQ + (n1 + n2 - (Q * k + lenQ)) = n1 + n2 := by omega
    have hsplit1 : countZeros (n1 + n2) v = countZeros (Q * k + lenQ) v +
        countZerosSlice (Q * k + lenQ) (n1 + n2 - (Q * k + lenQ)) v := by
      have h := countZeros_add (Q * k + lenQ) (n1 + n2 - (Q * k + lenQ)) v
      rwa [hsumN] at h
    have hsplit2 : countZeros (Q * k + lenQ) v = countZeros (Q * k) v +
        countZerosSlice (Q * k) lenQ v := countZeros_add (Q * k) lenQ v
    have hpre : countZeros (Q * k) v = Q * k := by
      have := countZerosSlice_all_false 0 (Q * k) v (fun i hi => by
        simp only [Nat.zero_add]
        apply hbelow i
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))
      simpa [countZerosSlice] using this
    have hpost : countZerosSlice (Q * k + lenQ) (n1 + n2 - (Q * k + lenQ)) v = 0 := by
      apply countZerosSlice_all_true
      intro i hi
      by_cases hfull : k ≤ n1 + n2 - Q * k
      · have hlenQ : lenQ = k := Nat.min_eq_left hfull
        apply habove
        have hge : (Q + 1) * k ≤ Q * k + lenQ + i := by rw [Nat.add_mul]; omega
        have hdiv_ge : Q + 1 ≤ (Q * k + lenQ + i) / k := by
          have := Nat.div_le_div_right (c := k) hge
          rwa [Nat.mul_div_cancel _ (by omega)] at this
        omega
      · have hlenQ : lenQ = n1 + n2 - Q * k := Nat.min_eq_right (by omega)
        omega
    change countZerosSlice (Q * k) lenQ v = (z1 + z2) % k
    have hZ_div' : z1 + z2 = Q * k + (z1 + z2) % k := hZ_div
    omega
  intro x hx
  unfold rowCleanupLayer sortedBool
  simp only [hx, ↓reduceIte]
  have hx_div : x = (x / k) * k + x % k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x k).symm
  have hx_mod : x % k < k := Nat.mod_lt x (by omega)
  have hsub : x - (x / k) * k = x % k := by omega
  by_cases hlt : x / k < (z1 + z2) / k
  · have hfull : k ≤ n1 + n2 - (x / k) * k := by
      have : (x / k + 1) * k ≤ ((z1 + z2) / k) * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul] at this
      omega
    have hmin : min k (n1 + n2 - (x / k) * k) = k := Nat.min_eq_left hfull
    have hcz : countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v = k := by
      rw [hmin]
      apply countZerosSlice_all_false
      intro i hi
      apply hbelow
      rw [Nat.mul_comm (x / k) k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]
      omega
    change decide (countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v ≤ x - (x / k) * k) =
      decide (z1 + z2 ≤ x)
    rw [hcz]
    have h1 : ¬ (k ≤ x - (x / k) * k) := by omega
    have h2 : ¬ (z1 + z2 ≤ x) := by
      have : (x / k + 1) * k ≤ ((z1 + z2) / k) * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.add_mul] at this
      omega
    simp [h1, h2]
  · by_cases heq : x / k = (z1 + z2) / k
    · have hQk_lt : ((z1 + z2) / k) * k < n1 + n2 := by
        rw [← heq]; omega
      have hcz : countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v = (z1 + z2) % k := by
        rw [heq]; exact hrowQ hQk_lt
      change decide (countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v ≤ x - (x / k) * k) =
        decide (z1 + z2 ≤ x)
      rw [hcz]
      have hiff : ((z1 + z2) % k ≤ x - (x / k) * k) ↔ (z1 + z2 ≤ x) := by
        rw [heq] at hx_div hsub ⊢; omega
      by_cases h : z1 + z2 ≤ x
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    · have hgt : (z1 + z2) / k < x / k := by omega
      have hcz : countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v = 0 := by
        apply countZerosSlice_all_true
        intro i hi
        have hik : i < k := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
        apply habove
        rw [Nat.mul_comm (x / k) k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hik]
        omega
      change decide (countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k)) v ≤ x - (x / k) * k) =
        decide (z1 + z2 ≤ x)
      rw [hcz]
      have h2 : z1 + z2 ≤ x := by
        have : ((z1 + z2) / k + 1) * k ≤ (x / k) * k := Nat.mul_le_mul_right k (by omega)
        rw [Nat.add_mul] at this
        omega
      simp [h2]

/-! ### Part 4: End-to-End Recursive Antipodal Mod-k Merge Algorithm & Correctness -/

/-- Exact recursive Antipodal Mod-k 2-Way Merge operator on a Boolean vector `v`
    whose prefix `[0, n1)` is sorted `A` and `[n1, n1 + n2)` is sorted `B`:
    - If `n1 + n2 ≤ 1`: identity (depth 0).
    - If `n1 + n2 ≤ k`: single `Sort_k` gate on `[0, n1 + n2)` (depth 1).
    - Otherwise: decimate into `k` antipodal columns `r : Fin k`, recursively merge
      `(A_r, B_r)` in parallel, place back at `(col, row)`, and apply ONE parallel
      `rowCleanupLayer` of `Sort_k` gates! -/
def antipodalMerge (k n1 n2 : Nat) (v : Nat → Bool) : Nat → Bool :=
  if hk : 2 ≤ k then
    if n1 + n2 ≤ 1 then v
    else if n1 + n2 ≤ k then
      let z := countZeros (n1 + n2) v
      fun x => if x < n1 + n2 then sortedBool z x else v x
    else
      let colMerged (r : Fin k) : Nat → Bool :=
        let m1 := colCountNormal k n1 r.val
        let m2 := colCountAntipodal k n2 r.val
        let colInput (p : Nat) : Bool :=
          if p < m1 then v (k * p + r.val)
          else v (n1 + k * (p - m1) + (k - 1 - r.val))
        antipodalMerge k m1 m2 colInput
      let postRec (x : Nat) : Bool :=
        if x < n1 + n2 then
          colMerged ⟨antipodalCol k n1 x, antipodalCol_lt k n1 x hk⟩ (x / k)
        else v x
      rowCleanupLayer k (n1 + n2) postRec
  else v
termination_by n1 + n2
decreasing_by
  have hlen : colCountNormal k n1 r.val + colCountAntipodal k n2 r.val ≤ (n1 + n2 + k - 1) / k :=
    antipodal_col_len_le_ceil k n1 n2 r.val hk r.isLt
  have hlt : (n1 + n2 + k - 1) / k < n1 + n2 := by
    have hmul : 2 * (n1 + n2) ≤ k * (n1 + n2) := Nat.mul_le_mul_right (n1 + n2) hk
    exact Nat.div_lt_of_lt_mul (by omega)
  exact Nat.lt_of_le_of_lt hlen hlt

/-- **END-TO-END RECURSIVE CORRECTNESS THEOREM:**
    For ALL `k ≥ 2`, ALL `n1, n2`, and EVERY Boolean input `v` whose `[0, n1)` is sorted with
    `z1` zeros and `[n1, n1 + n2)` is sorted with `z2` zeros, `antipodalMerge k n1 n2 v`
    outputs the EXACT globally sorted Boolean vector with `z1 + z2` zeros on `[0, n1 + n2)`! -/
theorem antipodalMerge_correct (k n1 n2 z1 z2 : Nat) (hk : 2 ≤ k)
    (hz1 : z1 ≤ n1) (hz2 : z2 ≤ n2) (v : Nat → Bool)
    (hA : ∀ i, i < n1 → v i = sortedBool z1 i)
    (hB : ∀ j, j < n2 → v (n1 + j) = sortedBool z2 j) :
    IsSortedWithZeros (n1 + n2) (z1 + z2) (antipodalMerge k n1 n2 v) := by
  unfold antipodalMerge
  simp only [hk, ↓reduceDIte]
  split
  · rename_i hle1
    refine ⟨by omega, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    by_cases hn1 : n1 = 0
    · have hz10 : z1 = 0 := by omega
      subst hn1; subst hz10
      simpa using hB 0 (by omega)
    · have hn2 : n2 = 0 := by omega
      have hz20 : z2 = 0 := by omega
      subst hn2; subst hz20
      simpa using hA 0 (by omega)
  · split
    · rename_i _ hlek
      -- Single `Sort_k` gate on `[0, n1 + n2)`: count of zeros is `z1 + z2`.
      have hcz : countZeros (n1 + n2) v = z1 + z2 := by
        rw [countZeros_add n1 n2 v]
        have hcz1 : countZeros n1 v = z1 := by
          rw [countZeros_congr n1 v (sortedBool z1) hA]
          exact countZeros_sortedBool n1 z1 hz1
        have hcz2 : countZerosSlice n1 n2 v = z2 := by
          unfold countZerosSlice
          rw [countZeros_congr n2 (fun i => v (n1 + i)) (sortedBool z2) hB]
          exact countZeros_sortedBool n2 z2 hz2
        omega
      refine ⟨by omega, ?_⟩
      intro i hi
      simp only [hi, ↓reduceIte, hcz]
    · rename_i hgt1 hgtk
      -- Inductive step: each column `r : Fin k` receives sorted `(A_r, B_r)` with `(zA(r), zB(r))` zeros!
      have hcol_sorted : ∀ r : Fin k,
          let m1 := colCountNormal k n1 r.val
          let m2 := colCountAntipodal k n2 r.val
          let colInput (p : Nat) : Bool :=
            if p < m1 then v (k * p + r.val)
            else v (n1 + k * (p - m1) + (k - 1 - r.val))
          IsSortedWithZeros (m1 + m2) (antipodalColZeros k z1 z2 r.val)
            (antipodalMerge k m1 m2 colInput) := by
        intro r
        dsimp only
        let m1 := colCountNormal k n1 r.val
        let m2 := colCountAntipodal k n2 r.val
        let cz1 := colCountNormal k z1 r.val
        let cz2 := colCountAntipodal k z2 r.val
        have hcz1_le : cz1 ≤ m1 := Nat.div_le_div_right (by omega)
        have hcz2_le : cz2 ≤ m2 := Nat.div_le_div_right (by omega)
        apply antipodalMerge_correct k m1 m2 cz1 cz2 hk hcz1_le hcz2_le
        · intro p hp
          have hp' : p < colCountNormal k n1 r.val := hp
          simp only [hp', ↓reduceIte]
          have hlt_n1 : k * p + r.val < n1 := by
            have hdm := Nat.mul_div_le (n1 + k - 1 - r.val) k
            have hle : p + 1 ≤ (n1 + k - 1 - r.val) / k := hp
            have hmul := Nat.le_trans (Nat.mul_le_mul_left k hle) hdm
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          rw [hA (k * p + r.val) hlt_n1]
          unfold sortedBool cz1 colCountNormal
          have hiff : ((z1 + k - 1 - r.val) / k ≤ p) ↔ (z1 ≤ k * p + r.val) := by
            have hrlt := r.isLt
            constructor
            · intro h
              have hdiv := Nat.div_add_mod (z1 + k - 1 - r.val) k
              have hmod : (z1 + k - 1 - r.val) % k < k := Nat.mod_lt _ (by omega)
              have hmul := Nat.mul_le_mul_left k h
              omega
            · intro h
              have hlt : z1 + k - 1 - r.val < k * (p + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have hq := Nat.div_lt_of_lt_mul hlt
              omega
          by_cases h : z1 ≤ k * p + r.val
          · simp [h, hiff.mpr h]
          · simp [h, mt hiff.mp h]
        · intro j hj
          have hnot : ¬ (colCountNormal k n1 r.val + j < colCountNormal k n1 r.val) := by omega
          simp only [m1, hnot, ↓reduceIte]
          have hsub : colCountNormal k n1 r.val + j - colCountNormal k n1 r.val = j := by omega
          rw [hsub]
          have hlt_n2 : k * j + (k - 1 - r.val) < n2 := by
            have hdm := Nat.mul_div_le (n2 + r.val) k
            have hle : j + 1 ≤ (n2 + r.val) / k := hj
            have hmul := Nat.le_trans (Nat.mul_le_mul_left k hle) hdm
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hrlt := r.isLt
            omega
          have hidx : n1 + k * j + (k - 1 - r.val) = n1 + (k * j + (k - 1 - r.val)) := by omega
          rw [hidx, hB _ hlt_n2]
          unfold sortedBool cz2 colCountAntipodal
          have hrlt := r.isLt
          have hiff : ((z2 + r.val) / k ≤ j) ↔ (z2 ≤ k * j + (k - 1 - r.val)) := by
            constructor
            · intro h
              have hdiv := Nat.div_add_mod (z2 + r.val) k
              have hmod : (z2 + r.val) % k < k := Nat.mod_lt _ (by omega)
              have hmul := Nat.mul_le_mul_left k h
              omega
            · intro h
              have hlt : z2 + r.val < k * (j + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have hq := Nat.div_lt_of_lt_mul hlt
              omega
          by_cases h : z2 ≤ k * j + (k - 1 - r.val)
          · simp [h, hiff.mpr h]
          · simp [h, mt hiff.mp h]
      -- Now show `postRec` agrees with `postRecursionVec k n1 z1 z2` on ALL `x < n1 + n2`!
      have hpost_eq : ∀ x, x < n1 + n2 →
          (if x < n1 + n2 then
            antipodalMerge k
              (colCountNormal k n1 (antipodalCol k n1 x))
              (colCountAntipodal k n2 (antipodalCol k n1 x))
              (fun p =>
                if p < colCountNormal k n1 (antipodalCol k n1 x) then
                  v (k * p + antipodalCol k n1 x)
                else
                  v (n1 + k * (p - colCountNormal k n1 (antipodalCol k n1 x)) +
                    (k - 1 - antipodalCol k n1 x)))
              (x / k)
          else v x) = postRecursionVec k n1 z1 z2 x := by
        intro x hx
        simp only [hx, ↓reduceIte]
        let r : Fin k := ⟨antipodalCol k n1 x, antipodalCol_lt k n1 x hk⟩
        have hsorted_r := hcol_sorted r
        have hrow_lt : x / k < colCountNormal k n1 r.val + colCountAntipodal k n2 r.val := by
          rw [← antipodal_row_eq_div k n1 x hk]
          unfold antipodalRow
          by_cases hxn1 : x < n1
          · simp only [hxn1, ↓reduceIte]
            have hrval : r.val = x % k := by simp [r, antipodalCol, hxn1]
            unfold colCountNormal
            have hdiv := Nat.div_add_mod x k
            have h1 : x / k < (n1 + k - 1 - r.val) / k := by
              have hle : k * (x / k + 1) ≤ n1 + k - 1 - r.val := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              have hq := Nat.div_le_div_right (c := k) hle
              rw [Nat.mul_div_right _ (by omega)] at hq
              omega
            omega
          · simp only [hxn1, ↓reduceIte]
            have hrval : r.val = k - 1 - (x - n1) % k := by simp [r, antipodalCol, hxn1]
            have hmod : (x - n1) % k < k := Nat.mod_lt (x - n1) (by omega)
            have hdiv := Nat.div_add_mod (x - n1) k
            unfold colCountAntipodal
            have hle : k * ((x - n1) / k + 1) ≤ n2 + r.val := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have hq := Nat.div_le_div_right (c := k) hle
            rw [Nat.mul_div_right _ (by omega)] at hq
            have hreq : antipodalCol k n1 x = r.val := rfl
            rw [hreq]
            omega
        exact hsorted_r.2 (x / k) hrow_lt
      -- Therefore `rowCleanupLayer k (n1 + n2)` gives the EXACT same output as on `postRecursionVec`!
      have hcleanup_congr : ∀ x, x < n1 + n2 →
          rowCleanupLayer k (n1 + n2)
            (fun y =>
              if y < n1 + n2 then
                antipodalMerge k
                  (colCountNormal k n1 (antipodalCol k n1 y))
                  (colCountAntipodal k n2 (antipodalCol k n1 y))
                  (fun p =>
                    if p < colCountNormal k n1 (antipodalCol k n1 y) then
                      v (k * p + antipodalCol k n1 y)
                    else
                      v (n1 + k * (p - colCountNormal k n1 (antipodalCol k n1 y)) +
                        (k - 1 - antipodalCol k n1 y)))
                  (y / k)
              else v y) x =
          rowCleanupLayer k (n1 + n2) (postRecursionVec k n1 z1 z2) x := by
        intro x hx
        unfold rowCleanupLayer
        simp only [hx, ↓reduceIte]
        have hcz_eq : countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k))
            (fun y =>
              if y < n1 + n2 then
                antipodalMerge k
                  (colCountNormal k n1 (antipodalCol k n1 y))
                  (colCountAntipodal k n2 (antipodalCol k n1 y))
                  (fun p =>
                    if p < colCountNormal k n1 (antipodalCol k n1 y) then
                      v (k * p + antipodalCol k n1 y)
                    else
                      v (n1 + k * (p - colCountNormal k n1 (antipodalCol k n1 y)) +
                        (k - 1 - antipodalCol k n1 y)))
                  (y / k)
              else v y) =
            countZerosSlice ((x / k) * k) (min k (n1 + n2 - (x / k) * k))
              (postRecursionVec k n1 z1 z2) := by
          unfold countZerosSlice
          apply countZeros_congr
          intro i hi
          have hbound : (x / k) * k + i < n1 + n2 := by
            have hle : (x / k) * k ≤ x := by rw [Nat.mul_comm]; exact Nat.mul_div_le x k
            omega
          exact hpost_eq _ hbound
        rw [hcz_eq]
      have hres := antipodal_step_sorts k n1 n2 z1 z2 hk hz1 hz2
      refine ⟨hres.1, ?_⟩
      intro x hx
      rw [hcleanup_congr x hx]
      exact hres.2 x hx
termination_by n1 + n2
decreasing_by
  have hlen : colCountNormal k n1 r.val + colCountAntipodal k n2 r.val ≤ (n1 + n2 + k - 1) / k :=
    antipodal_col_len_le_ceil k n1 n2 r.val hk r.isLt
  have hlt : (n1 + n2 + k - 1) / k < n1 + n2 := by
    have hmul : 2 * (n1 + n2) ≤ k * (n1 + n2) := Nat.mul_le_mul_right (n1 + n2) hk
    exact Nat.div_lt_of_lt_mul (by omega)
  exact Nat.lt_of_le_of_lt hlen hlt

/-! ### Part 5: Exact Depth Optimality `⌈log_k(n1 + n2)⌉` & Merge-Sort Recurrence -/

/-- Exact ceiling base-`k` logarithm `ceilLog k n`: smallest `d` with `n ≤ k ^ d`. -/
def ceilLogAux (k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | fuel + 1, n, d => if n ≤ k ^ d then d else ceilLogAux k fuel n (d + 1)

def ceilLog (k n : Nat) : Nat :=
  ceilLogAux k n n 0

theorem pow_ge_self (k d : Nat) (hk : 2 ≤ k) : d ≤ k ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
    have hmul : 2 * k ^ m ≤ k ^ m * k := by
      rw [Nat.mul_comm (k ^ m) k]
      exact Nat.mul_le_mul_right (k ^ m) hk
    omega

private theorem ceilLogAux_le (k fuel n d : Nat) (h : n ≤ k ^ (d + fuel)) :
    n ≤ k ^ ceilLogAux k fuel n d := by
  induction fuel generalizing d with
  | zero =>
    simp only [ceilLogAux, Nat.add_zero] at h ⊢
    exact h
  | succ f ih =>
    simp only [ceilLogAux]
    split
    · assumption
    · apply ih (d + 1)
      have : d + 1 + f = d + (f + 1) := by omega
      rw [this]; exact h

private theorem ceilLogAux_min (k fuel n d m : Nat) (hdm : d ≤ m) (hm : n ≤ k ^ m) :
    ceilLogAux k fuel n d ≤ m := by
  induction fuel generalizing d with
  | zero => simp only [ceilLogAux]; exact hdm
  | succ f ih =>
    simp only [ceilLogAux]
    split
    · exact hdm
    · rename_i hnot
      have hne : d ≠ m := fun heq => hnot (heq ▸ hm)
      exact ih (d + 1) (by omega)

/-- **Universal Characterization of `ceilLog k n`:**
    For ALL `k ≥ 2` and ALL `n`, `n ≤ k ^ ceilLog k n` and `ceilLog k n ≤ d ↔ n ≤ k ^ d`! -/
theorem le_pow_ceilLog (k n : Nat) (hk : 2 ≤ k) : n ≤ k ^ ceilLog k n := by
  unfold ceilLog
  apply ceilLogAux_le
  simp only [Nat.zero_add]
  exact pow_ge_self k n hk

theorem ceilLog_le_iff (k n d : Nat) (hk : 2 ≤ k) :
    ceilLog k n ≤ d ↔ n ≤ k ^ d := by
  constructor
  · intro h
    exact Nat.le_trans (le_pow_ceilLog k n hk) (Nat.pow_le_pow_right (by omega) h)
  · intro h
    unfold ceilLog
    exact ceilLogAux_min k n n 0 d (Nat.zero_le d) h

/-- Exact recursive depth of Antipodal Mod-k 2-way merge on `tot = n1 + n2` wires:
    - If `tot ≤ 1`: depth `0`.
    - If `tot ≤ k`: depth `1` (single `Sort_k` gate).
    - Otherwise: `1 + depth(⌈tot / k⌉)` (all `k` columns run in parallel, each of size `≤ ⌈tot / k⌉`). -/
def antipodalMergeDepth (k : Nat) (tot : Nat) : Nat :=
  if hk : 2 ≤ k then
    if tot ≤ 1 then 0
    else if tot ≤ k then 1
    else antipodalMergeDepth k ((tot + k - 1) / k) + 1
  else 0
termination_by tot
decreasing_by
  have hmul : 2 * tot ≤ k * tot := Nat.mul_le_mul_right tot hk
  exact Nat.div_lt_of_lt_mul (by omega)

/-- **EXACT DEPTH THEOREM (`D_merge^(k)(n1, n2) = ⌈log_k(n1 + n2)⌉`):**
    For ALL `k ≥ 2` and ALL `tot = n1 + n2`,
      `antipodalMergeDepth k tot ≤ d ↔ tot ≤ k ^ d`,
    and hence `antipodalMergeDepth k (n1 + n2) = ceilLog k (n1 + n2)` EXACTLY! -/
theorem antipodalMergeDepth_le_iff (k tot d : Nat) (hk : 2 ≤ k) :
    antipodalMergeDepth k tot ≤ d ↔ tot ≤ k ^ d := by
  induction d generalizing tot with
  | zero =>
    rw [Nat.pow_zero]
    unfold antipodalMergeDepth
    simp only [hk, ↓reduceDIte]
    split
    · rename_i h1; simp [h1]
    · rename_i h1
      split
      · simp [h1]
      · simp [h1]
  | succ m ih =>
    unfold antipodalMergeDepth
    simp only [hk, ↓reduceDIte]
    by_cases h1 : tot ≤ 1
    · simp only [h1, ↓reduceIte]
      have : 1 ≤ k ^ (m + 1) := Nat.one_le_pow (m + 1) k (by omega)
      omega
    · simp only [h1, ↓reduceIte]
      by_cases hk1 : tot ≤ k
      · simp only [hk1, ↓reduceIte]
        have hkm : k ≤ k ^ (m + 1) := by
          rw [Nat.pow_succ]
          have : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
          have := Nat.mul_le_mul_right k this
          omega
        omega
      · simp only [hk1, ↓reduceIte]
        have hstep : (antipodalMergeDepth k ((tot + k - 1) / k) + 1 ≤ m + 1) ↔
            (antipodalMergeDepth k ((tot + k - 1) / k) ≤ m) := by omega
        rw [hstep, ih ((tot + k - 1) / k), Nat.pow_succ]
        constructor
        · intro h
          have hdiv := Nat.div_add_mod (tot + k - 1) k
          have hmod : (tot + k - 1) % k < k := Nat.mod_lt _ (by omega)
          have hmul : k * ((tot + k - 1) / k) ≤ k * k ^ m := Nat.mul_le_mul_left k h
          rw [Nat.mul_comm k (k ^ m)] at hmul
          omega
        · intro h
          have hlt : tot + k - 1 < k * (k ^ m + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k (k ^ m)]
            omega
          have hq : (tot + k - 1) / k < k ^ m + 1 := Nat.div_lt_of_lt_mul hlt
          omega

theorem antipodalMergeDepth_eq_ceilLog (k n1 n2 : Nat) (hk : 2 ≤ k) :
    antipodalMergeDepth k (n1 + n2) = ceilLog k (n1 + n2) := by
  apply Nat.le_antisymm
  · exact (antipodalMergeDepth_le_iff k (n1 + n2) _ hk).mpr (le_pow_ceilLog k (n1 + n2) hk)
  · exact (ceilLog_le_iff k (n1 + n2) _ hk).mpr
      ((antipodalMergeDepth_le_iff k (n1 + n2) _ hk).mp (Nat.le_refl _))

/-- Information-theoretic fan-in lower bound: a depth-`d` `Sort_k` network has backward
    lightcone at most `k ^ d`, so any task requiring all `N` wires to influence an output
    needs depth `d ≥ ceilLog k N`! -/
def maxConeSize (k : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => k * maxConeSize k d

theorem maxConeSize_eq_pow (k d : Nat) : maxConeSize k d = k ^ d := by
  induction d with
  | zero => rfl
  | succ m ih =>
    simp only [maxConeSize, ih, Nat.pow_succ, Nat.mul_comm]

theorem sortK_depth_lower_bound (k N d : Nat) (hk : 2 ≤ k) (hneed : N ≤ maxConeSize k d) :
    ceilLog k N ≤ d := by
  rw [maxConeSize_eq_pow] at hneed
  exact (ceilLog_le_iff k N d hk).mpr hneed

/-! ### Part 6: Merge-Sort Depth Recurrence on `N = 2^m` Wires -/

/-- Exact depth of Antipodal Mod-k 2-Way Merge-Sort on `N = 2^m` wires:
    `antipodalSortDepthPow2 k 0 = 0`,
    `antipodalSortDepthPow2 k (m + 1) = antipodalSortDepthPow2 k m + antipodalMergeDepth k (2^m + 2^m)`. -/
def antipodalSortDepthPow2 (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => antipodalSortDepthPow2 k m + antipodalMergeDepth k (2 ^ m + 2 ^ m)

/-- Closed-form sum formula: `∑_{j=1}^m ceilLog k (2^j)`. -/
def sumCeilLogPow2 (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumCeilLogPow2 k m + ceilLog k (2 ^ (m + 1))

theorem antipodalSortDepthPow2_eq_sum (k m : Nat) (hk : 2 ≤ k) :
    antipodalSortDepthPow2 k m = sumCeilLogPow2 k m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [antipodalSortDepthPow2, sumCeilLogPow2, ih]
    rw [antipodalMergeDepth_eq_ceilLog k (2 ^ r) (2 ^ r) hk]
    have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by
      rw [Nat.pow_succ]; omega
    rw [hpow]

/-- Exact concrete DPX (`k = 3`) Antipodal Mod-3 merge & merge-sort depth values verified in kernel! -/
theorem am3_merge_depths_exact :
    antipodalMergeDepth 3 (4 + 4) = 2 ∧
    antipodalMergeDepth 3 (8 + 8) = 3 ∧
    antipodalMergeDepth 3 (12 + 12) = 3 ∧
    antipodalMergeDepth 3 (16 + 16) = 4 ∧
    antipodalMergeDepth 3 (32 + 32) = 4 ∧
    antipodalMergeDepth 3 (64 + 64) = 5 ∧
    antipodalMergeDepth 3 (128 + 128) = 6 := by
  simp only [antipodalMergeDepth_eq_ceilLog 3 _ _ (by omega)]
  decide

theorem am3_sort_pow2_depths_exact :
    antipodalSortDepthPow2 3 1 = 1 ∧
    antipodalSortDepthPow2 3 2 = 3 ∧
    antipodalSortDepthPow2 3 3 = 5 ∧
    antipodalSortDepthPow2 3 4 = 8 ∧
    antipodalSortDepthPow2 3 5 = 12 ∧
    antipodalSortDepthPow2 3 6 = 16 ∧
    antipodalSortDepthPow2 3 7 = 21 ∧
    antipodalSortDepthPow2 3 8 = 27 := by
  simp only [antipodalSortDepthPow2_eq_sum 3 _ (by omega)]
  decide

end AntipodalModK

#print axioms AntipodalModK.antipodal_col_zeros_bounds
#print axioms AntipodalModK.antipodal_spread_le_one
#print axioms AntipodalModK.antipodal_row_eq_div
#print axioms AntipodalModK.antipodal_step_sorts
#print axioms AntipodalModK.antipodalMerge_correct
#print axioms AntipodalModK.antipodalMergeDepth_eq_ceilLog
#print axioms AntipodalModK.antipodalSortDepthPow2_eq_sum

