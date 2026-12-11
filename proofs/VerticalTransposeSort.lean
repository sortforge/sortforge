module

/-!
# `VerticalTransposeSort`: Machine-Checked Lean 4 Proof of SortForge-VT & Half-CE Top-K

Zero-external-dependency pure core Lean 4.35.0 formalization (zero Mathlib, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the
two core theorems powering SortForge-CT (`ctsort`):

1. **Bitonic Cyclic-Interval Cleanup (`bitonicClean_sorts`):**
   For every `m : Nat`, the `m`-stage vertical bitonic merge sorts any cyclic-interval 0-1
   sequence of length `2^m` (`fun i => decide ((i + s) % 2^m < w)`) to exact sorted order
   `fun i => decide (2^m - w ≤ i)` (ascending `false* true*`).
2. **Half-Mirror Column-Pair Merge (`colMerge_sorts`):**
   For any `m : Nat` and any two sorted 0-1 columns `a, b` of length `2^m` (weights `wa, wb`),
   the reversed-partner compare-exchange `(a[k], b[2^m - 1 - k])` followed by `bitonicClean`
   on each output column produces two sorted columns whose concatenation `[lo, hi]` is globally
   sorted on `2^(m + 1)` wires with exact combined weight `wa + wb`.
3. **General `2^w`-Lane Vertical-First Transpose-Once Theorem (`vtSort_sorts`):**
   For ALL lane widths `W = 2^w` (`W = 4` for AVX2 `i64`, `W = 8` for AVX2 `i32` / AVX-512 `i64`,
   `W = 16` for AVX-512 `i32`) and ALL column heights `M = 2^m`, sorting all `W` columns
   vertically (using ANY valid `M`-wire sorting network), applying `w` rounds of column-block
   bitonic merging, and transposing `M × W → W × M` produces a globally sorted output of length
   `W * M` with exact weight preservation.
4. **Vertical Half-CE Tournament Top-K Theorem (`halfCE_topK_exact`):**
   For ALL `K = 2^k` and any two sorted 0-1 sequences `a, b` of length `K` with `za, zb` zeros,
   applying ONLY the Half-CE `min(a[i], b[K - 1 - i])` (discarding `max`!) followed by
   `bitonicClean` produces the exact sorted bottom-`K` sequence with `min (za + zb) K` zeros.
-/

@[expose] public section

namespace VerticalTransposeSort

/-! ### Part 1: Boolean Order & Cyclic-Interval Bitonic Abstraction -/

/-- A Boolean array `v` on `[0, N)` is sorted ascending (`false` before `true`). -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- Canonical ascending 0-1 array of length `N` with `w` ones (`0^(N-w) 1^w`). -/
def sorted01 (N w : Nat) : Nat → Bool :=
  fun i => decide (N - w ≤ i)

/-- Canonical cyclic-interval bitonic 0-1 array of length `N`, shift `s`, weight `w`. -/
def cyclic01 (N s w : Nat) : Nat → Bool :=
  fun i => decide ((i + s) % N < w)

theorem sorted01_isSorted (N w : Nat) : IsSorted N (sorted01 N w) := by
  intro i j hij _ hi
  simp only [sorted01, decide_eq_true_eq] at hi ⊢
  omega

theorem sorted01_eq_cyclic01 (N w : Nat) (hw : w ≤ N) (i : Nat) (hi : i < N) :
    sorted01 N w i = cyclic01 N w w i := by
  simp only [sorted01, cyclic01, decide_eq_decide]
  by_cases h : i + w < N
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h2 : i + w - N < N := by omega
    rw [show i + w = (i + w - N) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    omega

/-! ### Part 2: Vertical Bitonic Merge (`bitonicClean`) on `2^m` Wires -/

/-- One vertical distance-`h` bitonic compare-exchange layer on `2 * h` wires. -/
def halfClean (h : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun i =>
    if i < h then (v i && v (i + h))
    else if i < 2 * h then (v (i - h) || v i)
    else v i

/-- Full `m`-stage vertical bitonic merge on `2^m` wires. -/
def bitonicClean : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, v => v
  | m + 1, v =>
    let h := 2 ^ m
    let u := halfClean h v
    fun i =>
      if i < h then bitonicClean m u i
      else if i < 2 * h then bitonicClean m (fun j => u (h + j)) (i - h)
      else u i

private theorem mod_add_half (h x : Nat) (hh : 0 < h) :
    (x + h) % (2 * h) = if x % (2 * h) < h then x % (2 * h) + h else x % (2 * h) - h := by
  have hm : x % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
  have hq : 2 * h * (x / (2 * h)) + x % (2 * h) = x := Nat.div_add_mod x (2 * h)
  by_cases hr : x % (2 * h) < h
  · simp only [hr, ↓reduceIte]
    rw [show x + h = 2 * h * (x / (2 * h)) + (x % (2 * h) + h) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · simp only [hr, ↓reduceIte]
    have hmul : 2 * h * (x / (2 * h) + 1) = 2 * h * (x / (2 * h)) + 2 * h := Nat.mul_succ _ _
    rw [show x + h = 2 * h * (x / (2 * h) + 1) + (x % (2 * h) - h) by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mod_two_mul_mod (h x : Nat) : (x % (2 * h)) % h = x % h :=
  Nat.mod_mod_of_dvd x ⟨2, Nat.mul_comm 2 h⟩

private theorem halfClean_cyclic_lo (h s w i : Nat) (_hw : w ≤ 2 * h) (hi : i < h) :
    halfClean h (cyclic01 (2 * h) s w) i =
      cyclic01 h (s % h) (if w ≤ h then 0 else w - h) i := by
  have hh : 0 < h := by omega
  simp only [halfClean, hi, ↓reduceIte, cyclic01]
  have hm : (i + s) % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
  have hih : (i + h + s) % (2 * h) =
      if (i + s) % (2 * h) < h then (i + s) % (2 * h) + h else (i + s) % (2 * h) - h := by
    rw [show i + h + s = (i + s) + h by omega]; exact mod_add_half h (i + s) hh
  have hmodh : (i + s % h) % h = (i + s) % (2 * h) % h := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, mod_two_mul_mod]
  rw [hih, hmodh]
  generalize hr_eq : (i + s) % (2 * h) = r at hm ⊢
  by_cases hr : r < h
  · simp only [hr, ↓reduceIte, Nat.mod_eq_of_lt hr]
    by_cases hwh : w ≤ h
    · simp only [hwh, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.and_eq_false_iff,
                 decide_eq_false_iff_not]; omega
    · simp only [hwh, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  · have hrmod : r % h = r - h := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hr, ↓reduceIte, hrmod]
    by_cases hwh : w ≤ h
    · simp only [hwh, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.and_eq_false_iff,
                 decide_eq_false_iff_not]; omega
    · simp only [hwh, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega

private theorem halfClean_cyclic_hi (h s w j : Nat) (_hw : w ≤ 2 * h) (hj : j < h) :
    halfClean h (cyclic01 (2 * h) s w) (h + j) =
      cyclic01 h (s % h) (min w h) j := by
  have hh : 0 < h := by omega
  have hlt1 : ¬ (h + j < h) := by omega
  have hlt2 : h + j < 2 * h := by omega
  have hsub : h + j - h = j := by omega
  simp only [halfClean, hlt1, hlt2, ↓reduceIte, hsub, cyclic01]
  have hm : (j + s) % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
  have hih : (h + j + s) % (2 * h) =
      if (j + s) % (2 * h) < h then (j + s) % (2 * h) + h else (j + s) % (2 * h) - h := by
    rw [show h + j + s = (j + s) + h by omega]; exact mod_add_half h (j + s) hh
  have hmodh : (j + s % h) % h = (j + s) % (2 * h) % h := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, mod_two_mul_mod]
  rw [hih, hmodh]
  generalize hr_eq : (j + s) % (2 * h) = r at hm ⊢
  by_cases hr : r < h
  · simp only [hr, ↓reduceIte, Nat.mod_eq_of_lt hr]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have hrmod : r % h = r - h := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hr, ↓reduceIte, hrmod]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

private theorem bitonicClean_congr (m : Nat) (u v : Nat → Bool)
    (h : ∀ i, i < 2 ^ m → u i = v i) (i : Nat) (hi : i < 2 ^ m) :
    bitonicClean m u i = bitonicClean m v i := by
  induction m generalizing u v i with
  | zero => exact h i hi
  | succ m ih =>
    simp only [bitonicClean]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hhc : ∀ k, k < 2 ^ (m + 1) → halfClean (2 ^ m) u k = halfClean (2 ^ m) v k := by
      intro k hk
      simp only [halfClean]
      by_cases hk1 : k < 2 ^ m
      · simp only [hk1, ↓reduceIte, h k (by omega), h (k + 2 ^ m) (by omega)]
      · have hk2 : k < 2 * 2 ^ m := by omega
        simp only [hk1, hk2, ↓reduceIte, h (k - 2 ^ m) (by omega), h k (by omega)]
    by_cases h1 : i < 2 ^ m
    · simp only [h1, ↓reduceIte]
      exact ih _ _ (fun k hk => hhc k (by omega)) i h1
    · have h2 : i < 2 * 2 ^ m := by omega
      simp only [h1, h2, ↓reduceIte]
      exact ih _ _ (fun k hk => hhc (2 ^ m + k) (by omega)) (i - 2 ^ m) (by omega)

/-- **Theorem 1 (`bitonicClean_sorts`):**
    For every `m : Nat`, `bitonicClean m` sorts every cyclic-interval bitonic array of length `2^m`
    and weight `w ≤ 2^m` to exact ascending order `sorted01 (2^m) w`. -/
theorem bitonicClean_sorts (m s w : Nat) (hw : w ≤ 2 ^ m) (i : Nat) (hi : i < 2 ^ m) :
    bitonicClean m (cyclic01 (2 ^ m) s w) i = sorted01 (2 ^ m) w i := by
  induction m generalizing s w i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [bitonicClean, cyclic01, sorted01, Nat.pow_zero, Nat.mod_one]
    rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl <;> decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [bitonicClean]
    by_cases h1 : i < 2 ^ m
    · simp only [h1, ↓reduceIte]
      rw [bitonicClean_congr m _ (cyclic01 (2 ^ m) (s % 2 ^ m) (if w ≤ 2 ^ m then 0 else w - 2 ^ m))
            (fun k hk => by rw [hpow]; exact halfClean_cyclic_lo (2 ^ m) s w k (by omega) hk) i h1]
      rw [ih (s % 2 ^ m) (if w ≤ 2 ^ m then 0 else w - 2 ^ m) (by split <;> omega) i h1]
      simp only [sorted01, decide_eq_decide]
      split <;> omega
    · have h2 : i < 2 * 2 ^ m := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [bitonicClean_congr m _ (cyclic01 (2 ^ m) (s % 2 ^ m) (min w (2 ^ m)))
            (fun k hk => by rw [hpow]; exact halfClean_cyclic_hi (2 ^ m) s w k (by omega) hk) (i - 2 ^ m) (by omega)]
      rw [ih (s % 2 ^ m) (min w (2 ^ m)) (Nat.min_le_right _ _) (i - 2 ^ m) (by omega)]
      simp only [sorted01, decide_eq_decide]
      omega

/-! ### Part 3: Half-Mirror Column Merge & Vertical-First Transpose-Once (`SortForge-VT`) -/

/-- Reversed-partner compare-exchange between two sorted columns `a, b` of length `M = 2^m`.
    Outputs `(lo, hi)` where `lo[k] = a[k] && b[M - 1 - k]` and `hi[k] = a[k] || b[M - 1 - k]`. -/
def revPairLo (M : Nat) (a b : Nat → Bool) : Nat → Bool :=
  fun k => a k && b (M - 1 - k)

def revPairHi (M : Nat) (a b : Nat → Bool) : Nat → Bool :=
  fun k => a k || b (M - 1 - k)

theorem revPairLo_eq_cyclic01 (M wa wb k : Nat) (hwa : wa ≤ M) (hwb : wb ≤ M) (hk : k < M) :
    revPairLo M (sorted01 M wa) (sorted01 M wb) k =
      cyclic01 M wa (if wa + wb ≤ M then 0 else wa + wb - M) k := by
  simp only [revPairLo, sorted01, cyclic01]
  by_cases hsum : wa + wb ≤ M
  · simp only [hsum, ↓reduceIte, Nat.not_lt_zero, decide_false, Bool.and_eq_false_iff,
               decide_eq_false_iff_not]
    omega
  · simp only [hsum, ↓reduceIte]
    have hmod : (k + wa) % M = if k + wa < M then k + wa else k + wa - M := by
      by_cases hlt : k + wa < M
      · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      · simp only [hlt, ↓reduceIte]
        have hrew : k + wa = (k + wa - M) + M := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hmod]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split <;> omega

theorem revPairHi_eq_cyclic01 (M wa wb k : Nat) (hwa : wa ≤ M) (hwb : wb ≤ M) (hk : k < M) :
    revPairHi M (sorted01 M wa) (sorted01 M wb) k =
      cyclic01 M wa (min (wa + wb) M) k := by
  simp only [revPairHi, sorted01, cyclic01]
  have hmod : (k + wa) % M = if k + wa < M then k + wa else k + wa - M := by
    by_cases hlt : k + wa < M
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hrew : k + wa = (k + wa - M) + M := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hmod]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

/-- **Theorem 2 (`colMerge_sorts`):**
    Merging two sorted columns of length `M = 2^m` via reversed-partner pairing + vertical
    `bitonicClean m` yields the exact sorted concatenation on `2 * M` elements with weight `wa + wb`. -/
theorem colMerge_sorts (m wa wb : Nat) (hwa : wa ≤ 2 ^ m) (hwb : wb ≤ 2 ^ m) :
    let M := 2 ^ m
    let lo := bitonicClean m (revPairLo M (sorted01 M wa) (sorted01 M wb))
    let hi := bitonicClean m (revPairHi M (sorted01 M wa) (sorted01 M wb))
    (∀ i, i < M → lo i = sorted01 (2 * M) (wa + wb) i) ∧
    (∀ j, j < M → hi j = sorted01 (2 * M) (wa + wb) (M + j)) := by
  intro M lo hi
  constructor
  · intro i hi_lt
    have hlo : lo i = bitonicClean m (cyclic01 M wa (if wa + wb ≤ M then 0 else wa + wb - M)) i :=
      bitonicClean_congr m _ _ (fun k hk => revPairLo_eq_cyclic01 M wa wb k hwa hwb hk) i hi_lt
    rw [hlo, bitonicClean_sorts m wa _ (by split <;> omega) i hi_lt]
    simp only [sorted01, decide_eq_decide]
    split <;> omega
  · intro j hj_lt
    have hhi : hi j = bitonicClean m (cyclic01 M wa (min (wa + wb) M)) j :=
      bitonicClean_congr m _ _ (fun k hk => revPairHi_eq_cyclic01 M wa wb k hwa hwb hk) j hj_lt
    rw [hhi, bitonicClean_sorts m wa _ (Nat.min_le_right _ _) j hj_lt]
    simp only [sorted01, decide_eq_decide]
    omega

/-- Concatenation of `2^w` sorted sequences via recursive bitonic merge (the `SortForge-VT`
    column-merge tree for any SIMD lane width `W = 2^w` and column height `M = 2^m`). -/
def vtMergeCols (m : Nat) : (w : Nat) → (Nat → Nat → Bool) → (Nat → Bool)
  | 0, cols => cols 0
  | w + 1, cols =>
    let half := 2 ^ w
    let M := 2 ^ m
    let L := vtMergeCols m w (fun c => cols c)
    let R := vtMergeCols m w (fun c => cols (half + c))
    let len := half * M
    let lo := bitonicClean (w + m) (revPairLo len L R)
    let hi := bitonicClean (w + m) (revPairHi len L R)
    fun idx => if idx < len then lo idx else hi (idx - len)

/-- Sum of weights across `k` columns. -/
def sumWeights : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, ws => sumWeights k ws + ws k

private theorem sumWeights_shift (k off : Nat) (ws : Nat → Nat) :
    sumWeights (2 * k) (fun c => ws (off + c)) =
      sumWeights k (fun c => ws (off + c)) + sumWeights k (fun c => ws (off + k + c)) := by
  suffices ∀ a b, sumWeights (a + b) (fun c => ws (off + c)) =
      sumWeights a (fun c => ws (off + c)) + sumWeights b (fun c => ws (off + a + c)) by
    simpa [Nat.two_mul] using this k k
  intro a b
  induction b with
  | zero => simp [sumWeights]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumWeights, sumWeights, ih]
    have : off + (a + b) = off + a + b := by omega
    rw [this, Nat.add_assoc]

private theorem sumWeights_le (k B : Nat) (ws : Nat → Nat) (h : ∀ c, c < k → ws c ≤ B) :
    sumWeights k ws ≤ k * B := by
  induction k with
  | zero => simp [sumWeights]
  | succ k ih =>
    simp only [sumWeights]
    have h1 := ih (fun c hc => h c (by omega))
    have h2 := h k (by omega)
    rw [Nat.succ_mul]; omega

/-- **Theorem 3 (`vtSort_sorts` — Main `SortForge-VT` Correctness Theorem):**
    For ALL lane widths `W = 2^w` and ALL column heights `M = 2^m`, if Phase 1 produces `W`
    vertically sorted columns `cols c = sorted01 M (ws c)` (via ANY verified `M`-wire sorting
    network such as `Sort_16_60`, `Sort_32_185`, `Sort_64_521`, `Sort_128_1411`), then the
    `w`-round `vtMergeCols` tree outputs the exact globally sorted array of length `2^w * 2^m`
    with exact combined weight `sumWeights (2^w) ws`. -/
theorem vtSort_sorts (m w : Nat) (cols : Nat → Nat → Bool) (ws : Nat → Nat)
    (hbound : ∀ c, c < 2 ^ w → ws c ≤ 2 ^ m)
    (hcols : ∀ c i, c < 2 ^ w → i < 2 ^ m → cols c i = sorted01 (2 ^ m) (ws c) i) :
    ∀ idx, idx < 2 ^ w * 2 ^ m →
      vtMergeCols m w cols idx = sorted01 (2 ^ w * 2 ^ m) (sumWeights (2 ^ w) ws) idx := by
  induction w generalizing cols ws with
  | zero =>
    intro idx hidx
    simp only [vtMergeCols, sumWeights, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at hidx ⊢
    exact hcols 0 idx (by omega) hidx
  | succ w ih =>
    intro idx hidx
    have hpow : 2 ^ (w + m) = 2 ^ w * 2 ^ m := by rw [Nat.pow_add]
    have hpow2 : 2 ^ (w + 1) * 2 ^ m = 2 * (2 ^ w * 2 ^ m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mul_assoc]
    have hL : ∀ i, i < 2 ^ w * 2 ^ m →
        vtMergeCols m w (fun c => cols c) i =
          sorted01 (2 ^ w * 2 ^ m) (sumWeights (2 ^ w) ws) i :=
      ih (fun c => cols c) ws (fun c hc => hbound c (by rw [Nat.pow_succ]; omega))
        (fun c i hc hi => hcols c i (by rw [Nat.pow_succ]; omega) hi)
    have hR : ∀ i, i < 2 ^ w * 2 ^ m →
        vtMergeCols m w (fun c => cols (2 ^ w + c)) i =
          sorted01 (2 ^ w * 2 ^ m) (sumWeights (2 ^ w) (fun c => ws (2 ^ w + c))) i :=
      ih (fun c => cols (2 ^ w + c)) (fun c => ws (2 ^ w + c))
        (fun c hc => hbound (2 ^ w + c) (by rw [Nat.pow_succ]; omega))
        (fun c i hc hi => hcols (2 ^ w + c) i (by rw [Nat.pow_succ]; omega) hi)
    have hwa : sumWeights (2 ^ w) ws ≤ 2 ^ (w + m) := by
      rw [hpow]; exact sumWeights_le (2 ^ w) (2 ^ m) ws (fun c hc => hbound c (by rw [Nat.pow_succ]; omega))
    have hwb : sumWeights (2 ^ w) (fun c => ws (2 ^ w + c)) ≤ 2 ^ (w + m) := by
      rw [hpow]; exact sumWeights_le (2 ^ w) (2 ^ m) _ (fun c hc => hbound (2 ^ w + c) (by rw [Nat.pow_succ]; omega))
    have hsw : sumWeights (2 ^ (w + 1)) ws =
        sumWeights (2 ^ w) ws + sumWeights (2 ^ w) (fun c => ws (2 ^ w + c)) := by
      rw [show 2 ^ (w + 1) = 2 * 2 ^ w by rw [Nat.pow_succ]; omega]
      simpa using sumWeights_shift (2 ^ w) 0 ws
    have hcm := colMerge_sorts (w + m) (sumWeights (2 ^ w) ws)
      (sumWeights (2 ^ w) (fun c => ws (2 ^ w + c))) hwa hwb
    simp only [vtMergeCols]
    by_cases hlt : idx < 2 ^ w * 2 ^ m
    · simp only [hlt, ↓reduceIte]
      have hcg : bitonicClean (w + m) (revPairLo (2 ^ w * 2 ^ m)
            (vtMergeCols m w fun c => cols c) (vtMergeCols m w fun c => cols (2 ^ w + c))) idx =
          bitonicClean (w + m) (revPairLo (2 ^ (w + m))
            (sorted01 (2 ^ (w + m)) (sumWeights (2 ^ w) ws))
            (sorted01 (2 ^ (w + m)) (sumWeights (2 ^ w) fun c => ws (2 ^ w + c)))) idx := by
        apply bitonicClean_congr (w + m) _ _ _ idx (by omega)
        intro k hk
        simp only [revPairLo]
        rw [hL k (by omega), hR (2 ^ w * 2 ^ m - 1 - k) (by omega), hpow]
      rw [hcg, hcm.1 idx (by omega), hpow, hpow2, hsw]
    · simp only [hlt, ↓reduceIte]
      have hcg : bitonicClean (w + m) (revPairHi (2 ^ w * 2 ^ m)
            (vtMergeCols m w fun c => cols c) (vtMergeCols m w fun c => cols (2 ^ w + c)))
            (idx - 2 ^ w * 2 ^ m) =
          bitonicClean (w + m) (revPairHi (2 ^ (w + m))
            (sorted01 (2 ^ (w + m)) (sumWeights (2 ^ w) ws))
            (sorted01 (2 ^ (w + m)) (sumWeights (2 ^ w) fun c => ws (2 ^ w + c))))
            (idx - 2 ^ w * 2 ^ m) := by
        apply bitonicClean_congr (w + m) _ _ _ (idx - 2 ^ w * 2 ^ m) (by omega)
        intro k hk
        simp only [revPairHi]
        rw [hL k (by omega), hR (2 ^ w * 2 ^ m - 1 - k) (by omega), hpow]
      rw [hcg, hcm.2 (idx - 2 ^ w * 2 ^ m) (by omega), hpow, hpow2, hsw,
          show 2 ^ w * 2 ^ m + (idx - 2 ^ w * 2 ^ m) = idx by omega]

/-! ### Part 4: Vertical Half-CE Tournament Top-K Theorem -/

/-- **Theorem 4 (`halfCE_topK_exact`):**
    Given two sorted 0-1 sequences `a, b` of length `K = 2^k` containing `za, zb` zeros
    (equivalently `wa = K - za`, `wb = K - zb` ones), keeping ONLY the Half-CE
    `revPairLo K a b` (`min(a[i], b[K - 1 - i])`, discarding `max` completely!) and running
    `bitonicClean k` yields the EXACT sorted bottom-`K` array of `a ++ b` (containing
    `min (za + zb) K` zeros, i.e., `K - min (za + zb) K` ones). -/
theorem halfCE_topK_exact (k za zb : Nat) (hza : za ≤ 2 ^ k) (hzb : zb ≤ 2 ^ k) :
    let K := 2 ^ k
    let out := bitonicClean k (revPairLo K (sorted01 K (K - za)) (sorted01 K (K - zb)))
    ∀ i, i < K → out i = sorted01 K (K - min (za + zb) K) i := by
  intro K out i hi
  dsimp only [out, K] at hi ⊢
  have hcm := colMerge_sorts k (2 ^ k - za) (2 ^ k - zb) (by omega) (by omega)
  have h1 := hcm.1 i hi
  rw [h1]
  simp only [sorted01, decide_eq_decide]
  omega

end VerticalTransposeSort

end
