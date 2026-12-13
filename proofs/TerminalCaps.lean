module

/-
  TerminalCaps.lean — Complete unconditional headline theorems for `terminal_caps`:
  * Lemma 1 (`cutNet_sound`, `terminal_cap_replace` in `TerminalCapsAlgebra`)
  * Lemma 2 (`lemma2_second_row_min` in `TerminalCapsAlgebra`, `outerStep_sorts` in `TerminalCapsOuterHelper`)
  * Theorem 3 (`rect2_sorts` = `4,445`, `rect4_sorts` = `10,915`, `outer8_sorts` = `25,909`,
    `outer16_sorts` = `59,987`, `outer32_sorts` = `136,347`)
  * Lemma 4 (`lemma4_excluded_low`, `lemma4_excluded_high` in `TerminalCapsFoldCore`)
  * Theorem 5 (`fold1_sorts_pair`, `foldChain_sorts` in `TerminalCapsFold`,
    `tcYoung_sorts` + exact recurrence `tcYoung_length_eq` in `TerminalCapsYoung`, `f_8 = 1,997,513`)
  * All concrete sorting-network upper bounds:
    - `S(512)    ≤ 9,325`
    - `S(1024)   ≤ 23,091`
    - `S(2048)   ≤ 56,133`
    - `S(4096)   ≤ 133,571`
    - `S(8192)   ≤ 316,267`
    - `S(65536)  ≤ 3,860,681`
    - `S(131072) ≤ 8,769,427`
  * Unconditional all-power-of-two asymptotic bounds (`c < -0.414194365339` and `-0.414194`).
-/

public import AsymptoticBound
public import BinaryMerge
public import CornerLiftYoung
public import GridSort
public import LeafSort64
public import LeafSorters
public import LeafYoung
public import NetAlgebra
public import PeriodicMerge
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import TerminalCapsFold
public import TerminalCapsFoldCore
public import TerminalCapsOuter8
public import TerminalCapsOuterHelper
public import TerminalCapsOuterProofs
public import TerminalCapsRect2
public import TerminalCapsRect4
public import TerminalCapsRectBase
public import TerminalCapsYoung
public import YoungCornerSort

@[expose] public section

namespace TerminalCaps

open AsymptoticBound BinaryMerge CornerLiftYoung GridSort LeafSort64 LeafSorters LeafYoung NetAlgebra PeriodicMerge TerminalCapsAlgebra TerminalCapsCert TerminalCapsFold TerminalCapsOuter TerminalCapsRect TerminalCapsYoung YoungCornerSort

/-! ### 1. Generic `16k × 16` Rectangular Sorting-Network Composition -/

private theorem sortRect16k (k : Nat) (hk : 0 < k) (sH M : List (Nat × Nat))
    (hsH : IsSortingNet (16 * k) sH) (hM : IsYoungMerger (16 * k) 16 (rectCell k) M) :
    ∃ net : List (Nat × Nat), IsSortingNet (256 * k) net ∧
      net.length = 16 * sH.length + (16 * k) * 60 + M.length := by
  rcases exists_sort16_60 with ⟨s16, hs16, hl16⟩
  have hgs := gridSort_sorts (16 * k) 16 (rectCell k) (rectCell_gridBijection k hk) sH s16 M hsH hs16 hM
  refine ⟨gridSortColsRows (16 * k) 16 (rectCell k) sH s16 ++ M, ?_, ?_⟩
  · simpa [show 16 * k * 16 = 256 * k by omega] using hgs.1
  · rw [hgs.2, hl16]

/-! ### 2. Unconditional Concrete Sorting-Network Upper Bounds -/

/-- `S(512) ≤ 9,325` via `S(32) ≤ 185`, `S(16) ≤ 60`, and `H_2 = 4,445`. -/
theorem exists_sort512_9325 : ∃ net : List (Nat × Nat), IsSortingNet 512 net ∧ net.length = 9325 := by
  rcases sortRect16k 2 (by omega) s32Net rect2Net s32_sorts.1 rect2_sorts.1 with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, s32_sorts.2, rect2_sorts.2]⟩

/-- `S(1024) ≤ 23,091` via `S(64) ≤ 521`, `S(16) ≤ 60`, and `H_4 = 10,915`. -/
theorem exists_sort1024_23091 : ∃ net : List (Nat × Nat), IsSortingNet 1024 net ∧ net.length = 23091 := by
  rcases exists_sort64_521 with ⟨s64, hs64, hl64⟩
  rcases sortRect16k 4 (by omega) s64 rect4Net hs64 rect4_sorts.1 with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl64, rect4_sorts.2.1]⟩

/-- `S(2048) ≤ 56,133` via `S(128) ≤ 1,409`, `S(16) ≤ 60`, and `H_8 = 25,909`. -/
theorem exists_sort2048_56133 : ∃ net : List (Nat × Nat), IsSortingNet 2048 net ∧ net.length = 56133 := by
  rcases exists_sort128_1409 with ⟨s128, hs128, hl128⟩
  rcases sortRect16k 8 (by omega) s128 outer8Net hs128 outer8_sorts.1 with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl128, outer8_sorts.2.1]⟩

/-- `S(4096) ≤ 133,571` via `S(256) ≤ 3,639`, `S(16) ≤ 60`, and `H_16 = 59,987`. -/
theorem exists_sort4096_133571 : ∃ net : List (Nat × Nat), IsSortingNet 4096 net ∧ net.length = 133571 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases outer16_sorts with ⟨m16, hm16, hl16⟩
  rcases sortRect16k 16 (by omega) s256 m16 hs256 hm16 with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl256, hl16]⟩

/-- `S(8192) ≤ 316,267` via `S(512) ≤ 9,325`, `S(16) ≤ 60`, and `H_32 = 136,347`. -/
theorem exists_sort8192_316267 : ∃ net : List (Nat × Nat), IsSortingNet 8192 net ∧ net.length = 316267 := by
  rcases exists_sort512_9325 with ⟨s512, hs512, hl512⟩
  rcases outer32_sorts with ⟨m32, hm32, hl32⟩
  rcases sortRect16k 32 (by omega) s512 m32 hs512 hm32 with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl512, hl32]⟩

/-- `S(65536) ≤ 3,860,681` via `512 · S(256) + f_8 = 512 · 3639 + 1,997,513`. -/
theorem exists_sort65536_3860681 : ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3860681 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases squareSplit_step 8 (by omega) s256 (tcYoung 8) hs256 (tcYoung_sorts 8 (by omega)) with ⟨net, hn, hl⟩
  exact ⟨net, hn, by rw [hl, hl256, tcYoung_len_8]⟩

/-- `S(131072) ≤ 8,769,427` via `256 · S(512) + 512 · S(256) + 2 · f_8 + 524,033`. -/
theorem exists_sort131072_8769427 : ∃ net : List (Nat × Nat), IsSortingNet 131072 net ∧ net.length = 8769427 := by
  rcases exists_sort256_3639 with ⟨s256, hs256, hl256⟩
  rcases exists_sort512_9325 with ⟨s512, hs512, hl512⟩
  have hcls : ∀ z, IsMonotoneProfile 2 256 65536 z → IsSorted 131072 (YoungCornerSort.applyCEs (binaryNet 65536 8) (ProfileInit 2 z)) := by
    intro z hz i j hij hj hi
    have hpeq : ProfileInit 2 z = ProfileInit 2 (fun c => if c = 0 then z 0 else z 1) := by
      funext w; unfold ProfileInit
      by_cases h0 : w % 2 = 0
      · simp [h0]
      · have h1 : w % 2 = 1 := by omega
        simp [h1]
    rw [hpeq] at hi ⊢
    have h1 := binaryNet_sorts 65536 8 (z 0) (z 1) (hz.2.1 (by omega)) (hz.1 0 1 (by omega) (by omega)) (hz.2.2 (by omega))
    rw [h1 i (by omega)] at hi; rw [h1 j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega
  have hrm := rectYoungMerger_sorts 2 256 (by omega) (cell 8) (cell_gridBijection 8 (by omega))
    (tcYoung 8) (binaryNet 65536 8) (tcYoung_sorts 8 (by omega)) (binaryNet_valid 65536 8) hcls
  have hgr := gridSort_sorts 512 256 (rectWire 2 (cell 8))
    (rectWire_gridBijection 2 256 (by omega) (cell 8) (cell_gridBijection 8 (by omega))) s512 s256 _ hs512 hs256 hrm
  have hb := binaryNet_length 65536 8 (by decide)
  have hb' : (binaryNet 65536 8).length = 524033 := by
    revert hb; generalize (binaryNet 65536 8).length = L; intro h; omega
  refine ⟨_, hgr.1, ?_⟩
  rw [hgr.2, List.length_append, GridSort.mapCopies_length, hl512, hl256, tcYoung_len_8, hb']

/-! ### 3. Unconditional All-Power-of-Two Asymptotic Bounds (`c < -0.414194365339`) -/

private theorem tcLen_a_le : ∀ r, 3 ≤ r → 2 * tcLen r + 2 * 4 ^ r ≤ r * r * 4 ^ r := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk; match k with
    | 0 | 1 => omega
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hih := ih (by omega)
      change 2 * tcLen (m + 5) + 2 * 4 ^ (m + 5) ≤ (m + 5) * (m + 5) * 4 ^ (m + 5)
      have hstep : tcLen (m + 5) ≤ 4 * tcLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) := by
        have hdef : tcLen (m + 5) = 4 * tcLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) -
            (66 * 2 ^ (m + 1) - 5) := rfl
        omega
      have h4p : 4 ^ (m + 5) = 4 * 4 ^ (m + 4) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul := Nat.mul_le_mul_left 4 hih
      rw [Nat.mul_add, ← Nat.mul_assoc 4 2, Nat.mul_comm 4 2, Nat.mul_assoc 2 4, ← Nat.mul_assoc 4 2,
          Nat.mul_comm 4 2, Nat.mul_assoc 2 4, ← h4p, Nat.mul_left_comm 4 ((m + 4) * (m + 4)), ← h4p] at hmul
      have hsq : (m + 5) * (m + 5) * 4 ^ (m + 5) = (m + 4) * (m + 4) * 4 ^ (m + 5) + 2 * ((4 * (m + 5) - 2) * 4 ^ (m + 4)) := by
        rw [h4p, show 2 * ((4 * (m + 5) - 2) * 4 ^ (m + 4)) = (2 * (m + 4) + 1) * (4 * 4 ^ (m + 4)) by
          rw [← Nat.mul_assoc 2, ← Nat.mul_assoc (2 * (m + 4) + 1)]; congr 1; omega]
        rw [← Nat.add_mul]; congr 1
        have h1 : (m + 5) * (m + 5) = (m + 4 + 1) * (m + 4 + 1) := rfl
        rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

private theorem tc64_ineq :
    1000000000000 * (8 * 3639 * 4 ^ 60 + 4 * tcLen 8 * 4 ^ 56 + 2 * tcLen 16 * 4 ^ 48 +
      tcLen 32 * 4 ^ 32 + tcLen 64) + 64 * 414194365339 * 4 ^ 64 ≤
    3072 * 1000000000000 * 4 ^ 64 := by decide +kernel

/-- **Unconditional `TerminalCaps` Sharp Asymptotic Bound (`c < -0.414194365339`):**
    For EVERY `m ≥ 1`, there exists an explicit `2^m`-wire sorting network satisfying
    `S(2^m) ≤ (1/4) m^2 2^m - (414194365339 / 10^12) m 2^m + 65 * 2^m`. -/
theorem terminalCaps_asymptotic_sharp :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * 1000000000000 * net.length + 4 * 414194365339 * m * 2 ^ m ≤
        1000000000000 * m * m * 2 ^ m + 260 * 1000000000000 * 2 ^ m := by
  refine asymptotic_sort_pow2 tcYoung tcYoung_sorts
    (fun r hr => by rw [tcYoung_length_eq r hr]; exact tcLen_a_le r hr)
    414194365339 1000000000000 (by omega) (by omega) ?_
  rw [tcYoung_length_eq 8 (by omega), tcYoung_length_eq 16 (by omega),
      tcYoung_length_eq 32 (by omega), tcYoung_length_eq 64 (by omega)]
  exact tc64_ineq

/-- **Unconditional `TerminalCaps` Asymptotic Bound (`-0.414194`):**
    For EVERY `m ≥ 1` (and in particular every `m ≥ 10`), there exists an explicit `2^m`-wire
    sorting network satisfying `S(2^m) ≤ (1/4) m^2 2^m - (414194 / 1000000) m 2^m + 65 * 2^m`. -/
theorem terminalCaps_asymptotic :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * 1000000 * net.length + 4 * 414194 * m * 2 ^ m ≤
        1000000 * m * m * 2 ^ m + 260 * 1000000 * 2 ^ m := by
  intro m hm
  rcases terminalCaps_asymptotic_sharp m hm with ⟨net, hn, hle⟩
  refine ⟨net, hn, ?_⟩
  have hmono : 4 * 414194 * 1000000 * m * 2 ^ m ≤ 4 * 414194365339 * m * 2 ^ m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h1 : 1000000 * (4 * 1000000 * net.length + 4 * 414194 * m * 2 ^ m) ≤
      1000000 * (1000000 * m * m * 2 ^ m + 260 * 1000000 * 2 ^ m) := by
    have ha : 1000000 * (4 * 1000000 * net.length + 4 * 414194 * m * 2 ^ m) =
        4 * 1000000000000 * net.length + 4 * 414194 * 1000000 * m * 2 ^ m := by
      rw [Nat.mul_add]; congr 1
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 1000000 (4 * 414194)]
    have hb : 1000000 * (1000000 * m * m * 2 ^ m + 260 * 1000000 * 2 ^ m) =
        1000000000000 * m * m * 2 ^ m + 260 * 1000000000000 * 2 ^ m := by
      rw [Nat.mul_add]; congr 1
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
      · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [ha, hb]; omega
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

end TerminalCaps
