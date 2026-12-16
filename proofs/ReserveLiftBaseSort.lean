module

public import ReserveLiftOddEven
public import TerminalCaps

/-!
# `ReserveLiftBaseSort`: Small Optimal Leaves, `TerminalCaps` Bridge, and `tcSortCost`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Bridges `YoungCornerSort` / `LeafSorters` / `LeafSort64` / `TerminalCaps` sorting networks into
`SubQuadraticSort.IsSortingNet`, defines the recursive cost bound `tcSortCost k` combining
`TerminalCaps` base records, `squareSplit_step` + `tcYoung`, and `oeMergePow2`, and exports the
unconditional Batcher crossover at `N = 2 ^ 20` (`98,112,297 < 100,663,295`).
-/

@[expose] public section

namespace ReserveLiftBaseSort

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore ReserveLiftWindow
open ReserveLiftCover ReserveLiftOddEven

/-! ### Section 1: Bridge Between `YoungCornerSort.IsSortingNet` and `IsSortingNet` -/

theorem applyCEs_ycs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = YoungCornerSort.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (applyCE g.1 g.2 v)

theorem isSortingNet_of_ycs {N : Nat} {net : List (Nat × Nat)}
    (h : YoungCornerSort.IsSortingNet N net) : IsSortingNet N net :=
  ⟨h.1, fun v i j hij hj hi => by rw [applyCEs_ycs_eq] at hi ⊢; exact h.2 v i j hij hj hi⟩

theorem isSortingNet_to_ycs {N : Nat} {net : List (Nat × Nat)}
    (h : IsSortingNet N net) : YoungCornerSort.IsSortingNet N net :=
  ⟨h.1, fun v i j hij hj hi => by rw [← applyCEs_ycs_eq] at hi ⊢; exact h.2 v i j hij hj hi⟩

/-! ### Section 2: Concrete Small-Width & `TerminalCaps` Sorting Networks -/

theorem exists_sort2_1 : ∃ net : List (Nat × Nat), IsSortingNet 2 net ∧ net.length = 1 :=
  ⟨batcherSortPow2 1, batcherSortPow2_sorts 1, by have := batcherSortPow2_length 1 (by omega); omega⟩

theorem exists_sort4_5 : ∃ net : List (Nat × Nat), IsSortingNet 4 net ∧ net.length = 5 :=
  ⟨batcherSortPow2 2, batcherSortPow2_sorts 2, by have := batcherSortPow2_length 2 (by omega); omega⟩

theorem exists_sort8_19 : ∃ net : List (Nat × Nat), IsSortingNet 8 net ∧ net.length = 19 :=
  ⟨TerminalCapsLeavesCert.s8Gates, isSortingNet_of_ycs LeafSorters.s8_sorts.1, LeafSorters.s8_sorts.2⟩

theorem exists_sort16_60 : ∃ net : List (Nat × Nat), IsSortingNet 16 net ∧ net.length = 60 := by
  rcases YoungCornerSort.exists_sort16_60 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort32_185 : ∃ net : List (Nat × Nat), IsSortingNet 32 net ∧ net.length = 185 :=
  ⟨LeafSorters.s32Net, isSortingNet_of_ycs LeafSorters.s32_sorts.1, LeafSorters.s32_sorts.2⟩

theorem exists_sort64_521 : ∃ net : List (Nat × Nat), IsSortingNet 64 net ∧ net.length = 521 := by
  rcases LeafSort64.exists_sort64_521 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort128_1409 : ∃ net : List (Nat × Nat), IsSortingNet 128 net ∧ net.length = 1409 := by
  rcases LeafYoung.exists_sort128_1409 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort256_3639 : ∃ net : List (Nat × Nat), IsSortingNet 256 net ∧ net.length = 3639 := by
  rcases YoungCornerSort.exists_sort256_3639 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort512_9325 : ∃ net : List (Nat × Nat), IsSortingNet 512 net ∧ net.length = 9325 := by
  rcases TerminalCaps.exists_sort512_9325 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort1024_23091 : ∃ net : List (Nat × Nat), IsSortingNet 1024 net ∧ net.length = 23091 := by
  rcases TerminalCaps.exists_sort1024_23091 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort2048_56133 : ∃ net : List (Nat × Nat), IsSortingNet 2048 net ∧ net.length = 56133 := by
  rcases TerminalCaps.exists_sort2048_56133 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort4096_133571 : ∃ net : List (Nat × Nat), IsSortingNet 4096 net ∧ net.length = 133571 := by
  rcases TerminalCaps.exists_sort4096_133571 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort8192_316267 : ∃ net : List (Nat × Nat), IsSortingNet 8192 net ∧ net.length = 316267 := by
  rcases TerminalCaps.exists_sort8192_316267 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort65536_3860681 : ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3860681 := by
  rcases TerminalCaps.exists_sort65536_3860681 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

theorem exists_sort131072_8769427 : ∃ net : List (Nat × Nat), IsSortingNet 131072 net ∧ net.length = 8769427 := by
  rcases TerminalCaps.exists_sort131072_8769427 with ⟨net, hs, hl⟩
  exact ⟨net, isSortingNet_of_ycs hs, hl⟩

/-! ### Section 3: Doubling (`oeMergePow2`), Squaring (`tcYoung`), and `tcSortCost` -/

theorem double_sort_oeMergePow2 {k : Nat} {s : List (Nat × Nat)} (hs : IsSortingNet (2 ^ k) s) :
    IsSortingNet (2 ^ (k + 1)) (s ++ shiftNet (2 ^ k) s ++ oeMergePow2 k) ∧
    (s ++ shiftNet (2 ^ k) s ++ oeMergePow2 k).length = 2 * s.length + k * 2 ^ k + 1 := by
  have hsh : ∀ g ∈ shiftNet (2 ^ k) s, 2 ^ k ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < 2 ^ (k + 1) := by
    intro g hg; unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
    have := hs.1 g' hg'; rw [Nat.pow_succ]; exact ⟨by omega, by omega, by omega⟩
  refine ⟨⟨fun g hg => ?_, fun v => ?_⟩, ?_⟩
  · rw [List.mem_append, List.mem_append] at hg
    rcases hg with (h1 | h2) | h3
    · have := hs.1 g h1; rw [Nat.pow_succ]; exact ⟨this.1, by omega⟩
    · have := hsh g h2; exact ⟨this.2.1, this.2.2⟩
    · exact oeMergePow2_valid k g h3
  · rw [applyCEs_append, applyCEs_append]
    apply oeMergePow2_sorts k
    · have hfr : ∀ i, i < 2 ^ k → applyCEs (shiftNet (2 ^ k) s) (applyCEs s v) i = applyCEs s v i := fun i hi =>
        applyCEs_frame _ _ i (fun g hg => by have := hsh g hg; omega)
      intro i j hij hj hi; dsimp only at hi ⊢; rw [hfr j hj]
      exact hs.2 v i j hij hj (by rwa [hfr i (by omega)] at hi)
    · have heq : ∀ i, i < 2 ^ k → applyCEs (shiftNet (2 ^ k) s) (applyCEs s v) (2 ^ k + i) =
          applyCEs s (fun j => v (2 ^ k + j)) i := fun i hi => by
        rw [applyCEs_shiftNet]
        exact applyCEs_congr_lt (fun g hg => by have := hs.1 g hg; omega)
          (fun j _ => applyCEs_frame _ _ (2 ^ k + j) (fun g hg => by have := hs.1 g hg; omega)) i hi
      intro i j hij hj hi; dsimp only at hi ⊢; rw [heq j hj]
      exact hs.2 _ i j hij hj (by rwa [heq i (by omega)] at hi)
  · rw [List.length_append, List.length_append, shiftNet_length, oeMergePow2_length]; omega

theorem square_sort_tcYoung {r : Nat} (hr : 3 ≤ r) {s : List (Nat × Nat)} (hs : IsSortingNet (2 ^ r) s) :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ (2 * r)) net ∧
      net.length = 2 * 2 ^ r * s.length + TerminalCapsYoung.tcLen r := by
  rcases AsymptoticBound.squareSplit_step r hr s (TerminalCapsYoung.tcYoung r) (isSortingNet_to_ycs hs)
    (TerminalCapsYoung.tcYoung_sorts r hr) with ⟨net, hnet, hlen⟩
  refine ⟨net, isSortingNet_of_ycs hnet, ?_⟩
  rw [hlen, TerminalCapsYoung.tcYoung_length_eq r hr]

def tcSortCostAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k =>
    if k ≤ 13 then
      match k with
      | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 19 | 4 => 60 | 5 => 185 | 6 => 521
      | 7 => 1409 | 8 => 3639 | 9 => 9325 | 10 => 23091 | 11 => 56133 | 12 => 133571
      | _ => 316267
    else if k = 16 then 3860681
    else if k = 17 then 8769427
    else if k % 2 = 0 then
      2 * 2 ^ (k / 2) * tcSortCostAux fuel (k / 2) + TerminalCapsYoung.tcLen (k / 2)
    else
      2 * tcSortCostAux fuel (k - 1) + (k - 1) * 2 ^ (k - 1) + 1

def tcSortCost (k : Nat) : Nat := tcSortCostAux (k + 1) k

private theorem exists_tcSort_small (fuel : Nat) : ∀ k, k ≤ 13 →
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ k) net ∧ net.length ≤ tcSortCostAux (fuel + 1) k := by
  intro k hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, fun _ i j hij hj hi => by rwa [show i = j by omega] at hi⟩, by simp [tcSortCostAux]⟩
  · rcases exists_sort2_1 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort4_5 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort8_19 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort16_60 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort32_185 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort64_521 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort128_1409 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort256_3639 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort512_9325 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort1024_23091 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort2048_56133 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort4096_133571 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
  · rcases exists_sort8192_316267 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩

private theorem exists_tcSortAux : ∀ fuel k, k < fuel →
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ k) net ∧ net.length ≤ tcSortCostAux fuel k
  | 0, _, hk => by omega
  | fuel + 1, k, hk => by
    by_cases h13 : k ≤ 13
    · exact exists_tcSort_small fuel k h13
    · by_cases h16 : k = 16
      · subst h16; rcases exists_sort65536_3860681 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
      · by_cases h17 : k = 17
        · subst h17; rcases exists_sort131072_8769427 with ⟨n, hn, hl⟩; exact ⟨n, hn, by simp [tcSortCostAux, hl]⟩
        · simp only [tcSortCostAux, h13, h16, h17, ↓reduceIte]
          by_cases hev : k % 2 = 0
          · simp only [hev, ↓reduceIte]
            rcases exists_tcSortAux fuel (k / 2) (by omega) with ⟨s, hs, hsl⟩
            rcases square_sort_tcYoung (by omega : 3 ≤ k / 2) hs with ⟨net, hnet, hlen⟩
            refine ⟨net, by rwa [show 2 * (k / 2) = k by omega] at hnet, ?_⟩
            rw [hlen]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsl) _
          · simp only [hev, ↓reduceIte]
            rcases exists_tcSortAux fuel (k - 1) (by omega) with ⟨s, hs, hsl⟩
            have ⟨hd1, hd2⟩ := double_sort_oeMergePow2 hs
            refine ⟨_, by rwa [show k - 1 + 1 = k by omega] at hd1, ?_⟩
            rw [hd2]; omega

theorem exists_tcSort (k : Nat) :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ k) net ∧ net.length ≤ tcSortCost k :=
  exists_tcSortAux (k + 1) k (by omega)

theorem tcSortCost_20 : tcSortCost 20 = 98112297 := by decide

theorem exists_unconditional_batcher_crossover_pow20 :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ 20) net ∧ net.length < 100663295 := by
  rcases exists_tcSort 20 with ⟨net, hnet, hle⟩
  rw [tcSortCost_20] at hle
  exact ⟨net, hnet, by omega⟩

end ReserveLiftBaseSort

end
