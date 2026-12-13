module

/-
  LeafYoung.lean — Kernel-verified Young-diagram base mergers `Y8` (221 gates) and
  `Y128` (625 gates), yielding `exists_sort128_1409` (`S(128) ≤ 1,409`).
-/

public import BitSim
public import GridSort
public import LeafSorters
public import LeafYoungBits
public import PackMonoSound
public import TerminalCapsLeavesCert
public import YoungCornerSort

@[expose] public section

namespace LeafYoung

open BitSim GridSort LeafSorters LeafYoungBits NetAlgebra PackMonoSound PeriodicMerge TerminalCapsLeavesCert YoungCornerSort

/-! ### 1. `Y8` (`8 × 8` Young Merger on `cell 3`, 221 gates) -/

theorem y8_sorts_young : IsYoungMerger 8 8 (cell 3) y8Gates ∧ y8Gates.length = 221 := by
  have hwf : ∀ g ∈ y8Gates, g.1 < g.2 ∧ g.2 < 64 := fun g hg => of_decide_eq_true (List.all_eq_true.mp y8_y128_valid.1 g hg)
  refine ⟨⟨hwf, fun v hv => ?_⟩, y8_y128_valid.2.1⟩
  let z := rowZeros 8 (cell 3) v
  have hspec := packYoung8_spec 8 (Nat.le_refl 8) 8
  rcases hspec.2.2 z (fun r1 r2 _ h12 h2 => rowZeros_antitone 8 8 (cell 3) v hv r1 r2 h12 h2)
    (fun r _ _ => rowZeros_le 8 (cell 3) v r) with ⟨idx, _, hidxEq⟩
  have hcert := y8_cert; unfold checkY8 at hcert
  generalize hpy : packYoung8 8 8 = py at hcert hidxEq
  have hinit : ∀ w, w < 2 ^ 6 → Nat.testBit (Tree.get 6 (buildTree (fun w => py.2.getD w 0) 6 0) w) idx = v w := fun w hw => by
    rw [buildTree_get _ 6 0 w hw, Nat.zero_add, hidxEq w hw (Nat.zero_le _) (by omega)]
    have hcell : cell 3 (w / 8) (w % 8) = w := by simp [cell]; omega
    have hdec := young_row_decide 8 8 (cell 3) v hv (w / 8) (w % 8) (by omega) (by omega)
    rw [hcell] at hdec; exact hdec.symm
  have hev := testBit_applyGatesT 6 y8Gates hwf _ (buildTree_full _ 6 0) v idx hinit
  have hst := isSorted_of_checkSortedT 6 64 _ idx hcert
  intro i j hij hj hi; rw [← hev j hj]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi

/-! ### 2. `Y128` (`8 × 16` Young Merger, 625 gates) & `S(128) ≤ 1,409` -/

def y128Net : List (Nat × Nat) :=
  relabelNet (fun x => 2 * x) y128EvenGates ++ relabelNet (fun x => 2 * x + 1) y128OddGates ++ y128SufGates

private theorem y128_half_wf :
    (∀ g ∈ y128EvenGates, g.1 < g.2 ∧ g.2 < 64) ∧
    (∀ g ∈ y128OddGates, g.1 < g.2 ∧ g.2 < 64) ∧
    (∀ g ∈ y128SufGates, g.1 < g.2 ∧ g.2 < 128) :=
  ⟨fun g hg => of_decide_eq_true (List.all_eq_true.mp y8_y128_valid.2.2.1 g hg),
   fun g hg => of_decide_eq_true (List.all_eq_true.mp y8_y128_valid.2.2.2.1 g hg),
   fun g hg => of_decide_eq_true (List.all_eq_true.mp y8_y128_valid.2.2.2.2.1 g hg)⟩

private theorem y128_pair_mem (v : Nat → Bool) (hv : IsYoung 8 16 (fun i j => 16 * i + j) v) :
    ∃ p ∈ y128Pairs, ∀ w, w < 128 → Nat.testBit p w =
      if w % 2 = 0 then YoungCornerSort.applyCEs y128EvenGates (fun x => v (2 * x)) (w / 2)
      else YoungCornerSort.applyCEs y128OddGates (fun x => v (2 * x + 1)) (w / 2) := by
  have hwfE := y128_half_wf.1; have hwfO := y128_half_wf.2.1
  let z := rowZeros 16 (fun i j => 16 * i + j) v
  let ze := fun r => (z r + 1) / 2
  let zo := fun r => z r / 2
  have hve : ∀ w, w < 64 → v (2 * w) = decide (ze (w / 8) ≤ w % 8) := fun w hw => by
    have h := young_row_decide 8 16 (fun i j => 16 * i + j) v hv (w / 8) (2 * (w % 8)) (by omega) (by omega)
    rw [show 16 * (w / 8) + 2 * (w % 8) = 2 * w by omega] at h; rw [h, decide_eq_decide]; dsimp [ze, z]; omega
  have hvo : ∀ w, w < 64 → v (2 * w + 1) = decide (zo (w / 8) ≤ w % 8) := fun w hw => by
    have h := young_row_decide 8 16 (fun i j => 16 * i + j) v hv (w / 8) (2 * (w % 8) + 1) (by omega) (by omega)
    rw [show 16 * (w / 8) + (2 * (w % 8) + 1) = 2 * w + 1 by omega] at h; rw [h, decide_eq_decide]; dsimp [zo, z]; omega
  have hze_m : ∀ r1 r2, 0 ≤ r1 → r1 ≤ r2 → r2 < 8 → ze r2 ≤ ze r1 := fun r1 r2 _ h12 h2 => by
    have := rowZeros_antitone 8 16 (fun i j => 16 * i + j) v hv r1 r2 h12 h2; dsimp [ze, z]; omega
  have hzo_m : ∀ r1 r2, 0 ≤ r1 → r1 ≤ r2 → r2 < 8 → zo r2 ≤ zo r1 := fun r1 r2 _ h12 h2 => by
    have := rowZeros_antitone 8 16 (fun i j => 16 * i + j) v hv r1 r2 h12 h2; dsimp [zo, z]; omega
  have hze_b : ∀ r, r < 8 → ze r ≤ 8 := fun r _ => by have := rowZeros_le 16 (fun i j => 16 * i + j) v r; dsimp [ze, z]; omega
  have hzo_b : ∀ r, r < 8 → zo r ≤ 8 := fun r _ => by have := rowZeros_le 16 (fun i j => 16 * i + j) v r; dsimp [zo, z]; omega
  have hsum_lo : sumRange zo 8 ≤ sumRange ze 8 := sumRange_mono zo ze 8 fun r _ => by dsimp [ze, zo]; omega
  have hsum_hi : sumRange ze 8 ≤ sumRange zo 8 + 8 := by
    have := sumRange_mono ze (fun r => zo r + 1) 8 fun r _ => by dsimp [ze, zo]; omega
    rwa [sumRange_add, sumRange_const, Nat.mul_one] at this
  by_cases hzo0 : sumRange zo 8 = 0
  · have hzo_all : ∀ r, r < 8 → zo r = 0 := fun r hr => by
      have hge : zo r ≤ sumRange zo 8 := by
        have h1 := sumRange_mono (fun i => if r = i then zo r else 0) zo 8 fun i _ => by split; { next h => subst h; exact Nat.le_refl _ }; { exact Nat.zero_le _ }
        have hm : ∀ (h : Nat → Nat) c n, sumRange (fun i => h i * c) n = sumRange h n * c := by
          intro h c n; induction n with | zero => simp [sumRange] | succ k ihk => simp [sumRange, ihk, Nat.add_mul]
        rw [show sumRange (fun i => if r = i then zo r else 0) 8 = sumRange (fun i => (if r = i then 1 else 0) * zo r) 8 from
          sumRange_congr fun i _ => by split <;> simp, hm, sumRange_indicator 8 r hr, Nat.one_mul] at h1; exact h1
      omega
    let k := sumRange ze 8
    have hze_eq : ∀ r, r < 8 → ze r = if r < k then 1 else 0 :=
      mono01_eq_lt_sumRange ze 8 (fun i j h12 h2 => hze_m i j (Nat.zero_le _) h12 h2)
        (fun r hr => by have := hzo_all r hr; dsimp [ze, zo] at this ⊢; omega)
    refine ⟨interleaveBits64 (evalNet64 y128EvenGates (col0Diagram k)) (runMask 64), ?_, fun w hw => ?_⟩
    · unfold y128Pairs; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by dsimp [k]; omega), rfl⟩
    · rw [testBit_interleaveBits64 _ _ w hw]; split
      · rw [testBit_evalNet64]
        exact YoungCornerSort.applyCEs_congr 64 y128EvenGates _ _
          (fun g hg => ⟨Nat.lt_trans (hwfE g hg).1 (hwfE g hg).2, (hwfE g hg).2⟩)
          (fun x hx => by
            rw [testBit_col0Diagram k x hx, hve x hx, hze_eq (x / 8) (by omega)]
            by_cases h1 : x / 8 < k <;> by_cases h2 : x % 8 = 0 <;> simp [h1, h2] <;> omega) (w / 2) (by omega)
      · rw [testBit_runMask, decide_eq_true (by omega)]
        rw [YoungCornerSort.applyCEs_congr 64 y128OddGates (fun x => v (2 * x + 1)) (fun _ => true)
          (fun g hg => ⟨Nat.lt_trans (hwfO g hg).1 (hwfO g hg).2, (hwfO g hg).2⟩)
          (fun x hx => by rw [hvo x hx, hzo_all (x / 8) (by omega)]; simp) (w / 2) (by omega), applyCEs_const]
  · by_cases hze64 : sumRange ze 8 = 64
    · have hze_all : ∀ r, r < 8 → ze r = 8 := fun r hr => by
        refine Nat.le_antisymm (hze_b r hr) (Nat.le_of_not_lt fun hlt => ?_)
        have h1 := sumRange_mono ze (fun i => if r = i then 7 else 8) 8 fun i hi => by
          split; { next h => subst h; omega }; { exact hze_b i hi }
        have h3 : sumRange (fun i => (if r = i then 7 else 8) + (if r = i then 1 else 0)) 8 = 64 := by
          rw [sumRange_congr (f2 := fun _ => 8) (fun i _ => by split <;> simp), sumRange_const]
        rw [sumRange_add, sumRange_indicator 8 r hr] at h3; omega
      let k := sumRange zo 8 - 56
      have hzo_ge7 : ∀ r, r < 8 → 7 ≤ zo r := fun r hr => by have := hze_all r hr; dsimp [ze, zo] at this ⊢; omega
      have hsum7 : sumRange (fun i => zo i - 7) 8 = k := by
        have h1 : sumRange zo 8 = sumRange (fun i => (zo i - 7) + 7) 8 := sumRange_congr fun i hi => by have := hzo_ge7 i hi; omega
        rw [sumRange_add, sumRange_const] at h1; dsimp [k]; omega
      have hzo_eq : ∀ r, r < 8 → zo r = if r < k then 8 else 7 := fun r hr => by
        have h := mono01_eq_lt_sumRange (fun i => zo i - 7) 8
          (fun i j h12 h2 => by have := hzo_m i j (Nat.zero_le _) h12 h2; omega)
          (fun i hi => by have := hzo_b i hi; omega) r hr
        rw [hsum7] at h; have := hzo_ge7 r hr; by_cases hrk : r < k <;> simp [hrk] at h ⊢ <;> omega
      refine ⟨interleaveBits64 0 (evalNet64 y128OddGates (col7Diagram k)), ?_, fun w hw => ?_⟩
      · unfold y128Pairs; apply List.mem_append_right
        have hle64 : sumRange zo 8 ≤ 64 := by have := sumRange_mono zo (fun _ => 8) 8 hzo_b; rwa [sumRange_const] at this
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by dsimp [k]; omega), rfl⟩
      · rw [testBit_interleaveBits64 _ _ w hw]; split
        · rw [Nat.zero_testBit]
          rw [YoungCornerSort.applyCEs_congr 64 y128EvenGates (fun x => v (2 * x)) (fun _ => false)
            (fun g hg => ⟨Nat.lt_trans (hwfE g hg).1 (hwfE g hg).2, (hwfE g hg).2⟩)
            (fun x hx => by rw [hve x hx, hze_all (x / 8) (by omega)]; simp [show ¬ (8 ≤ x % 8) by omega]) (w / 2) (by omega), applyCEs_const]
        · rw [testBit_evalNet64]
          exact YoungCornerSort.applyCEs_congr 64 y128OddGates _ _
            (fun g hg => ⟨Nat.lt_trans (hwfO g hg).1 (hwfO g hg).2, (hwfO g hg).2⟩)
            (fun x hx => by
              rw [testBit_col7Diagram k x hx, hvo x hx, hzo_eq (x / 8) (by omega)]
              by_cases h1 : x / 8 < k <;> by_cases h2 : x % 8 = 7 <;> simp [h1, h2] <;> omega) (w / 2) (by omega)
    · have hspec := packYoung8_spec 8 (Nat.le_refl 8) 8
      rcases hspec.2.2 ze hze_m (fun r _ hr => hze_b r hr) with ⟨iE, hiELt, hiEEq⟩
      rcases hspec.2.2 zo hzo_m (fun r _ hr => hzo_b r hr) with ⟨iO, hiOLt, hiOEq⟩
      have hEcert := y128_even_cert; unfold checkY128Even at hEcert
      have hOcert := y128_odd_cert; unfold checkY128Odd at hOcert
      generalize hpy : packYoung8 8 8 = py at hEcert hOcert hiELt hiEEq hiOLt hiOEq
      have hevE := testBit_applyGatesT 6 y128EvenGates hwfE _ (buildTree_full _ 6 0) (fun x => v (2 * x)) iE
        (fun w hw => by rw [buildTree_get _ 6 0 w hw, Nat.zero_add, hiEEq w hw (Nat.zero_le _) (by omega), hve w hw])
      have hevO := testBit_applyGatesT 6 y128OddGates hwfO _ (buildTree_full _ 6 0) (fun x => v (2 * x + 1)) iO
        (fun w hw => by rw [buildTree_get _ 6 0 w hw, Nat.zero_add, hiOEq w hw (Nat.zero_le _) (by omega), hvo w hw])
      rcases mem_of_checkInSetT 6 64 py.1 y128Img0 _ iE hiELt hEcert with ⟨u, huMem, huEq⟩
      rcases mem_of_checkInSetT 6 64 py.1 y128Img1 _ iO hiOLt hOcert with ⟨u', hu'Mem, hu'Eq⟩
      have hczE : countZeroBits64 u = sumRange ze 8 := by
        rw [countZeroBits64_eq]
        have h1 : countZeros 64 (fun i => Nat.testBit u i) = countZeros 64 (YoungCornerSort.applyCEs y128EvenGates (fun x => v (2 * x))) :=
          sumRange_congr fun i hi => by rw [← hevE i hi, huEq i hi]
        rw [h1, countZeros_applyCEs 64 y128EvenGates (fun g hg => ⟨Nat.lt_trans (hwfE g hg).1 (hwfE g hg).2, (hwfE g hg).2⟩),
            show countZeros 64 (fun x => v (2 * x)) = countZeros 64 (fun x => decide (ze (x / 8) ≤ x % 8)) from sumRange_congr fun i hi => by simp [hve i hi]]
        exact countZeros_young8 ze hze_b
      have hczO : countZeroBits64 u' = sumRange zo 8 := by
        rw [countZeroBits64_eq]
        have h1 : countZeros 64 (fun i => Nat.testBit u' i) = countZeros 64 (YoungCornerSort.applyCEs y128OddGates (fun x => v (2 * x + 1))) :=
          sumRange_congr fun i hi => by rw [← hevO i hi, hu'Eq i hi]
        rw [h1, countZeros_applyCEs 64 y128OddGates (fun g hg => ⟨Nat.lt_trans (hwfO g hg).1 (hwfO g hg).2, (hwfO g hg).2⟩),
            show countZeros 64 (fun x => v (2 * x + 1)) = countZeros 64 (fun x => decide (zo (x / 8) ≤ x % 8)) from sumRange_congr fun i hi => by simp [hvo i hi]]
        exact countZeros_young8 zo hzo_b
      refine ⟨interleaveBits64 u u', ?_, fun w hw => ?_⟩
      · unfold y128Pairs; apply List.mem_append_left; apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨u, huMem, ?_⟩
        have hlt64 : countZeroBits64 u < 64 := by
          have := sumRange_mono ze (fun _ => 8) 8 hze_b; rw [sumRange_const] at this; omega
        simp only [hlt64, ↓reduceIte]
        refine List.mem_filterMap.mpr ⟨u', hu'Mem, ?_⟩
        have hc : (0 < countZeroBits64 u' && countZeroBits64 u' ≤ countZeroBits64 u && countZeroBits64 u ≤ countZeroBits64 u' + 8) = true := by
          rw [hczE, hczO]; simp [show 0 < sumRange zo 8 by omega, hsum_lo, hsum_hi]
        simp [hc]
      · rw [testBit_interleaveBits64 u u' w hw]
        split; { rw [← huEq (w / 2) (by omega), hevE (w / 2) (by omega)] }; { rw [← hu'Eq (w / 2) (by omega), hevO (w / 2) (by omega)] }

theorem y128_sorts_young : IsYoungMerger 8 16 (fun i j => 16 * i + j) y128Net ∧ y128Net.length = 625 := by
  have hwfE := y128_half_wf.1; have hwfO := y128_half_wf.2.1; have hwfS := y128_half_wf.2.2
  have hlen : y128Net.length = 625 := by
    simp [y128Net, relabelNet, y8_y128_valid.2.2.2.2.2.1, y8_y128_valid.2.2.2.2.2.2.1, y8_y128_valid.2.2.2.2.2.2.2]
  refine ⟨⟨fun g hg => ?_, fun v hv => ?_⟩, hlen⟩
  · unfold y128Net at hg; rcases List.mem_append.mp hg with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rcases List.mem_map.mp h1a with ⟨e, he, rfl⟩; have := hwfE e he; dsimp only; exact ⟨by omega, by omega⟩
      · rcases List.mem_map.mp h1b with ⟨e, he, rfl⟩; have := hwfO e he; dsimp only; exact ⟨by omega, by omega⟩
    · exact hwfS g h2
  · unfold y128Net; rw [YoungCornerSort.applyCEs_append, YoungCornerSort.applyCEs_append]
    have hrelE := applyCEs_relabel 64 (fun x => 2 * x) (fun _ _ _ _ heq => by omega) y128EvenGates
      (fun g hg => ⟨Nat.lt_trans (hwfE g hg).1 (hwfE g hg).2, (hwfE g hg).2⟩) v
    let vE := YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x) y128EvenGates) v
    have hrelO := applyCEs_relabel 64 (fun x => 2 * x + 1) (fun _ _ _ _ heq => by omega) y128OddGates
      (fun g hg => ⟨Nat.lt_trans (hwfO g hg).1 (hwfO g hg).2, (hwfO g hg).2⟩) vE
    have hmid : ∀ w, w < 128 →
        YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x + 1) y128OddGates) vE w =
        if w % 2 = 0 then YoungCornerSort.applyCEs y128EvenGates (fun x => v (2 * x)) (w / 2)
        else YoungCornerSort.applyCEs y128OddGates (fun x => v (2 * x + 1)) (w / 2) := fun w hw => by
      by_cases hp : w % 2 = 0
      · simp only [hp, ↓reduceIte]; rw [hrelO.2 w (fun x _ heq => by omega)]
        have h := hrelE.1 (w / 2) (by omega); rw [show 2 * (w / 2) = w by omega] at h; exact h
      · simp only [hp, ↓reduceIte]
        have h := hrelO.1 (w / 2) (by omega); rw [show 2 * (w / 2) + 1 = w by omega] at h; rw [h]
        exact YoungCornerSort.applyCEs_congr 64 y128OddGates _ _
          (fun g hg => ⟨Nat.lt_trans (hwfO g hg).1 (hwfO g hg).2, (hwfO g hg).2⟩)
          (fun x hx => hrelE.2 (2 * x + 1) (fun y _ heq => by omega)) (w / 2) (by omega)
    rcases y128_pair_mem v hv with ⟨p, hpMem, hpEq⟩
    rcases List.getElem_of_mem hpMem with ⟨idx, hidx, hidxEq⟩
    have hcert := y128_suf_cert; unfold checkY128Suf at hcert
    generalize hpm : packList 128 y128Pairs = pm at hcert
    have hinit : ∀ w, w < 2 ^ 7 → Nat.testBit (Tree.get 7 (buildTree (fun w => pm.getD w 0) 7 0) w) idx =
        YoungCornerSort.applyCEs (relabelNet (fun x => 2 * x + 1) y128OddGates) vE w := fun w hw => by
      rw [buildTree_get _ 7 0 w hw, Nat.zero_add, ← hpm, testBit_packList 128 y128Pairs w idx hw hidx, hidxEq, hpEq w hw, hmid w hw]
    have hev := testBit_applyGatesT 7 y128SufGates hwfS _ (buildTree_full _ 7 0) _ idx hinit
    have hst := isSorted_of_checkSortedT 7 128 _ idx hcert
    intro i j hij hj hi; rw [← hev j hj]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi

theorem exists_sort128_1409 : ∃ net : List (Nat × Nat), IsSortingNet 128 net ∧ net.length = 1409 := by
  rcases exists_sort16_60 with ⟨s16, hs16, hs16len⟩
  have hg := gridSort_sorts 8 16 (fun i j => 16 * i + j) (rowMajor_gridBijection 8 16)
    s8Gates s16 y128Net s8_sorts.1 hs16 y128_sorts_young.1
  exact ⟨_, hg.1, by rw [hg.2, s8_sorts.2, hs16len, y128_sorts_young.2]⟩

end LeafYoung
