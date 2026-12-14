module

public import ReserveLiftResMap

/-!
# `ReserveLiftSweepStage`: Stages 1b–3 (Gathering, Two-Sided Reserve Sweep & Recompression)

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Given a single-block gathering network `gatherBlock` on `W = J * V` wires (`V = 2 ^ k`),
a reserve subset `isRes` enumerated strictly increasingly by `resPos`, and a reserve
compressor `compV` on `V` wires, constructs Stages 1b–3 on `M = B_tot * W` wires and proves:
1. Non-reserve coordinates stay equal to the block-gathered output.
2. Reserve coordinates in each block equal `compV` applied to the swept reserve block.
3. Both prefix-ones and suffix-zeros exterior loads are bounded by `D' / 32`.
-/

@[expose] public section

namespace ReserveLiftSweepStage

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveLiftCore
open ReserveLiftWindow ReserveLiftCover ReserveLiftResMap

private theorem left_exterior_bound {V W B_tot E D' t_sweep : Nat}
    (hV : 0 < V) (hW : 0 < W) (hE : 0 < E) (h5E : 5 * E ≤ V) (h16t : 64 * E ≤ 16 ^ t_sweep * D')
    {gatherBlock sweepNet recompTile : List (Nat × Nat)}
    {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hgb_val : ∀ g ∈ gatherBlock, g.1 < g.2 ∧ g.2 < W)
    (hpos_mono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hpos_lt : ∀ i, i < V → resPos i < W)
    (hpos_iff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    {compV : List (Nat × Nat)} (hcv_val : ∀ g ∈ compV, g.1 < g.2 ∧ g.2 < V)
    (hrecomp : recompTile = tileNet V compV B_tot)
    (hsw_ok : ∀ v : Nat → Bool, ∀ i : Nat, i + 1 ≤ B_tot →
      5 * countOnesRange 0 ((i + 1) * V) v ≤ V →
        16 ^ t_sweep * countOnesRange 0 (i * V) (applyCEs sweepNet v) ≤ countOnesRange 0 ((i + 1) * V) v)
    (v1 v2 v3 v4 : Nat → Bool)
    (hv2 : v2 = applyCEs (tileNet W gatherBlock B_tot) v1)
    (hnonRes : ∀ idx, idx < B_tot * W → isRes (idx % W) = false → v4 idx = v2 idx)
    (hsg_in : ∀ idx, idx < B_tot * V → v3 (globalResIdx W V resPos idx) = applyCEs sweepNet (fun t => v2 (globalResIdx W V resPos t)) idx)
    (hra_in : ∀ idx, idx < B_tot * V → v4 (globalResIdx W V resPos idx) = applyCEs recompTile (fun t => v3 (globalResIdx W V resPos t)) idx)
    (hce : cutError (B_tot * W) v1 ≤ E)
    (hgon : ∀ j, j < B_tot → countOnesRange 0 W (fun i => v1 (j * W + i)) ≤ E →
      64 * E * ((List.range W).countP fun i => !isRes i && applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
        D' * countOnesRange 0 W (fun i => v1 (j * W + i)))
    {j : Nat} (hj : j ≤ B_tot) (hWle : (j + 1) * W ≤ countZerosRange 0 (B_tot * W) v1) :
    32 * countOnesRange 0 (j * W) v4 ≤ D' := by
  have hzle : countZerosRange 0 (B_tot * W) v1 ≤ B_tot * W := countZerosRange_le 0 (B_tot * W) v1
  have hj1 : j + 1 ≤ B_tot := Nat.le_of_mul_le_mul_right (Nat.le_trans hWle hzle) hW
  have hones1 : countOnesRange 0 ((j + 1) * W) v1 ≤ E := by
    have hsp := countOnesRange_split 0 ((j + 1) * W) (countZerosRange 0 (B_tot * W) v1 - (j + 1) * W) v1
    rw [Nat.zero_add, Nat.add_sub_of_le hWle] at hsp
    have : countOnesRange 0 (countZerosRange 0 (B_tot * W) v1) v1 ≤ E := hce; omega
  have hones2 : countOnesRange 0 ((j + 1) * W) v2 ≤ E := by
    rw [hv2, tileNet_block_ones hgb_val B_tot (j + 1) hj1 v1]; exact hones1
  have hres2_le : countOnesRange 0 ((j + 1) * V) (fun idx => v2 (globalResIdx W V resPos idx)) ≤ E := by
    have hd := prefix_ones_block_sum hV hpos_mono hpos_lt hpos_iff v2 (j + 1); omega
  have hsw := hsw_ok (fun idx => v2 (globalResIdx W V resPos idx)) j hj1 (by omega)
  have hres4 : countOnesRange 0 (j * V) (fun idx => v4 (globalResIdx W V resPos idx)) =
      countOnesRange 0 (j * V) (applyCEs sweepNet (fun idx => v2 (globalResIdx W V resPos idx))) := by
    have h1 : countOnesRange 0 (j * V) (fun idx => v4 (globalResIdx W V resPos idx)) =
        countOnesRange 0 (j * V) (applyCEs recompTile (fun idx => v3 (globalResIdx W V resPos idx))) :=
      countOnesRange_congr fun t ht => by
        rw [Nat.zero_add]; exact hra_in t (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right V hj))
    rw [h1, hrecomp, tileNet_block_ones hcv_val B_tot j hj]
    exact countOnesRange_congr fun t ht => by
      rw [Nat.zero_add]; exact hsg_in t (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_right V hj))
  have h64_res : 64 * countOnesRange 0 (j * V) (fun idx => v4 (globalResIdx W V resPos idx)) ≤ D' := by
    rw [hres4]
    have h1 : 16 ^ t_sweep * (64 * countOnesRange 0 (j * V) (applyCEs sweepNet (fun idx => v2 (globalResIdx W V resPos idx)))) ≤
        16 ^ t_sweep * D' := by
      calc 16 ^ t_sweep * (64 * _) = 64 * (16 ^ t_sweep * _) := by rw [Nat.mul_left_comm]
        _ ≤ 64 * E := Nat.mul_le_mul_left 64 (Nat.le_trans hsw hres2_le)
        _ ≤ 16 ^ t_sweep * D' := h16t
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have hnr_sum : 64 * E * sumFin j (fun b => (List.range W).countP fun i => !isRes i && v4 (b * W + i)) ≤
      D' * countOnesRange 0 (j * W) v1 := by
    have hstep : ∀ m, m ≤ j →
        64 * E * sumFin m (fun b => (List.range W).countP fun i => !isRes i && v4 (b * W + i)) ≤
        D' * countOnesRange 0 (m * W) v1 := by
      intro m; induction m with
      | zero => intro _; simp [sumFin, countOnesRange]
      | succ r ihr =>
        intro hr; have hrb : r < B_tot := by omega
        have hsp := countOnesRange_split 0 (r * W) W v1
        rw [Nat.zero_add, show r * W + W = (r + 1) * W by rw [Nat.add_mul, Nat.one_mul]] at hsp
        have hblk_le : countOnesRange 0 W (fun i => v1 (r * W + i)) ≤ E := by
          have hsp' := countOnesRange_split 0 ((r + 1) * W) ((j + 1 - (r + 1)) * W) v1
          rw [Nat.zero_add, ← Nat.add_mul, Nat.add_sub_of_le (by omega : r + 1 ≤ j + 1)] at hsp'
          have h1 : countOnesRange (r * W) W v1 = countOnesRange 0 W (fun i => v1 (r * W + i)) :=
            sumFin_congr fun i _ => by rw [Nat.zero_add]
          omega
        have hgb_eq : (List.range W).countP (fun i => !isRes i && v4 (r * W + i)) =
            (List.range W).countP (fun i => !isRes i && applyCEs gatherBlock (fun t => v1 (r * W + t)) i) := by
          apply List.countP_congr; intro i hi; have hiW := List.mem_range.mp hi
          cases hri : isRes i
          · have hmod : (r * W + i) % W = i := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hiW]
            have hltM : r * W + i < B_tot * W := by
              have hmul : (r + 1) * W ≤ B_tot * W := Nat.mul_le_mul_right W (by omega)
              rw [Nat.succ_mul] at hmul; omega
            rw [hnonRes (r * W + i) hltM (by rw [hmod]; exact hri), hv2]
            simp [applyCEs_tileNet W gatherBlock hgb_val B_tot v1 r i hrb hiW]
          · simp
        have h1 : countOnesRange (r * W) W v1 = countOnesRange 0 W (fun i => v1 (r * W + i)) :=
          sumFin_congr fun i _ => by rw [Nat.zero_add]
        rw [show sumFin (r + 1) _ = sumFin r _ + _ from rfl, Nat.mul_add, hsp, Nat.mul_add, hgb_eq, h1]
        exact Nat.add_le_add (ihr (by omega)) (hgon r hrb hblk_le)
    exact hstep j (Nat.le_refl j)
  have h64_nr : 64 * sumFin j (fun b => (List.range W).countP fun i => !isRes i && v4 (b * W + i)) ≤ D' := by
    have hj_le : countOnesRange 0 (j * W) v1 ≤ E := by
      have hsp := countOnesRange_split 0 (j * W) W v1
      rw [Nat.zero_add, show j * W + W = (j + 1) * W by rw [Nat.add_mul, Nat.one_mul]] at hsp; omega
    have h1 : E * (64 * sumFin j (fun b => (List.range W).countP fun i => !isRes i && v4 (b * W + i))) ≤ E * D' := by
      calc E * (64 * _) = 64 * E * _ := by rw [← Nat.mul_assoc, Nat.mul_comm E 64]
        _ ≤ D' * countOnesRange 0 (j * W) v1 := hnr_sum
        _ ≤ D' * E := Nat.mul_le_mul_left D' hj_le
        _ = E * D' := Nat.mul_comm D' E
    exact Nat.le_of_mul_le_mul_left h1 hE
  have hd4 := prefix_ones_block_sum hV hpos_mono hpos_lt hpos_iff v4 j
  omega

private theorem right_exterior_bound {V W B_tot E D' t_sweep : Nat}
    (hV : 0 < V) (hW : 0 < W) (hE : 0 < E) (h5E : 5 * E ≤ V) (h16t : 64 * E ≤ 16 ^ t_sweep * D')
    {gatherBlock sweepNet recompTile : List (Nat × Nat)}
    {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hgb_val : ∀ g ∈ gatherBlock, g.1 < g.2 ∧ g.2 < W)
    (hpos_mono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hpos_lt : ∀ i, i < V → resPos i < W)
    (hpos_iff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    {compV : List (Nat × Nat)} (hcv_val : ∀ g ∈ compV, g.1 < g.2 ∧ g.2 < V)
    (hrecomp : recompTile = tileNet V compV B_tot)
    (hsw_ok : ∀ v : Nat → Bool, ∀ i : Nat, i + 1 ≤ B_tot →
      5 * countZerosRange ((B_tot - (i + 1)) * V) ((i + 1) * V) v ≤ V →
        16 ^ t_sweep * countZerosRange ((B_tot - i) * V) (i * V) (applyCEs sweepNet v) ≤
          countZerosRange ((B_tot - (i + 1)) * V) ((i + 1) * V) v)
    (v1 v2 v3 v4 : Nat → Bool)
    (hv2 : v2 = applyCEs (tileNet W gatherBlock B_tot) v1)
    (hnonRes : ∀ idx, idx < B_tot * W → isRes (idx % W) = false → v4 idx = v2 idx)
    (hsg_in : ∀ idx, idx < B_tot * V → v3 (globalResIdx W V resPos idx) = applyCEs sweepNet (fun t => v2 (globalResIdx W V resPos t)) idx)
    (hra_in : ∀ idx, idx < B_tot * V → v4 (globalResIdx W V resPos idx) = applyCEs recompTile (fun t => v3 (globalResIdx W V resPos t)) idx)
    (hce : cutError (B_tot * W) v1 ≤ E)
    (hgz : ∀ j, j < B_tot → countZerosRange 0 W (fun i => v1 (j * W + i)) ≤ E →
      64 * E * ((List.range W).countP fun i => !isRes i && !applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
        D' * countZerosRange 0 W (fun i => v1 (j * W + i)))
    {j : Nat} (hj : j ≤ B_tot) (hzW : countZerosRange 0 (B_tot * W) v1 + W ≤ j * W) :
    32 * countZerosRange (j * W) ((B_tot - j) * W) v4 ≤ D' := by
  let i := B_tot - j
  have hi1 : i + 1 ≤ B_tot := by
    by_cases hj0 : j = 0
    · subst hj0; simp at hzW; omega
    · omega
  have hj_eq : j = B_tot - i := by omega
  have hbi1_le : countZerosRange ((B_tot - (i + 1)) * W) ((i + 1) * W) v1 ≤ E := by
    have hzle : countZerosRange 0 (B_tot * W) v1 ≤ (B_tot - (i + 1)) * W := by
      have : (B_tot - (i + 1)) * W + W = j * W := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    have hsp := countZerosRange_split (countZerosRange 0 (B_tot * W) v1)
      ((B_tot - (i + 1)) * W - countZerosRange 0 (B_tot * W) v1) ((i + 1) * W) v1
    rw [Nat.add_sub_of_le hzle] at hsp
    have hlen : (B_tot - (i + 1)) * W - countZerosRange 0 (B_tot * W) v1 + (i + 1) * W =
        B_tot * W - countZerosRange 0 (B_tot * W) v1 := by
      have : (B_tot - (i + 1)) * W + (i + 1) * W = B_tot * W := by rw [← Nat.add_mul, Nat.sub_add_cancel hi1]
      omega
    rw [hlen] at hsp
    have hce0 : countZerosRange (countZerosRange 0 (B_tot * W) v1) (B_tot * W - countZerosRange 0 (B_tot * W) v1) v1 ≤ E := by
      rwa [← cutError_eq_suffix_zeros]
    omega
  have hzeros2 : countZerosRange ((B_tot - (i + 1)) * W) ((i + 1) * W) v2 ≤ E := by
    rw [hv2, tileNet_block_zeros hgb_val B_tot (i + 1) hi1 v1]; exact hbi1_le
  have hres2_le : countZerosRange ((B_tot - (i + 1)) * V) ((i + 1) * V) (fun idx => v2 (globalResIdx W V resPos idx)) ≤ E := by
    have hd := suffix_zeros_block_sum (B := B_tot) hV hpos_mono hpos_lt hpos_iff v2 (i + 1) hi1; omega
  have hsw := hsw_ok (fun idx => v2 (globalResIdx W V resPos idx)) i hi1 (by omega)
  have hres4 : countZerosRange ((B_tot - i) * V) (i * V) (fun idx => v4 (globalResIdx W V resPos idx)) =
      countZerosRange ((B_tot - i) * V) (i * V) (applyCEs sweepNet (fun idx => v2 (globalResIdx W V resPos idx))) := by
    have hadd : (B_tot - i) * V + i * V = B_tot * V := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h1 : countZerosRange ((B_tot - i) * V) (i * V) (fun idx => v4 (globalResIdx W V resPos idx)) =
        countZerosRange ((B_tot - i) * V) (i * V) (applyCEs recompTile (fun idx => v3 (globalResIdx W V resPos idx))) :=
      countZerosRange_congr fun t ht => hra_in ((B_tot - i) * V + t) (by omega)
    rw [h1, hrecomp, tileNet_block_zeros hcv_val B_tot i (by omega)]
    exact countZerosRange_congr fun t ht => hsg_in ((B_tot - i) * V + t) (by omega)
  have h64_res : 64 * countZerosRange ((B_tot - i) * V) (i * V) (fun idx => v4 (globalResIdx W V resPos idx)) ≤ D' := by
    rw [hres4]
    have h1 : 16 ^ t_sweep * (64 * countZerosRange ((B_tot - i) * V) (i * V) (applyCEs sweepNet (fun idx => v2 (globalResIdx W V resPos idx)))) ≤
        16 ^ t_sweep * D' := by
      calc 16 ^ t_sweep * (64 * _) = 64 * (16 ^ t_sweep * _) := by rw [Nat.mul_left_comm]
        _ ≤ 64 * E := Nat.mul_le_mul_left 64 (Nat.le_trans hsw hres2_le)
        _ ≤ 16 ^ t_sweep * D' := h16t
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have hnr_sum : 64 * E * sumFin i (fun r => (List.range W).countP fun t => !isRes t && !v4 ((B_tot - i + r) * W + t)) ≤
      D' * countZerosRange ((B_tot - i) * W) (i * W) v1 := by
    have hstep : ∀ m, m ≤ i →
        64 * E * sumFin m (fun r => (List.range W).countP fun t => !isRes t && !v4 ((B_tot - i + r) * W + t)) ≤
        D' * countZerosRange ((B_tot - i) * W) (m * W) v1 := by
      intro m; induction m with
      | zero => intro _; simp [sumFin, countZerosRange]
      | succ r ihr =>
        intro hr; have hrb : B_tot - i + r < B_tot := by omega
        have hsp := countZerosRange_split ((B_tot - i) * W) (r * W) W v1
        rw [show r * W + W = (r + 1) * W by rw [Nat.add_mul, Nat.one_mul], ← Nat.add_mul] at hsp
        have hblk_le : countZerosRange 0 W (fun t => v1 ((B_tot - i + r) * W + t)) ≤ E := by
          have hspA := countZerosRange_split ((B_tot - (i + 1)) * W) ((r + 1) * W) ((i - r) * W) v1
          have hspB := countZerosRange_split ((B_tot - i + r) * W) W ((i - r - 1) * W) v1
          have h1 : countZerosRange ((B_tot - i + r) * W) W v1 = countZerosRange 0 W (fun t => v1 ((B_tot - i + r) * W + t)) :=
            sumFin_congr fun t _ => by rw [Nat.zero_add]
          have hlenA : (r + 1) * W + (i - r) * W = (i + 1) * W := by rw [← Nat.add_mul]; congr 1; omega
          have hstart : (B_tot - (i + 1)) * W + (r + 1) * W = (B_tot - i + r) * W := by
            rw [← Nat.add_mul]; congr 1; omega
          have hlenB : W + (i - r - 1) * W = (i - r) * W := by
            have : (i - r) * W = (i - r - 1 + 1) * W := by congr 1; omega
            rw [this, Nat.add_mul, Nat.one_mul]; omega
          rw [hlenA, hstart] at hspA; rw [hlenB] at hspB; omega
        have hgb_eq : (List.range W).countP (fun t => !isRes t && !v4 ((B_tot - i + r) * W + t)) =
            (List.range W).countP (fun t => !isRes t && !applyCEs gatherBlock (fun u => v1 ((B_tot - i + r) * W + u)) t) := by
          apply List.countP_congr; intro t ht; have htW := List.mem_range.mp ht
          cases hrt : isRes t
          · have hmod : ((B_tot - i + r) * W + t) % W = t := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt htW]
            have hltM : (B_tot - i + r) * W + t < B_tot * W := by
              have hmul : (B_tot - i + r + 1) * W ≤ B_tot * W := Nat.mul_le_mul_right W (by omega)
              rw [Nat.succ_mul] at hmul; omega
            rw [hnonRes ((B_tot - i + r) * W + t) hltM (by rw [hmod]; exact hrt), hv2]
            simp [applyCEs_tileNet W gatherBlock hgb_val B_tot v1 (B_tot - i + r) t hrb htW]
          · simp
        have h1 : countZerosRange ((B_tot - i + r) * W) W v1 = countZerosRange 0 W (fun t => v1 ((B_tot - i + r) * W + t)) :=
          sumFin_congr fun t _ => by rw [Nat.zero_add]
        rw [show sumFin (r + 1) _ = sumFin r _ + _ from rfl, Nat.mul_add, hsp, Nat.mul_add, hgb_eq, h1]
        exact Nat.add_le_add (ihr (by omega)) (hgz (B_tot - i + r) hrb hblk_le)
    exact hstep i (Nat.le_refl i)
  have h64_nr : 64 * sumFin i (fun r => (List.range W).countP fun t => !isRes t && !v4 ((B_tot - i + r) * W + t)) ≤ D' := by
    have hi_le : countZerosRange ((B_tot - i) * W) (i * W) v1 ≤ E := by
      have hsp := countZerosRange_split ((B_tot - (i + 1)) * W) W (i * W) v1
      rw [show W + i * W = (i + 1) * W by rw [Nat.add_mul, Nat.one_mul]; omega,
          show (B_tot - (i + 1)) * W + W = (B_tot - i) * W by rw [← Nat.succ_mul]; congr 1; omega] at hsp
      omega
    have h1 : E * (64 * sumFin i (fun r => (List.range W).countP fun t => !isRes t && !v4 ((B_tot - i + r) * W + t))) ≤ E * D' := by
      calc E * (64 * _) = 64 * E * _ := by rw [← Nat.mul_assoc, Nat.mul_comm E 64]
        _ ≤ D' * countZerosRange ((B_tot - i) * W) (i * W) v1 := hnr_sum
        _ ≤ D' * E := Nat.mul_le_mul_left D' hi_le
        _ = E * D' := Nat.mul_comm D' E
    exact Nat.le_of_mul_le_mul_left h1 hE
  have hd4 := suffix_zeros_block_sum (B := B_tot) hV hpos_mono hpos_lt hpos_iff v4 i (by omega)
  rw [show j = B_tot - i from hj_eq, show B_tot - (B_tot - i) = i by omega]; omega

theorem exists_sweep_and_recomp_stage {k B_tot J E D' t_sweep : Nat}
    (hB : 1 ≤ B_tot) (hJ : 1 ≤ J) (hE : 0 < E)
    (h5E : 5 * E ≤ 2 ^ k) (h16t : 64 * E ≤ 16 ^ t_sweep * D')
    {gatherBlock : List (Nat × Nat)} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hgb_val : ∀ g ∈ gatherBlock, g.1 < g.2 ∧ g.2 < J * 2 ^ k)
    (hpos_mono : ∀ i j, i < j → j < 2 ^ k → resPos i < resPos j)
    (hpos_lt : ∀ i, i < 2 ^ k → resPos i < J * 2 ^ k)
    (hpos_iff : ∀ i, i < J * 2 ^ k → (isRes i = true ↔ ∃ j, j < 2 ^ k ∧ resPos j = i))
    {compV : List (Nat × Nat)} (hcv_val : ∀ g ∈ compV, g.1 < g.2 ∧ g.2 < 2 ^ k) :
    let V := 2 ^ k
    let W := J * V
    let M := B_tot * W
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < M) ∧
      net.length ≤ B_tot * gatherBlock.length + (2 + 264 * t_sweep) * B_tot * V + B_tot * compV.length ∧
      ∀ v1 : Nat → Bool,
        let v2 := applyCEs (tileNet W gatherBlock B_tot) v1
        let v4 := applyCEs net v1
        (∀ idx, idx < M → isRes (idx % W) = false → v4 idx = v2 idx) ∧
        (∃ u_res : Nat → Bool, ∀ j i, j < B_tot → i < V →
          v4 (j * W + resPos i) = applyCEs compV (fun t => u_res (j * V + t)) i) ∧
        (cutError M v1 ≤ E →
          (∀ j, j < B_tot → countOnesRange 0 W (fun i => v1 (j * W + i)) ≤ E →
            64 * E * ((List.range W).countP fun i => !isRes i && applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
              D' * countOnesRange 0 W (fun i => v1 (j * W + i))) →
          (∀ j, j < B_tot → countZerosRange 0 W (fun i => v1 (j * W + i)) ≤ E →
            64 * E * ((List.range W).countP fun i => !isRes i && !applyCEs gatherBlock (fun t => v1 (j * W + t)) i) ≤
              D' * countZerosRange 0 W (fun i => v1 (j * W + i))) →
          let z := countZerosRange 0 M v1
          (∀ j, j ≤ B_tot → (j + 1) * W ≤ z → 32 * countOnesRange 0 (j * W) v4 ≤ D') ∧
          (∀ j, j ≤ B_tot → z + W ≤ j * W → 32 * countZerosRange (j * W) ((B_tot - j) * W) v4 ≤ D')) := by
  let V := 2 ^ k; let W := J * V; let M := B_tot * W
  have hV : 0 < V := Nat.pow_pos (by decide)
  have hW : 0 < W := Nat.mul_pos (by omega) hV
  let emb := globalResIdx W V resPos
  have hemb_mono := globalResIdx_strictMono (B := B_tot) hV hpos_mono hpos_lt
  have hemb_lt := globalResIdx_lt (B := B_tot) hV hpos_lt
  have hemb_inj := globalResIdx_inj (B := B_tot) hV hpos_mono hpos_lt
  obtain ⟨sweepNet, hsw_val, hsw_len, hsw_ok⟩ := exists_two_sided_reserve_sweep k B_tot t_sweep hB
  let gatherAll := tileNet W gatherBlock B_tot
  let sweepGlobal := remapNet emb sweepNet
  let recompTile := tileNet V compV B_tot
  let recompAll := remapNet emb recompTile
  have hga_val : ∀ g ∈ gatherAll, g.1 < g.2 ∧ g.2 < M := tileNet_valid hgb_val B_tot
  have hsg_val : ∀ g ∈ sweepGlobal, g.1 < g.2 ∧ g.2 < M := remapNet_valid hemb_mono hemb_lt hsw_val
  have hrt_val : ∀ g ∈ recompTile, g.1 < g.2 ∧ g.2 < B_tot * V := tileNet_valid hcv_val B_tot
  have hra_val : ∀ g ∈ recompAll, g.1 < g.2 ∧ g.2 < M := remapNet_valid hemb_mono hemb_lt hrt_val
  refine ⟨gatherAll ++ sweepGlobal ++ recompAll, ?_, ?_, ?_⟩
  · intro g hg; rw [List.mem_append, List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact hga_val g h
    · exact hsg_val g h
    · exact hra_val g h
  · simp only [List.length_append, gatherAll, sweepGlobal, recompAll, recompTile,
               tileNet_length, remapNet_length]; omega
  · intro v1
    let v2 := applyCEs gatherAll v1; let v3 := applyCEs sweepGlobal v2; let v4 := applyCEs recompAll v3
    have hv4_eq : applyCEs (gatherAll ++ sweepGlobal ++ recompAll) v1 = v4 := by
      simp only [applyCEs_append, v2, v3, v4]
    rw [hv4_eq]
    have hsw_in_lt : ∀ g ∈ sweepNet, g.1 < B_tot * V ∧ g.2 < B_tot * V := fun g hg => by
      have := hsw_val g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩
    have hrt_in_lt : ∀ g ∈ recompTile, g.1 < B_tot * V ∧ g.2 < B_tot * V := fun g hg => by
      have := hrt_val g hg; exact ⟨Nat.lt_trans this.1 this.2, this.2⟩
    have ⟨hsg_in, hsg_out⟩ := applyCEs_remapNet hemb_inj hsw_in_lt v2
    have ⟨hra_in, hra_out⟩ := applyCEs_remapNet hemb_inj hrt_in_lt v3
    have hnonRes : ∀ idx, idx < M → isRes (idx % W) = false → v4 idx = v2 idx := fun idx _ hnr => by
      have hne := globalResIdx_ne_of_nonRes (B := B_tot) hV hW hpos_lt hpos_iff hnr
      exact (hra_out idx hne).trans (hsg_out idx hne)
    refine ⟨hnonRes, ?_, ?_⟩
    · refine ⟨fun idx => v3 (emb idx), fun j i hj hi => ?_⟩
      have hidx : j * V + i < B_tot * V := by
        have hmul : (j + 1) * V ≤ B_tot * V := Nat.mul_le_mul_right V (by omega)
        rw [Nat.succ_mul] at hmul; omega
      rw [← globalResIdx_block (W := W) (resPos := resPos) hV j i hi]
      exact (hra_in (j * V + i) hidx).trans (applyCEs_tileNet V compV hcv_val B_tot (fun idx => v3 (emb idx)) j i hj hi)
    · intro hce hgon hgz
      refine ⟨fun j hj hWle => left_exterior_bound hV hW hE h5E h16t hgb_val hpos_mono hpos_lt hpos_iff hcv_val rfl
                (fun u i hi => (hsw_ok u i hi).1) v1 v2 v3 v4 rfl hnonRes hsg_in hra_in hce hgon hj hWle,
              fun j hj hzW => right_exterior_bound hV hW hE h5E h16t hgb_val hpos_mono hpos_lt hpos_iff hcv_val rfl
                (fun u i hi => (hsw_ok u i hi).2) v1 v2 v3 v4 rfl hnonRes hsg_in hra_in hce hgz hj hzW⟩

end ReserveLiftSweepStage

end
