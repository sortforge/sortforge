module

public import ReserveLiftResMap

/-!
# `PolarSweepResSweep`: Block-Dependent Reserve Transport (`polar_sweep.tex` Lemma 3, Stage B)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Generalizes `ReserveLiftResMap` to block-dependent reserve wire maps `resPos : Nat → Nat → Nat`
and wraps `ReserveSweep.exists_two_sided_reserve_sweep` to prove that after gathering + reserve
transport (`t` rounds with `16^t ≥ 8 * 2^b`, `5 * E ≤ V`, `V = 2^k`), every block boundary
at distance `≥ W` from the true cut `z(x)` has exterior load `≤ D / 4`.
-/

@[expose] public section

namespace PolarSweepResSweep

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftResMap

def blockResIdx (W V : Nat) (resPos : Nat → Nat → Nat) (idx : Nat) : Nat :=
  (idx / V) * W + resPos (idx / V) (idx % V)

theorem blockResIdx_block {W V : Nat} {resPos : Nat → Nat → Nat} (hV : 0 < V) (c i : Nat) (hi : i < V) :
    blockResIdx W V resPos (c * V + i) = c * W + resPos c i := by
  unfold blockResIdx
  have hd : (c * V + i) / V = c := by rw [Nat.mul_comm c V, Nat.mul_add_div hV, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hm : (c * V + i) % V = i := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [hd, hm]

theorem blockResIdx_strictMono {W V B : Nat} {resPos : Nat → Nat → Nat} (hV : 0 < V)
    (hmono : ∀ c, c < B → ∀ i j, i < j → j < V → resPos c i < resPos c j)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W) :
    ∀ i j, i < j → j < B * V → blockResIdx W V resPos i < blockResIdx W V resPos j := by
  intro i j hij hjBV; unfold blockResIdx
  have hqj : j / V < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hqi : i / V ≤ j / V := Nat.div_le_div_right (Nat.le_of_lt hij)
  by_cases hq : i / V = j / V
  · have hri : i % V < j % V := by have hi := Nat.div_add_mod i V; have hj := Nat.div_add_mod j V; rw [hq] at hi; omega
    rw [hq]; have := hmono (j / V) hqj (i % V) (j % V) hri (Nat.mod_lt j hV); omega
  · have hmul : (i / V + 1) * W ≤ (j / V) * W := Nat.mul_le_mul_right W (by omega)
    have hri := hlt (i / V) (by omega) (i % V) (Nat.mod_lt i hV)
    rw [Nat.succ_mul] at hmul; omega

theorem blockResIdx_lt {W V B : Nat} {resPos : Nat → Nat → Nat} (hV : 0 < V)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W) :
    ∀ idx, idx < B * V → blockResIdx W V resPos idx < B * W := by
  intro idx hidx; unfold blockResIdx
  have hq : idx / V < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmul : (idx / V + 1) * W ≤ B * W := Nat.mul_le_mul_right W (by omega)
  have hr := hlt (idx / V) hq (idx % V) (Nat.mod_lt idx hV)
  rw [Nat.succ_mul] at hmul; omega

theorem blockResIdx_inj {W V B : Nat} {resPos : Nat → Nat → Nat} (hV : 0 < V)
    (hmono : ∀ c, c < B → ∀ i j, i < j → j < V → resPos c i < resPos c j)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W) :
    ∀ i j, i < B * V → j < B * V → blockResIdx W V resPos i = blockResIdx W V resPos j → i = j := fun i j hi hj heq => by
  by_cases h1 : i < j
  · exact absurd heq (Nat.ne_of_lt (blockResIdx_strictMono hV hmono hlt i j h1 hj))
  · by_cases h2 : j < i
    · exact absurd heq.symm (Nat.ne_of_lt (blockResIdx_strictMono hV hmono hlt j i h2 hi))
    · omega

theorem blockResIdx_ne_of_nonRes {W V B : Nat} {isRes : Nat → Nat → Bool} {resPos : Nat → Nat → Nat}
    (hV : 0 < V) (hW : 0 < W)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W)
    (hiff : ∀ c, c < B → ∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w))
    {c w : Nat} (hc : c < B) (hw : w < W) (hnon : isRes c w = false) :
    ∀ idx, idx < B * V → blockResIdx W V resPos idx ≠ c * W + w := by
  intro idx hidx heq; unfold blockResIdx at heq
  have hq : idx / V < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr := hlt (idx / V) hq (idx % V) (Nat.mod_lt idx hV)
  have hdiv : idx / V = c := by
    have h1 := congrArg (· / W) heq
    rw [Nat.mul_comm (idx / V) W, Nat.mul_add_div hW, Nat.div_eq_of_lt hr, Nat.add_zero,
        Nat.mul_comm c W, Nat.mul_add_div hW, Nat.div_eq_of_lt hw, Nat.add_zero] at h1
    exact h1
  have hmod : resPos (idx / V) (idx % V) = w := by
    have h1 := congrArg (· % W) heq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw] at h1
    exact h1
  rw [hdiv] at hmod
  have htr := (hiff c hc w hw).mpr ⟨idx % V, Nat.mod_lt idx hV, hmod⟩
  rw [hnon] at htr; cases htr

private theorem list_countP_split (l : List Nat) (r p : Nat → Bool) :
    l.countP p = l.countP (fun i => !r i && p i) + l.countP (fun i => r i && p i) := by
  induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons]; cases r a <;> cases p a <;> simp <;> omega

private theorem countOnes_prefix_blocks {W V B : Nat} {isRes : Nat → Nat → Bool} {resPos : Nat → Nat → Nat}
    (hV : 0 < V)
    (hmono : ∀ c, c < B → ∀ i j, i < j → j < V → resPos c i < resPos c j)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W)
    (hiff : ∀ c, c < B → ∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w))
    (u : Nat → Bool) :
    ∀ i, i ≤ B →
      countOnesRange 0 (i * W) u =
        ((List.range i).map fun c => (List.range W).countP fun w => !isRes c w && u (c * W + w)).sum +
        countOnesRange 0 (i * V) (fun idx => u (blockResIdx W V resPos idx))
  | 0, _ => by simp [countOnesRange, sumFin]
  | k + 1, hk => by
    have ih := countOnes_prefix_blocks hV hmono hlt hiff u k (by omega)
    have hspW := countOnesRange_split 0 (k * W) W u
    rw [Nat.zero_add, show k * W + W = (k + 1) * W by rw [Nat.succ_mul]] at hspW
    have hspV := countOnesRange_split 0 (k * V) V (fun idx => u (blockResIdx W V resPos idx))
    rw [Nat.zero_add, show k * V + V = (k + 1) * V by rw [Nat.succ_mul]] at hspV
    have hblkW : countOnesRange (k * W) W u =
        (List.range W).countP (fun w => !isRes k w && u (k * W + w)) +
        (List.range W).countP (fun w => isRes k w && u (k * W + w)) := by
      rw [ReserveLiftCore.countOnesRange_eq_countP]; exact list_countP_split _ (isRes k) (fun w => u (k * W + w))
    have hblkV : (List.range W).countP (fun w => isRes k w && u (k * W + w)) =
        countOnesRange (k * V) V (fun idx => u (blockResIdx W V resPos idx)) := by
      rw [countP_res_eq_map (hmono k (by omega)) (hlt k (by omega)) (hiff k (by omega)) (fun w => u (k * W + w)),
          ReserveLiftCore.countOnesRange_eq_countP]
      exact List.countP_congr fun j hj => by rw [blockResIdx_block hV k j (List.mem_range.mp hj)]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem countZeros_suffix_blocks {W V B : Nat} {isRes : Nat → Nat → Bool} {resPos : Nat → Nat → Nat}
    (hV : 0 < V)
    (hmono : ∀ c, c < B → ∀ i j, i < j → j < V → resPos c i < resPos c j)
    (hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W)
    (hiff : ∀ c, c < B → ∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w))
    (u : Nat → Bool) :
    ∀ i, i ≤ B →
      countZerosRange ((B - i) * W) (i * W) u =
        ((List.range i).map fun j => (List.range W).countP fun w => !isRes (B - 1 - j) w && !u ((B - 1 - j) * W + w)).sum +
        countZerosRange ((B - i) * V) (i * V) (fun idx => u (blockResIdx W V resPos idx))
  | 0, _ => by simp [countZerosRange, sumFin]
  | k + 1, hk => by
    have ih := countZeros_suffix_blocks hV hmono hlt hiff u k (by omega)
    have hspW := countZerosRange_split ((B - (k + 1)) * W) W (k * W) u
    have hspV := countZerosRange_split ((B - (k + 1)) * V) V (k * V) (fun idx => u (blockResIdx W V resPos idx))
    have haddW : (B - (k + 1)) * W + W = (B - k) * W := by rw [← Nat.succ_mul]; congr 1; omega
    have haddV : (B - (k + 1)) * V + V = (B - k) * V := by rw [← Nat.succ_mul]; congr 1; omega
    have hlenW : W + k * W = (k + 1) * W := by rw [Nat.succ_mul]; omega
    have hlenV : V + k * V = (k + 1) * V := by rw [Nat.succ_mul]; omega
    rw [haddW, hlenW] at hspW; rw [haddV, hlenV] at hspV
    have hblkW : countZerosRange ((B - (k + 1)) * W) W u =
        (List.range W).countP (fun w => !isRes (B - 1 - k) w && !u ((B - 1 - k) * W + w)) +
        (List.range W).countP (fun w => isRes (B - 1 - k) w && !u ((B - 1 - k) * W + w)) := by
      rw [ReserveLiftCore.countZerosRange_eq_countP, show B - (k + 1) = B - 1 - k by omega]
      exact list_countP_split _ (isRes (B - 1 - k)) (fun w => !u ((B - 1 - k) * W + w))
    have hblkV : (List.range W).countP (fun w => isRes (B - 1 - k) w && !u ((B - 1 - k) * W + w)) =
        countZerosRange ((B - (k + 1)) * V) V (fun idx => u (blockResIdx W V resPos idx)) := by
      rw [countP_res_eq_map (hmono (B - 1 - k) (by omega)) (hlt (B - 1 - k) (by omega)) (hiff (B - 1 - k) (by omega)) (fun w => !u ((B - 1 - k) * W + w)),
          ReserveLiftCore.countZerosRange_eq_countP, show B - (k + 1) = B - 1 - k by omega]
      exact List.countP_congr fun j hj => by rw [blockResIdx_block hV (B - 1 - k) j (List.mem_range.mp hj)]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **Stage 3B (`polar_sweep.tex` Lemma 3, Transport):**
    Remaps `ReserveSweep.exists_two_sided_reserve_sweep` onto the block-dependent reserves of
    `B` blocks (`V = 2^k ≥ 5 * E`, `16^t * (D / 8) ≥ E`), leaving total prefix ones and suffix
    zeros at every boundary at distance `≥ W` from the true cut at most `D / 4`. -/
theorem exists_polar_reserve_transport {k B t W E D : Nat} (hB : 1 ≤ B) (hW : 0 < W)
    (hV5 : 5 * E ≤ 2 ^ k) (ht : E ≤ 16 ^ t * (D / 8))
    (resPos : Nat → Nat → Nat) (isRes : Nat → Nat → Bool)
    (hres : ∀ c, c < B → (∀ i, i < 2 ^ k → resPos c i < W) ∧
      (∀ i j, i < j → j < 2 ^ k → resPos c i < resPos c j) ∧
      (∀ w, w < W → (isRes c w = true ↔ ∃ i, i < 2 ^ k ∧ resPos c i = w))) :
    let V := 2 ^ k
    ∃ sweepNet : List (Nat × Nat),
      (∀ g ∈ sweepNet, g.1 < g.2 ∧ g.2 < B * W) ∧
      sweepNet.length ≤ (2 + 264 * t) * B * V ∧
      ∀ u : Nat → Bool,
        cutError (B * W) u ≤ E →
        (∀ i, i ≤ B → i * W ≤ countZerosRange 0 (B * W) u →
          ((List.range i).map fun c => (List.range W).countP fun w => !isRes c w && u (c * W + w)).sum ≤ D / 8) →
        (∀ i, i ≤ B → countZerosRange 0 (B * W) u ≤ (B - i) * W →
          ((List.range i).map fun j => (List.range W).countP fun w => !isRes (B - 1 - j) w && !u ((B - 1 - j) * W + w)).sum ≤ D / 8) →
        (∀ i, i + 1 ≤ B → (i + 1) * W ≤ countZerosRange 0 (B * W) u →
          countOnesRange 0 (i * W) (applyCEs sweepNet u) ≤ D / 8 + D / 8) ∧
        (∀ i, i + 1 ≤ B → countZerosRange 0 (B * W) u ≤ (B - (i + 1)) * W →
          countZerosRange ((B - i) * W) (i * W) (applyCEs sweepNet u) ≤ D / 8 + D / 8) := by
  let V := 2 ^ k; have hVpos : 0 < V := Nat.pow_pos (by decide)
  obtain ⟨rawNet, hraw_val, hraw_len, hraw_ok⟩ := exists_two_sided_reserve_sweep k B t hB
  let emb : Nat → Nat := blockResIdx W V resPos
  have hmono : ∀ c, c < B → ∀ i j, i < j → j < V → resPos c i < resPos c j := fun c hc => (hres c hc).2.1
  have hlt : ∀ c, c < B → ∀ i, i < V → resPos c i < W := fun c hc => (hres c hc).1
  have hiff : ∀ c, c < B → ∀ w, w < W → (isRes c w = true ↔ ∃ i, i < V ∧ resPos c i = w) := fun c hc => (hres c hc).2.2
  let sweepNet := remapNet emb rawNet
  have hin : ∀ g ∈ rawNet, g.1 < B * V ∧ g.2 < B * V := fun g hg => by have := hraw_val g hg; dsimp only [V]; omega
  refine ⟨sweepNet, remapNet_valid (blockResIdx_strictMono hVpos hmono hlt) (blockResIdx_lt hVpos hlt) hraw_val,
    by rw [remapNet_length]; exact hraw_len, fun u herr hnon1 hnon0 => ?_⟩
  have hmap := applyCEs_remapNet (blockResIdx_inj hVpos hmono hlt) hin u
  have hres_eq : ∀ idx, idx < B * V → applyCEs sweepNet u (emb idx) = applyCEs rawNet (fun j => u (emb j)) idx := hmap.1
  have hnon_eq : ∀ c w, c < B → w < W → isRes c w = false → applyCEs sweepNet u (c * W + w) = u (c * W + w) := fun c w hc hw hnr =>
    hmap.2 (c * W + w) (blockResIdx_ne_of_nonRes hVpos hW hlt hiff hc hw hnr)
  constructor
  · intro i hi hcut
    have hdecomp_u := countOnes_prefix_blocks hVpos hmono hlt hiff u (i + 1) hi
    have hdecomp_s := countOnes_prefix_blocks hVpos hmono hlt hiff (applyCEs sweepNet u) i (by omega)
    have hpre_u : countOnesRange 0 ((i + 1) * W) u ≤ E := by
      have hsp := countOnesRange_split 0 ((i + 1) * W) (countZerosRange 0 (B * W) u - (i + 1) * W) u
      rw [Nat.zero_add, Nat.add_sub_of_le hcut] at hsp; unfold cutError at herr; omega
    have hres_u : countOnesRange 0 ((i + 1) * V) (fun idx => u (emb idx)) ≤ E := by dsimp only [emb]; omega
    have hsw := (hraw_ok (fun idx => u (emb idx)) i hi).1 (by dsimp only [V] at hres_u; omega)
    have hres_s : countOnesRange 0 (i * V) (fun idx => applyCEs sweepNet u (emb idx)) =
        countOnesRange 0 (i * V) (applyCEs rawNet (fun idx => u (emb idx))) :=
      countOnesRange_congr fun j hj => by
        rw [Nat.zero_add]; exact hres_eq j (Nat.lt_of_lt_of_le hj (Nat.mul_le_mul_right V (by omega)))
    have hres_le : countOnesRange 0 (i * V) (fun idx => applyCEs sweepNet u (emb idx)) ≤ D / 8 := by
      rw [hres_s]; have hpow_pos : 0 < 16 ^ t := Nat.pow_pos (by decide)
      dsimp only [V] at hres_u ⊢
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hsw (Nat.le_trans hres_u ht)) hpow_pos
    have hnon_pres : ((List.range i).map fun c => (List.range W).countP fun w => !isRes c w && applyCEs sweepNet u (c * W + w)).sum =
        ((List.range i).map fun c => (List.range W).countP fun w => !isRes c w && u (c * W + w)).sum := by
      congr 1; apply List.map_congr_left; intro c hc; rw [List.mem_range] at hc
      exact List.countP_congr fun w hw => by
        cases hr : isRes c w <;> simp [hr, hnon_eq c w (by omega) (List.mem_range.mp hw)]
    have hnon_le := hnon1 i (by omega) (Nat.le_trans (Nat.mul_le_mul_right W (by omega)) hcut)
    rw [hdecomp_s, hnon_pres]; dsimp only [emb] at hres_le; omega
  · intro i hi hcut
    have hdecomp_u := countZeros_suffix_blocks hVpos hmono hlt hiff u (i + 1) hi
    have hdecomp_s := countZeros_suffix_blocks hVpos hmono hlt hiff (applyCEs sweepNet u) i (by omega)
    have hsuf_u : countZerosRange ((B - (i + 1)) * W) ((i + 1) * W) u ≤ E := by
      let z := countZerosRange 0 (B * W) u; have hz := countZerosRange_le 0 (B * W) u
      have hsp := countZerosRange_split z ((B - (i + 1)) * W - z) ((i + 1) * W) u
      have h1 : z + ((B - (i + 1)) * W - z) = (B - (i + 1)) * W := by omega
      have h2 : (B - (i + 1)) * W - z + (i + 1) * W = B * W - z := by
        have hmul : (B - (i + 1)) * W + (i + 1) * W = B * W := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
        omega
      rw [h1, h2] at hsp; rw [cutError_eq_suffix_zeros] at herr; change countZerosRange z (B * W - z) u ≤ E at herr; omega
    have hres_u : countZerosRange ((B - (i + 1)) * V) ((i + 1) * V) (fun idx => u (emb idx)) ≤ E := by dsimp only [emb]; omega
    have hsw := (hraw_ok (fun idx => u (emb idx)) i hi).2 (by dsimp only [V] at hres_u; omega)
    have hres_s : countZerosRange ((B - i) * V) (i * V) (fun idx => applyCEs sweepNet u (emb idx)) =
        countZerosRange ((B - i) * V) (i * V) (applyCEs rawNet (fun idx => u (emb idx))) :=
      countZerosRange_congr fun j hj => by
        have hmul : (B - i) * V + i * V = B * V := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        exact hres_eq ((B - i) * V + j) (by omega)
    have hres_le : countZerosRange ((B - i) * V) (i * V) (fun idx => applyCEs sweepNet u (emb idx)) ≤ D / 8 := by
      rw [hres_s]; have hpow_pos : 0 < 16 ^ t := Nat.pow_pos (by decide)
      dsimp only [V] at hres_u ⊢
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hsw (Nat.le_trans hres_u ht)) hpow_pos
    have hnon_pres : ((List.range i).map fun j => (List.range W).countP fun w => !isRes (B - 1 - j) w && !applyCEs sweepNet u ((B - 1 - j) * W + w)).sum =
        ((List.range i).map fun j => (List.range W).countP fun w => !isRes (B - 1 - j) w && !u ((B - 1 - j) * W + w)).sum := by
      congr 1; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
      exact List.countP_congr fun w hw => by
        cases hr : isRes (B - 1 - j) w <;> simp [hr, hnon_eq (B - 1 - j) w (by omega) (List.mem_range.mp hw)]
    have hnon_le := hnon0 i (by omega) (Nat.le_trans hcut (Nat.mul_le_mul_right W (by omega)))
    rw [hdecomp_s, hnon_pres]; dsimp only [emb] at hres_le; omega

end PolarSweepResSweep

end
