module

public import ReserveLiftCover

/-!
# `ReserveLiftResMap`: Global Reserve Indexing & Block-Reserve Count Decompositions

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides `globalResIdx` (strictly increasing embedding of `B * V` reserve wires into `B * W`
block wires) and exact decompositions of prefix ones and suffix zeros into non-reserve
block sums plus reserve-wire counts.
-/

@[expose] public section

namespace ReserveLiftResMap

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep ReserveLiftCore
open ReserveLiftWindow ReserveLiftCover

def globalResIdx (W V : Nat) (resPos : Nat → Nat) (idx : Nat) : Nat :=
  (idx / V) * W + resPos (idx % V)

theorem globalResIdx_block {W V : Nat} {resPos : Nat → Nat} (hV : 0 < V) (j i : Nat) (hi : i < V) :
    globalResIdx W V resPos (j * V + i) = j * W + resPos i := by
  unfold globalResIdx
  have hd : (j * V + i) / V = j := by rw [Nat.mul_comm j V, Nat.mul_add_div hV, Nat.div_eq_of_lt hi, Nat.add_zero]
  have hm : (j * V + i) % V = i := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [hd, hm]

theorem globalResIdx_strictMono {W V B : Nat} {resPos : Nat → Nat} (hV : 0 < V)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W) :
    ∀ i j, i < j → j < B * V → globalResIdx W V resPos i < globalResIdx W V resPos j := by
  intro i j hij _
  unfold globalResIdx
  have hqi : i / V ≤ j / V := Nat.div_le_div_right (Nat.le_of_lt hij)
  by_cases hq : i / V = j / V
  · have hri : i % V < j % V := by
      have hi := Nat.div_add_mod i V; have hj := Nat.div_add_mod j V; rw [hq] at hi; omega
    have hlt_r := hmono (i % V) (j % V) hri (Nat.mod_lt j hV)
    rw [hq]; omega
  · have hqlt : i / V + 1 ≤ j / V := by omega
    have hmul : (i / V + 1) * W ≤ (j / V) * W := Nat.mul_le_mul_right W hqlt
    have hri := hlt (i % V) (Nat.mod_lt i hV)
    rw [Nat.succ_mul] at hmul; omega

theorem globalResIdx_lt {W V B : Nat} {resPos : Nat → Nat} (hV : 0 < V)
    (hlt : ∀ i, i < V → resPos i < W) :
    ∀ idx, idx < B * V → globalResIdx W V resPos idx < B * W := by
  intro idx hidx; unfold globalResIdx
  have hq : idx / V < B := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hmul : (idx / V + 1) * W ≤ B * W := Nat.mul_le_mul_right W (by omega)
  have hr := hlt (idx % V) (Nat.mod_lt idx hV)
  rw [Nat.succ_mul] at hmul; omega

theorem globalResIdx_inj {W V B : Nat} {resPos : Nat → Nat} (hV : 0 < V)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W) :
    ∀ i j, i < B * V → j < B * V → globalResIdx W V resPos i = globalResIdx W V resPos j → i = j := by
  intro i j hi hj heq
  by_cases h1 : i < j
  · exact absurd heq (Nat.ne_of_lt (globalResIdx_strictMono hV hmono hlt i j h1 hj))
  · by_cases h2 : j < i
    · exact absurd heq.symm (Nat.ne_of_lt (globalResIdx_strictMono hV hmono hlt j i h2 hi))
    · omega

theorem globalResIdx_ne_of_nonRes {W V B : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hV : 0 < V) (hW : 0 < W) (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    {k : Nat} (hk : isRes (k % W) = false) :
    ∀ idx, idx < B * V → globalResIdx W V resPos idx ≠ k := by
  intro idx _ heq
  have hr := hlt (idx % V) (Nat.mod_lt idx hV)
  have hmod : k % W = resPos (idx % V) := by
    rw [← heq]; unfold globalResIdx
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have htr : isRes (k % W) = true := (hiff (k % W) (Nat.mod_lt k hW)).mpr ⟨idx % V, Nat.mod_lt idx hV, hmod.symm⟩
  rw [hk] at htr; cases htr

theorem countOnesRange_eq_countP (n : Nat) (f : Nat → Bool) :
    countOnesRange 0 n f = (List.range n).countP f := by
  induction n with
  | zero => simp [countOnesRange, sumFin]
  | succ m ih =>
    have hsp := countOnesRange_split 0 m 1 f
    rw [List.range_succ, List.countP_append, ← ih]
    simp only [Nat.zero_add, List.countP_cons, List.countP_nil, countOnesRange, sumFin] at hsp ⊢

theorem countZerosRange_eq_countP (n : Nat) (f : Nat → Bool) :
    countZerosRange 0 n f = (List.range n).countP (fun i => !f i) := by
  induction n with
  | zero => simp [countZerosRange, sumFin]
  | succ m ih =>
    have hsp := countZerosRange_split 0 m 1 f
    rw [List.range_succ, List.countP_append, ← ih]
    simp only [Nat.zero_add, List.countP_cons, List.countP_nil, countZerosRange, sumFin] at hsp ⊢
    cases f m <;> simp at hsp ⊢

private theorem list_countP_split_bool (l : List Nat) (r p : Nat → Bool) :
    l.countP p = l.countP (fun i => !r i && p i) + l.countP (fun i => r i && p i) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.countP_cons]; cases r a <;> cases p a <;> simp <;> omega

theorem countP_res_eq_map {W V : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i)) (p : Nat → Bool) :
    (List.range W).countP (fun i => isRes i && p i) = (List.range V).countP (fun j => p (resPos j)) := by
  have hnd : ((List.range V).map resPos).Nodup := by
    suffices ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < V) → (l.map resPos).Nodup from
      this (List.range V) List.nodup_range (fun _ hx => List.mem_range.mp hx)
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hall x (List.Mem.tail _ hx))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have ha := hall a (List.Mem.head _); have hbv := hall b (List.Mem.tail _ hb)
      have hne : b ≠ a := fun h => hnd.1 (h ▸ hb)
      by_cases hlt' : b < a
      · exact absurd hba (Nat.ne_of_lt (hmono b a hlt' ha))
      · exact absurd hba.symm (Nat.ne_of_lt (hmono a b (by omega) hbv))
  have hmem : ∀ y, y ∈ (List.range V).map resPos ↔ y ∈ (List.range W).filter isRes := fun y => by
    rw [List.mem_map, List.mem_filter, List.mem_range]; constructor
    · rintro ⟨j, hj, rfl⟩
      have hjv := List.mem_range.mp hj
      exact ⟨hlt j hjv, (hiff _ (hlt j hjv)).mpr ⟨j, hjv, rfl⟩⟩
    · rintro ⟨hy, hr⟩
      obtain ⟨j, hj, hjeq⟩ := (hiff y hy).mp hr
      exact ⟨j, List.mem_range.mpr hj, hjeq⟩
  have hflt : (List.range W).countP (fun i => isRes i && p i) = ((List.range W).filter isRes).countP p := by
    suffices ∀ l : List Nat, l.countP (fun i => isRes i && p i) = (l.filter isRes).countP p from this (List.range W)
    intro l; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.countP_cons, List.filter_cons]
      cases isRes a
      · simp [ih]
      · simp only [Bool.true_and, ↓reduceIte, List.countP_cons, ih]
  rw [hflt, ← countP_eq_of_nodup_mem hnd (List.nodup_range.filter isRes) hmem p, List.countP_map]; rfl

theorem block_ones_decomp {W V : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i)) (f : Nat → Bool) :
    countOnesRange 0 W f =
      (List.range W).countP (fun i => !isRes i && f i) + countOnesRange 0 V (fun j => f (resPos j)) := by
  rw [countOnesRange_eq_countP W f, countOnesRange_eq_countP V (fun j => f (resPos j)),
      list_countP_split_bool (List.range W) isRes f, countP_res_eq_map hmono hlt hiff f]

theorem block_zeros_decomp {W V : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat}
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i)) (f : Nat → Bool) :
    countZerosRange 0 W f =
      (List.range W).countP (fun i => !isRes i && !f i) + countZerosRange 0 V (fun j => f (resPos j)) := by
  rw [countZerosRange_eq_countP W f, countZerosRange_eq_countP V (fun j => f (resPos j)),
      list_countP_split_bool (List.range W) isRes (fun i => !f i), countP_res_eq_map hmono hlt hiff (fun i => !f i)]

theorem prefix_ones_block_sum {W V : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat} (hV : 0 < V)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    (u : Nat → Bool) :
    ∀ j : Nat, countOnesRange 0 (j * W) u =
      sumFin j (fun b => (List.range W).countP (fun i => !isRes i && u (b * W + i))) +
      countOnesRange 0 (j * V) (fun idx => u (globalResIdx W V resPos idx)) := by
  intro j; induction j with
  | zero => simp [countOnesRange, sumFin]
  | succ m ih =>
    have hsp1 := countOnesRange_split 0 (m * W) W u
    have hsp2 := countOnesRange_split 0 (m * V) V (fun idx => u (globalResIdx W V resPos idx))
    rw [Nat.zero_add, ← Nat.succ_mul] at hsp1 hsp2
    have hblk := block_ones_decomp hmono hlt hiff (fun i => u (m * W + i))
    have hb1 : countOnesRange (m * W) W u = countOnesRange 0 W (fun i => u (m * W + i)) :=
      sumFin_congr fun i _ => by rw [Nat.zero_add]
    have hb2 : countOnesRange (m * V) V (fun idx => u (globalResIdx W V resPos idx)) =
        countOnesRange 0 V (fun i => u (m * W + resPos i)) :=
      sumFin_congr fun i hi => by simp only [Nat.zero_add, globalResIdx_block hV m i hi]
    rw [hsp1, hsp2, show sumFin (m + 1) _ = sumFin m _ + _ from rfl, hb1, hb2, hblk, ih]; omega

theorem suffix_zeros_block_sum {W V B : Nat} {isRes : Nat → Bool} {resPos : Nat → Nat} (hV : 0 < V)
    (hmono : ∀ i j, i < j → j < V → resPos i < resPos j)
    (hlt : ∀ i, i < V → resPos i < W)
    (hiff : ∀ i, i < W → (isRes i = true ↔ ∃ j, j < V ∧ resPos j = i))
    (u : Nat → Bool) :
    ∀ i : Nat, i ≤ B → countZerosRange ((B - i) * W) (i * W) u =
      sumFin i (fun r => (List.range W).countP (fun t => !isRes t && !u ((B - i + r) * W + t))) +
      countZerosRange ((B - i) * V) (i * V) (fun idx => u (globalResIdx W V resPos idx)) := by
  intro i hi; induction i with
  | zero => simp [countZerosRange, sumFin]
  | succ m ih =>
    have hbm : (B - (m + 1)).succ = B - m := by omega
    have hsp1 := countZerosRange_split ((B - (m + 1)) * W) W (m * W) u
    have hsp2 := countZerosRange_split ((B - (m + 1)) * V) V (m * V) (fun idx => u (globalResIdx W V resPos idx))
    rw [show W + m * W = (m + 1) * W by rw [Nat.succ_mul]; omega,
        show (B - (m + 1)) * W + W = (B - m) * W by rw [← Nat.succ_mul, hbm]] at hsp1
    rw [show V + m * V = (m + 1) * V by rw [Nat.succ_mul]; omega,
        show (B - (m + 1)) * V + V = (B - m) * V by rw [← Nat.succ_mul, hbm]] at hsp2
    have hblk := block_zeros_decomp hmono hlt hiff (fun t => u ((B - (m + 1)) * W + t))
    have hb1 : countZerosRange ((B - (m + 1)) * W) W u = countZerosRange 0 W (fun t => u ((B - (m + 1)) * W + t)) :=
      sumFin_congr fun t _ => by rw [Nat.zero_add]
    have hb2 : countZerosRange ((B - (m + 1)) * V) V (fun idx => u (globalResIdx W V resPos idx)) =
        countZerosRange 0 V (fun t => u ((B - (m + 1)) * W + resPos t)) :=
      sumFin_congr fun t ht => by simp only [Nat.zero_add, globalResIdx_block hV (B - (m + 1)) t ht]
    have hsum : sumFin (m + 1) (fun r => (List.range W).countP (fun t => !isRes t && !u ((B - (m + 1) + r) * W + t))) =
        (List.range W).countP (fun t => !isRes t && !u ((B - (m + 1)) * W + t)) +
        sumFin m (fun r => (List.range W).countP (fun t => !isRes t && !u ((B - m + r) * W + t))) := by
      have h0 : ∀ n (g : Nat → Nat), sumFin (n + 1) g = g 0 + sumFin n (fun r => g (r + 1)) := by
        intro n; induction n with
        | zero => intro g; simp [sumFin]
        | succ k ihk => intro g; change sumFin (k + 1) g + g (k + 1) = _; rw [ihk g]; change _ = g 0 + (sumFin k (fun r => g (r + 1)) + g (k + 1)); omega
      rw [h0 m]; congr 1
      exact sumFin_congr fun r _ => by rw [show B - (m + 1) + (r + 1) = B - m + r by omega]
    rw [hsp1, hsp2, hb1, hb2, hblk, ih (by omega), hsum]; omega

theorem tileNet_block_ones {W : Nat} {net : List (Nat × Nat)}
    (hnet : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < W) (B j : Nat) (hj : j ≤ B) (v : Nat → Bool) :
    countOnesRange 0 (j * W) (applyCEs (tileNet W net B) v) = countOnesRange 0 (j * W) v := by
  induction j with
  | zero => simp [countOnesRange, sumFin]
  | succ m ih =>
    have hsp1 := countOnesRange_split 0 (m * W) W (applyCEs (tileNet W net B) v)
    have hsp2 := countOnesRange_split 0 (m * W) W v
    rw [Nat.zero_add, ← Nat.succ_mul] at hsp1 hsp2
    have hblk : countOnesRange (m * W) W (applyCEs (tileNet W net B) v) = countOnesRange (m * W) W v := by
      have h1 : countOnesRange (m * W) W (applyCEs (tileNet W net B) v) =
          countOnesRange 0 W (applyCEs net (fun t => v (m * W + t))) :=
        sumFin_congr fun t ht => by rw [Nat.zero_add, applyCEs_tileNet W net hnet B v m t (by omega) ht]
      rw [h1, countOnesRange_applyCEs_conserved (fun g hg => by have := hnet g hg; omega)]
      exact sumFin_congr fun t _ => by rw [Nat.zero_add]
    rw [hsp1, hsp2, ih (by omega), hblk]

theorem tileNet_block_zeros {W : Nat} {net : List (Nat × Nat)}
    (hnet : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < W) (B i : Nat) (hi : i ≤ B) (v : Nat → Bool) :
    countZerosRange ((B - i) * W) (i * W) (applyCEs (tileNet W net B) v) =
      countZerosRange ((B - i) * W) (i * W) v := by
  have htot := countOnesRange_applyCEs_conserved (start := 0) (len := B * W) (fun g hg => by have := tileNet_valid hnet B g hg; omega) v
  have hpre := tileNet_block_ones hnet B (B - i) (by omega) v
  have hsp1 := countOnesRange_split 0 ((B - i) * W) (i * W) v
  have hsp2 := countOnesRange_split 0 ((B - i) * W) (i * W) (applyCEs (tileNet W net B) v)
  have hadd : (B - i) * W + i * W = B * W := by rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  rw [Nat.zero_add, hadd] at hsp1 hsp2
  have ha1 := countOnesRange_add_zeros ((B - i) * W) (i * W) v
  have ha2 := countOnesRange_add_zeros ((B - i) * W) (i * W) (applyCEs (tileNet W net B) v)
  omega

end ReserveLiftResMap

end
