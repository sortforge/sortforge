module

public import ReserveLiftCover

/-!
# `ReserveLiftOddEvenCore`: General-Length & Power-of-Two Odd-Even Merge

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides sorted-vector helpers, the odd-even repair layer `oeRepair`, general-length odd-even
merge `oeMerge (m : Nat)` (`≤ m * log2Ceil m + 1` gates), and `oeMergePow2 (b : Nat)`
(exact `b * 2 ^ b + 1` gates).
-/

@[expose] public section

namespace ReserveLiftOddEven

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore ReserveLiftWindow ReserveLiftCover

/-! ### Section 1: Sorted-Vector, Congruence & `log2Ceil` Helpers -/

theorem applyCEs_congr_lt {N : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < N ∧ g.2 < N) {u1 u2 : Nat → Bool}
    (heq : ∀ w, w < N → u1 w = u2 w) : ∀ w, w < N → applyCEs net u1 w = applyCEs net u2 w := by
  induction net generalizing u1 u2 with
  | nil => exact heq
  | cons g rest ih =>
    rcases g with ⟨a, b⟩; have hg := hin (a, b) (List.Mem.head _)
    refine ih (fun g' hg' => hin g' (List.Mem.tail _ hg')) fun w hw => ?_
    unfold applyCE; rw [heq a hg.1, heq b hg.2, heq w hw]

theorem countZerosRange_applyCEs_conserved {N : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < N ∧ g.2 < N) (v : Nat → Bool) :
    countZerosRange 0 N (applyCEs net v) = countZerosRange 0 N v := by
  have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := N) (fun g hg => by have := hin g hg; omega) v
  have h2 := countOnesRange_add_zeros 0 N (applyCEs net v); have h3 := countOnesRange_add_zeros 0 N v; omega

theorem isSorted_eq_decide {N : Nat} {v : Nat → Bool} (hs : IsSorted N v) :
    ∀ i, i < N → v i = decide (countZerosRange 0 N v ≤ i) := by
  have hz : countZerosRange 0 N v ≤ N := countZerosRange_le 0 N v
  have h0 : cutError N v = 0 := (cutError_zero_iff_sorted N v).mpr hs
  have hpre : (List.range (countZerosRange 0 N v)).countP v = 0 := by rw [← countOnesRange_zero_eq_countP]; exact h0
  have hsuf : (List.range (N - countZerosRange 0 N v)).countP (fun idx => !v (countZerosRange 0 N v + idx)) = 0 := by
    rw [← countZerosRange_eq_countP, ← cutError_eq_suffix_zeros]; exact h0
  intro i hi
  by_cases hiz : i < countZerosRange 0 N v
  · have h := List.countP_eq_zero.mp hpre i (List.mem_range.mpr hiz)
    cases hv : v i
    · simp [show ¬(countZerosRange 0 N v ≤ i) by omega]
    · simp [hv] at h
  · have h := List.countP_eq_zero.mp hsuf (i - countZerosRange 0 N v) (List.mem_range.mpr (by omega))
    rw [show countZerosRange 0 N v + (i - countZerosRange 0 N v) = i by omega] at h
    cases hv : v i
    · simp [hv] at h
    · simp [show countZerosRange 0 N v ≤ i by omega]

theorem isSorted_of_decide {N z : Nat} {v : Nat → Bool}
    (h : ∀ i, i < N → v i = decide (z ≤ i)) : IsSorted N v := by
  intro i j hij hj hi
  rw [h i (by omega), decide_eq_true_eq] at hi
  rw [h j hj, decide_eq_true_eq]; omega

theorem countZerosRange_decide (N z : Nat) (hz : z ≤ N) :
    countZerosRange 0 N (fun i => decide (z ≤ i)) = z := by
  rw [countZerosRange_eq_countP, range_split_eq hz, List.countP_append, List.countP_map]
  have hL : (List.range z).countP (fun i => !decide (z ≤ 0 + i)) = z := by
    rw [List.countP_congr (q := fun _ => true) (fun i hi => by rw [List.mem_range] at hi; simp [show ¬(z ≤ i) by omega]),
        List.countP_true, List.length_range]
  have hR : (List.range (N - z)).countP ((fun i => !decide (z ≤ 0 + i)) ∘ fun i => z + i) = 0 := by
    rw [List.countP_eq_zero]; intro i _; simp [Function.comp]
  rw [hL, hR, Nat.add_zero]

theorem log2Ceil_le_of_le_pow2 {n k : Nat} (hn : 1 ≤ n) (hle : n ≤ 2 ^ k) : log2Ceil n ≤ k := by
  have hlt := pow2_log2Ceil_lt_two_mul hn
  exact Nat.le_of_not_lt fun hgt => by
    have hp : 2 ^ (k + 1) ≤ 2 ^ log2Ceil n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm] at hp; omega

theorem log2Ceil_half_le {m : Nat} (hm : 2 ≤ m) :
    log2Ceil ((m + 1) / 2) ≤ log2Ceil m - 1 ∧ log2Ceil (m / 2) ≤ log2Ceil m - 1 := by
  have hle := log2Ceil_le_pow2 (by omega : 1 ≤ m)
  have hpos : 1 ≤ log2Ceil m := by
    by_cases h0 : log2Ceil m = 0; · rw [h0] at hle; simp at hle; omega
    · omega
  have hpow : 2 ^ log2Ceil m = 2 * 2 ^ (log2Ceil m - 1) := by
    conv => lhs; rw [show log2Ceil m = (log2Ceil m - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hle
  exact ⟨log2Ceil_le_of_le_pow2 (by omega) (by omega), log2Ceil_le_of_le_pow2 (by omega) (by omega)⟩

/-! ### Section 2: Odd-Even Repair Layer -/

def oeRepair (k : Nat) : List (Nat × Nat) :=
  (List.range k).map fun j => (2 * j + 1, 2 * j + 2)

theorem oeRepair_length (k : Nat) : (oeRepair k).length = k := by simp [oeRepair]

theorem oeRepair_valid (k N : Nat) (hk : 2 * k < N) :
    ∀ g ∈ oeRepair k, g.1 < g.2 ∧ g.2 < N := by
  intro g hg; rw [oeRepair, List.mem_map] at hg
  rcases hg with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj; exact ⟨by omega, by omega⟩

theorem applyCEs_oeRepair (k : Nat) (v : Nat → Bool) :
    applyCEs (oeRepair k) v 0 = v 0 ∧
    (∀ j, j < k →
      applyCEs (oeRepair k) v (2 * j + 1) = (v (2 * j + 1) && v (2 * j + 2)) ∧
      applyCEs (oeRepair k) v (2 * j + 2) = (v (2 * j + 1) || v (2 * j + 2))) ∧
    (∀ w, 2 * k + 1 ≤ w → applyCEs (oeRepair k) v w = v w) := by
  induction k with
  | zero => exact ⟨rfl, fun _ h => by omega, fun _ _ => rfl⟩
  | succ r ih =>
    have hstep : oeRepair (r + 1) = oeRepair r ++ [(2 * r + 1, 2 * r + 2)] := by
      simp only [oeRepair, List.range_succ, List.map_append, List.map_singleton]
    rw [hstep, applyCEs_append, applyCEs, applyCEs]
    have hfr1 := ih.2.2 (2 * r + 1) (by omega); have hfr2 := ih.2.2 (2 * r + 2) (by omega)
    refine ⟨by unfold applyCE; simp [ih.1], fun j hj => ?_, fun w hw => ?_⟩
    · by_cases hjr : j < r
      · unfold applyCE
        have h1 : 2 * j + 1 ≠ 2 * r + 1 := by omega
        have h2 : 2 * j + 1 ≠ 2 * r + 2 := by omega
        have h3 : 2 * j + 2 ≠ 2 * r + 1 := by omega
        have h4 : 2 * j + 2 ≠ 2 * r + 2 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, ih.2.1 j hjr, and_self]
      · have hjeq : j = r := by omega
        subst hjeq; unfold applyCE
        have hne : 2 * j + 2 ≠ 2 * j + 1 := by omega
        simp only [↓reduceIte, hne, hfr1, hfr2, and_self]
    · unfold applyCE
      have h1 : w ≠ 2 * r + 1 := by omega
      have h2 : w ≠ 2 * r + 2 := by omega
      simp only [h1, h2, ↓reduceIte, ih.2.2 w (by omega)]

theorem oeRepair_sorts_interleaved {N zE zO nE nO : Nat} (hN : nE + nO = N) (hN2 : 2 ≤ N)
    (hdiff : zO ≤ zE ∧ zE ≤ zO + 2) (hzE : zE ≤ nE) (hzO : zO ≤ nO)
    (hodd_hi : nE = nO + 2 → zE = nE → zO = nO) (hsz : nO ≤ nE ∧ nE ≤ nO + 2)
    {u : Nat → Bool} (hu0 : u 0 = decide (zE ≤ 0))
    (hupair : ∀ j, j < (N - 1) / 2 →
      (u (2 * j + 1) = decide (zO ≤ j) ∧ u (2 * j + 2) = decide (zE ≤ j + 1)) ∨
      (u (2 * j + 1) = decide (zE ≤ j + 1) ∧ u (2 * j + 2) = decide (zO ≤ j)))
    (hulast : N % 2 = 0 →
      (nE = nO → u (N - 1) = decide (zO ≤ nO - 1)) ∧
      (nE = nO + 2 → u (N - 1) = decide (zE ≤ nE - 1))) :
    IsSorted N (applyCEs (oeRepair ((N - 1) / 2)) u) := by
  have hrep := applyCEs_oeRepair ((N - 1) / 2) u
  apply isSorted_of_decide (z := zE + zO); intro w hw
  by_cases hw0 : w = 0
  · subst hw0; rw [hrep.1, hu0]
    by_cases h : zE ≤ 0 <;> simp [h, show (zE + zO ≤ 0) ↔ (zE ≤ 0) by omega]
  · by_cases hlt : w < 2 * ((N - 1) / 2) + 1
    · have hj : (w - 1) / 2 < (N - 1) / 2 := by omega
      have hodd_cases : ∃ j, j < (N - 1) / 2 ∧ (w = 2 * j + 1 ∨ w = 2 * j + 2) :=
        ⟨(w - 1) / 2, hj, by omega⟩
      rcases hodd_cases with ⟨j, hj', hw1 | hw2⟩
      · rw [hw1, (hrep.2.1 j hj').1]
        rcases hupair j hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [h1, h2]; by_cases ha : zO ≤ j <;> by_cases hb : zE ≤ j + 1 <;>
            simp [ha, hb, show (zE + zO ≤ 2 * j + 1) ↔ (zO ≤ j ∧ zE ≤ j + 1) by omega])
      · rw [hw2, (hrep.2.1 j hj').2]
        rcases hupair j hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [h1, h2]; by_cases ha : zO ≤ j <;> by_cases hb : zE ≤ j + 1 <;>
            simp [ha, hb, show (zE + zO ≤ 2 * j + 2) ↔ (zO ≤ j ∨ zE ≤ j + 1) by omega])
    · have hweq : w = N - 1 := by omega
      rw [hweq, hrep.2.2 (N - 1) (by omega)]; have hl := hulast (by omega)
      by_cases h1 : nE = nO
      · rw [hl.1 h1]
        by_cases ha : zO ≤ nO - 1 <;> simp [ha, show (zE + zO ≤ N - 1) ↔ (zO ≤ nO - 1) by omega]
      · have h2 : nE = nO + 2 := by omega
        rw [hl.2 h2]
        by_cases ha : zE ≤ nE - 1
        · simp [ha, show zE + zO ≤ N - 1 by omega]
        · have := hodd_hi h2 (by omega); simp [ha, show ¬(zE + zO ≤ N - 1) by omega]

/-! ### Section 3: General-Length `oeMerge` and Power-of-Two `oeMergePow2` -/

def embEven (m i : Nat) : Nat := if i < (m + 1) / 2 then 2 * i else m + 2 * (i - (m + 1) / 2)
def embOdd (m i : Nat) : Nat := if i < m / 2 then 2 * i + 1 else m + 2 * (i - m / 2) + 1

theorem embEven_spec (m : Nat) :
    (∀ i j, i < j → j < 2 * ((m + 1) / 2) → embEven m i < embEven m j) ∧
    (∀ i, i < 2 * ((m + 1) / 2) → embEven m i < 2 * m) :=
  ⟨fun _ _ _ _ => by unfold embEven; split <;> split <;> omega, fun _ _ => by unfold embEven; split <;> omega⟩

theorem embOdd_spec (m : Nat) :
    (∀ i j, i < j → j < 2 * (m / 2) → embOdd m i < embOdd m j) ∧
    (∀ i, i < 2 * (m / 2) → embOdd m i < 2 * m) :=
  ⟨fun _ _ _ _ => by unfold embOdd; split <;> split <;> omega, fun _ _ => by unfold embOdd; split <;> omega⟩

theorem embEven_disjoint_embOdd (m i j : Nat)
    (_hi : i < 2 * ((m + 1) / 2)) (_hj : j < 2 * (m / 2)) : embEven m i ≠ embOdd m j := by
  unfold embEven embOdd; split <;> split <;> omega

private theorem emb_pairs {m : Nat} (hm : 2 ≤ m) :
    embEven m 0 = 0 ∧
    (∀ j, j < m - 1 →
      (embOdd m j = 2 * j + 1 ∧ embEven m (j + 1) = 2 * j + 2) ∨
      (embEven m (j + 1) = 2 * j + 1 ∧ embOdd m j = 2 * j + 2)) ∧
    (m % 2 = 0 → embOdd m (2 * (m / 2) - 1) = 2 * m - 1) ∧
    (m % 2 = 1 → embEven m (2 * ((m + 1) / 2) - 1) = 2 * m - 1) := by
  refine ⟨by unfold embEven; simp [show 0 < (m + 1) / 2 by omega], fun j hj => ?_,
          fun he => by unfold embOdd; simp [show ¬(2 * (m / 2) - 1 < m / 2) by omega]; omega,
          fun ho => by unfold embEven; simp [show ¬(2 * ((m + 1) / 2) - 1 < (m + 1) / 2) by omega]; omega⟩
  by_cases hj1 : j < m / 2
  · left; unfold embOdd embEven; simp only [hj1, ↓reduceIte]; split <;> exact ⟨trivial, by omega⟩
  · by_cases hpar : m % 2 = 0
    · left; unfold embOdd embEven; simp only [hj1, ↓reduceIte, show ¬(j + 1 < (m + 1) / 2) by omega]; exact ⟨by omega, by omega⟩
    · right; unfold embOdd embEven; simp only [hj1, ↓reduceIte, show ¬(j + 1 < (m + 1) / 2) by omega]; exact ⟨by omega, by omega⟩

def oeMerge (m : Nat) : List (Nat × Nat) :=
  if m ≤ 1 then if m = 1 then [(0, 1)] else []
  else remapNet (embEven m) (oeMerge ((m + 1) / 2)) ++ remapNet (embOdd m) (oeMerge (m / 2)) ++ oeRepair (m - 1)
termination_by m

theorem oeMerge_valid : ∀ m, ∀ g ∈ oeMerge m, g.1 < g.2 ∧ g.2 < 2 * m := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold oeMerge; split
    · split
      · subst_vars; intro g hg; simp only [List.mem_singleton] at hg; subst hg; decide
      · intro _ hg; cases hg
    · intro g hg; rw [List.mem_append, List.mem_append] at hg
      rcases hg with (h1 | h2) | h3
      · exact remapNet_valid (embEven_spec m).1 (embEven_spec m).2 (ih ((m + 1) / 2) (by omega)) g h1
      · exact remapNet_valid (embOdd_spec m).1 (embOdd_spec m).2 (ih (m / 2) (by omega)) g h2
      · exact oeRepair_valid (m - 1) (2 * m) (by omega) g h3

theorem oeMerge_length : ∀ m, 1 ≤ m → (oeMerge m).length ≤ m * log2Ceil m + 1 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm; unfold oeMerge; split
    · have hm1 : m = 1 := by omega
      subst hm1; simp [log2Ceil_one]
    · simp only [List.length_append, remapNet_length, oeRepair_length]
      have h1 := ih ((m + 1) / 2) (by omega) (by omega); have h2 := ih (m / 2) (by omega) (by omega)
      have ⟨hl1, hl2⟩ := log2Ceil_half_le (by omega : 2 ≤ m)
      have hpos : 1 ≤ log2Ceil m := by
        have h := log2Ceil_le_pow2 hm; by_cases h0 : log2Ceil m = 0; · rw [h0] at h; simp at h; omega
        · omega
      have hm1 := Nat.mul_le_mul_left ((m + 1) / 2) hl1; have hm2 := Nat.mul_le_mul_left (m / 2) hl2
      have hsum : (m + 1) / 2 * (log2Ceil m - 1) + m / 2 * (log2Ceil m - 1) + m = m * log2Ceil m := by
        rw [← Nat.add_mul, show (m + 1) / 2 + m / 2 = m by omega,
            show m * (log2Ceil m - 1) + m = m * ((log2Ceil m - 1) + 1) by rw [Nat.mul_succ], Nat.sub_add_cancel hpos]
      omega

private theorem oeMerge_sub_zeros (m z0 z1 : Nat) (_hz0 : z0 ≤ m) (_hz1 : z1 ≤ m)
    {v : Nat → Bool} (h0 : ∀ i, i < m → v i = decide (z0 ≤ i)) (h1 : ∀ i, i < m → v (m + i) = decide (z1 ≤ i)) :
    (∀ i, i < (m + 1) / 2 → v (embEven m i) = decide ((z0 + 1) / 2 ≤ i)) ∧
    (∀ i, i < (m + 1) / 2 → v (embEven m ((m + 1) / 2 + i)) = decide ((z1 + 1) / 2 ≤ i)) ∧
    (∀ i, i < m / 2 → v (embOdd m i) = decide (z0 / 2 ≤ i)) ∧
    (∀ i, i < m / 2 → v (embOdd m (m / 2 + i)) = decide (z1 / 2 ≤ i)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold embEven; simp only [hi, ↓reduceIte]; rw [h0 (2 * i) (by omega)]; by_cases h : z0 ≤ 2 * i <;> simp_all <;> omega
  · unfold embEven; simp only [show ¬((m + 1) / 2 + i < (m + 1) / 2) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [h1 (2 * i) (by omega)]; by_cases h : z1 ≤ 2 * i <;> simp_all <;> omega
  · unfold embOdd; simp only [hi, ↓reduceIte]; rw [h0 (2 * i + 1) (by omega)]; by_cases h : z0 ≤ 2 * i + 1 <;> simp_all <;> omega
  · unfold embOdd; simp only [show ¬(m / 2 + i < m / 2) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show m + 2 * i + 1 = m + (2 * i + 1) by omega, h1 (2 * i + 1) (by omega)]; by_cases h : z1 ≤ 2 * i + 1 <;> simp_all <;> omega

private theorem inj_of_strictMono {n : Nat} {f : Nat → Nat} (hm : ∀ i j, i < j → j < n → f i < f j) :
    ∀ i j, i < n → j < n → f i = f j → i = j := fun i j hi hj heq =>
  Classical.byContradiction fun hne => by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hm i j h hj; omega
    · have := hm j i h hi; omega

theorem oeMerge_sorts : ∀ m, 1 ≤ m → ∀ v : Nat → Bool,
    IsSorted m (fun i => v i) → IsSorted m (fun i => v (m + i)) →
    IsSorted (2 * m) (applyCEs (oeMerge m) v) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm v hs0 hs1; unfold oeMerge; split
    · have hm1 : m = 1 := by omega
      subst hm1; simp only [↓reduceIte, applyCEs]; intro i j hij hj hi; unfold applyCE at hi ⊢
      have : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := by omega
      rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;> simp_all
    · let mE := (m + 1) / 2; let mO := m / 2
      let z0 := countZerosRange 0 m v; let z1 := countZerosRange 0 m (fun i => v (m + i))
      have hz0 : z0 ≤ m := countZerosRange_le 0 m v; have hz1 : z1 ≤ m := countZerosRange_le 0 m _
      have hsub := oeMerge_sub_zeros m z0 z1 hz0 hz1 (isSorted_eq_decide hs0) (isSorted_eq_decide hs1)
      have hE_in : ∀ g ∈ oeMerge mE, g.1 < 2 * mE ∧ g.2 < 2 * mE := fun g hg => by have := oeMerge_valid mE g hg; omega
      have hO_in : ∀ g ∈ oeMerge mO, g.1 < 2 * mO ∧ g.2 < 2 * mO := fun g hg => by have := oeMerge_valid mO g hg; omega
      rw [applyCEs_append, applyCEs_append]
      let uE := applyCEs (remapNet (embEven m) (oeMerge mE)) v
      let u := applyCEs (remapNet (embOdd m) (oeMerge mO)) uE
      have hmapE := applyCEs_remapNet (inj_of_strictMono (embEven_spec m).1) hE_in v
      have hmapO := applyCEs_remapNet (inj_of_strictMono (embOdd_spec m).1) hO_in uE
      have hE_s := ih mE (by omega) (by omega) (fun i => v (embEven m i)) (isSorted_of_decide hsub.1) (isSorted_of_decide hsub.2.1)
      have hO_s := ih mO (by omega) (by omega) (fun i => v (embOdd m i)) (isSorted_of_decide hsub.2.2.1) (isSorted_of_decide hsub.2.2.2)
      have hzE : countZerosRange 0 (2 * mE) (applyCEs (oeMerge mE) (fun i => v (embEven m i))) = (z0 + 1) / 2 + (z1 + 1) / 2 := by
        rw [countZerosRange_applyCEs_conserved hE_in, show 2 * mE = mE + mE by omega, countZerosRange_split, Nat.zero_add]
        have hL : countZerosRange 0 mE (fun i => v (embEven m i)) = (z0 + 1) / 2 :=
          (countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hsub.1 i hi).trans (countZerosRange_decide mE _ (by omega))
        have hR : countZerosRange mE mE (fun i => v (embEven m i)) = (z1 + 1) / 2 := by
          unfold countZerosRange; rw [sumFin_congr (g := fun i => if decide ((z1 + 1) / 2 ≤ i) then 0 else 1) fun i hi => by dsimp only [mE]; simp only [hsub.2.1 i hi]]
          simpa [countZerosRange] using countZerosRange_decide mE ((z1 + 1) / 2) (by omega)
        rw [hL, hR]
      have hzO : countZerosRange 0 (2 * mO) (applyCEs (oeMerge mO) (fun i => v (embOdd m i))) = z0 / 2 + z1 / 2 := by
        rw [countZerosRange_applyCEs_conserved hO_in, show 2 * mO = mO + mO by omega, countZerosRange_split, Nat.zero_add]
        have hL : countZerosRange 0 mO (fun i => v (embOdd m i)) = z0 / 2 :=
          (countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hsub.2.2.1 i hi).trans (countZerosRange_decide mO _ (by omega))
        have hR : countZerosRange mO mO (fun i => v (embOdd m i)) = z1 / 2 := by
          unfold countZerosRange; rw [sumFin_congr (g := fun i => if decide (z1 / 2 ≤ i) then 0 else 1) fun i hi => by dsimp only [mO]; simp only [hsub.2.2.2 i hi]]
          simpa [countZerosRange] using countZerosRange_decide mO (z1 / 2) (by omega)
        rw [hL, hR]
      have huE : ∀ i, i < 2 * mE → u (embEven m i) = decide ((z0 + 1) / 2 + (z1 + 1) / 2 ≤ i) := fun i hi => by
        dsimp only [u]; rw [hmapO.2 _ (fun j hj heq => embEven_disjoint_embOdd m i j hi hj heq.symm)]
        dsimp only [uE]; rw [hmapE.1 i hi, isSorted_eq_decide hE_s i hi, hzE]
      have huO : ∀ i, i < 2 * mO → u (embOdd m i) = decide (z0 / 2 + z1 / 2 ≤ i) := fun i hi => by
        dsimp only [u]; rw [hmapO.1 i hi]
        rw [applyCEs_congr_lt hO_in (u2 := fun j => v (embOdd m j)) (fun j hj => hmapE.2 _ (fun k hk heq => embEven_disjoint_embOdd m k j hk hj heq)) i hi]
        rw [isSorted_eq_decide hO_s i hi, hzO]
      have hpr := emb_pairs (by omega : 2 ≤ m)
      rw [show m - 1 = (2 * m - 1) / 2 by omega]
      exact oeRepair_sorts_interleaved (N := 2 * m) (zE := (z0 + 1) / 2 + (z1 + 1) / 2) (zO := z0 / 2 + z1 / 2)
        (nE := 2 * mE) (nO := 2 * mO)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun h1 h2 => by omega) (by omega)
        (by have h0 := huE 0 (by omega); rwa [hpr.1] at h0)
        (fun j hj => by rcases hpr.2.1 j (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl ⟨by rw [← h1]; exact huO j (by omega), by rw [← h2]; exact huE (j + 1) (by omega)⟩
                        · exact Or.inr ⟨by rw [← h1]; exact huE (j + 1) (by omega), by rw [← h2]; exact huO j (by omega)⟩)
        (fun _ => ⟨fun h1 => by rw [← hpr.2.2.1 (by omega)]; exact huO (2 * mO - 1) (by omega),
                   fun h2 => by rw [← hpr.2.2.2 (by omega)]; exact huE (2 * mE - 1) (by omega)⟩)

def oeMergePow2 (b : Nat) : List (Nat × Nat) := oeMerge (2 ^ b)

theorem oeMergePow2_valid (b : Nat) : ∀ g ∈ oeMergePow2 b, g.1 < g.2 ∧ g.2 < 2 ^ (b + 1) := by
  simpa [oeMergePow2, Nat.pow_succ, Nat.mul_comm] using oeMerge_valid (2 ^ b)

theorem oeMergePow2_length (b : Nat) : (oeMergePow2 b).length = b * 2 ^ b + 1 := by
  induction b with
  | zero => unfold oeMergePow2 oeMerge; simp
  | succ k ih =>
    unfold oeMergePow2; conv => lhs; unfold oeMerge
    have h2 : ¬(2 ^ (k + 1) ≤ 1) := by have := Nat.pow_pos (a := 2) (n := k) (by omega); rw [Nat.pow_succ]; omega
    simp only [h2, ↓reduceIte, List.length_append, remapNet_length, oeRepair_length]
    have hdiv1 : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    have hdiv2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv1, hdiv2]; change (oeMergePow2 k).length + (oeMergePow2 k).length + (2 ^ (k + 1) - 1) = _
    rw [ih, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := k) (by omega); grind

theorem oeMergePow2_sorts (b : Nat) (v : Nat → Bool)
    (hs0 : IsSorted (2 ^ b) (fun i => v i)) (hs1 : IsSorted (2 ^ b) (fun i => v (2 ^ b + i))) :
    IsSorted (2 ^ (b + 1)) (applyCEs (oeMergePow2 b) v) := by
  simpa [oeMergePow2, Nat.pow_succ, Nat.mul_comm] using oeMerge_sorts (2 ^ b) (Nat.pow_pos (by omega)) v hs0 hs1

end ReserveLiftOddEven

end