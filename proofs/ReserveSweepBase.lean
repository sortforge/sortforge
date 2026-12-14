module

public import SubQuadraticSort
public import SubtreeBudgetWords
public import SubtreeBudgetNet

/-!
# `ReserveSweepBase`: Core Comparator Range Helpers & Binomial Inequalities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `Rat` power helpers, `SubQuadraticSort.applyCEs` range/shift/conservation lemmas,
and the binomial upper bounds `choose_le_two_pow` and `choose_mul_pow_le`.
-/

@[expose] public section

namespace ReserveSweepBase

open DarbouxLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort

theorem rat_pow_add (x : Rat) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem rat_pow_mul (x y : Rat) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with | zero => rfl | succ k ih => rw [Rat.pow_succ, ih]; grind

theorem sumFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFin_add {n : Nat} (f g : Nat → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with | zero => rfl | succ k ih => simp only [sumFin, ih]; omega

theorem sumFin_le_sumFin {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]; have h1 := ih (fun i hi => h i (by omega)); have h2 := h k (by omega); omega

theorem sumFin_split (a b : Nat) (f : Nat → Nat) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun i => f (a + i)) := by
  induction b with
  | zero => rfl
  | succ k ih => rw [show a + (k + 1) = (a + k) + 1 by omega]; simp only [sumFin, ih]; omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with | zero => simp [sumFin] | succ k ih => simp only [sumFin, ih, Nat.succ_mul]

theorem countOnesRange_split (start a b : Nat) (v : Nat → Bool) :
    countOnesRange start (a + b) v =
      countOnesRange start a v + countOnesRange (start + a) b v := by
  unfold countOnesRange; rw [sumFin_split a b]
  congr 1; exact sumFin_congr fun i _ => by rw [Nat.add_assoc]

theorem countZerosRange_split (start a b : Nat) (v : Nat → Bool) :
    countZerosRange start (a + b) v =
      countZerosRange start a v + countZerosRange (start + a) b v := by
  unfold countZerosRange; rw [sumFin_split a b]
  congr 1; exact sumFin_congr fun i _ => by rw [Nat.add_assoc]

theorem countOnesRange_add_zeros (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v + countZerosRange start len v = len := by
  unfold countOnesRange countZerosRange; rw [← sumFin_add]
  have h1 : sumFin len (fun i => (if v (start + i) then 1 else 0) + (if v (start + i) then 0 else 1)) =
      sumFin len (fun _ => 1) := sumFin_congr fun i _ => by cases v (start + i) <;> rfl
  rw [h1, sumFin_const, Nat.mul_one]

theorem countOnesRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countOnesRange start len u = countOnesRange start len v :=
  sumFin_congr fun i hi => by rw [h i hi]

theorem countZerosRange_congr {start len : Nat} {u v : Nat → Bool}
    (h : ∀ i, i < len → u (start + i) = v (start + i)) :
    countZerosRange start len u = countZerosRange start len v :=
  sumFin_congr fun i hi => by rw [h i hi]

theorem countOnesRange_eq_weight (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = weight (fun i : Fin len => v (start + i.val)) := by
  unfold countOnesRange weight
  induction len with
  | zero => rfl
  | succ k ih =>
    rw [sumFin, finRange_succ_eq_append, List.countP_append, List.countP_map,
        List.countP_cons, List.countP_nil, ih]
    have h1 : (List.finRange k).countP ((fun i : Fin (k + 1) => v (start + i.val)) ∘
        fun i : Fin k => ⟨i.val, by omega⟩) =
        (List.finRange k).countP (fun i : Fin k => v (start + i.val)) := rfl
    rw [h1]; cases v (start + k) <;> simp

theorem countOnesRange_le (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v ≤ len := by have := countOnesRange_add_zeros start len v; omega

theorem countZerosRange_le (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v ≤ len := by have := countOnesRange_add_zeros start len v; omega

theorem sumFin_point_eq (len idx : Nat) (hidx : idx < len) (f : Nat → Nat) :
    sumFin len f = f idx + sumFin len (fun i => if i = idx then 0 else f i) := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [sumFin]
    by_cases h : idx = k
    · subst h
      have hz : sumFin idx (fun i => if i = idx then 0 else f i) = sumFin idx f :=
        sumFin_congr fun i hi => by simp [show i ≠ idx by omega]
      simp [hz]; omega
    · have := ih (by omega); simp [show k ≠ idx by omega]; omega

theorem countOnesRange_applyCE_conserved {start len a b : Nat}
    (ha1 : start ≤ a) (ha2 : a < start + len) (hb1 : start ≤ b) (hb2 : b < start + len)
    (v : Nat → Bool) :
    countOnesRange start len (applyCE a b v) = countOnesRange start len v := by
  by_cases hab : a = b
  · subst hab
    exact countOnesRange_congr fun i _ => by unfold applyCE; by_cases h : start + i = a <;> simp [h]
  · unfold countOnesRange
    rw [sumFin_point_eq len (a - start) (by omega), sumFin_point_eq len (a - start) (by omega) (fun i => if v (start + i) then 1 else 0)]
    rw [sumFin_point_eq len (b - start) (by omega) (fun i => if i = a - start then 0 else if applyCE a b v (start + i) then 1 else 0),
        sumFin_point_eq len (b - start) (by omega) (fun i => if i = a - start then 0 else if v (start + i) then 1 else 0)]
    have hrest : sumFin len (fun i => if i = b - start then 0 else if i = a - start then 0 else
        if applyCE a b v (start + i) then 1 else 0) =
      sumFin len (fun i => if i = b - start then 0 else if i = a - start then 0 else
        if v (start + i) then 1 else 0) :=
      sumFin_congr fun i hi => by
        by_cases hb' : i = b - start
        · simp [hb']
        · by_cases ha' : i = a - start
          · simp [ha']
          · have hna : start + i ≠ a := by omega
            have hnb : start + i ≠ b := by omega
            simp [hb', ha', applyCE, hna, hnb]
    rw [hrest]
    have hba : b - start ≠ a - start := by omega
    have hsa : start + (a - start) = a := by omega
    have hsb : start + (b - start) = b := by omega
    simp only [hba, ↓reduceIte, hsa, hsb, applyCE, show b ≠ a from Ne.symm hab]
    cases v a <;> cases v b <;> simp <;> omega

theorem countOnesRange_applyCEs_conserved {start len : Nat} {net : List (Nat × Nat)}
    (hnet : ∀ g ∈ net, start ≤ g.1 ∧ g.1 < start + len ∧ start ≤ g.2 ∧ g.2 < start + len)
    (v : Nat → Bool) :
    countOnesRange start len (applyCEs net v) = countOnesRange start len v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := hnet (a, b) (List.Mem.head _)
    rw [applyCEs, ih (fun g' hg' => hnet g' (List.Mem.tail _ hg'))]
    exact countOnesRange_applyCE_conserved hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 v

theorem countOnesRange_applyCE_prefix_le {c a b : Nat} (hab : a < b) (v : Nat → Bool) :
    countOnesRange 0 c (applyCE a b v) ≤ countOnesRange 0 c v := by
  by_cases hbc : b < c
  · exact Nat.le_of_eq (countOnesRange_applyCE_conserved (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) v)
  · apply sumFin_le_sumFin; intro i hi
    unfold applyCE
    have hnb : i ≠ b := by omega
    simp only [Nat.zero_add, hnb, ↓reduceIte]
    by_cases ha : i = a
    · simp only [ha, ↓reduceIte]; cases v a <;> cases v b <;> decide
    · simp [ha]

theorem countOnesRange_applyCEs_prefix_le {c : Nat} {net : List (Nat × Nat)}
    (hstd : ∀ g ∈ net, g.1 < g.2) (v : Nat → Bool) :
    countOnesRange 0 c (applyCEs net v) ≤ countOnesRange 0 c v := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := hstd (a, b) (List.Mem.head _)
    rw [applyCEs]
    exact Nat.le_trans (ih (fun g' hg' => hstd g' (List.Mem.tail _ hg')) _)
      (countOnesRange_applyCE_prefix_le hg v)

def shiftNet (off : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (g.1 + off, g.2 + off)

theorem shiftNet_length (off : Nat) (net : List (Nat × Nat)) :
    (shiftNet off net).length = net.length := by simp [shiftNet]

theorem applyCEs_shiftNet (off : Nat) (net : List (Nat × Nat)) (v : Nat → Bool) (i : Nat) :
    applyCEs (shiftNet off net) v (off + i) = applyCEs net (fun j => v (off + j)) i := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hcons : shiftNet off ((a, b) :: rest) = (a + off, b + off) :: shiftNet off rest := rfl
    rw [hcons, applyCEs, ih (applyCE (a + off) (b + off) v)]
    have heq : (fun j => applyCE (a + off) (b + off) v (off + j)) = applyCE a b (fun j => v (off + j)) := by
      funext j; unfold applyCE
      rw [show a + off = off + a by omega, show b + off = off + b by omega]
      by_cases hja : j = a
      · subst hja; simp
      · by_cases hjb : j = b
        · subst hjb; simp [hja]
        · simp [hja, hjb]
    rw [heq]; rfl

/-! ### Section 3: Binomial Inequalities -/

theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [allWords, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem choose_le_two_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  rw [← wordsOfWeight_length, ← allWords_length]; exact List.length_filter_le _ _

theorem choose_mul_fact_le_pow (n k : Nat) : choose n k * fact k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp [choose, fact]
  | succ j ih =>
    by_cases hjn : j < n
    · have hst := choose_step hjn
      have hf : fact (j + 1) = (j + 1) * fact j := rfl
      have h1 : choose n (j + 1) * fact (j + 1) = choose n j * fact j * (n - j) := by
        calc choose n (j + 1) * fact (j + 1)
            = choose n (j + 1) * (j + 1) * fact j := by rw [hf]; simp only [Nat.mul_assoc]
          _ = choose n j * (n - j) * fact j := by rw [← hst]
          _ = choose n j * fact j * (n - j) := by simp only [Nat.mul_assoc, Nat.mul_comm (n - j)]
      rw [h1, Nat.pow_succ]; exact Nat.mul_le_mul (ih n) (by omega)
    · rw [choose_gt (by omega), Nat.zero_mul]; exact Nat.zero_le _

private theorem two_pow_pred_le_fact : ∀ i, 1 ≤ i → 2 ^ (i - 1) ≤ fact i
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_pow_pred_le_fact (k + 1) (by omega)
    have hstep : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
    rw [hstep, show k + 2 - 1 = k + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

private theorem sum_inv_two_pow_le (r : Nat) :
    sumRange (r + 1) (fun i => if i = 0 then (1 : Rat) else ((2 : Rat) ^ (i - 1))⁻¹) ≤ 3 := by
  have hgeom : ∀ m : Nat, sumRange m (fun i => ((2 : Rat) ^ i)⁻¹) = 2 - ((2 : Rat) ^ m)⁻¹ * 2 := by
    intro m; induction m with
    | zero => simp only [sumRange, Rat.pow_zero]; grind
    | succ k ih =>
      rw [sumRange, ih, Rat.pow_succ]
      have hpos : (2 : Rat) ^ k ≠ 0 := by have := rat_pow_pos (by grind : (0 : Rat) < 2) k; grind
      have hinv : ((2 : Rat) ^ k * 2)⁻¹ = ((2 : Rat) ^ k)⁻¹ * (1 / 2) := by
        have h1 : ((2 : Rat) ^ k * 2) * (((2 : Rat) ^ k)⁻¹ * (1 / 2)) = 1 := by
          calc ((2 : Rat) ^ k * 2) * (((2 : Rat) ^ k)⁻¹ * (1 / 2))
              = ((2 : Rat) ^ k * ((2 : Rat) ^ k)⁻¹) * (2 * (1 / 2)) := by grind
            _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hpos]; grind
            _ = 1 := by grind
        have h2 := congrArg (fun x => ((2 : Rat) ^ k * 2)⁻¹ * x) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h2
        exact h2.symm
      rw [hinv]; grind
  have hshift : sumRange (r + 1) (fun i => if i = 0 then (1 : Rat) else ((2 : Rat) ^ (i - 1))⁻¹) =
      1 + sumRange r (fun i => ((2 : Rat) ^ i)⁻¹) := by
    induction r with
    | zero => simp only [sumRange, ↓reduceIte]; grind
    | succ k ih => rw [sumRange, ih, sumRange]; simp; grind
  rw [hshift, hgeom r]
  have hp : (0 : Rat) ≤ ((2 : Rat) ^ r)⁻¹ := by
    have := rat_inv_pos (rat_pow_pos (by grind : (0 : Rat) < 2) r); grind
  grind

theorem pow_le_three_pow_mul_fact (k : Nat) : k ^ k ≤ 3 ^ k * fact k := by
  induction k with
  | zero => decide
  | succ r ih =>
    cases r with
    | zero => decide
    | succ m =>
      let r := m + 1
      have hrat : ((r + 1 : Nat) : Rat) ^ r ≤ ((3 : Nat) : Rat) * (r : Rat) ^ r := by
        have hexp := rat_binom_expand (1 : Rat) (r : Rat) r
        rw [show (1 : Rat) + (r : Rat) = ((r + 1 : Nat) : Rat) by rw [Rat.natCast_add]; grind] at hexp
        rw [hexp]
        have hterm : ∀ i, i < r + 1 →
            (choose r i : Rat) * (1 : Rat) ^ i * (r : Rat) ^ (r - i) ≤
            (if i = 0 then (1 : Rat) else ((2 : Rat) ^ (i - 1))⁻¹) * (r : Rat) ^ r := by
          intro i hi; rw [rat_one_pow, Rat.mul_one]
          by_cases hi0 : i = 0
          · subst hi0; simp [choose]
          · simp only [hi0, ↓reduceIte]
            have hcf : (choose r i : Rat) * (fact i : Rat) ≤ (r : Rat) ^ i := by
              have := Rat.natCast_le_natCast.mpr (choose_mul_fact_le_pow r i); rwa [Rat.natCast_mul, Rat.natCast_pow] at this
            have h2f : (2 : Rat) ^ (i - 1) ≤ (fact i : Rat) := by
              have := Rat.natCast_le_natCast.mpr (two_pow_pred_le_fact i (by omega)); rwa [Rat.natCast_pow] at this
            have h2pos : (0 : Rat) < (2 : Rat) ^ (i - 1) := rat_pow_pos (by grind) _
            have hcf2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h2f (rat_natCast_nonneg _)) hcf
            have hc_le : (choose r i : Rat) ≤ ((2 : Rat) ^ (i - 1))⁻¹ * (r : Rat) ^ i := by
              have := rat_mul_le_mul_of_nonneg_right hcf2 (by have := rat_inv_pos h2pos; grind : 0 ≤ ((2 : Rat) ^ (i - 1))⁻¹)
              rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this; grind
            have hpow : (r : Rat) ^ i * (r : Rat) ^ (r - i) = (r : Rat) ^ r := by
              rw [← rat_pow_add, Nat.add_sub_of_le (by omega)]
            calc (choose r i : Rat) * (r : Rat) ^ (r - i)
                ≤ (((2 : Rat) ^ (i - 1))⁻¹ * (r : Rat) ^ i) * (r : Rat) ^ (r - i) :=
                  rat_mul_le_mul_of_nonneg_right hc_le (rat_pow_nonneg (rat_natCast_nonneg _) _)
              _ = ((2 : Rat) ^ (i - 1))⁻¹ * (r : Rat) ^ r := by rw [Rat.mul_assoc, hpow]
        have hsum := sumRange_mono (r + 1) _ _ hterm
        have hpull : sumRange (r + 1) (fun i => (if i = 0 then (1 : Rat) else ((2 : Rat) ^ (i - 1))⁻¹) * (r : Rat) ^ r) =
            sumRange (r + 1) (fun i => if i = 0 then (1 : Rat) else ((2 : Rat) ^ (i - 1))⁻¹) * (r : Rat) ^ r := by
          rw [Rat.mul_comm, ← sumRange_smul]; exact sumRange_congr _ _ _ fun _ _ => by grind
        rw [hpull] at hsum
        exact Rat.le_trans hsum (rat_mul_le_mul_of_nonneg_right (sum_inv_two_pow_le r) (rat_pow_nonneg (rat_natCast_nonneg _) _))
      have hnat : (r + 1) ^ r ≤ 3 * r ^ r :=
        Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_pow, Rat.natCast_mul] using hrat)
      have h3step : 3 * (3 ^ r * fact r) = 3 ^ (r + 1) * fact r := by
        rw [← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ r), ← Nat.pow_succ]
      have hfstep : fact (r + 1) = (r + 1) * fact r := rfl
      calc (r + 1) ^ (r + 1) = (r + 1) ^ r * (r + 1) := Nat.pow_succ _ _
        _ ≤ (3 * r ^ r) * (r + 1) := Nat.mul_le_mul_right _ hnat
        _ ≤ (3 * (3 ^ r * fact r)) * (r + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ih)
        _ = (3 ^ (r + 1) * fact r) * (r + 1) := by rw [h3step]
        _ = 3 ^ (r + 1) * fact (r + 1) := by rw [hfstep, Nat.mul_assoc, Nat.mul_comm (fact r)]

theorem choose_mul_pow_le (n k : Nat) : choose n k * k ^ k ≤ (3 * n) ^ k := by
  have h1 := choose_mul_fact_le_pow n k
  have h2 := pow_le_three_pow_mul_fact k
  have h3 : (choose n k * k ^ k) * fact k ≤ ((3 * n) ^ k) * fact k := by
    calc (choose n k * k ^ k) * fact k
        = (choose n k * fact k) * k ^ k := by simp only [Nat.mul_assoc, Nat.mul_comm (k ^ k)]
      _ ≤ n ^ k * (3 ^ k * fact k) := Nat.mul_le_mul h1 h2
      _ = (3 * n) ^ k * fact k := by rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right h3 (fact_pos k)

end ReserveSweepBase

end
