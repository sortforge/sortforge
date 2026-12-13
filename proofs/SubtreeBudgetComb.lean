module

public import DarbouxLog

/-!
# `SubtreeBudgetComb`: Factorials, Binomial Mode Bound, and Multinomial Upper Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves `binom_upper`, `binom_mode_lower`, and `multinom_upper` in exact `Rat` arithmetic.
-/

@[expose] public section

namespace SubtreeBudgetComb

open DarbouxLog

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem choose_gt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => unfold choose; rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold choose; rw [ih, choose_gt (by omega)]

theorem choose_mul_fact {n k : Nat} (hk : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; decide
  | succ n ih =>
    cases k with
    | zero => simp only [choose, fact, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; rw [choose_self, Nat.sub_self]; simp only [fact, Nat.one_mul, Nat.mul_one]
      · have h1 := ih (k := k) (by omega)
        have h2 := ih (k := k + 1) (by omega)
        unfold choose
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
        have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          rw [hsub2, fact, ← hsub2]
        have hfn : fact (n + 1) = (n + 1) * fact n := rfl
        rw [Nat.add_mul, Nat.add_mul, hfn]
        have t1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          rw [hf1, show choose n k * ((k + 1) * fact k) * fact (n - k) =
            (k + 1) * (choose n k * fact k * fact (n - k)) by
              rw [Nat.mul_left_comm (choose n k), Nat.mul_assoc, Nat.mul_assoc], h1]
        have t2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          rw [hf2, show choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) =
            (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) by
              rw [Nat.mul_left_comm _ (n - k), ← Nat.mul_assoc], h2]
        rw [t1, t2, ← Nat.add_mul]; congr 1; omega

theorem choose_pos {n k : Nat} (hk : k ≤ n) : 0 < choose n k := by
  have h := choose_mul_fact hk; have hp := fact_pos n
  by_cases hz : choose n k = 0
  · rw [hz, Nat.zero_mul, Nat.zero_mul] at h; omega
  · omega

theorem choose_step {n j : Nat} (hj : j < n) :
    choose n j * (n - j) = choose n (j + 1) * (j + 1) := by
  have h1 := choose_mul_fact (n := n) (k := j) (by omega)
  have h2 := choose_mul_fact (n := n) (k := j + 1) (by omega)
  have hf1 : fact (j + 1) = (j + 1) * fact j := rfl
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hf2 : fact (n - j) = (n - j) * fact (n - (j + 1)) := by rw [hsub, fact, ← hsub]
  have hpos : 0 < fact j * fact (n - (j + 1)) := Nat.mul_pos (fact_pos j) (fact_pos _)
  have heq : (choose n j * (n - j)) * (fact j * fact (n - (j + 1))) =
      (choose n (j + 1) * (j + 1)) * (fact j * fact (n - (j + 1))) := by
    have hl : (choose n j * (n - j)) * (fact j * fact (n - (j + 1))) =
        choose n j * fact j * fact (n - j) := by
      rw [hf2]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hr : (choose n (j + 1) * (j + 1)) * (fact j * fact (n - (j + 1))) =
        choose n (j + 1) * fact (j + 1) * fact (n - (j + 1)) := by
      rw [hf1]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hl, hr, h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

theorem rat_binom_expand (a b : Rat) (n : Nat) :
    (a + b) ^ n = sumRange (n + 1) (fun j => (choose n j : Rat) * a ^ j * b ^ (n - j)) := by
  induction n with
  | zero => simp only [sumRange, choose, Rat.pow_zero, Nat.sub_self]; grind
  | succ m ih =>
    rw [Rat.pow_succ, ih, Rat.mul_add]
    have hshift : ∀ (f : Nat → Rat) (k : Nat),
        sumRange (k + 1) f = f 0 + sumRange k (fun j => f (j + 1)) := by
      intro f k; induction k with
      | zero => simp only [sumRange]; grind
      | succ t iht => rw [sumRange, iht, sumRange]; grind
    have hmul_r : ∀ (k : Nat) (f : Nat → Rat) (c : Rat),
        sumRange k f * c = sumRange k (fun j => f j * c) := fun k f c => by
      rw [Rat.mul_comm, ← sumRange_smul]; exact sumRange_congr k _ _ fun _ _ => by grind
    rw [hmul_r, hmul_r]
    have hA : sumRange (m + 1) (fun j => (choose m j : Rat) * a ^ j * b ^ (m - j) * a) =
        sumRange m (fun j => (choose m j : Rat) * a ^ (j + 1) * b ^ (m - j)) + a ^ (m + 1) := by
      rw [sumRange, choose_self, Nat.sub_self, Rat.pow_zero, Rat.pow_succ]
      congr 1
      · refine sumRange_congr m _ _ fun j _ => by rw [Rat.pow_succ]; grind
      · grind
    have hB : sumRange (m + 1) (fun j => (choose m j : Rat) * a ^ j * b ^ (m - j) * b) =
        b ^ (m + 1) + sumRange m (fun j => (choose m (j + 1) : Rat) * a ^ (j + 1) * b ^ (m - j)) := by
      rw [hshift]
      simp only [choose, Rat.pow_zero, Nat.sub_zero, Rat.pow_succ]
      congr 1
      · grind
      · refine sumRange_congr m _ _ fun j hj => ?_
        rw [show m - j = (m - (j + 1)) + 1 by omega, Rat.pow_succ]; grind
    rw [hA, hB, hshift _ (m + 1), sumRange]
    simp only [choose, choose_self, Rat.pow_zero, Nat.sub_zero, Nat.sub_self]
    have hmid :
        sumRange m (fun j => (choose m j : Rat) * a ^ (j + 1) * b ^ (m - j)) +
        sumRange m (fun j => (choose m (j + 1) : Rat) * a ^ (j + 1) * b ^ (m - j)) =
        sumRange m (fun j => ((choose m j + choose m (j + 1) : Nat) : Rat) * a ^ (j + 1) * b ^ (m + 1 - (j + 1))) := by
      rw [← sumRange_add]
      refine sumRange_congr m _ _ fun j _ => ?_
      rw [Rat.natCast_add, show m + 1 - (j + 1) = m - j by omega]; grind
    have hgt : choose m (m + 1) = 0 := choose_gt (by omega)
    rw [hgt]; grind

private theorem sumRange_term_le {N j : Nat} (f : Nat → Rat) (hf : ∀ i, i < N → 0 ≤ f i) (hj : j < N) :
    f j ≤ sumRange N f := by
  induction N with
  | zero => omega
  | succ m ih =>
    rw [sumRange]
    by_cases hjm : j = m
    · subst hjm
      have h0 : 0 ≤ sumRange j f := by
        have := sumRange_mono j (fun _ => (0 : Rat)) f (fun i hi => hf i (by omega))
        rw [sumRange_const] at this; grind
      grind
    · have h1 := ih (fun i hi => hf i (by omega)) (by omega)
      have h2 := hf m (by omega); grind

theorem binom_upper {n k : Nat} (hk : k ≤ n) :
    (choose n k : Rat) * ((k : Rat) ^ k * ((n - k : Nat) : Rat) ^ (n - k)) ≤ (n : Rat) ^ n := by
  have hsum := rat_binom_expand (k : Rat) ((n - k : Nat) : Rat) n
  have hadd : (k : Rat) + ((n - k : Nat) : Rat) = (n : Rat) := by
    rw [← Rat.natCast_add, Nat.add_sub_of_le hk]
  rw [hadd] at hsum; rw [hsum]
  have hle := sumRange_term_le (N := n + 1) (j := k)
    (fun j => (choose n j : Rat) * (k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - j))
    (fun i _ => rat_mul_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg (rat_natCast_nonneg _) _))
      (rat_pow_nonneg (rat_natCast_nonneg _) _)) (by omega)
  grind

private theorem nat_mode_ineq_inc {n k j : Nat} (hk : k ≤ n) (hj : j < k) :
    (j + 1) * (n - k) ≤ (n - j) * k := by
  have h1 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
  have h2 : (j + 1) * (n - k) + (j + 1) * k = (j + 1) * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have h3 : (n - j) * k + j * k = n * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h4 : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm k n] at h1; omega

private theorem nat_mode_ineq_dec {n k j : Nat} (hk : k ≤ n) (hkj : k ≤ j) (hjn : j < n) :
    (n - j) * k ≤ (j + 1) * (n - k) := by
  have h1 : (k + 1) * n ≤ (j + 1) * n := Nat.mul_le_mul_right n (by omega)
  have h1' : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : (j + 1) * (n - k) + (j + 1) * k = (j + 1) * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have h3 : (n - j) * k + j * k = n * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h4 : (j + 1) * k = j * k + k := by rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm n k] at h3; omega

private theorem rat_le_of_mul_pos_right {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have hinv := rat_mul_le_mul_of_nonneg_right h (by have := rat_inv_pos hc; grind : 0 ≤ c⁻¹)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hinv
  exact hinv

theorem binom_mode_lower {n k : Nat} (hk : k ≤ n) :
    (n : Rat) ^ n ≤ ((n + 1 : Nat) : Rat) *
      ((choose n k : Rat) * ((k : Rat) ^ k * ((n - k : Nat) : Rat) ^ (n - k))) := by
  let term : Nat → Rat := fun j => (choose n j : Rat) * (k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - j)
  have hterm_mul_le : ∀ j, j < n →
      (term j * ((j + 1 : Nat) : Rat) =
        (choose n j : Rat) * ((k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - (j + 1))) * (((j + 1 : Nat) : Rat) * ((n - k : Nat) : Rat))) ∧
      (term (j + 1) * ((j + 1 : Nat) : Rat) =
        (choose n j : Rat) * ((k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - (j + 1))) * (((n - j : Nat) : Rat) * (k : Rat))) := by
    intro j hj
    have hnj : n - j = (n - (j + 1)) + 1 := by omega
    have hst : (choose n j : Rat) * ((n - j : Nat) : Rat) = (choose n (j + 1) : Rat) * ((j + 1 : Nat) : Rat) := by
      have := congrArg (fun x : Nat => (x : Rat)) (choose_step hj); simpa only [Rat.natCast_mul] using this
    constructor
    · dsimp only [term]; rw [hnj, Rat.pow_succ]; grind
    · dsimp only [term]; rw [Rat.pow_succ]
      calc _ = ((choose n (j + 1) : Rat) * ((j + 1 : Nat) : Rat)) *
               ((k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - (j + 1))) * (k : Rat) := by grind
        _ = ((choose n j : Rat) * ((n - j : Nat) : Rat)) *
            ((k : Rat) ^ j * ((n - k : Nat) : Rat) ^ (n - (j + 1))) * (k : Rat) := by rw [hst]
        _ = _ := by grind
  have hinc : ∀ j, j < k → term j ≤ term (j + 1) := fun j hj => by
    have ⟨hl, hr⟩ := hterm_mul_le j (by omega)
    have hineq : ((j + 1 : Nat) : Rat) * ((n - k : Nat) : Rat) ≤ ((n - j : Nat) : Rat) * (k : Rat) := by
      have := Rat.natCast_le_natCast.mpr (nat_mode_ineq_inc hk hj); simpa only [Rat.natCast_mul] using this
    have hmul : term j * ((j + 1 : Nat) : Rat) ≤ term (j + 1) * ((j + 1 : Nat) : Rat) := by
      rw [hl, hr]
      exact Rat.mul_le_mul_of_nonneg_left hineq
        (rat_mul_nonneg (rat_natCast_nonneg _)
          (rat_mul_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (rat_pow_nonneg (rat_natCast_nonneg _) _)))
    exact rat_le_of_mul_pos_right (rat_natCast_pos (Nat.succ_pos j)) hmul
  have hdec : ∀ j, k ≤ j → j < n → term (j + 1) ≤ term j := fun j hkj hjn => by
    have ⟨hl, hr⟩ := hterm_mul_le j hjn
    have hineq : ((n - j : Nat) : Rat) * (k : Rat) ≤ ((j + 1 : Nat) : Rat) * ((n - k : Nat) : Rat) := by
      have := Rat.natCast_le_natCast.mpr (nat_mode_ineq_dec hk hkj hjn); simpa only [Rat.natCast_mul] using this
    have hmul : term (j + 1) * ((j + 1 : Nat) : Rat) ≤ term j * ((j + 1 : Nat) : Rat) := by
      rw [hl, hr]
      exact Rat.mul_le_mul_of_nonneg_left hineq
        (rat_mul_nonneg (rat_natCast_nonneg _)
          (rat_mul_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (rat_pow_nonneg (rat_natCast_nonneg _) _)))
    exact rat_le_of_mul_pos_right (rat_natCast_pos (Nat.succ_pos j)) hmul
  have hmax : ∀ j, j < n + 1 → term j ≤ term k := by
    intro j hj
    by_cases hjk : j ≤ k
    · suffices ∀ d j, j + d = k → term j ≤ term k from this (k - j) j (by omega)
      intro d; induction d with
      | zero =>
        intro j heq
        have hjk0 : j = k := by omega
        subst hjk0; exact Rat.le_refl
      | succ d ih =>
        intro j heq
        exact Rat.le_trans (hinc j (by omega)) (ih (j + 1) (by omega))
    · suffices ∀ d j, k + d = j → j < n + 1 → term j ≤ term k from this (j - k) j (by omega) hj
      intro d; induction d with
      | zero =>
        intro j heq _
        have hjk0 : j = k := by omega
        subst hjk0; exact Rat.le_refl
      | succ d ih =>
        intro j heq hj'
        have hstep := hdec (k + d) (by omega) (by omega)
        have hprev := ih (k + d) rfl (by omega)
        rw [← heq]; exact Rat.le_trans hstep hprev
  have hsum := rat_binom_expand (k : Rat) ((n - k : Nat) : Rat) n
  have hadd : (k : Rat) + ((n - k : Nat) : Rat) = (n : Rat) := by
    rw [← Rat.natCast_add, Nat.add_sub_of_le hk]
  rw [hadd] at hsum
  have hbound := sumRange_mono (n + 1) term (fun _ => term k) hmax
  rw [sumRange_const] at hbound
  rw [hsum]; dsimp only [term] at hbound; grind

theorem multinom_upper {h a b c : Nat} (hsum : a + b + c = h) :
    ((choose h a * choose (h - a) b : Nat) : Rat) *
      ((a : Rat) ^ a * (b : Rat) ^ b * (c : Rat) ^ c) ≤ (h : Rat) ^ h := by
  have h1 := binom_upper (n := h) (k := a) (by omega)
  have h2 := binom_upper (n := h - a) (k := b) (by omega)
  have hc : h - a - b = c := by omega
  rw [hc] at h2
  have hmul := Rat.mul_le_mul_of_nonneg_left h2
    (rat_mul_nonneg (rat_natCast_nonneg (choose h a)) (rat_pow_nonneg (rat_natCast_nonneg a) a))
  rw [Rat.natCast_mul]; grind

end SubtreeBudgetComb

end
