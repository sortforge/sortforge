module

public import SubtreeBudgetLog
public import SubtreeBudgetComb

/-!
# `SubtreeBudgetProb`: Rational Entropy Exponentials and `DarbouxLog.ln` Identities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines `expH`, `expJ`, `expCost` and proves their exact `DarbouxLog.ln` correspondence
with `HRat`, `JRat`, and `IRat`, plus the rational single-split probability bound.
-/

@[expose] public section

namespace SubtreeBudgetProb

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb

def expH (n k : Nat) : Rat :=
  ((n ^ n : Nat) : Rat) / (((k ^ k * (n - k) ^ (n - k) : Nat) : Rat))

def expJ (h a b c : Nat) : Rat :=
  ((h ^ h * 2 ^ b : Nat) : Rat) / (((a ^ a * b ^ b * c ^ c : Nat) : Rat))

def expCost (n k a : Nat) : Rat :=
  expH n k / expJ (n / 2) a (k - 2 * a) (n / 2 + a - k)

theorem nat_self_pow_pos (m : Nat) : 0 < m ^ m := by
  cases m with
  | zero => decide
  | succ k => exact Nat.pow_pos (Nat.succ_pos k)

theorem expH_pos (n k : Nat) : 0 < expH n k :=
  rat_div_pos (rat_natCast_pos (nat_self_pow_pos n))
    (rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos k) (nat_self_pow_pos (n - k))))

theorem expJ_pos (h a b c : Nat) : 0 < expJ h a b c :=
  rat_div_pos (rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos h) (Nat.pow_pos (by decide))))
    (rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (nat_self_pow_pos a) (nat_self_pow_pos b)) (nat_self_pow_pos c)))

theorem expCost_pos (n k a : Nat) : 0 < expCost n k a :=
  rat_div_pos (expH_pos n k) (expJ_pos _ _ _ _)

theorem choose_le_expH {n k : Nat} (hk : k ≤ n) : (choose n k : Rat) ≤ expH n k := by
  unfold expH
  have hden : (0 : Rat) < ((k ^ k * (n - k) ^ (n - k) : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos k) (nat_self_pow_pos (n - k)))
  rw [rat_le_div_iff hden]
  have h := binom_upper hk
  simpa only [Rat.natCast_mul, Rat.natCast_pow] using h

theorem expH_le_choose_mul {n k : Nat} (hk : k ≤ n) :
    expH n k ≤ ((n + 1 : Nat) : Rat) * (choose n k : Rat) := by
  unfold expH
  have hden : (0 : Rat) < ((k ^ k * (n - k) ^ (n - k) : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos k) (nat_self_pow_pos (n - k)))
  rw [rat_div_le_iff hden]
  have h := binom_mode_lower hk
  simp only [Rat.natCast_mul, Rat.natCast_pow]; grind

theorem pairWays_le_expJ {h a b c : Nat} (hsum : a + b + c = h) :
    ((choose h a * choose (h - a) b * 2 ^ b : Nat) : Rat) ≤ expJ h a b c := by
  unfold expJ
  have hden : (0 : Rat) < ((a ^ a * b ^ b * c ^ c : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (nat_self_pow_pos a) (nat_self_pow_pos b)) (nat_self_pow_pos c))
  rw [rat_le_div_iff hden]
  have h := multinom_upper hsum
  have h2 := rat_mul_le_mul_of_nonneg_right h (rat_natCast_nonneg (2 ^ b))
  simp only [Rat.natCast_mul, Rat.natCast_pow] at *; grind

theorem split_prob_le_expCost {h k a : Nat} (ha1 : 2 * a ≤ k) (ha2 : k ≤ h + a) :
    ((choose h a * choose (h - a) (k - 2 * a) * 2 ^ (k - 2 * a) : Nat) : Rat) / (choose (2 * h) k : Rat) ≤
      ((2 * h + 1 : Nat) : Rat) / expCost (2 * h) k a := by
  have hk : k ≤ 2 * h := by omega
  have hch_pos : (0 : Rat) < (choose (2 * h) k : Rat) := rat_natCast_pos (choose_pos hk)
  have hdiv2 : (2 * h) / 2 = h := Nat.mul_div_cancel_left h (by decide)
  unfold expCost; rw [hdiv2]
  have hJ := pairWays_le_expJ (h := h) (a := a) (b := k - 2 * a) (c := h + a - k) (by omega)
  have hH := expH_le_choose_mul hk
  have hHpos : 0 < expH (2 * h) k := expH_pos (2 * h) k
  have hJpos : 0 < expJ h a (k - 2 * a) (h + a - k) := expJ_pos _ _ _ _
  have hdiv_inv : ((2 * h + 1 : Nat) : Rat) / (expH (2 * h) k / expJ h a (k - 2 * a) (h + a - k)) =
      ((2 * h + 1 : Nat) : Rat) * expJ h a (k - 2 * a) (h + a - k) / expH (2 * h) k := by
    have hne1 : expH (2 * h) k ≠ 0 := by grind
    have hne2 : expJ h a (k - 2 * a) (h + a - k) ≠ 0 := by grind
    have hmul : (expH (2 * h) k / expJ h a (k - 2 * a) (h + a - k)) *
        (expJ h a (k - 2 * a) (h + a - k) / expH (2 * h) k) = 1 := by
      rw [Rat.div_def, Rat.div_def]
      calc _ = (expH (2 * h) k * (expH (2 * h) k)⁻¹) *
               ((expJ h a (k - 2 * a) (h + a - k))⁻¹ * expJ h a (k - 2 * a) (h + a - k)) := by grind
        _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hne1, Rat.inv_mul_cancel _ hne2]
        _ = 1 := by grind
    have hne3 : expH (2 * h) k / expJ h a (k - 2 * a) (h + a - k) ≠ 0 := by
      have := rat_div_pos hHpos hJpos; grind
    have hinv : (expH (2 * h) k / expJ h a (k - 2 * a) (h + a - k))⁻¹ =
        expJ h a (k - 2 * a) (h + a - k) / expH (2 * h) k := by
      have h1 := congrArg (fun z => (expH (2 * h) k / expJ h a (k - 2 * a) (h + a - k))⁻¹ * z) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne3, Rat.one_mul, Rat.mul_one] at h1
      exact h1.symm
    rw [Rat.div_def, hinv, Rat.div_def, Rat.div_def]; grind
  rw [hdiv_inv, rat_div_le_iff hch_pos]
  have hcross : ((choose h a * choose (h - a) (k - 2 * a) * 2 ^ (k - 2 * a) : Nat) : Rat) * expH (2 * h) k ≤
      expJ h a (k - 2 * a) (h + a - k) * (((2 * h + 1 : Nat) : Rat) * (choose (2 * h) k : Rat)) := by
    have m1 := rat_mul_le_mul_of_nonneg_right hJ (by grind : 0 ≤ expH (2 * h) k)
    have m2 := Rat.mul_le_mul_of_nonneg_left hH (by grind : 0 ≤ expJ h a (k - 2 * a) (h + a - k))
    exact Rat.le_trans m1 m2
  have hinv_h := rat_mul_le_mul_of_nonneg_right hcross (by have := rat_inv_pos hHpos; grind : 0 ≤ (expH (2 * h) k)⁻¹)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hinv_h
  have heq : expJ h a (k - 2 * a) (h + a - k) * (((2 * h + 1 : Nat) : Rat) * (choose (2 * h) k : Rat)) * (expH (2 * h) k)⁻¹ =
      ((2 * h + 1 : Nat) : Rat) * expJ h a (k - 2 * a) (h + a - k) / expH (2 * h) k * (choose (2 * h) k : Rat) := by
    rw [Rat.div_def]; grind
  rwa [heq] at hinv_h

private theorem ln_nat_self_pow_ratio (m n : Nat) (hn : 0 < n) :
    (n : Rat) • hRat ((m : Rat) / (n : Rat)) =
      (m : Rat) • ln (n : Rat) - ln ((m ^ m : Nat) : Rat) := by
  cases m with
  | zero =>
    simp only [Nat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl, show ((1 : Nat) : Rat) = 1 from rfl,
               Rat.div_def, Rat.zero_mul, hRat_zero, QReal.smul_zero, QReal.zero_smul, ln_one, QReal.sub_self]
  | succ k =>
    have hm_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
    have hn_pos : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
    have hdiv_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) / (n : Rat) := rat_div_pos hm_pos hn_pos
    unfold hRat; simp only [hdiv_pos, ↓reduceIte]
    rw [QReal.smul_smul, ln_div hm_pos hn_pos, Rat.natCast_pow, ln_pow hm_pos (k + 1)]
    have hcoef : (n : Rat) * -(((k + 1 : Nat) : Rat) / (n : Rat)) = -((k + 1 : Nat) : Rat) := by
      have := rat_div_mul_cancel (a := ((k + 1 : Nat) : Rat)) (b := (n : Rat)) (by grind)
      rw [Rat.mul_neg, Rat.mul_comm (n : Rat), this]
    rw [hcoef, QReal.neg_smul, QReal.smul_sub, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg,
        QReal.sub_eq_add_neg, QReal.add_comm]

theorem ln_expH {n k : Nat} (hn : 0 < n) (hk : k ≤ n) :
    ln (expH n k) = (n : Rat) • HRat ((k : Rat) / (n : Rat)) := by
  have hn_pos : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
  have h1mk : 1 - (k : Rat) / (n : Rat) = ((n - k : Nat) : Rat) / (n : Rat) := by
    have : (n - k) + k = n := by omega
    have hc := congrArg (fun x : Nat => (x : Rat)) this; rw [Rat.natCast_add] at hc
    rw [show (1 : Rat) = (n : Rat) / (n : Rat) by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]; congr 1; grind
  unfold HRat; rw [h1mk, QReal.smul_add, ln_nat_self_pow_ratio k n hn, ln_nat_self_pow_ratio (n - k) n hn]
  unfold expH
  rw [ln_div (rat_natCast_pos (nat_self_pow_pos n))
        (rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos k) (nat_self_pow_pos (n - k)))),
      Rat.natCast_mul, ln_mul (rat_natCast_pos (nat_self_pow_pos k)) (rat_natCast_pos (nat_self_pow_pos (n - k))),
      Rat.natCast_pow, ln_pow hn_pos n]
  have hsum : (k : Rat) + ((n - k : Nat) : Rat) = (n : Rat) := by
    rw [← Rat.natCast_add, Nat.add_sub_of_le hk]
  simp only [QReal.sub_eq_add_neg, QReal.neg_add]
  have hcombine : (k : Rat) • ln (n : Rat) + ((n - k : Nat) : Rat) • ln (n : Rat) = (n : Rat) • ln (n : Rat) := by
    rw [← QReal.add_smul, hsum]
  rw [← hcombine]; ac_rfl

theorem ln_expJ {h a b c : Nat} (hh : 0 < h) (hsum : a + b + c = h) :
    ln (expJ h a b c) =
      (h : Rat) • JRat (((2 * a + b : Nat) : Rat) / ((2 * h : Nat) : Rat))
        ((b : Rat) / ((2 * h : Nat) : Rat)) := by
  have hh_pos : (0 : Rat) < (h : Rat) := rat_natCast_pos hh
  have h2r : ((2 : Nat) : Rat) = (2 : Rat) := rfl
  have hl : ((2 * a + b : Nat) : Rat) / ((2 * h : Nat) : Rat) - (b : Rat) / ((2 * h : Nat) : Rat) =
      (a : Rat) / (h : Rat) := by
    rw [rat_div_sub_div, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, h2r]
    rw [show (2 : Rat) * (a : Rat) + (b : Rat) - (b : Rat) = (2 : Rat) * (a : Rat) by grind]
    exact rat_mul_div_mul_left (by grind : (2 : Rat) ≠ 0) (by grind)
  have hsr : 1 - (((2 * a + b : Nat) : Rat) / ((2 * h : Nat) : Rat) + (b : Rat) / ((2 * h : Nat) : Rat)) =
      (c : Rat) / (h : Rat) := by
    have hc : 2 * h = 2 * a + b + b + 2 * c := by omega
    have hcr := congrArg (fun x : Nat => (x : Rat)) hc
    simp only [Rat.natCast_add, Rat.natCast_mul, h2r] at hcr
    rw [rat_div_add_div, show (1 : Rat) = ((2 * h : Nat) : Rat) / ((2 * h : Nat) : Rat) by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by have := rat_natCast_pos (by omega : 0 < 2 * h); grind)],
      rat_div_sub_div, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, h2r]
    rw [show (2 : Rat) * (h : Rat) - ((2 : Rat) * (a : Rat) + (b : Rat) + (b : Rat)) = (2 : Rat) * (c : Rat) by grind]
    exact rat_mul_div_mul_left (by grind : (2 : Rat) ≠ 0) (by grind)
  have hd_term : (h : Rat) • ((2 : Rat) • hRat ((b : Rat) / ((2 * h : Nat) : Rat))) =
      (b : Rat) • ln (h : Rat) + (b : Rat) • ln 2 - ln ((b ^ b : Nat) : Rat) := by
    rw [QReal.smul_smul, show (h : Rat) * 2 = ((2 * h : Nat) : Rat) by rw [Rat.natCast_mul, h2r]; grind,
        ln_nat_self_pow_ratio b (2 * h) (by omega), Rat.natCast_mul, h2r,
        ln_mul (by grind) hh_pos, QReal.smul_add, QReal.add_comm ((b : Rat) • ln 2)]
  unfold JRat; rw [hl, hsr, QReal.smul_add, QReal.smul_add,
      ln_nat_self_pow_ratio a h hh, ln_nat_self_pow_ratio c h hh, hd_term]
  unfold expJ
  rw [ln_div (rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos h) (Nat.pow_pos (by decide))))
        (rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (nat_self_pow_pos a) (nat_self_pow_pos b)) (nat_self_pow_pos c))),
      Rat.natCast_mul, Rat.natCast_mul,
      ln_mul (rat_natCast_pos (nat_self_pow_pos h)) (rat_natCast_pos (Nat.pow_pos (by decide))),
      ln_mul (rat_natCast_pos (Nat.mul_pos (nat_self_pow_pos a) (nat_self_pow_pos b))) (rat_natCast_pos (nat_self_pow_pos c)),
      Rat.natCast_mul,
      ln_mul (rat_natCast_pos (nat_self_pow_pos a)) (rat_natCast_pos (nat_self_pow_pos b)),
      Rat.natCast_pow, Rat.natCast_pow, h2r, ln_pow hh_pos h, ln_pow (by grind) b]
  have hsum_r : (a : Rat) + (b : Rat) + (c : Rat) = (h : Rat) := by
    rw [← Rat.natCast_add, ← Rat.natCast_add, hsum]
  simp only [QReal.sub_eq_add_neg, QReal.neg_add]
  have hcomb : (a : Rat) • ln (h : Rat) + (b : Rat) • ln (h : Rat) + (c : Rat) • ln (h : Rat) =
      (h : Rat) • ln (h : Rat) := by
    rw [← QReal.add_smul, ← QReal.add_smul, hsum_r]
  rw [← hcomb]; ac_rfl

theorem ln_expCost {h k a : Nat} (hh : 0 < h) (ha1 : 2 * a ≤ k) (ha2 : k ≤ h + a) :
    ln (expCost (2 * h) k a) =
      ((2 * h : Nat) : Rat) • IRat ((k : Rat) / ((2 * h : Nat) : Rat))
        (((k - 2 * a : Nat) : Rat) / ((2 * h : Nat) : Rat)) := by
  have hdiv2 : (2 * h) / 2 = h := Nat.mul_div_cancel_left h (by decide)
  unfold expCost; rw [hdiv2]
  rw [ln_div (expH_pos (2 * h) k) (expJ_pos h a (k - 2 * a) (h + a - k))]
  rw [ln_expH (by omega) (by omega),
      ln_expJ hh (a := a) (b := k - 2 * a) (c := h + a - k) (by omega)]
  have h2ab : 2 * a + (k - 2 * a) = k := by omega
  rw [h2ab]
  unfold IRat; rw [QReal.smul_sub, QReal.smul_smul]
  have hhalf : ((2 * h : Nat) : Rat) * (1 / 2) = (h : Rat) := by rw [Rat.natCast_mul]; grind
  rw [hhalf]

end SubtreeBudgetProb

end
