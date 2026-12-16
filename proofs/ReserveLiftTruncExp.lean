module

public import ReserveLiftAnalytic

/-!
# `ReserveLiftTruncExp`: Truncated Exponential Upper Bound `ln (truncExp n t) ≤ t`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves `ln (truncExp n t) ≤ QReal.ofRat t` for all `n : Nat` and `0 ≤ t : Rat`
via finite negative-binomial domination and the `QReal` Archimedean lemma.
-/

@[expose] public section

namespace ReserveLiftTruncExp

open DarbouxLog SubtreeBudgetLog ReserveLiftAnalytic

def truncExp (n : Nat) (t : Rat) : Rat :=
  sumRange (n + 1) (fun k => t ^ k / (fact k : Rat))

theorem truncExp_ge_one (n : Nat) {t : Rat} (ht : 0 ≤ t) : 1 ≤ truncExp n t := by
  induction n with
  | zero => unfold truncExp; simp only [sumRange, fact, Rat.pow_zero]; grind
  | succ k ih =>
    unfold truncExp at ih ⊢
    rw [sumRange]
    have hterm : 0 ≤ t ^ (k + 1) / (fact (k + 1) : Rat) :=
      rat_div_nonneg (rat_pow_nonneg ht (k + 1)) (rat_natCast_pos (fact_pos (k + 1)))
    grind

private def negBinomRow (prev : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => negBinomRow prev k + prev (k + 1)

private def negBinom : Nat → Nat → Nat
  | 0, _ => 1
  | m + 1, k => negBinomRow (negBinom m) k

private theorem negBinom_zero (m : Nat) : negBinom m 0 = 1 := by
  cases m <;> rfl

private theorem negBinom_succ (m k : Nat) :
    negBinom (m + 1) (k + 1) = negBinom (m + 1) k + negBinom m (k + 1) := rfl

private theorem negBinom_one (m : Nat) : negBinom m 1 = m + 1 := by
  induction m with
  | zero => rfl
  | succ j ih => rw [negBinom_succ, negBinom_zero, ih]; omega

private theorem negBinom_step (m k : Nat) :
    (k + 1) * negBinom m (k + 1) = (m + 1 + k) * negBinom m k := by
  induction m generalizing k with
  | zero => simp only [negBinom]; omega
  | succ m' ihm =>
    induction k with
    | zero => rw [negBinom_one, negBinom_zero]; omega
    | succ k' ihk =>
      rw [negBinom_succ m' (k' + 1), Nat.mul_add, ihm (k' + 1)]
      have hsplit : (k' + 2) * negBinom (m' + 1) (k' + 1) =
          negBinom (m' + 1) (k' + 1) + (k' + 1) * negBinom (m' + 1) (k' + 1) := by
        rw [show k' + 2 = 1 + (k' + 1) by omega, Nat.add_mul, Nat.one_mul]
      rw [hsplit, ihk]
      have hcoeff : m' + 1 + (k' + 1) = m' + 1 + 1 + k' := by omega
      rw [hcoeff, Nat.add_assoc, ← Nat.mul_add, ← negBinom_succ m' k']
      have : (1 + (m' + 1 + 1 + k')) * negBinom (m' + 1) (k' + 1) =
          negBinom (m' + 1) (k' + 1) + (m' + 1 + 1 + k') * negBinom (m' + 1) (k' + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← this]; congr 1; omega

private theorem pow_le_fact_mul_negBinom (m k : Nat) :
    (m + 1) ^ k ≤ fact k * negBinom m k := by
  induction k with
  | zero => simp only [Nat.pow_zero, fact, negBinom_zero, Nat.mul_one]; exact Nat.le_refl 1
  | succ k' ih =>
    rw [Nat.pow_succ, fact,
        show (k' + 1) * fact k' * negBinom m (k' + 1) = fact k' * ((k' + 1) * negBinom m (k' + 1)) by
          rw [Nat.mul_comm (k' + 1) (fact k'), Nat.mul_assoc],
        negBinom_step m k']
    have h1 : (m + 1) * (fact k' * negBinom m k') ≤ (m + 1 + k') * (fact k' * negBinom m k') :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (m + 1) ^ k' * (m + 1) ≤ (m + 1) * (fact k' * negBinom m k') := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ ih
    have h3 : (m + 1 + k') * (fact k' * negBinom m k') = fact k' * ((m + 1 + k') * negBinom m k') := by
      rw [← Nat.mul_assoc, Nat.mul_comm (m + 1 + k'), Nat.mul_assoc]
    omega

private theorem negBinom_sum_le (n : Nat) {u : Rat} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∀ m : Nat, (1 - u) ^ (m + 1) * sumRange (n + 1) (fun k => (negBinom m k : Rat) * u ^ k) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    rw [Rat.pow_one]
    have hgeom : ∀ r : Nat, (1 - u) * sumRange (r + 1) (fun k => (negBinom 0 k : Rat) * u ^ k) = 1 - u ^ (r + 1) := by
      intro r; induction r with
      | zero => simp only [sumRange, negBinom, Rat.pow_zero]; grind
      | succ j ihj =>
        rw [sumRange, Rat.mul_add, ihj]
        simp only [negBinom, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul, Rat.pow_succ]; grind
    rw [hgeom n]; have := rat_pow_nonneg hu0 (n + 1); grind
  | succ m' ihm =>
    have hstep : (1 - u) * sumRange (n + 1) (fun k => (negBinom (m' + 1) k : Rat) * u ^ k) ≤
        sumRange (n + 1) (fun k => (negBinom m' k : Rat) * u ^ k) := by
      have hid : ∀ r : Nat, (1 - u) * sumRange (r + 1) (fun k => (negBinom (m' + 1) k : Rat) * u ^ k) =
          sumRange (r + 1) (fun k => (negBinom m' k : Rat) * u ^ k) - (negBinom (m' + 1) r : Rat) * u ^ (r + 1) := by
        intro r; induction r with
        | zero => simp only [sumRange, negBinom_zero, Rat.pow_zero]; grind
        | succ j ihj =>
          (conv => lhs; rw [sumRange])
          rw [Rat.mul_add, ihj]
          (conv => rhs; rw [sumRange])
          have hdef : (negBinom (m' + 1) (j + 1) : Rat) = (negBinom (m' + 1) j : Rat) + (negBinom m' (j + 1) : Rat) := by
            rw [negBinom_succ, Rat.natCast_add]
          rw [Rat.pow_succ (q := u) (n := j + 1)]; grind
      rw [hid n]
      have hnn := rat_mul_nonneg (rat_natCast_nonneg (negBinom (m' + 1) n)) (rat_pow_nonneg hu0 (n + 1))
      grind
    rw [Rat.pow_succ, Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hstep (rat_pow_nonneg (by grind : 0 ≤ 1 - u) (m' + 1))) ihm

private theorem truncExp_le_inv_pow (n M : Nat) (hMnat : 1 ≤ M) {t : Rat} (ht : 0 ≤ t) (hMt : t < (M : Rat)) :
    truncExp n t ≤ 1 / (1 - t / (M : Rat)) ^ M := by
  have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos (by omega)
  let u : Rat := t / (M : Rat)
  have hu0 : 0 ≤ u := rat_div_nonneg ht hMpos
  have hu1 : u < 1 := by
    have hlt := Rat.mul_lt_mul_of_pos_right hMt (rat_inv_pos hMpos)
    rw [Rat.mul_inv_cancel _ (by grind)] at hlt
    simpa [u, Rat.div_def] using hlt
  have hterm_le : truncExp n t ≤ sumRange (n + 1) (fun k => (negBinom (M - 1) k : Rat) * u ^ k) := by
    unfold truncExp
    refine sumRange_mono (n + 1) _ _ fun k _ => ?_
    have hpow_u : ∀ j : Nat, t ^ j = ((M : Rat) ^ j) * u ^ j := fun j => by
      induction j with
      | zero => simp [Rat.pow_zero]
      | succ i ihi =>
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ihi]
        have hMu : (M : Rat) * u = t := by dsimp only [u]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
        grind
    have hnb : ((M : Rat) ^ k) / (fact k : Rat) ≤ (negBinom (M - 1) k : Rat) := by
      rw [rat_div_le_iff (rat_natCast_pos (fact_pos k))]
      have hnat := pow_le_fact_mul_negBinom (M - 1) k
      rw [Nat.sub_add_cancel hMnat] at hnat
      have hr := Rat.natCast_le_natCast.mpr hnat
      rw [Rat.natCast_pow, Rat.natCast_mul] at hr; grind
    rw [hpow_u k, show ((M : Rat) ^ k * u ^ k) / (fact k : Rat) = ((M : Rat) ^ k / (fact k : Rat)) * u ^ k by
      rw [Rat.div_def, Rat.div_def]; grind]
    exact rat_mul_le_mul_of_nonneg_right hnb (rat_pow_nonneg hu0 k)
  have h1mu : 0 < 1 - u := by grind
  have hnb_le := negBinom_sum_le n hu0 hu1 (M - 1)
  rw [Nat.sub_add_cancel hMnat] at hnb_le
  rw [rat_le_div_iff (rat_pow_pos h1mu M), Rat.mul_comm]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hterm_le (rat_pow_nonneg (by grind) M)) hnb_le

theorem ln_truncExp_le (n : Nat) {t : Rat} (ht : 0 ≤ t) :
    ln (truncExp n t) ≤ QReal.ofRat t := by
  by_cases ht0 : t = 0
  · subst ht0
    have heq : truncExp n 0 = 1 := by
      induction n with
      | zero => unfold truncExp; simp only [sumRange, fact, Rat.pow_zero]; grind
      | succ k ih =>
        unfold truncExp at ih ⊢
        rw [sumRange, ih, Rat.pow_succ, Rat.mul_zero,
            show (0 : Rat) / (fact (k + 1) : Rat) = 0 by rw [Rat.div_def]; grind, Rat.add_zero]
    rw [heq, ln_one]; exact QReal.le_refl 0
  · apply qreal_le_of_forall_pos
    intro ε hε
    obtain ⟨M0, hM0pos, hM0⟩ := rat_exists_div_lt (rat_mul_nonneg ht ht) hε
    obtain ⟨M1, hM1pos, hM1⟩ := rat_exists_div_lt ht (by decide : (0 : Rat) < 1)
    let M : Nat := M0 + M1 + 1
    have hM1_gt : t < (M1 : Rat) := by
      have hlt := Rat.mul_lt_mul_of_pos_right hM1 (rat_natCast_pos hM1pos)
      rwa [rat_div_mul_cancel (by have := rat_natCast_pos hM1pos; grind), Rat.one_mul] at hlt
    have hM_gt_t : t < (M : Rat) := by
      have h2 : (M1 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega); grind
    have hMpos : (0 : Rat) < (M : Rat) := by grind
    let u : Rat := t / (M : Rat)
    have h1mu : 0 < 1 - u := by
      have hlt := Rat.mul_lt_mul_of_pos_right hM_gt_t (rat_inv_pos hMpos)
      rw [Rat.mul_inv_cancel _ (by grind)] at hlt
      have : u < 1 := by simpa [u, Rat.div_def] using hlt
      grind
    have hln1 := ln_mono (by have := truncExp_ge_one n ht; grind) (truncExp_le_inv_pow n M (by omega) ht hM_gt_t)
    rw [ln_div (by decide) (rat_pow_pos h1mu M), ln_one, ln_pow h1mu M,
        QReal.sub_eq_add_neg, QReal.zero_add, ← QReal.smul_neg, ← ln_inv h1mu] at hln1
    have hln2 := QReal.le_trans hln1 (QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg M) (ln_le_sub_one (rat_inv_pos h1mu)))
    rw [← qreal_ofRat_mul] at hln2
    rw [← QReal.ofRat_add]
    refine QReal.le_trans hln2 (QReal.ofRat_le_ofRat.mpr ?_)
    have hMu : (M : Rat) * ((1 - u)⁻¹ - 1) = t + (t * t) / ((M : Rat) - t) := by
      have h1mu_eq : 1 - u = ((M : Rat) - t) / (M : Rat) := by
        dsimp only [u]; rw [show (1 : Rat) = (M : Rat) / (M : Rat) by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]
      have hinv_eq : (1 - u)⁻¹ = (M : Rat) / ((M : Rat) - t) := by
        have hmul : (1 - u) * ((M : Rat) / ((M : Rat) - t)) = 1 := by
          rw [h1mu_eq, Rat.div_def, Rat.div_def,
              show ((M : Rat) - t) * (M : Rat)⁻¹ * ((M : Rat) * ((M : Rat) - t)⁻¹) =
                (((M : Rat) - t) * ((M : Rat) - t)⁻¹) * ((M : Rat)⁻¹ * (M : Rat)) by grind,
              Rat.mul_inv_cancel _ (by grind), Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
        have h := congrArg (fun z => (1 - u)⁻¹ * z) hmul
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h; exact h.symm
      rw [hinv_eq, show (M : Rat) / ((M : Rat) - t) - 1 = t / ((M : Rat) - t) by
        rw [show (1 : Rat) = ((M : Rat) - t) / ((M : Rat) - t) by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]; congr 1; grind]
      rw [show (M : Rat) * (t / ((M : Rat) - t)) = (t * ((M : Rat) - t) + t * t) / ((M : Rat) - t) by
        rw [Rat.div_def, Rat.div_def]; grind, ← rat_div_add_div, rat_mul_div_cancel (by grind)]
    rw [hMu]
    have hMsub_ge : (M0 : Rat) ≤ (M : Rat) - t := by
      have h2 : (M : Rat) = (M0 : Rat) + (M1 : Rat) + 1 := by simp only [M, Rat.natCast_add]; rfl
      grind
    have hdiv_le := rat_div_le_div_of_nonneg_left (rat_mul_nonneg ht ht) (rat_natCast_pos hM0pos) hMsub_ge
    grind

end ReserveLiftTruncExp

end
