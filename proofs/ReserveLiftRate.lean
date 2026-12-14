module

public import ReserveLiftCover

/-!
# `ReserveLiftRate`: Exact Per-Period Parameter & Transfer-Rate Arithmetic

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Verifies all exact dyadic parameter bounds for the `R = 2^208` reserve-lift period
(`b = R - 80`, `J = 2^20`, `t_sweep = (b + 9) / 4`), the total period gate-cost algebra,
and the three headline transfer-rate inequalities:
- `SubtreeBudget` (`D / 2`): `rate ≤ 7.324475`
- `a = 6.20` (`31 * R / 5`): `rate ≤ 7.994480`
- `a = 8.20` (`41 * R / 5`): `rate ≤ 9.994498`
-/

@[expose] public section

namespace ReserveLiftRate

open DarbouxLog SubtreeBudget ReserveLiftCover

def R0 : Nat := 2 ^ 208
def b0 : Nat := R0 - 80
def J0 : Nat := 2 ^ 20
def tSweep0 : Nat := (b0 + 9) / 4

def periodRateDen (P_den : Nat) : Nat := 100000 * J0 * P_den

def periodRateNum (P_num P_den : Nat) : Nat :=
  100000 * (J0 + 9) * P_num + (J0 + 8) * 179435 * R0 * P_den +
    100000 * (420 * J0 + 2 + 264 * tSweep0) * P_den

theorem pow2_40_le_R0 : 2 ^ 40 ≤ R0 :=
  Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 208)

theorem R0_ge_const : 1099511627776 ≤ R0 := by
  have h := pow2_40_le_R0
  have h40 : 2 ^ 40 = 1099511627776 := by decide
  omega

theorem b0_ge_one : 1 ≤ b0 := by have := R0_ge_const; unfold b0; omega

theorem tSweep0_pow16 {e : Nat} (he : b0 + 6 ≤ e) :
    64 * 2 ^ e ≤ 16 ^ tSweep0 * 2 ^ (e - b0) := by
  have h16 : 16 ^ tSweep0 = 2 ^ (4 * tSweep0) := by
    rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, h16, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hdiv : 4 * tSweep0 ≥ b0 + 6 := by unfold tSweep0; omega
  omega

theorem winLen_le_two_pow_R0_mul_T {e : Nat} (he : b0 + 98 ≤ e) :
    J0 * (J0 * (J0 * 2 ^ e)) ≤ 2 ^ R0 * 2 ^ (e - b0 - 6) := by
  have hJ : J0 * (J0 * (J0 * 2 ^ e)) = 2 ^ (60 + e) := by
    unfold J0; simp only [← Nat.pow_add]; congr 1; omega
  rw [hJ, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := R0_ge_const; unfold b0 at *; omega

theorem ln_pow_from_unit {C_len q r A : Nat} (hC : 0 < C_len)
    (hln : ln (C_len : Rat) ≤ QReal.ofRat ((r : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hq : q * r ≤ A * 2 ^ (R0 + 14)) :
    ln ((C_len ^ q : Nat) : Rat) ≤ QReal.ofRat ((A : Nat) : Rat) := by
  rw [ln_nat_pow C_len hC q]
  have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg q) hln
  rw [← SubtreeBudgetLog.qreal_ofRat_mul] at h1
  refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
  have hden : (0 : Rat) < ((2 ^ (R0 + 14) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, rat_div_le_iff hden, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr hq

theorem ln_pow_div_from_unit {C_len q r D' s : Nat} (hC : 0 < C_len)
    (hln : ln (C_len : Rat) ≤ QReal.ofRat ((r : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hq : q * r * 2 ^ s ≤ D' * 2 ^ (R0 + 14)) :
    ln ((C_len ^ q : Nat) : Rat) ≤ QReal.ofRat ((D' : Rat) / ((2 ^ s : Nat) : Rat)) := by
  rw [ln_nat_pow C_len hC q]
  have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg q) hln
  rw [← SubtreeBudgetLog.qreal_ofRat_mul] at h1
  refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
  have hd1 : (0 : Rat) < ((2 ^ (R0 + 14) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hd2 : (0 : Rat) < ((2 ^ s : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [Rat.div_def, ← Rat.mul_assoc, ← Rat.div_def, rat_div_le_iff hd1,
      Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ (((2 ^ (R0 + 14) : Nat) : Rat)), ← Rat.mul_assoc, ← Rat.div_def,
      rat_le_div_iff hd2, ← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr hq

theorem period_cost_bound {numWin E compLen gbLen s4Len jcLen qW qV r P_num P_den : Nat}
    (hcomp_len : P_den * compLen ≤ P_num * r)
    (hgb_len : gbLen ≤ 420 * (J0 * (J0 * E)))
    (hqWr : qW * r = J0 * (J0 * E)) (hqVr : qV * r = J0 * E)
    (hs4_len : 100000 * s4Len ≤ 179435 * R0 * (numWin * (J0 * (J0 * (J0 * E)))))
    (hjc_len : 100000 * jcLen ≤ 179435 * R0 * (8 * (J0 * (J0 * E)))) :
    let V := J0 * E; let W := J0 * V; let M := numWin * (J0 * W)
    let total := numWin * J0 * qW * compLen +
      (numWin * J0 * gbLen + (2 + 264 * tSweep0) * (numWin * J0) * V + numWin * J0 * qV * compLen) +
      (s4Len + (numWin - 1) * (8 * qW * compLen + jcLen))
    periodRateDen P_den * total ≤ periodRateNum P_num P_den * M := by
  let V := J0 * E; let W := J0 * V; let M := numWin * (J0 * W)
  have hMV : numWin * J0 * V * J0 = M := by
    simp only [M, W, V, Nat.mul_left_comm, Nat.mul_comm]
  have hMW : numWin * J0 * W = M := by simp only [M, W, V, Nat.mul_assoc]
  have h1a : P_den * (numWin * J0 * qW * compLen) ≤ P_num * M := by
    calc P_den * (numWin * J0 * qW * compLen) = numWin * J0 * qW * (P_den * compLen) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ numWin * J0 * qW * (P_num * r) := Nat.mul_le_mul_left _ hcomp_len
      _ = P_num * (numWin * J0 * (qW * r)) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = P_num * M := by rw [hqWr]; exact congrArg (P_num * ·) hMW
  have h1b : J0 * (P_den * (numWin * J0 * qV * compLen)) ≤ P_num * M := by
    calc J0 * (P_den * (numWin * J0 * qV * compLen)) = numWin * J0 * J0 * qV * (P_den * compLen) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ numWin * J0 * J0 * qV * (P_num * r) := Nat.mul_le_mul_left _ hcomp_len
      _ = P_num * (numWin * J0 * (J0 * (qV * r))) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = P_num * M := by rw [hqVr]; exact congrArg (P_num * ·) hMW
  have h5c : J0 * (P_den * ((numWin - 1) * (8 * qW * compLen))) ≤ 8 * P_num * M := by
    have hle : (numWin - 1) * (8 * qW * compLen) ≤ numWin * (8 * qW * compLen) :=
      Nat.mul_le_mul_right _ (Nat.sub_le numWin 1)
    calc J0 * (P_den * ((numWin - 1) * (8 * qW * compLen)))
        ≤ J0 * (P_den * (numWin * (8 * qW * compLen))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)
      _ = 8 * (numWin * J0 * qW * (P_den * compLen)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 8 * (numWin * J0 * qW * (P_num * r)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hcomp_len)
      _ = 8 * P_num * (numWin * J0 * (qW * r)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 8 * P_num * M := by rw [hqWr]; exact congrArg (8 * P_num * ·) hMW
  have h5j : 100000 * J0 * ((numWin - 1) * jcLen) ≤ 8 * 179435 * R0 * M := by
    have hle : (numWin - 1) * jcLen ≤ numWin * jcLen := Nat.mul_le_mul_right _ (Nat.sub_le numWin 1)
    calc 100000 * J0 * ((numWin - 1) * jcLen)
        ≤ 100000 * J0 * (numWin * jcLen) := Nat.mul_le_mul_left _ hle
      _ = numWin * J0 * (100000 * jcLen) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ numWin * J0 * (179435 * R0 * (8 * W)) := Nat.mul_le_mul_left _ hjc_len
      _ = 8 * 179435 * R0 * (numWin * J0 * W) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 8 * 179435 * R0 * M := by rw [hMW]
  have hgb : numWin * J0 * gbLen ≤ 420 * M := by
    calc numWin * J0 * gbLen ≤ numWin * J0 * (420 * W) := Nat.mul_le_mul_left _ hgb_len
      _ = 420 * (numWin * J0 * W) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = 420 * M := by rw [hMW]
  have hsw : J0 * ((2 + 264 * tSweep0) * (numWin * J0) * V) = (2 + 264 * tSweep0) * M := by
    calc J0 * ((2 + 264 * tSweep0) * (numWin * J0) * V) = (2 + 264 * tSweep0) * (numWin * J0 * V * J0) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (2 + 264 * tSweep0) * M := by rw [hMV]
  have ht1 : periodRateDen P_den * (numWin * J0 * qW * compLen) ≤ 100000 * J0 * P_num * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * (numWin * J0 * qW * compLen) = 100000 * J0 * (P_den * (numWin * J0 * qW * compLen)) := by
          simp only [Nat.mul_assoc]
      _ ≤ 100000 * J0 * (P_num * M) := Nat.mul_le_mul_left _ h1a
      _ = 100000 * J0 * P_num * M := by simp only [Nat.mul_assoc]
  have ht2 : periodRateDen P_den * (numWin * J0 * qV * compLen) ≤ 100000 * P_num * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * (numWin * J0 * qV * compLen) = 100000 * (J0 * (P_den * (numWin * J0 * qV * compLen))) := by
          simp only [Nat.mul_assoc]
      _ ≤ 100000 * (P_num * M) := Nat.mul_le_mul_left _ h1b
      _ = 100000 * P_num * M := by simp only [Nat.mul_assoc]
  have ht3 : periodRateDen P_den * ((numWin - 1) * (8 * qW * compLen)) ≤ 800000 * P_num * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * ((numWin - 1) * (8 * qW * compLen)) = 100000 * (J0 * (P_den * ((numWin - 1) * (8 * qW * compLen)))) := by
          simp only [Nat.mul_assoc]
      _ ≤ 100000 * (8 * P_num * M) := Nat.mul_le_mul_left _ h5c
      _ = 800000 * P_num * M := by
        rw [← Nat.mul_assoc 100000 (8 * P_num) M, ← Nat.mul_assoc 100000 8 P_num, show 100000 * 8 = 800000 by decide]
  have ht4 : periodRateDen P_den * s4Len ≤ J0 * 179435 * R0 * P_den * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * s4Len = J0 * P_den * (100000 * s4Len) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ J0 * P_den * (179435 * R0 * M) := Nat.mul_le_mul_left _ hs4_len
      _ = J0 * 179435 * R0 * P_den * M := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have ht5 : periodRateDen P_den * ((numWin - 1) * jcLen) ≤ 8 * 179435 * R0 * P_den * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * ((numWin - 1) * jcLen) = P_den * (100000 * J0 * ((numWin - 1) * jcLen)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ P_den * (8 * 179435 * R0 * M) := Nat.mul_le_mul_left _ h5j
      _ = 8 * 179435 * R0 * P_den * M := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  have ht6 : periodRateDen P_den * (numWin * J0 * gbLen) ≤ 100000 * (420 * J0) * P_den * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * (numWin * J0 * gbLen) ≤ 100000 * J0 * P_den * (420 * M) := Nat.mul_le_mul_left _ hgb
      _ = 100000 * (420 * J0) * P_den * M := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have ht7 : periodRateDen P_den * ((2 + 264 * tSweep0) * (numWin * J0) * V) = 100000 * (2 + 264 * tSweep0) * P_den * M := by
    unfold periodRateDen
    calc 100000 * J0 * P_den * ((2 + 264 * tSweep0) * (numWin * J0) * V)
        = 100000 * P_den * (J0 * ((2 + 264 * tSweep0) * (numWin * J0) * V)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 100000 * P_den * ((2 + 264 * tSweep0) * M) := by rw [hsw]
      _ = 100000 * (2 + 264 * tSweep0) * P_den * M := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hrhs : periodRateNum P_num P_den * M =
      (100000 * J0 * P_num * M + 100000 * P_num * M + 800000 * P_num * M) +
      (J0 * 179435 * R0 * P_den * M + 8 * 179435 * R0 * P_den * M) +
      (100000 * (420 * J0) * P_den * M + 100000 * (2 + 264 * tSweep0) * P_den * M) := by
    unfold periodRateNum
    have hA : 100000 * (J0 + 9) * P_num * M = 100000 * J0 * P_num * M + 100000 * P_num * M + 800000 * P_num * M := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, show 100000 * 9 = 100000 + 800000 by decide, Nat.add_mul, Nat.add_mul]; omega
    have hB : (J0 + 8) * 179435 * R0 * P_den * M = J0 * 179435 * R0 * P_den * M + 8 * 179435 * R0 * P_den * M := by
      simp only [Nat.add_mul]
    have hC : 100000 * (420 * J0 + 2 + 264 * tSweep0) * P_den * M =
        100000 * (420 * J0) * P_den * M + 100000 * (2 + 264 * tSweep0) * P_den * M := by
      rw [show 420 * J0 + 2 + 264 * tSweep0 = 420 * J0 + (2 + 264 * tSweep0) by omega, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mul, Nat.add_mul, hA, hB, hC]
  dsimp only
  simp only [Nat.mul_add]
  have ht7' : periodRateDen P_den * ((2 + 264 * tSweep0) * (numWin * J0) * (J0 * E)) =
      100000 * (2 + 264 * tSweep0) * P_den * M := ht7
  rw [hrhs]; omega

/-! ### Exact Headline Transfer-Rate Inequalities at `R0 = 2^208` -/

theorem rate_subtree_budget_7324475 :
    1000000 * periodRateNum (depthOf R0) 2 ≤ 7324475 * (b0 * periodRateDen 2) := by
  have hR := R0_ge_const
  have hJ : J0 = 1048576 := by decide
  have hD : 50 * depthOf R0 ≤ 553 * (R0 + 32) + 49 := by
    have := Nat.div_mul_le_self (553 * (R0 + 32) + 49) 50
    rw [Nat.mul_comm] at this; exact this
  have ht : 4 * tSweep0 ≤ b0 + 9 := by
    have := Nat.div_mul_le_self (b0 + 9) 4
    rw [Nat.mul_comm] at this; exact this
  unfold periodRateNum periodRateDen b0 at *; rw [hJ] at *
  generalize R0 = R at hR hD ht ⊢
  generalize depthOf R = D at hD ⊢
  generalize tSweep0 = ts at ht ⊢
  omega

theorem rate_reserve_lift_7994480 :
    1000000 * periodRateNum (31 * R0) 5 ≤ 7994480 * (b0 * periodRateDen 5) := by
  have hR := R0_ge_const
  have hJ : J0 = 1048576 := by decide
  have ht : 4 * tSweep0 ≤ b0 + 9 := by
    have := Nat.div_mul_le_self (b0 + 9) 4; rw [Nat.mul_comm] at this; exact this
  unfold periodRateNum periodRateDen b0 at *; rw [hJ] at *
  generalize R0 = R at hR ht ⊢
  generalize tSweep0 = ts at ht ⊢
  omega

theorem rate_reserve_lift_9994498 :
    1000000 * periodRateNum (41 * R0) 5 ≤ 9994498 * (b0 * periodRateDen 5) := by
  have hR := R0_ge_const
  have hJ : J0 = 1048576 := by decide
  have ht : 4 * tSweep0 ≤ b0 + 9 := by
    have := Nat.div_mul_le_self (b0 + 9) 4; rw [Nat.mul_comm] at this; exact this
  unfold periodRateNum periodRateDen b0 at *; rw [hJ] at *
  generalize R0 = R at hR ht ⊢
  generalize tSweep0 = ts at ht ⊢
  omega

end ReserveLiftRate

end
