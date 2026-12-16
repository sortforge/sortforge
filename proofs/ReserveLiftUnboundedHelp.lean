module

public import ReserveLiftAccountFinish

/-!
# `ReserveLiftUnboundedHelp`: Unbounded-Width Opening, Table, and Finish Helpers

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides the `ln_le_sub_one`-based unbounded opening/table bounds and period+finish assembly
for `N > 2 ^ 80`.
-/

@[expose] public section

namespace ReserveLiftUnboundedHelp

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftOpeningWords ReserveLiftLaneTable ReserveLiftLaneCert ReserveLiftLaneBridge
open ReserveLiftBaseSort ReserveLiftFinish ReserveLiftLog44 ReserveLiftLogBridge
open ReserveLiftPeriod12 ReserveLiftAccountCore ReserveLiftAccountFinish

def L80 : Nat := 2 ^ 80

def fin0RateScaled (V : Array Nat) (b : Nat) : Nat :=
  let L_blk := 2 ^ b
  (V[b]! * L_blk + V_SCALE * (2 * (b * L_blk + 1)) + L_blk - 1) / L_blk

private theorem qreal_sub_shift {A X B Y : QReal} (h : A - X ≤ B + Y) : A - (X + B) ≤ Y := by
  have hsub := qreal_sub_le_sub h (QReal.le_refl B)
  have hR : B + Y - B = Y := by
    rw [QReal.sub_eq_add_neg, show B + Y + -B = Y + (B + -B) by ac_rfl, QReal.add_neg_cancel, QReal.add_zero]
  have hL : A - X - B = A - (X + B) := by
    rw [QReal.sub_eq_add_neg, QReal.sub_eq_add_neg, QReal.sub_eq_add_neg, QReal.neg_add, QReal.add_assoc]
  rwa [hL, hR] at hsub

private theorem entropy_plus_drift_le {P i c : Nat} (hi20 : i ≤ 20) (hc25 : c ≤ 25) :
    (P : Rat) • runEntropy i + QReal.ofRat ((c : Rat) * ((P : Rat) / (L80 : Rat))) ≤
      QReal.ofRat ((P : Rat) * ((((logRatio44 (2 ^ i + 1) 1).2 + 1 : Int) : Rat) / ((U44 * 2 ^ i : Nat) : Rat))) := by
  have hcU2 : c * (U44 * 2 ^ i) ≤ L80 := by
    have h1 : 2 ^ i ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) hi20
    have h2 : 25 * (U44 * 2 ^ 20) ≤ L80 := by
      have hU : U44 = 2 ^ 44 := by unfold U44; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hL : L80 = 2 ^ 16 * (2 ^ 44 * 2 ^ 20) := by
        unfold L80; rw [← Nat.pow_add, ← Nat.pow_add]
      rw [hU, hL]; exact Nat.mul_le_mul_right _ (by decide : 25 ≤ 2 ^ 16)
    have h3 : U44 * 2 ^ i ≤ U44 * 2 ^ 20 := Nat.mul_le_mul_left U44 h1
    exact Nat.le_trans (Nat.mul_le_mul hc25 h3) h2
  have hstep : (c : Rat) * ((P : Rat) / (L80 : Rat)) ≤ (P : Rat) * (1 / ((U44 * 2 ^ i : Nat) : Rat)) := by
    have hU2 : (0 : Rat) < ((U44 * 2 ^ i : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
    have hL : (0 : Rat) < (L80 : Rat) := rat_natCast_pos (by unfold L80; exact Nat.pow_pos (by omega))
    have h1 := Rat.natCast_le_natCast.mpr hcU2; rw [Rat.natCast_mul] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (rat_natCast_nonneg P)
    have h3 := rat_div_le_div_of_pos_right h2 (rat_mul_pos hL hU2)
    have hL0 : (L80 : Rat) ≠ 0 := by grind
    have hU0 : ((U44 * 2 ^ i : Nat) : Rat) ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def, rat_inv_mul_pair hL0 hU0] at h3
    rw [Rat.div_def, Rat.div_def]
    have hL3 : (P : Rat) * ((c : Rat) * ((U44 * 2 ^ i : Nat) : Rat)) * ((L80 : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) =
        (c : Rat) * ((P : Rat) * (L80 : Rat)⁻¹) := by
      calc _ = (c : Rat) * ((P : Rat) * (L80 : Rat)⁻¹) * (((U44 * 2 ^ i : Nat) : Rat) * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) := by grind
        _ = _ := by rw [Rat.mul_inv_cancel _ hU0, Rat.mul_one]
    have hR3 : (P : Rat) * (L80 : Rat) * ((L80 : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) =
        (P : Rat) * (1 * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) := by
      calc _ = (P : Rat) * (1 * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) * ((L80 : Rat) * (L80 : Rat)⁻¹) := by grind
        _ = _ := by rw [Rat.mul_inv_cancel _ hL0, Rat.mul_one]
    rwa [hL3, hR3] at h3
  have h1 := QReal.add_le_add
    (QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg P) (runEntropy_le_logRatio44 i))
    (QReal.ofRat_le_ofRat.mpr hstep)
  rw [← qreal_ofRat_mul, ← QReal.ofRat_add] at h1
  refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
  rw [Rat.intCast_add, show ((1 : Int) : Rat) = 1 from rfl, Rat.div_def, Rat.div_def, Rat.div_def]; grind

theorem unbounded_open_cond {P i dNum dDen : Nat}
    (hLP : L80 ≤ P) (hi20 : i ≤ 20) (hdDen : 0 < dDen)
    (hrate : 0 < 8 * (dNum : Int) * (dNum : Int) * ((U44 * 2 ^ i : Nat) : Int) -
      ((logRatio44 (2 ^ i + 1) 1).2 + 1) * (dDen : Int) * (dDen : Int))
    (hcond : (logRatio44 (8 * L80) 1).2 * (dDen : Int) * (dDen : Int) * ((2 ^ i : Nat) : Int) <
      (L80 : Int) * (8 * (dNum : Int) * (dNum : Int) * ((U44 * 2 ^ i : Nat) : Int) -
        ((logRatio44 (2 ^ i + 1) 1).2 + 1) * (dDen : Int) * (dDen : Int))) :
    ¬ (QReal.ofRat (8 * (P : Rat) * ((dNum : Rat) / (dDen : Rat)) ^ 2) - (P : Rat) • runEntropy i ≤
      ln ((4 * (P + 1) : Nat) : Rat)) := by
  have hL80_pos : 0 < L80 := by unfold L80; exact Nat.pow_pos (by omega)
  have hL0 : (L80 : Rat) ≠ 0 := by have := rat_natCast_pos hL80_pos; grind
  have hPr : (0 : Rat) < (P : Rat) / (L80 : Rat) := rat_div_pos (rat_natCast_pos (by omega)) (rat_natCast_pos hL80_pos)
  have h4P : ln ((4 * (P + 1) : Nat) : Rat) ≤ QReal.ofRat ((1 : Nat) * ((P : Rat) / (L80 : Rat))) + ln ((8 * L80 : Nat) : Rat) := by
    have hle1 : ((4 * (P + 1) : Nat) : Rat) ≤ ((P : Rat) / (L80 : Rat)) * ((8 * L80 : Nat) : Rat) := by
      have heq : ((P : Rat) / (L80 : Rat)) * ((8 * L80 : Nat) : Rat) = ((8 * P : Nat) : Rat) := by
        rw [Rat.natCast_mul, Rat.natCast_mul, Rat.div_def]
        calc _ = 8 * (P : Rat) * ((L80 : Rat)⁻¹ * (L80 : Rat)) := by grind
          _ = 8 * (P : Rat) := by rw [Rat.inv_mul_cancel _ hL0, Rat.mul_one]
      rw [heq]; exact Rat.natCast_le_natCast.mpr (by omega)
    have hlnPr : ln ((P : Rat) / (L80 : Rat)) ≤ QReal.ofRat ((P : Rat) / (L80 : Rat)) :=
      QReal.le_trans (ln_le_sub_one hPr) (QReal.ofRat_le_ofRat.mpr (by grind))
    have h2 := QReal.le_trans (ln_mono (rat_natCast_pos (by omega)) hle1) (by
      rw [ln_mul hPr (rat_natCast_pos (Nat.mul_pos (by decide) hL80_pos))]
      exact QReal.add_le_add hlnPr (QReal.le_refl _))
    simpa [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul] using h2
  intro hle
  refine not_le_sub_of_bounds (entropy_plus_drift_le (P := P) hi20 (c := 1) (by omega))
    (logRatio44_nat_upper (Nat.mul_pos (by decide) hL80_pos)) ?_ (qreal_sub_shift (QReal.le_trans hle h4P))
  have hden : (0 : Int) < (dDen : Int) * (dDen : Int) := by
    have : 0 < dDen * dDen := Nat.mul_pos hdDen hdDen
    have : ((dDen * dDen : Nat) : Int) = (dDen : Int) * (dDen : Int) := Int.natCast_mul _ _; omega
  have hlt := rat_rate_lt_of_int (i := i) (numA := 8 * (dNum : Int) * (dNum : Int))
    (denA := (dDen : Int) * (dDen : Int)) (I_hi := (logRatio44 (2 ^ i + 1) 1).2 + 1)
    (rhsNum := (logRatio44 (8 * L80) 1).2) hLP hden
    (by rw [Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2 + 1)] at hrate; exact hrate)
    (by rw [Int.mul_assoc ((logRatio44 (8 * L80) 1).2), Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2 + 1)] at hcond; exact hcond)
  have hd0 : (dDen : Rat) ≠ 0 := by have := rat_natCast_pos hdDen; grind
  have heq : (P : Rat) * (((8 * (dNum : Int) * (dNum : Int) : Int) : Rat) / (((dDen : Int) * (dDen : Int) : Int) : Rat)) =
      8 * (P : Rat) * ((dNum : Rat) / (dDen : Rat)) ^ 2 := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast]
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.div_def, Rat.div_def, rat_inv_mul_pair hd0 hd0]; grind
  rwa [heq] at hlt

theorem unbounded_tbl_cond {P i d sNum sDen : Nat}
    (hLP : L80 ≤ P) (hi20 : i ≤ 20) (hd25 : d ≤ 25) (hsNum : 0 < sNum) (hsDen : 0 < sDen)
    (hmb1 : 0 < laneMaxB1 d)
    (hrate : 0 < (sNum : Int) * (laneH : Int) * ((U44 * 2 ^ i : Nat) : Int) -
      ((logRatio44 (2 ^ i + 1) 1).2 + 1) * (sDen : Int) * (D50 : Int))
    (hcond : (d : Int) * ((logRatio44 (315 * 8 * sNum * L80 * laneMaxB1 d) (sDen * D50)).2 + 24 * (U44 : Int)) *
        (sDen : Int) * (D50 : Int) * ((2 ^ i : Nat) : Int) <
      (L80 : Int) * ((sNum : Int) * (laneH : Int) * ((U44 * 2 ^ i : Nat) : Int) -
        ((logRatio44 (2 ^ i + 1) 1).2 + 1) * (sDen : Int) * (D50 : Int))) :
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    ¬ (QReal.ofRat (σ * (laneH : Rat)) - (P : Rat) • runEntropy i ≤
      (d : Rat) • (ln (((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat)) + QReal.ofRat 24)) := by
  intro σ
  let lnT := (logRatio44 (315 * 8 * sNum * L80 * laneMaxB1 d) (sDen * D50)).2
  have hL80_pos : 0 < L80 := by unfold L80; exact Nat.pow_pos (by omega)
  have hD50 : 0 < D50 := by decide
  have hL0 : (L80 : Rat) ≠ 0 := by have := rat_natCast_pos hL80_pos; grind
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  have hu0 : (U44 : Rat) ≠ 0 := by have := rat_natCast_pos (by decide : 0 < U44); grind
  have hPr : (0 : Rat) < (P : Rat) / (L80 : Rat) := rat_div_pos (rat_natCast_pos (by omega)) (rat_natCast_pos hL80_pos)
  have hnum_pos : 0 < 315 * 8 * sNum * L80 * laneMaxB1 d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 315 * 8) hsNum) hL80_pos) hmb1
  have harg_eq : ((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat) =
      ((P : Rat) / (L80 : Rat)) * (((315 * 8 * sNum * L80 * laneMaxB1 d : Nat) : Rat) / ((sDen * D50 : Nat) : Rat)) := by
    rw [show ((laneM : Rat) + 1) = (315 : Rat) by change ((314 : Nat) : Rat) + 1 = (315 : Rat); grind]
    dsimp only [σ]; simp only [Rat.natCast_mul]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0]
    calc _ = (315 : Rat) * 8 * (sNum : Rat) * (P : Rat) * (laneMaxB1 d : Rat) * (sDen : Rat)⁻¹ * (D50 : Rat)⁻¹ * ((L80 : Rat)⁻¹ * (L80 : Rat)) := by
          rw [Rat.inv_mul_cancel _ hL0, Rat.mul_one]; grind
      _ = _ := by grind
  have hYsplit : (d : Rat) • (ln (((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat)) + QReal.ofRat 24) ≤
      QReal.ofRat ((d : Rat) * ((P : Rat) / (L80 : Rat))) +
      QReal.ofRat ((((d : Int) * (lnT + 24 * (U44 : Int)) : Int) : Rat) / (U44 : Rat)) := by
    rw [harg_eq, ln_mul hPr (rat_div_pos (rat_natCast_pos hnum_pos) (rat_natCast_pos (Nat.mul_pos hsDen hD50)))]
    have hlnPr : ln ((P : Rat) / (L80 : Rat)) ≤ QReal.ofRat ((P : Rat) / (L80 : Rat)) :=
      QReal.le_trans (ln_le_sub_one hPr) (QReal.ofRat_le_ofRat.mpr (by grind))
    have hlnT_bnd := (logRatio44_sound hnum_pos (Nat.mul_pos hsDen hD50)).2
    have h1 := QReal.add_le_add hlnPr (QReal.add_le_add hlnT_bnd (QReal.le_refl (QReal.ofRat 24)))
    have h1' : ln ((P : Rat) / (L80 : Rat)) + ln (((315 * 8 * sNum * L80 * laneMaxB1 d : Nat) : Rat) / ((sDen * D50 : Nat) : Rat)) + QReal.ofRat 24 ≤
        QReal.ofRat ((P : Rat) / (L80 : Rat)) + QReal.ofRat ((lnT : Rat) / (U44 : Rat) + 24) := by
      rw [QReal.add_assoc, QReal.ofRat_add]; exact h1
    have h2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg d) h1'
    have hR : (d : Rat) • (QReal.ofRat ((P : Rat) / (L80 : Rat)) + QReal.ofRat ((lnT : Rat) / (U44 : Rat) + 24)) =
        QReal.ofRat ((d : Rat) * ((P : Rat) / (L80 : Rat))) + QReal.ofRat ((d : Rat) * ((lnT : Rat) / (U44 : Rat) + 24)) := by
      rw [QReal.smul_add, ← qreal_ofRat_mul, ← qreal_ofRat_mul]
    rw [hR] at h2
    have heq : (d : Rat) * ((lnT : Rat) / (U44 : Rat) + 24) =
        (((d : Int) * (lnT + 24 * (U44 : Int)) : Int) : Rat) / (U44 : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast]; rw [Rat.div_def, Rat.div_def]
      calc _ = (d : Rat) * ((lnT : Rat) * (U44 : Rat)⁻¹ + 24 * ((U44 : Rat) * (U44 : Rat)⁻¹)) := by rw [Rat.mul_inv_cancel _ hu0, Rat.mul_one]
        _ = _ := by grind
    rwa [heq] at h2
  intro hle
  refine not_le_sub_of_bounds (entropy_plus_drift_le (P := P) hi20 hd25) (QReal.le_refl _) ?_
    (qreal_sub_shift (QReal.le_trans hle hYsplit))
  have hden : (0 : Int) < (sDen : Int) * (D50 : Int) := by
    have : 0 < sDen * D50 := Nat.mul_pos hsDen hD50
    have : ((sDen * D50 : Nat) : Int) = (sDen : Int) * (D50 : Int) := Int.natCast_mul _ _; omega
  have hlt := rat_rate_lt_of_int (i := i) (numA := (sNum : Int) * (laneH : Int))
    (denA := (sDen : Int) * (D50 : Int)) (I_hi := (logRatio44 (2 ^ i + 1) 1).2 + 1)
    (rhsNum := (d : Int) * (lnT + 24 * (U44 : Int))) hLP hden
    (by rw [Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2 + 1)] at hrate; exact hrate)
    (by rw [Int.mul_assoc ((d : Int) * _), Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2 + 1)] at hcond; exact hcond)
  have heq : (P : Rat) * ((((sNum : Int) * (laneH : Int) : Int) : Rat) / (((sDen : Int) * (D50 : Int) : Int) : Rat)) =
      σ * (laneH : Rat) := by
    dsimp only [σ]; simp only [Rat.intCast_mul, Rat.intCast_natCast]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0]; grind
  rwa [heq] at hlt

private theorem k_le_pow_sub70 : ∀ k, 81 ≤ k → k ≤ 2 ^ (k - 70) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 80
    · subst hm; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1 - 70) = 2 * 2 ^ (m - 70) := by
        rw [show m + 1 - 70 = (m - 70) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

theorem unbounded_pnet_cost {N k P t pLen : Nat} (hpowL : 2 ^ (k - 1) < N) (hk81 : 81 ≤ k)
    (hP_le : P ≤ N + 2 ^ 20) (ht : t = (k - 39) / 12)
    (hpLen : 4095 * rlPDen * pLen ≤ 4095 * t * rlPNum * P + 4096 * rlPDen * 22 * 2 ^ (k - 1)) :
    let cTail := (4096 * 22 * V_SCALE + 4094) / 4095 + 1
    rlPDen * (V_SCALE * pLen) ≤ (t * rlPNum * V_SCALE + rlPDen * cTail) * N := by
  intro cTail
  have h4095 : 0 < 4095 := by decide
  have ht_le : t ≤ 2 ^ (k - 70) := Nat.le_trans (by omega) (k_le_pow_sub70 k hk81)
  have ht20 : 2 ^ 49 * (t * 2 ^ 20) ≤ N := by
    have h1 := Nat.mul_le_mul_left (2 ^ 49) (Nat.mul_le_mul_right (2 ^ 20) ht_le)
    have h2 : 2 ^ 49 * (2 ^ (k - 70) * 2 ^ 20) = 2 ^ (k - 1) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    omega
  have htP : 2 ^ 49 * (t * P) ≤ (2 ^ 49 * t + 1) * N := by
    have h1 := Nat.mul_le_mul_left (2 ^ 49) (Nat.mul_le_mul_left t hP_le)
    rw [Nat.mul_add, Nat.mul_add] at h1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  have hrl_small : rlPNum * V_SCALE ≤ 2 ^ 49 * rlPDen := by
    have h1 : rlPNum ≤ 150 * rlPDen := by decide
    have h2 : 150 * V_SCALE ≤ 2 ^ 49 := by
      have ha : 150 * V_SCALE ≤ 2 ^ 8 * 2 ^ 30 := by
        have : 150 ≤ 2 ^ 8 := by decide
        have : V_SCALE ≤ 2 ^ 30 := by decide
        exact Nat.mul_le_mul ‹_› ‹_›
      have hb : 2 ^ 8 * 2 ^ 30 ≤ 2 ^ 49 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h3 := Nat.mul_le_mul_right V_SCALE h1
    have h4 := Nat.mul_le_mul_right rlPDen h2
    have ha : 150 * rlPDen * V_SCALE = 150 * V_SCALE * rlPDen := by ac_rfl
    omega
  have htail_ceil : 4096 * 22 * V_SCALE ≤ 4095 * (cTail - 1) := by
    have h1 := ceil_div_mul_ge (4096 * 22 * V_SCALE) 4095 h4095
    dsimp only [cTail]; rwa [Nat.add_sub_cancel, Nat.mul_comm 4095]
  have hterm1 : 4095 * (t * rlPNum * V_SCALE * P) ≤ 4095 * ((t * rlPNum * V_SCALE + rlPDen) * N) := by
    have ha : 2 ^ 49 * (t * rlPNum * V_SCALE * P) = rlPNum * V_SCALE * (2 ^ 49 * (t * P)) := by ac_rfl
    have hb : rlPNum * V_SCALE * ((2 ^ 49 * t + 1) * N) =
        2 ^ 49 * (t * rlPNum * V_SCALE * N) + (rlPNum * V_SCALE) * N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; congr 1; ac_rfl
    have hc := Nat.mul_le_mul_left (rlPNum * V_SCALE) htP
    have hd := Nat.mul_le_mul_right N hrl_small
    have he : 2 ^ 49 * (t * rlPNum * V_SCALE * N) + 2 ^ 49 * rlPDen * N =
        2 ^ 49 * ((t * rlPNum * V_SCALE + rlPDen) * N) := by
      rw [Nat.add_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    have hle := Nat.le_of_mul_le_mul_left
      (show 2 ^ 49 * (t * rlPNum * V_SCALE * P) ≤ 2 ^ 49 * ((t * rlPNum * V_SCALE + rlPDen) * N) by omega) (by decide)
    exact Nat.mul_le_mul_left 4095 hle
  have hterm2 : 4096 * rlPDen * 22 * 2 ^ (k - 1) * V_SCALE ≤ 4095 * (rlPDen * (cTail - 1) * N) := by
    have h1' := Nat.mul_le_mul_left rlPDen (Nat.mul_le_mul_right N htail_ceil)
    have h2' : 4096 * rlPDen * 22 * 2 ^ (k - 1) * V_SCALE ≤ rlPDen * (4096 * 22 * V_SCALE * N) := by
      have : 4096 * rlPDen * 22 * 2 ^ (k - 1) * V_SCALE = rlPDen * (4096 * 22 * V_SCALE * 2 ^ (k - 1)) := by ac_rfl
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hpowL))
    have h3' : rlPDen * (4095 * (cTail - 1) * N) = 4095 * (rlPDen * (cTail - 1) * N) := by ac_rfl
    omega
  have hcT : 1 ≤ cTail := by dsimp only [cTail]; omega
  have hsum4095 : 4095 * (rlPDen * (V_SCALE * pLen)) ≤ 4095 * ((t * rlPNum * V_SCALE + rlPDen * cTail) * N) := by
    have h1 := Nat.mul_le_mul_left V_SCALE hpLen
    have ha : 4095 * (rlPDen * (V_SCALE * pLen)) = V_SCALE * (4095 * rlPDen * pLen) := by ac_rfl
    have hb : V_SCALE * (4095 * t * rlPNum * P + 4096 * rlPDen * 22 * 2 ^ (k - 1)) =
        4095 * (t * rlPNum * V_SCALE * P) + 4096 * rlPDen * 22 * 2 ^ (k - 1) * V_SCALE := by
      rw [Nat.mul_add]; congr 1 <;> ac_rfl
    have hc : (t * rlPNum * V_SCALE + rlPDen) * N + rlPDen * (cTail - 1) * N =
        (t * rlPNum * V_SCALE + rlPDen * cTail) * N := by
      rw [← Nat.add_mul, Nat.add_assoc]
      have hrl_add : rlPDen + rlPDen * (cTail - 1) = rlPDen * cTail := by
        calc rlPDen + rlPDen * (cTail - 1) = rlPDen * 1 + rlPDen * (cTail - 1) := by rw [Nat.mul_one]
          _ = rlPDen * (1 + (cTail - 1)) := (Nat.mul_add _ _ _).symm
          _ = rlPDen * cTail := by rw [show 1 + (cTail - 1) = cTail by omega]
      rw [hrl_add]
    rw [← hc, Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left hsum4095 h4095

theorem unbounded_fnet_cost {V : Array Nat} {N P b sLen fLen : Nat}
    (hN80 : L80 < N) (hP_le : P ≤ N + 2 ^ 20) (hb43 : b ≤ 43)
    (hsB : V_SCALE * sLen ≤ V[b]! * 2 ^ b)
    (hfLen : fLen ≤ ((P + 2 ^ b - 1) / 2 ^ b) * (sLen + 2 * (b * 2 ^ b + 1))) :
    let cFin := (fin0RateScaled V b * (2 ^ 36 + 1) + 2 ^ 36 - 1) / 2 ^ 36
    V_SCALE * fLen ≤ cFin * N := by
  intro cFin
  let L_blk := 2 ^ b
  have hLpos : 0 < L_blk := Nat.pow_pos (by omega)
  have hL43 : L_blk ≤ 2 ^ 43 := Nat.pow_le_pow_right (by omega) hb43
  have hB_le : ((P + L_blk - 1) / L_blk) * L_blk ≤ N + 2 ^ 44 := by
    have hd := Nat.div_mul_le_self (P + L_blk - 1) L_blk
    have h244 : 2 ^ 20 + 2 ^ 43 ≤ 2 ^ 44 := by decide
    omega
  have hB36 : 2 ^ 36 * (((P + L_blk - 1) / L_blk) * L_blk) ≤ (2 ^ 36 + 1) * N := by
    have h1 := Nat.mul_le_mul_left (2 ^ 36) hB_le; rw [Nat.mul_add] at h1
    have h2 : 2 ^ 36 * 2 ^ 44 = L80 := by unfold L80; rw [← Nat.pow_add]
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hblk : V_SCALE * (sLen + 2 * (b * L_blk + 1)) ≤ fin0RateScaled V b * L_blk := by
    have h1 : V_SCALE * (sLen + 2 * (b * L_blk + 1)) ≤ V[b]! * L_blk + V_SCALE * (2 * (b * L_blk + 1)) := by
      rw [Nat.mul_add]; exact Nat.add_le_add_right hsB _
    exact Nat.le_trans h1 (ceil_div_mul_ge _ L_blk hLpos)
  have hf1 : V_SCALE * fLen ≤ fin0RateScaled V b * (((P + L_blk - 1) / L_blk) * L_blk) := by
    have h1 := Nat.mul_le_mul_left V_SCALE hfLen
    have h2 : V_SCALE * (((P + L_blk - 1) / L_blk) * (sLen + 2 * (b * L_blk + 1))) =
        ((P + L_blk - 1) / L_blk) * (V_SCALE * (sLen + 2 * (b * L_blk + 1))) := by ac_rfl
    have h3 := Nat.mul_le_mul_left ((P + L_blk - 1) / L_blk) hblk
    have h4 : ((P + L_blk - 1) / L_blk) * (fin0RateScaled V b * L_blk) =
        fin0RateScaled V b * (((P + L_blk - 1) / L_blk) * L_blk) := by ac_rfl
    dsimp only [L_blk] at h2 h3 h4 ⊢; omega
  have hcF := ceil_div_mul_ge (fin0RateScaled V b * (2 ^ 36 + 1)) (2 ^ 36) (by decide)
  have h236 : 2 ^ 36 * (V_SCALE * fLen) ≤ 2 ^ 36 * (cFin * N) := by
    have ha := Nat.mul_le_mul_left (2 ^ 36) hf1
    have hb : 2 ^ 36 * (fin0RateScaled V b * (((P + L_blk - 1) / L_blk) * L_blk)) =
        fin0RateScaled V b * (2 ^ 36 * (((P + L_blk - 1) / L_blk) * L_blk)) := by ac_rfl
    have hc := Nat.mul_le_mul_left (fin0RateScaled V b) hB36
    have hd : fin0RateScaled V b * ((2 ^ 36 + 1) * N) = (fin0RateScaled V b * (2 ^ 36 + 1)) * N := by ac_rfl
    have he := Nat.mul_le_mul_right N hcF
    have hf : cFin * 2 ^ 36 * N = 2 ^ 36 * (cFin * N) := by ac_rfl
    dsimp only [cFin] at hcF he hf ⊢; omega
  exact Nat.le_of_mul_le_mul_left h236 (by decide)

end ReserveLiftUnboundedHelp

end
