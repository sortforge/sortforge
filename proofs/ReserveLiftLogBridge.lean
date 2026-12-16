module

public import ReserveLiftOpeningWords
public import ReserveLiftLaneBridge
public import ReserveLiftLog44

/-!
# `ReserveLiftLogBridge`: `logRatio44` to `QReal` Inequality Combinators

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Bridges 44-bit outward-rounded integer logarithms (`ReserveLiftLog44.logRatio44`) into the
`QReal`/`DarbouxLog.ln` inequalities required by opening, auxiliary-lane, lane-table, and
final `N * log₂ N` rate bounds.
-/

@[expose] public section

namespace ReserveLiftLogBridge

open DarbouxLog SubtreeBudgetLog ReserveLiftOpeningWords
open ReserveLiftLaneCert ReserveLiftLaneBridge ReserveLiftLog44

def D50 : Nat := 2 ^ 50

/-! ### Section 1: Basic `logRatio44` / `QReal` Bridges -/

theorem rat_div_one (x : Rat) : x / 1 = x := by
  rw [Rat.div_def]; have h1 : (1 : Rat)⁻¹ = 1 := by
    have := Rat.mul_inv_cancel (1 : Rat) (by grind); rwa [Rat.one_mul] at this
  rw [h1, Rat.mul_one]

theorem logRatio44_nat_upper {n : Nat} (hn : 0 < n) :
    ln (n : Rat) ≤ QReal.ofRat (((logRatio44 n 1).2 : Rat) / (U44 : Rat)) := by
  have h := (logRatio44_sound hn (by decide : 0 < 1)).2
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, rat_div_one] at h

theorem logRatio44_nat_lower {n : Nat} (hn : 0 < n) :
    QReal.ofRat (((logRatio44 n 1).1 : Rat) / (U44 : Rat)) ≤ ln (n : Rat) := by
  have h := (logRatio44_sound hn (by decide : 0 < 1)).1
  rwa [show ((1 : Nat) : Rat) = 1 from rfl, rat_div_one] at h

theorem rat_inv_mul_pair {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hmul : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ ha, Rat.mul_inv_cancel _ hb]
      _ = 1 := Rat.one_mul 1
  have hab : a * b ≠ 0 := by grind
  have := congrArg (fun x => (a * b)⁻¹ * x) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at this
  exact this.symm

theorem runEntropy_le_logRatio44 (i : Nat) :
    runEntropy i ≤ QReal.ofRat (((logRatio44 (2 ^ i + 1) 1).2 : Rat) / ((U44 * 2 ^ i : Nat) : Rat)) := by
  unfold runEntropy
  have hln := logRatio44_nat_upper (Nat.succ_pos (2 ^ i))
  have h2pos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hsm := QReal.smul_le_smul_of_nonneg (rat_div_nonneg (by grind : (0 : Rat) ≤ 1)
    (rat_natCast_pos h2pos)) hln
  rw [← qreal_ofRat_mul] at hsm
  have h2 : ((2 ^ i : Nat) : Rat) ≠ 0 := by have := rat_natCast_pos h2pos; grind
  have hu : (U44 : Rat) ≠ 0 := by have := rat_natCast_pos (by decide : 0 < U44); grind
  have heq : (1 / ((2 ^ i : Nat) : Rat)) * (((logRatio44 (2 ^ i + 1) 1).2 : Rat) / (U44 : Rat)) =
      ((logRatio44 (2 ^ i + 1) 1).2 : Rat) / ((U44 * 2 ^ i : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, rat_inv_mul_pair hu h2]; grind
  rwa [heq] at hsm

theorem not_le_sub_of_bounds {a b c : Rat} {X Y : QReal}
    (hX : X ≤ QReal.ofRat b) (hY : Y ≤ QReal.ofRat c) (hlt : c < a - b) :
    ¬ (QReal.ofRat a - X ≤ Y) := by
  intro hle
  have h1 : QReal.ofRat (a - b) ≤ QReal.ofRat a - X := by
    rw [QReal.ofRat_sub]; exact qreal_sub_le_sub (QReal.le_refl _) hX
  have h2 := QReal.ofRat_le_ofRat.mp (QReal.le_trans h1 (QReal.le_trans hle hY))
  grind

theorem not_le_add_of_bounds {a b c : Rat} {X Y : QReal}
    (hX : X ≤ QReal.ofRat b) (hY : Y ≤ QReal.ofRat c) (hlt : b + c < a) :
    ¬ (QReal.ofRat a ≤ X + Y) := by
  intro hle
  have h1 := QReal.le_trans hle (QReal.add_le_add hX hY)
  rw [← QReal.ofRat_add] at h1
  have h2 := QReal.ofRat_le_ofRat.mp h1
  grind

theorem ratio_bound_of_logRatio44 {L N len rateNum rateDen cNum cDen : Nat}
    (hL2 : 2 ≤ L) (hLN : L ≤ N) (hrDen : 0 < rateDen)
    (hlen : rateDen * len ≤ rateNum * N)
    (hchk : ((cDen * rateNum : Nat) : Int) * (ln2_44.2 : Int) ≤
            ((cNum * rateDen : Nat) : Int) * (logRatio44 L 1).1) :
    ((cDen * len : Nat) : Rat) • ln 2 ≤ ((cNum * N : Nat) : Rat) • ln (N : Rat) := by
  have hln2 := ln2_44_sound.2
  have hlnL := QReal.le_trans (logRatio44_nat_lower (by omega : 0 < L))
    (ln_mono (rat_natCast_pos (by omega : 0 < L)) (Rat.natCast_le_natCast.mpr hLN))
  have hUpos : (0 : Rat) < (U44 : Rat) := rat_natCast_pos (by decide)
  have hrpos : (0 : Rat) < (rateDen : Rat) := rat_natCast_pos hrDen
  have hstep1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (cDen * len)) hln2
  rw [← qreal_ofRat_mul] at hstep1
  have hstep2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (cNum * N)) hlnL
  rw [← qreal_ofRat_mul] at hstep2
  refine QReal.le_trans hstep1 (QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hstep2)
  have hlenR : (rateDen : Rat) * (len : Rat) ≤ (rateNum : Rat) * (N : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr hlen
  have hchkR : ((cDen * rateNum : Nat) : Rat) * (ln2_44.2 : Rat) ≤
      ((cNum * rateDen : Nat) : Rat) * ((logRatio44 L 1).1 : Rat) := by
    have h1 := Rat.intCast_le_intCast.mpr hchk
    simpa [Rat.intCast_mul, Rat.intCast_natCast] using h1
  have hprod : ((cDen * len : Nat) : Rat) * (ln2_44.2 : Rat) * (rateDen : Rat) ≤
      ((cNum * N : Nat) : Rat) * ((logRatio44 L 1).1 : Rat) * (rateDen : Rat) := by
    have hB := Rat.mul_le_mul_of_nonneg_left hlenR
      (rat_mul_nonneg (rat_natCast_nonneg cDen) (rat_natCast_nonneg ln2_44.2))
    have hD := rat_mul_le_mul_of_nonneg_right hchkR (rat_natCast_nonneg N)
    simp only [Rat.natCast_mul] at hD ⊢; grind
  have hmul_c := rat_div_le_div_of_pos_right hprod hrpos
  rw [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at hmul_c
  have hdiv := rat_div_le_div_of_pos_right hmul_c hUpos
  rwa [rat_mul_div_assoc, rat_mul_div_assoc] at hdiv

/-! ### Section 2: Shared Linear-Rate Combinator & Opening/Table/Aux Bridges -/

theorem rat_rate_lt_of_int {L P i : Nat} {numA denA I_hi rhsNum : Int}
    (hLP : L ≤ P) (hden : 0 < denA)
    (hrate : 0 < numA * ((U44 * 2 ^ i : Nat) : Int) - I_hi * denA)
    (hcond : rhsNum * denA * ((2 ^ i : Nat) : Int) <
      (L : Int) * (numA * ((U44 * 2 ^ i : Nat) : Int) - I_hi * denA)) :
    (rhsNum : Rat) / (U44 : Rat) <
      (P : Rat) * ((numA : Rat) / (denA : Rat)) -
      (P : Rat) * ((I_hi : Rat) / ((U44 * 2 ^ i : Nat) : Rat)) := by
  have hPge := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hLP) (Int.le_of_lt hrate)
  have hltI := Int.lt_of_lt_of_le hcond hPge
  have hltR := Rat.intCast_lt_intCast.mpr hltI
  simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast] at hltR
  have hUpos : (0 : Rat) < (U44 : Rat) := rat_natCast_pos (by decide)
  have h2pos : (0 : Rat) < ((2 ^ i : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
  have hdenR : (0 : Rat) < (denA : Rat) := by have := Rat.intCast_lt_intCast.mpr hden; simpa using this
  have hDpos : (0 : Rat) < (denA : Rat) * ((U44 * 2 ^ i : Nat) : Rat) :=
    rat_mul_pos hdenR (rat_natCast_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))
  have hdiv := Rat.mul_lt_mul_of_pos_right hltR (rat_inv_pos hDpos)
  have hu0 : (U44 : Rat) ≠ 0 := by grind
  have hd0 : (denA : Rat) ≠ 0 := by grind
  have hU2 : ((U44 * 2 ^ i : Nat) : Rat) ≠ 0 := by rw [Rat.natCast_mul]; grind
  have hinv := rat_inv_mul_pair hd0 hU2
  have hL : (rhsNum : Rat) * (denA : Rat) * ((2 ^ i : Nat) : Rat) * ((denA : Rat) * ((U44 * 2 ^ i : Nat) : Rat))⁻¹ =
      (rhsNum : Rat) / (U44 : Rat) := by
    rw [hinv, Rat.div_def, Rat.natCast_mul, rat_inv_mul_pair hu0 (by grind : ((2 ^ i : Nat) : Rat) ≠ 0)]
    calc _ = (rhsNum : Rat) * (U44 : Rat)⁻¹ * ((denA : Rat) * (denA : Rat)⁻¹) * (((2 ^ i : Nat) : Rat) * ((2 ^ i : Nat) : Rat)⁻¹) := by grind
      _ = (rhsNum : Rat) * (U44 : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hd0, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.mul_one]
  have hR : (P : Rat) * ((numA : Rat) * ((U44 * 2 ^ i : Nat) : Rat) - (I_hi : Rat) * (denA : Rat)) *
      ((denA : Rat) * ((U44 * 2 ^ i : Nat) : Rat))⁻¹ =
      (P : Rat) * ((numA : Rat) / (denA : Rat)) - (P : Rat) * ((I_hi : Rat) / ((U44 * 2 ^ i : Nat) : Rat)) := by
    rw [hinv, Rat.div_def, Rat.div_def]
    have ht1 : (P : Rat) * ((numA : Rat) * ((U44 * 2 ^ i : Nat) : Rat)) * ((denA : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) =
        (P : Rat) * ((numA : Rat) * (denA : Rat)⁻¹) := by
      calc _ = (P : Rat) * ((numA : Rat) * (denA : Rat)⁻¹) * (((U44 * 2 ^ i : Nat) : Rat) * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) := by grind
        _ = _ := by rw [Rat.mul_inv_cancel _ hU2, Rat.mul_one]
    have ht2 : (P : Rat) * ((I_hi : Rat) * (denA : Rat)) * ((denA : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) =
        (P : Rat) * ((I_hi : Rat) * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) := by
      calc _ = (P : Rat) * ((I_hi : Rat) * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) * ((denA : Rat) * (denA : Rat)⁻¹) := by grind
        _ = _ := by rw [Rat.mul_inv_cancel _ hd0, Rat.mul_one]
    have hdist : (P : Rat) * ((numA : Rat) * ((U44 * 2 ^ i : Nat) : Rat) - (I_hi : Rat) * (denA : Rat)) *
        ((denA : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) =
        (P : Rat) * ((numA : Rat) * ((U44 * 2 ^ i : Nat) : Rat)) * ((denA : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) -
        (P : Rat) * ((I_hi : Rat) * (denA : Rat)) * ((denA : Rat)⁻¹ * ((U44 * 2 ^ i : Nat) : Rat)⁻¹) := by grind
    rw [hdist, ht1, ht2]
  rwa [hL, hR] at hdiv

theorem global_open_cond {L P P_U i dNum dDen : Nat}
    (hLP : L ≤ P) (hPU : P ≤ P_U) (hdDen : 0 < dDen)
    (hrate : 0 < 8 * (dNum : Int) * (dNum : Int) * ((U44 * 2 ^ i : Nat) : Int) -
      (logRatio44 (2 ^ i + 1) 1).2 * (dDen : Int) * (dDen : Int))
    (hcond : (logRatio44 (4 * (P_U + 1)) 1).2 * (dDen : Int) * (dDen : Int) * ((2 ^ i : Nat) : Int) <
      (L : Int) * (8 * (dNum : Int) * (dNum : Int) * ((U44 * 2 ^ i : Nat) : Int) -
        (logRatio44 (2 ^ i + 1) 1).2 * (dDen : Int) * (dDen : Int))) :
    ¬ (QReal.ofRat (8 * (P : Rat) * ((dNum : Rat) / (dDen : Rat)) ^ 2) - (P : Rat) • runEntropy i ≤
      ln ((4 * (P + 1) : Nat) : Rat)) := by
  have hX : (P : Rat) • runEntropy i ≤ QReal.ofRat ((P : Rat) * (((logRatio44 (2 ^ i + 1) 1).2 : Rat) / ((U44 * 2 ^ i : Nat) : Rat))) := by
    rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg P) (runEntropy_le_logRatio44 i)
  have hY : ln ((4 * (P + 1) : Nat) : Rat) ≤ QReal.ofRat (((logRatio44 (4 * (P_U + 1)) 1).2 : Rat) / (U44 : Rat)) :=
    QReal.le_trans (ln_mono (rat_natCast_pos (by omega)) (Rat.natCast_le_natCast.mpr (by omega)))
      (logRatio44_nat_upper (by omega))
  refine not_le_sub_of_bounds hX hY ?_
  have hden : (0 : Int) < (dDen : Int) * (dDen : Int) := by
    have : 0 < dDen * dDen := Nat.mul_pos hdDen hdDen
    have hcast : ((dDen * dDen : Nat) : Int) = (dDen : Int) * (dDen : Int) := Int.natCast_mul _ _
    omega
  have hlt := rat_rate_lt_of_int (numA := 8 * (dNum : Int) * (dNum : Int)) (denA := (dDen : Int) * (dDen : Int))
    (I_hi := (logRatio44 (2 ^ i + 1) 1).2) (rhsNum := (logRatio44 (4 * (P_U + 1)) 1).2)
    hLP hden (by rw [Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2)] at hrate; exact hrate)
    (by rw [Int.mul_assoc ((logRatio44 (4 * (P_U + 1)) 1).2), Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2)] at hcond; exact hcond)
  have hd0 : (dDen : Rat) ≠ 0 := by have := rat_natCast_pos hdDen; grind
  have heq : (P : Rat) * (((8 * (dNum : Int) * (dNum : Int) : Int) : Rat) / (((dDen : Int) * (dDen : Int) : Int) : Rat)) =
      8 * (P : Rat) * ((dNum : Rat) / (dDen : Rat)) ^ 2 := by
    simp only [Rat.intCast_mul, Rat.intCast_natCast]
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul, Rat.div_def, Rat.div_def, rat_inv_mul_pair hd0 hd0]; grind
  rwa [heq] at hlt

private theorem tbl_arg_le {P P_U d sNum sDen : Nat} (hPU : P ≤ P_U) (hsDen : 0 < sDen) :
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    (((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat)) ≤
      ((315 * 8 * sNum * P_U * laneMaxB1 d : Nat) : Rat) / ((sDen * D50 : Nat) : Rat) := by
  intro σ
  have hD50 : 0 < D50 := by decide
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  rw [show ((laneM : Rat) + 1) = (315 : Rat) by change ((314 : Nat) : Rat) + 1 = (315 : Rat); grind]
  dsimp only [σ]; simp only [Rat.natCast_mul]
  rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0]
  have hnn1 : 0 ≤ (315 : Rat) * 8 * (sNum : Rat) := rat_mul_nonneg (by grind) (rat_natCast_nonneg sNum)
  have hnn2 : 0 ≤ (sDen : Rat)⁻¹ * (D50 : Rat)⁻¹ :=
    rat_mul_nonneg (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos hsDen))) (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos hD50)))
  have hnn : 0 ≤ (315 : Rat) * 8 * (sNum : Rat) * (sDen : Rat)⁻¹ * (D50 : Rat)⁻¹ * (laneMaxB1 d : Rat) := by
    have := rat_mul_nonneg (rat_mul_nonneg hnn1 hnn2) (rat_natCast_nonneg (laneMaxB1 d)); grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hPU) hnn; grind

theorem global_tbl_cond {L P P_U i d sNum sDen : Nat}
    (hLP : L ≤ P) (hPU : P ≤ P_U) (hsNum : 0 < sNum) (hsDen : 0 < sDen)
    (hPpos : 0 < P) (hmb1 : 0 < laneMaxB1 d)
    (hrate : 0 < (sNum : Int) * (laneH : Int) * ((U44 * 2 ^ i : Nat) : Int) -
      (logRatio44 (2 ^ i + 1) 1).2 * (sDen : Int) * (D50 : Int))
    (hcond : (d : Int) * ((logRatio44 (315 * 8 * sNum * P_U * laneMaxB1 d) (sDen * D50)).2 + 24 * (U44 : Int)) *
        (sDen : Int) * (D50 : Int) * ((2 ^ i : Nat) : Int) <
      (L : Int) * ((sNum : Int) * (laneH : Int) * ((U44 * 2 ^ i : Nat) : Int) -
        (logRatio44 (2 ^ i + 1) 1).2 * (sDen : Int) * (D50 : Int))) :
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    ¬ (QReal.ofRat (σ * (laneH : Rat)) - (P : Rat) • runEntropy i ≤
      (d : Rat) • (ln (((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat)) + QReal.ofRat 24)) := by
  intro σ
  let lnT := (logRatio44 (315 * 8 * sNum * P_U * laneMaxB1 d) (sDen * D50)).2
  have hD50 : 0 < D50 := by decide
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  have hu0 : (U44 : Rat) ≠ 0 := by have := rat_natCast_pos (by decide : 0 < U44); grind
  have hσ_pos : 0 < σ := rat_div_pos (rat_mul_pos (rat_div_pos (rat_natCast_pos hsNum) (rat_natCast_pos hsDen)) (rat_natCast_pos hPpos)) (rat_natCast_pos hD50)
  have hX : (P : Rat) • runEntropy i ≤ QReal.ofRat ((P : Rat) * (((logRatio44 (2 ^ i + 1) 1).2 : Rat) / ((U44 * 2 ^ i : Nat) : Rat))) := by
    rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg P) (runEntropy_le_logRatio44 i)
  have harg_pos : 0 < ((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat) :=
    rat_mul_pos (rat_mul_pos (rat_mul_pos (by change (0 : Rat) < ((314 : Nat) : Rat) + 1; grind) (by grind)) hσ_pos) (rat_natCast_pos hmb1)
  have hnum_pos : 0 < 315 * 8 * sNum * P_U * laneMaxB1 d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 315 * 8) hsNum) (by omega)) hmb1
  have hY : (d : Rat) • (ln (((laneM : Rat) + 1) * 8 * σ * (laneMaxB1 d : Rat)) + QReal.ofRat 24) ≤
      QReal.ofRat ((((d : Int) * (lnT + 24 * (U44 : Int)) : Int) : Rat) / (U44 : Rat)) := by
    have hlnT_bnd := (logRatio44_sound hnum_pos (Nat.mul_pos hsDen hD50)).2
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg d)
      (QReal.add_le_add (QReal.le_trans (ln_mono harg_pos (tbl_arg_le hPU hsDen)) hlnT_bnd) (QReal.le_refl (QReal.ofRat 24)))
    rw [← QReal.ofRat_add, ← qreal_ofRat_mul] at h1
    have heq : (d : Rat) * ((lnT : Rat) / (U44 : Rat) + 24) =
        (((d : Int) * (lnT + 24 * (U44 : Int)) : Int) : Rat) / (U44 : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast]; rw [Rat.div_def, Rat.div_def]
      calc _ = (d : Rat) * ((lnT : Rat) * (U44 : Rat)⁻¹ + 24 * ((U44 : Rat) * (U44 : Rat)⁻¹)) := by rw [Rat.mul_inv_cancel _ hu0, Rat.mul_one]
        _ = _ := by grind
    rwa [heq] at h1
  refine not_le_sub_of_bounds hX hY ?_
  have hden : (0 : Int) < (sDen : Int) * (D50 : Int) := by
    have : 0 < sDen * D50 := Nat.mul_pos hsDen hD50
    have hcast : ((sDen * D50 : Nat) : Int) = (sDen : Int) * (D50 : Int) := Int.natCast_mul _ _
    omega
  have hlt := rat_rate_lt_of_int (numA := (sNum : Int) * (laneH : Int)) (denA := (sDen : Int) * (D50 : Int))
    (I_hi := (logRatio44 (2 ^ i + 1) 1).2) (rhsNum := (d : Int) * (lnT + 24 * (U44 : Int)))
    hLP hden (by rw [Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2)] at hrate; exact hrate)
    (by rw [Int.mul_assoc ((d : Int) * _), Int.mul_assoc ((logRatio44 (2 ^ i + 1) 1).2)] at hcond; exact hcond)
  have heq : (P : Rat) * ((((sNum : Int) * (laneH : Int) : Int) : Rat) / (((sDen : Int) * (D50 : Int) : Int) : Rat)) =
      σ * (laneH : Rat) := by
    dsimp only [σ]; simp only [Rat.intCast_mul, Rat.intCast_natCast]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0]; grind
  rwa [heq] at hlt

theorem global_aux_cond {L P i d q sNum sDen : Nat}
    (hLP : L ≤ P) (hsDen : 0 < sDen)
    (hrate : 0 < 31 * (sNum : Int) * (laneAd d : Int) * ((U44 * 2 ^ i : Nat) : Int) -
      (logRatio44 (2 ^ i + 1) 1).2 * 100000 * (sDen : Int) * (D50 : Int))
    (hcond : (logRatio44 (4 * max 1 q) 1).2 * 100000 * (sDen : Int) * (D50 : Int) * ((2 ^ i : Nat) : Int) <
      (L : Int) * (31 * (sNum : Int) * (laneAd d : Int) * ((U44 * 2 ^ i : Nat) : Int) -
        (logRatio44 (2 ^ i + 1) 1).2 * 100000 * (sDen : Int) * (D50 : Int))) :
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    ¬ (QReal.ofRat ((31 / 100000 : Rat) * (σ * (laneAd d : Rat))) ≤
      (P : Rat) • runEntropy i + ln ((4 * max 1 q : Nat) : Rat)) := by
  intro σ
  have hD50 : 0 < D50 := by decide
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  have hX : (P : Rat) • runEntropy i ≤ QReal.ofRat ((P : Rat) * (((logRatio44 (2 ^ i + 1) 1).2 : Rat) / ((U44 * 2 ^ i : Nat) : Rat))) := by
    rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg P) (runEntropy_le_logRatio44 i)
  have hY : ln ((4 * max 1 q : Nat) : Rat) ≤ QReal.ofRat (((logRatio44 (4 * max 1 q) 1).2 : Rat) / (U44 : Rat)) :=
    logRatio44_nat_upper (Nat.mul_pos (by decide) (by omega))
  refine not_le_add_of_bounds hX hY ?_
  have hden : (0 : Int) < 100000 * (sDen : Int) * (D50 : Int) := by
    have : 0 < 100000 * sDen * D50 := Nat.mul_pos (Nat.mul_pos (by decide) hsDen) hD50
    have hcast : ((100000 * sDen * D50 : Nat) : Int) = 100000 * (sDen : Int) * (D50 : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul]; rfl
    omega
  have hlt := rat_rate_lt_of_int (i := i) (numA := 31 * (sNum : Int) * (laneAd d : Int))
    (denA := 100000 * (sDen : Int) * (D50 : Int)) (I_hi := (logRatio44 (2 ^ i + 1) 1).2)
    (rhsNum := (logRatio44 (4 * max 1 q) 1).2) hLP hden
    (by have : (logRatio44 (2 ^ i + 1) 1).2 * 100000 * (sDen : Int) * (D50 : Int) =
          (logRatio44 (2 ^ i + 1) 1).2 * (100000 * (sDen : Int) * (D50 : Int)) := by ac_rfl
        omega)
    (by have h1 : (logRatio44 (4 * max 1 q) 1).2 * 100000 * (sDen : Int) * (D50 : Int) * ((2 ^ i : Nat) : Int) =
          (logRatio44 (4 * max 1 q) 1).2 * (100000 * (sDen : Int) * (D50 : Int)) * ((2 ^ i : Nat) : Int) := by ac_rfl
        have h2 : (logRatio44 (2 ^ i + 1) 1).2 * 100000 * (sDen : Int) * (D50 : Int) =
          (logRatio44 (2 ^ i + 1) 1).2 * (100000 * (sDen : Int) * (D50 : Int)) := by ac_rfl
        rw [← h1, ← h2]; exact hcond)
  have heq : (P : Rat) * (((31 * (sNum : Int) * (laneAd d : Int) : Int) : Rat) / (((100000 * (sDen : Int) * (D50 : Int) : Int) : Rat))) =
      (31 / 100000 : Rat) * (σ * (laneAd d : Rat)) := by
    dsimp only [σ]; simp only [Rat.intCast_mul, Rat.intCast_natCast,
      show ((31 : Int) : Rat) = (31 : Rat) from rfl, show ((100000 : Int) : Rat) = (100000 : Rat) from rfl]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def,
        rat_inv_mul_pair (by grind : (100000 : Rat) * (sDen : Rat) ≠ 0) hD0,
        rat_inv_mul_pair (by grind : (100000 : Rat) ≠ 0) hs0]; grind
  rw [heq] at hlt; grind

end ReserveLiftLogBridge

end
