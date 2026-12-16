module

public import ReserveLiftLog44Core

/-!
# `ReserveLiftLog44`: 44-Bit Outward-Rounded `logRatio44` and `expUp44`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Re-exports `ReserveLiftLog44Core` (`U44`, `UE64`, `A_DEN`, `V_DEN`, `logUnit44`, `ln2_44`,
`logUnitTight44`) and proves exact soundness for arbitrary positive rational ratios
(`logRatio44_sound`) and 20-squaring upward exponentials (`expUp44_sound`).
-/

@[expose] public section

namespace ReserveLiftLog44

open DarbouxLog SubtreeBudgetLog ReserveLiftAtanh44

def logRatioGe44 (num den : Nat) : Int × Int :=
  let k := (num / den).log2
  let d := den * (2 ^ k)
  let p := logUnitTight44 num d
  ((k : Int) * (ln2_44.1 : Int) + p.1, (k : Int) * (ln2_44.2 : Int) + p.2)

def logRatio44 (num den : Nat) : Int × Int :=
  if den ≤ num then logRatioGe44 num den
  else
    let p := logRatioGe44 den num
    (-p.2, -p.1)

def expSq (U : Nat) : Nat → Nat → Nat
  | 0, e => e
  | k + 1, e => expSq U k ((e * e + U - 1) / U)

def expSq64 (k e : Nat) : Nat := expSq UE64 k e

def expUp44 (tNum tDen : Nat) : Nat :=
  let d2 := 2 * tDen * (1 <<< 20)
  let e0 := (UE64 * (d2 + tNum) + (d2 - tNum) - 1) / (d2 - tNum)
  (expSq UE64 20 e0 + (1 <<< 20) - 1) >>> 20

private theorem ratio_pow2_split {num den k : Nat} (hden : 0 < den) :
    (num : Rat) / (den : Rat) = (2 : Rat) ^ k * ((num : Rat) / ((den * 2 ^ k : Nat) : Rat)) := by
  rw [Rat.natCast_mul, Rat.natCast_pow, show ((2 : Nat) : Rat) = (2 : Rat) from rfl,
      Rat.div_def, Rat.div_def]
  have h2k : (2 : Rat) ^ k ≠ 0 := by have := rat_pow_pos (by grind : (0 : Rat) < 2) k; grind
  have hd0 : (den : Rat) ≠ 0 := by have := rat_natCast_pos hden; grind
  have hmul : ((den : Rat) * (2 : Rat) ^ k) * ((den : Rat)⁻¹ * ((2 : Rat) ^ k)⁻¹) = 1 := by
    calc ((den : Rat) * (2 : Rat) ^ k) * ((den : Rat)⁻¹ * ((2 : Rat) ^ k)⁻¹)
        = ((den : Rat) * (den : Rat)⁻¹) * ((2 : Rat) ^ k * ((2 : Rat) ^ k)⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hd0, Rat.mul_inv_cancel _ h2k]
      _ = 1 := by grind
  have hinv : ((den : Rat) * (2 : Rat) ^ k)⁻¹ = (den : Rat)⁻¹ * ((2 : Rat) ^ k)⁻¹ := by
    have hne : (den : Rat) * (2 : Rat) ^ k ≠ 0 := by
      have := rat_mul_pos (rat_natCast_pos hden) (rat_pow_pos (by grind : (0 : Rat) < 2) k); grind
    have := congrArg (fun x => ((den : Rat) * (2 : Rat) ^ k)⁻¹ * x) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at this
    exact this.symm
  rw [hinv]
  calc (num : Rat) * (den : Rat)⁻¹
      = (num : Rat) * (den : Rat)⁻¹ * ((2 : Rat) ^ k * ((2 : Rat) ^ k)⁻¹) := by
          rw [Rat.mul_inv_cancel _ h2k, Rat.mul_one]
    _ = (2 : Rat) ^ k * ((num : Rat) * ((den : Rat)⁻¹ * ((2 : Rat) ^ k)⁻¹)) := by grind

private theorem logRatioGe44_sound {num den : Nat} (hden : 0 < den) (hle : den ≤ num) :
    QReal.ofRat (((logRatioGe44 num den).1 : Rat) / (U44 : Rat)) ≤ ln ((num : Rat) / (den : Rat)) ∧
    ln ((num : Rat) / (den : Rat)) ≤ QReal.ofRat (((logRatioGe44 num den).2 : Rat) / (U44 : Rat)) := by
  let q := num / den
  have hq : q ≠ 0 := by have := Nat.div_pos hle hden; omega
  let k := q.log2
  let d := den * (2 ^ k)
  have hd : 0 < d := Nat.mul_pos hden (Nat.pow_pos (by decide))
  have hdn : d ≤ num :=
    Nat.le_trans (Nat.mul_le_mul_left den (Nat.log2_self_le hq))
      (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self num den)
  have hn2 : num ≤ 2 * d := by
    have hlt : q < 2 ^ (k + 1) := Nat.lt_log2_self
    have hmod := Nat.div_add_mod num den
    have hmlt := Nat.mod_lt num hden
    have hq1 : num < den * (q + 1) := by
      have : den * q + num % den = num := hmod
      have : den * (q + 1) = den * q + den := Nat.mul_succ den q
      omega
    have hq2 : den * (q + 1) ≤ den * 2 ^ (k + 1) := Nat.mul_le_mul_left den hlt
    have hpow : den * 2 ^ (k + 1) = 2 * d := by
      show den * 2 ^ (k + 1) = 2 * (den * 2 ^ k)
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (den * 2 ^ k) 2]
    omega
  have hp := logUnitTight44_sound hd hdn hn2
  have hln2 := ln2_44_sound
  have hid : ln ((num : Rat) / (den : Rat)) = (k : Rat) • ln 2 + ln ((num : Rat) / (d : Rat)) := by
    rw [ratio_pow2_split (k := k) hden,
        ln_mul (rat_pow_pos (by grind) k) (rat_div_pos (rat_natCast_pos (by omega)) (rat_natCast_pos hd)),
        ln_pow (by grind) k]
  rw [hid]
  have h1 := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg k) hln2.1) hp.1
  have h2 := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg k) hln2.2) hp.2
  rw [← qreal_ofRat_mul, ← QReal.ofRat_add] at h1 h2
  have heq1 : (((logRatioGe44 num den).1 : Rat) / (U44 : Rat)) =
      (k : Rat) * ((ln2_44.1 : Rat) / (U44 : Rat)) + ((logUnitTight44 num d).1 : Rat) / (U44 : Rat) := by
    unfold logRatioGe44; dsimp only [q, k, d]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
        Rat.div_def, Rat.div_def, Rat.div_def]; grind
  have heq2 : (((logRatioGe44 num den).2 : Rat) / (U44 : Rat)) =
      (k : Rat) * ((ln2_44.2 : Rat) / (U44 : Rat)) + ((logUnitTight44 num d).2 : Rat) / (U44 : Rat) := by
    unfold logRatioGe44; dsimp only [q, k, d]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast,
        Rat.div_def, Rat.div_def, Rat.div_def]; grind
  exact ⟨by rwa [heq1], by rwa [heq2]⟩

theorem logRatio44_sound {num den : Nat} (hnum : 0 < num) (hden : 0 < den) :
    QReal.ofRat (((logRatio44 num den).1 : Rat) / (U44 : Rat)) ≤ ln ((num : Rat) / (den : Rat)) ∧
    ln ((num : Rat) / (den : Rat)) ≤ QReal.ofRat (((logRatio44 num den).2 : Rat) / (U44 : Rat)) := by
  unfold logRatio44
  split
  · rename_i hle; exact logRatioGe44_sound hden hle
  · rename_i hgt
    have hp := logRatioGe44_sound hnum (by omega : num ≤ den)
    have hinv : ln ((num : Rat) / (den : Rat)) = -ln ((den : Rat) / (num : Rat)) := by
      rw [ln_div (rat_natCast_pos hnum) (rat_natCast_pos hden),
          ln_div (rat_natCast_pos hden) (rat_natCast_pos hnum),
          QReal.sub_eq_add_neg, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg, QReal.add_comm]
    rw [hinv]
    have h1 := qreal_neg_le_neg hp.2
    have h2 := qreal_neg_le_neg hp.1
    rw [← QReal.ofRat_neg] at h1 h2
    have heq1 : (((-(logRatioGe44 den num).2 : Int) : Rat) / (U44 : Rat)) =
        -(((logRatioGe44 den num).2 : Rat) / (U44 : Rat)) := by
      rw [Rat.intCast_neg, Rat.div_def, Rat.div_def]; grind
    have heq2 : (((-(logRatioGe44 den num).1 : Int) : Rat) / (U44 : Rat)) =
        -(((logRatioGe44 den num).1 : Rat) / (U44 : Rat)) := by
      rw [Rat.intCast_neg, Rat.div_def, Rat.div_def]; grind
    exact ⟨by rwa [heq1], by rwa [heq2]⟩

private theorem sqUp_pos {U e : Nat} (hU : 0 < U) (he : 0 < e) : 0 < (e * e + U - 1) / U := by
  have h1 : 1 * U ≤ e * e + U - 1 := by have := Nat.mul_pos he he; omega
  have := Nat.div_le_div_right (c := U) h1
  rwa [Nat.mul_div_cancel _ hU] at this

private theorem expSq_pos (U : Nat) (hU : 0 < U) : ∀ k e, 0 < e → 0 < expSq U k e
  | 0, _, he => he
  | k + 1, _, he => expSq_pos U hU k _ (sqUp_pos hU he)

private theorem expSq_gt (U : Nat) (hU : 0 < U) : ∀ k e, U < e → U < expSq U k e
  | 0, _, he => he
  | k + 1, e, he => by
    unfold expSq
    refine expSq_gt U hU k _ ?_
    have h1 : (U + 1) * (U + 1) ≤ e * e := Nat.mul_le_mul he he
    have h2 : (U + 1) * U ≤ e * e + U - 1 := by
      have : (U + 1) * (U + 1) = (U + 1) * U + (U + 1) := Nat.mul_succ _ _
      omega
    have h3 : U + 1 ≤ (e * e + U - 1) / U := by
      have := Nat.div_le_div_right (c := U) h2
      rwa [Nat.mul_div_cancel _ hU] at this
    omega

private theorem rat_div_sq (x y : Rat) : (x / y) ^ 2 = (x * x) / y / y := by
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul,
      Rat.div_def, Rat.div_def, Rat.div_def]; grind

private theorem expSq_ln (U : Nat) (hU : 0 < U) (k : Nat) : ∀ (e : Nat), 0 < e →
    ((2 ^ k : Nat) : Rat) • ln ((e : Rat) / (U : Rat)) ≤
      ln ((expSq U k e : Rat) / (U : Rat)) := by
  induction k with
  | zero =>
    intro e _
    change ((1 : Nat) : Rat) • ln ((e : Rat) / (U : Rat)) ≤ ln ((e : Rat) / (U : Rat))
    rw [show ((1 : Nat) : Rat) = (1 : Rat) from rfl, QReal.one_smul]
    exact QReal.le_refl _
  | succ k ih =>
    intro e he
    have hUr : (0 : Rat) < (U : Rat) := rat_natCast_pos hU
    let e' := (e * e + U - 1) / U
    have he' : 0 < e' := sqUp_pos hU he
    have hsq : ((e : Rat) / (U : Rat)) ^ 2 ≤ (e' : Rat) / (U : Rat) := by
      have h1 := rat_le_nat_ceil_div (e * e) U hU
      have h2 := rat_div_le_div_of_pos_right h1 hUr
      rw [Rat.natCast_mul] at h2
      rwa [rat_div_sq]
    have hstep : ((2 : Nat) : Rat) • ln ((e : Rat) / (U : Rat)) ≤ ln ((e' : Rat) / (U : Rat)) := by
      rw [← ln_pow (rat_div_pos (rat_natCast_pos he) hUr) 2]
      exact ln_mono (rat_pow_pos (rat_div_pos (rat_natCast_pos he) hUr) 2) hsq
    have hmul := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ k)) hstep
    rw [QReal.smul_smul] at hmul
    have hpow : ((2 ^ (k + 1) : Nat) : Rat) = ((2 ^ k : Nat) : Rat) * ((2 : Nat) : Rat) := by
      rw [Nat.pow_succ, Rat.natCast_mul]
    rw [hpow]
    exact QReal.le_trans hmul (ih e' he')

private theorem ceil_shift20_gt {s : Nat} (hs : UE64 < s) :
    U44 < (s + (1 <<< 20) - 1) >>> 20 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hUE : UE64 = U44 * (2 ^ 20) := by decide
  have hsh : (1 <<< 20 : Nat) = 2 ^ 20 := by decide
  have h1 : (U44 + 1) * (2 ^ 20) ≤ s + (1 <<< 20) - 1 := by omega
  have h2 := Nat.div_le_div_right (c := 2 ^ 20) h1
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 20)] at h2; omega

private theorem ceil_shift20_rat {s : Nat} :
    (s : Rat) / (UE64 : Rat) ≤ (((s + (1 <<< 20) - 1) >>> 20 : Nat) : Rat) / (U44 : Rat) := by
  rw [Nat.shiftRight_eq_div_pow, show (1 <<< 20 : Nat) = 2 ^ 20 by decide]
  have hceil := rat_le_nat_ceil_div s (2 ^ 20) (by decide)
  have hdiv := rat_div_le_div_of_pos_right hceil (rat_natCast_pos (by decide : 0 < U44))
  have hUE : (UE64 : Rat) = ((2 ^ 20 : Nat) : Rat) * (U44 : Rat) := by
    rw [← Rat.natCast_mul]; congr 1
  have h20 : ((2 ^ 20 : Nat) : Rat) ≠ 0 := by
    have := rat_natCast_pos (by decide : 0 < 2 ^ 20); grind
  have h44 : (U44 : Rat) ≠ 0 := by
    have := rat_natCast_pos (by decide : 0 < U44); grind
  rw [hUE, ← rat_div_div h20 h44]; exact hdiv

theorem expUp44_gt {tNum tDen : Nat} (hnum : 0 < tNum) (_hden : 0 < tDen)
    (hlt : tNum < 2 * tDen * (1 <<< 20)) : U44 < expUp44 tNum tDen := by
  unfold expUp44
  let d2 := 2 * tDen * (1 <<< 20)
  let e0 := (UE64 * (d2 + tNum) + (d2 - tNum) - 1) / (d2 - tNum)
  have hdm : 0 < d2 - tNum := by omega
  have he0_gt : UE64 < e0 := by
    have h1 : (UE64 + 1) * (d2 - tNum) ≤ UE64 * (d2 + tNum) + (d2 - tNum) - 1 := by
      have hmul : UE64 * (d2 - tNum) + 2 * UE64 * tNum = UE64 * (d2 + tNum) := by
        have : d2 - tNum + 2 * tNum = d2 + tNum := by omega
        calc UE64 * (d2 - tNum) + 2 * UE64 * tNum = UE64 * (d2 - tNum + 2 * tNum) := by
              rw [Nat.mul_add, Nat.mul_comm 2 UE64, Nat.mul_assoc]
          _ = UE64 * (d2 + tNum) := by rw [this]
      have hU2 : 1 ≤ 2 * UE64 * tNum := by
        have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by decide : 0 < UE64)) hnum; omega
      have : (UE64 + 1) * (d2 - tNum) = UE64 * (d2 - tNum) + (d2 - tNum) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have := Nat.div_le_div_right (c := d2 - tNum) h1
    rwa [Nat.mul_div_cancel _ hdm] at this
  exact ceil_shift20_gt (expSq_gt UE64 (by decide) 20 e0 he0_gt)

theorem expUp44_ln {tNum tDen : Nat} (hden : 0 < tDen) (hlt : tNum < 2 * tDen * (1 <<< 20)) :
    QReal.ofRat ((tNum : Rat) / (tDen : Rat)) ≤ ln ((expUp44 tNum tDen : Rat) / (U44 : Rat)) := by
  unfold expUp44
  let d2 := 2 * tDen * (1 <<< 20)
  let e0 := (UE64 * (d2 + tNum) + (d2 - tNum) - 1) / (d2 - tNum)
  have hdm : 0 < d2 - tNum := by omega
  have hd2 : 0 < d2 := by omega
  have he0_pos : 0 < e0 := by
    have h1 : 1 * (d2 - tNum) ≤ UE64 * (d2 + tNum) + (d2 - tNum) - 1 := by
      have hpos := Nat.mul_pos (by decide : 0 < UE64) (Nat.add_pos_left hd2 tNum)
      omega
    have := Nat.div_le_div_right (c := d2 - tNum) h1
    rwa [Nat.mul_div_cancel _ hdm] at this
  let y : Rat := (tNum : Rat) / (d2 : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hd2)
  have hy1 : y < 1 := by
    have h1 : (tNum : Rat) < (d2 : Rat) := Rat.natCast_lt_natCast.mpr hlt
    have h2 : y ≤ 1 := by
      rw [show y = (tNum : Rat) / (d2 : Rat) from rfl, rat_div_le_iff (rat_natCast_pos hd2), Rat.one_mul]
      grind
    have hne : y ≠ 1 := by
      intro heq
      have := congrArg (fun x => x * (d2 : Rat)) heq
      rw [show y = (tNum : Rat) / (d2 : Rat) from rfl,
          rat_div_mul_cancel (by have := rat_natCast_pos hd2; grind), Rat.one_mul] at this; grind
    grind
  have hrat_y : (1 + y) / (1 - y) = ((d2 + tNum : Nat) : Rat) / ((d2 - tNum : Nat) : Rat) := by
    have hsub : ((d2 - tNum : Nat) : Rat) = (d2 : Rat) - (tNum : Rat) := by
      have := congrArg (fun k : Nat => (k : Rat)) (show d2 - tNum + tNum = d2 by omega)
      rw [Rat.natCast_add] at this; grind
    have h1 : (1 : Rat) = (d2 : Rat) / (d2 : Rat) := by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by have := rat_natCast_pos hd2; grind)]
    rw [show y = (tNum : Rat) / (d2 : Rat) from rfl, h1, rat_div_add_div, rat_div_sub_div,
        rat_div_div_cancel (by have := rat_natCast_pos hd2; grind) (by grind), Rat.natCast_add, hsub]
  have hU64 : (0 : Rat) < (UE64 : Rat) := rat_natCast_pos (by decide)
  have he0_ge : (1 + y) / (1 - y) ≤ (e0 : Rat) / (UE64 : Rat) := by
    rw [hrat_y, rat_le_div_iff hU64]
    have h1 := rat_le_nat_ceil_div (UE64 * (d2 + tNum)) (d2 - tNum) hdm
    rw [Rat.natCast_mul, rat_mul_div_assoc, Rat.mul_comm] at h1; exact h1
  have hstep0 := QReal.le_trans (two_mul_le_ln_one_add_div_one_sub hy0 hy1)
    (ln_mono (by rw [hrat_y]; exact rat_div_pos (rat_natCast_pos (Nat.add_pos_left hd2 tNum)) (rat_natCast_pos hdm)) he0_ge)
  have hstep20 := QReal.le_trans (QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ 20)) hstep0)
    (expSq_ln UE64 (by decide) 20 e0 he0_pos)
  rw [← qreal_ofRat_mul] at hstep20
  have hlhs : ((2 ^ 20 : Nat) : Rat) * (2 * y) = (tNum : Rat) / (tDen : Rat) := by
    show ((2 ^ 20 : Nat) : Rat) * (2 * ((tNum : Rat) / ((2 * tDen * (1 <<< 20) : Nat) : Rat))) = _
    rw [Rat.natCast_mul, Rat.natCast_mul, show ((2 : Nat) : Rat) = (2 : Rat) from rfl,
        show ((1 <<< 20 : Nat) : Rat) = ((2 ^ 20 : Nat) : Rat) by congr 1]
    have h20 : ((2 ^ 20 : Nat) : Rat) ≠ 0 := by
      have := rat_natCast_pos (by decide : 0 < 2 ^ 20); grind
    have ht0 : (tDen : Rat) ≠ 0 := by have := rat_natCast_pos hden; grind
    have hden0 : (2 : Rat) * (tDen : Rat) * ((2 ^ 20 : Nat) : Rat) ≠ 0 := by grind
    have hmul : (((2 ^ 20 : Nat) : Rat) * (2 * ((tNum : Rat) / (2 * (tDen : Rat) * ((2 ^ 20 : Nat) : Rat))))) * (tDen : Rat) = (tNum : Rat) := by
      calc _ = ((tNum : Rat) / (2 * (tDen : Rat) * ((2 ^ 20 : Nat) : Rat))) * (2 * (tDen : Rat) * ((2 ^ 20 : Nat) : Rat)) := by grind
        _ = (tNum : Rat) := rat_div_mul_cancel hden0
    have := congrArg (fun x => x * (tDen : Rat)⁻¹) hmul
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ ht0, Rat.mul_one] at this; exact this
  rw [hlhs] at hstep20
  exact QReal.le_trans hstep20
    (ln_mono (rat_div_pos (rat_natCast_pos (expSq_pos UE64 (by decide) 20 e0 he0_pos)) hU64) ceil_shift20_rat)

theorem expUp44_sound {tNum tDen : Nat} (hden : 0 < tDen) (hlt : tNum < 2 * tDen * (1 <<< 20)) :
    (0 < tNum → U44 < expUp44 tNum tDen) ∧
    QReal.ofRat ((tNum : Rat) / (tDen : Rat)) ≤ ln ((expUp44 tNum tDen : Rat) / (U44 : Rat)) :=
  ⟨fun hnum => expUp44_gt hnum hden hlt, expUp44_ln hden hlt⟩

end ReserveLiftLog44

end
