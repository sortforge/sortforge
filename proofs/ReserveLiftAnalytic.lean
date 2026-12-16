module

public import SubtreeBudgetNegLog

/-!
# `ReserveLiftAnalytic`: Factorial Trapezoid Bound, `expUpperInt`, and `logNat`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides elementary `DarbouxLog`/`QReal` analytic tools:
- `qreal_le_of_forall_pos`, `ln_two_mul_le_of_atanh`, `ln_eight_ge_two`
- `fact` and the trapezoid bound `ln_fact_le`
- `expUpperInt` (at `U_scale = 2^28`) via 14 upward squarings of `(1 + u/2)/(1 - u/2)`
- `logNat` (at `U_scale = 2^28`) for all `x ≥ 1`
-/

@[expose] public section

namespace ReserveLiftAnalytic

open DarbouxLog SubtreeBudgetLog SubtreeBudgetAtanh SubtreeBudgetNegLog

/-! ### `QReal` Archimedean Helper and `atanh` Lower Bound -/

theorem qreal_le_of_forall_pos {x y : QReal}
    (h : ∀ ε : Rat, 0 < ε → x ≤ y + QReal.ofRat ε) : x ≤ y := by
  refine QReal.ind₂ x y (fun a b h => ?_) h
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N, hN⟩ := h (ε / 2) hε2 (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [CSeq.add, CSeq.const] at h1
  grind

theorem ln_two_mul_le_of_atanh {y : Rat} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 3) :
    QReal.ofRat (2 * y) ≤ ln ((1 + y) / (1 - y)) := by
  refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) (atanhPoly_le_ln hy0 hy1)
  unfold atanhPoly
  have := rat_div_nonneg (rat_pow_nonneg hy0 3) (by decide : (0 : Rat) < 3)
  have := rat_div_nonneg (rat_pow_nonneg hy0 5) (by decide : (0 : Rat) < 5)
  have := rat_div_nonneg (rat_pow_nonneg hy0 7) (by decide : (0 : Rat) < 7)
  have := rat_div_nonneg (rat_pow_nonneg hy0 9) (by decide : (0 : Rat) < 9)
  have := rat_div_nonneg (rat_pow_nonneg hy0 11) (by decide : (0 : Rat) < 11)
  grind

theorem ln_eight_ge_two : QReal.ofRat 2 ≤ ln 8 := by
  have h8 : (8 : Rat) = (2 : Rat) ^ 3 := by decide
  rw [h8, ln_pow (by decide : (0 : Rat) < 2) 3]
  have h := QReal.smul_le_smul_of_nonneg (by decide : (0 : Rat) ≤ (3 : Nat)) ln_two_ge_two_thirds
  rw [← qreal_ofRat_mul] at h
  have h2 : ((3 : Nat) : Rat) * (2 / 3 : Rat) = 2 := by grind
  rwa [h2] at h

/-! ### Factorial and Trapezoid Bound -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem ln_succ_div_ge (k : Nat) (hk : 1 ≤ k) :
    QReal.ofRat 1 ≤ ((k : Rat) + 1 / 2) • (ln ((k + 1 : Nat) : Rat) - ln (k : Rat)) := by
  have hkpos : (0 : Rat) < (k : Rat) := rat_natCast_pos (by omega)
  have hk1pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
  let d : Rat := 2 * (k : Rat) + 1
  have hden : 0 < d := by dsimp only [d]; grind
  let y : Rat := 1 / d
  have hy0 : 0 ≤ y := rat_div_nonneg (by decide) hden
  have hy1 : y ≤ 1 / 3 := by
    rw [rat_div_le_iff hden]
    have hk1 : (1 : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr hk
    dsimp only [d]; grind
  have hrat : (1 + y) / (1 - y) = ((k + 1 : Nat) : Rat) / (k : Rat) := by
    have hnum : 1 + y = (2 * ((k + 1 : Nat) : Rat)) / d := by
      have h1 : (1 : Rat) = d / d := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
      dsimp only [y]; conv => lhs; arg 1; rw [h1]
      rw [rat_div_add_div, Rat.natCast_add]; congr 1; dsimp only [d]; grind
    have hden' : 1 - y = (2 * (k : Rat)) / d := by
      have h1 : (1 : Rat) = d / d := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
      dsimp only [y]; conv => lhs; arg 1; rw [h1]
      rw [rat_div_sub_div]; congr 1; dsimp only [d]; grind
    rw [hnum, hden', rat_div_div_cancel (by grind) (by grind)]
    exact rat_mul_div_mul_left (by decide) (by grind)
  have hln := ln_two_mul_le_of_atanh hy0 hy1
  rw [hrat, ln_div hk1pos hkpos] at hln
  have hmul := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (k : Rat) + 1 / 2) hln
  rw [← qreal_ofRat_mul] at hmul
  have heq : ((k : Rat) + 1 / 2) * (2 * y) = 1 := by
    dsimp only [y, d]
    rw [show ((k : Rat) + 1 / 2) * (2 * (1 / (2 * (k : Rat) + 1))) =
        (1 / (2 * (k : Rat) + 1)) * (2 * (k : Rat) + 1) by grind,
        rat_div_mul_cancel (by dsimp only [d] at hden; grind)]
  rwa [heq] at hmul

theorem ln_fact_le (x : Nat) (hx : 1 ≤ x) :
    ln (fact x : Rat) ≤
      (x : Rat) • ln (x : Rat) - QReal.ofRat (x : Rat) + QReal.ofRat 1 + (1 / 2 : Rat) • ln (x : Rat) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [fact, Nat.zero_add, Nat.mul_one, show ((1 : Nat) : Rat) = 1 from rfl, ln_one,
        QReal.smul_zero, QReal.sub_eq_add_neg, QReal.zero_add, QReal.add_zero, QReal.neg_add_cancel]
      exact QReal.le_refl 0
    · have hk : 1 ≤ k := by omega
      have hih := ih hk
      have hstep := ln_succ_div_ge k hk
      have hfact : ln (fact (k + 1) : Rat) = ln ((k + 1 : Nat) : Rat) + ln (fact k : Rat) := by
        simp only [fact, Rat.natCast_mul]
        exact ln_mul (rat_natCast_pos (Nat.succ_pos k)) (rat_natCast_pos (fact_pos k))
      rw [hfact]
      have h2 := QReal.add_le_add (QReal.add_le_add (QReal.le_refl (ln ((k + 1 : Nat) : Rat))) hih) hstep
      let L1 := ln ((k + 1 : Nat) : Rat)
      let L0 := ln (k : Rat)
      have hsimp :
          L1 + ((k : Rat) • L0 - QReal.ofRat (k : Rat) + QReal.ofRat 1 + (1 / 2 : Rat) • L0) +
            ((k : Rat) + 1 / 2) • (L1 - L0) =
          (((k + 1 : Nat) : Rat) • L1 - QReal.ofRat ((k + 1 : Nat) : Rat) +
            QReal.ofRat 1 + (1 / 2 : Rat) • L1) + QReal.ofRat 1 := by
        rw [QReal.smul_sub, QReal.add_smul, QReal.add_smul,
            show ((k + 1 : Nat) : Rat) = (k : Rat) + 1 by rw [Rat.natCast_add]; rfl,
            QReal.add_smul, QReal.one_smul, QReal.ofRat_add]
        simp only [QReal.sub_eq_add_neg, QReal.neg_add]
        have hcancel : (k : Rat) • L0 + (1 / 2 : Rat) • L0 + (-((k : Rat) • L0) + -((1 / 2 : Rat) • L0)) = 0 := by
          have : (k : Rat) • L0 + (1 / 2 : Rat) • L0 + (-((k : Rat) • L0) + -((1 / 2 : Rat) • L0)) =
              ((k : Rat) • L0 + -((k : Rat) • L0)) + ((1 / 2 : Rat) • L0 + -((1 / 2 : Rat) • L0)) := by ac_rfl
          rw [this, QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.zero_add]
        have h10 : -QReal.ofRat 1 + QReal.ofRat 1 = 0 := QReal.neg_add_cancel _
        have hre : L1 + ((k : Rat) • L0 + -QReal.ofRat (k : Rat) + QReal.ofRat 1 + (1 / 2 : Rat) • L0) +
            ((k : Rat) • L1 + (1 / 2 : Rat) • L1 + (-((k : Rat) • L0) + -((1 / 2 : Rat) • L0))) =
            ((k : Rat) • L1 + L1 + -QReal.ofRat (k : Rat) + (1 / 2 : Rat) • L1 + QReal.ofRat 1) +
            ((k : Rat) • L0 + (1 / 2 : Rat) • L0 + (-((k : Rat) • L0) + -((1 / 2 : Rat) • L0))) := by ac_rfl
        have hrhs : ((k : Rat) • L1 + L1 + (-QReal.ofRat (k : Rat) + -QReal.ofRat 1) + QReal.ofRat 1 +
            (1 / 2 : Rat) • L1) + QReal.ofRat 1 =
            ((k : Rat) • L1 + L1 + -QReal.ofRat (k : Rat) + (1 / 2 : Rat) • L1 + QReal.ofRat 1) +
            (-QReal.ofRat 1 + QReal.ofRat 1) := by ac_rfl
        rw [hre, hcancel, QReal.add_zero, hrhs, h10, QReal.add_zero]
      have h3 := QReal.add_le_add h2 (QReal.le_refl (-QReal.ofRat 1))
      dsimp only [L1, L0] at hsimp
      rw [hsimp, QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero,
          QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero] at h3
      exact h3

/-! ### `expUpperInt`: Certified Rational Upper Bound for `exp(t / U_scale)` -/

def E_scale : Nat := 2 ^ 44
def E_shift : Nat := 2 ^ 16

private theorem E_scale_pos : 0 < E_scale := Nat.pow_pos (by decide)
private theorem E_shift_pos : 0 < E_shift := Nat.pow_pos (by decide)
private theorem U_scale_pos : 0 < U_scale := Nat.pow_pos (by decide)
private theorem E_scale_eq : E_scale = E_shift * U_scale := by
  unfold E_scale E_shift U_scale
  rw [show (44 : Nat) = 16 + 28 from rfl, Nat.pow_add]

def sqUp (S r : Nat) : Nat := (r * r + S - 1) / S

def sqUpIter (S : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => sqUpIter S k (sqUp S r)

def expUpperInt (t : Nat) : Nat :=
  let D := 2 ^ 15 * U_scale
  let r0 := (E_scale * (D + t) + (D - t) - 1) / (D - t)
  let r14 := sqUpIter E_scale 14 r0
  (r14 + E_shift - 1) / E_shift

private theorem rat_le_ceil_div (a b : Nat) (hb : 0 < b) :
    (a : Rat) / (b : Rat) ≤ (((a + b - 1) / b : Nat) : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  rw [rat_div_le_iff hb']
  have hmod := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at hmod
  have hlt := Nat.mod_lt (a + b - 1) hb
  have := Rat.natCast_le_natCast.mpr (show a ≤ ((a + b - 1) / b) * b by omega)
  rwa [Rat.natCast_mul] at this

private theorem sqUp_ge {S : Nat} (hS : 0 < S) (r : Nat) :
    ((r : Rat) / (S : Rat)) ^ 2 ≤ (sqUp S r : Rat) / (S : Rat) := by
  have hSr : (0 : Rat) < (S : Rat) := rat_natCast_pos hS
  have h1 := rat_div_le_div_of_pos_right (rat_le_ceil_div (r * r) S hS) hSr
  have hlhs : ((r * r : Nat) : Rat) / (S : Rat) / (S : Rat) = ((r : Rat) / (S : Rat)) ^ 2 := by
    rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rwa [hlhs] at h1

private theorem sqUpIter_ge {S : Nat} (hS : 0 < S) (k r : Nat) :
    ((r : Rat) / (S : Rat)) ^ (2 ^ k) ≤ (sqUpIter S k r : Rat) / (S : Rat) := by
  induction k generalizing r with
  | zero => simp [sqUpIter, Nat.pow_zero, Rat.pow_one]
  | succ m ih =>
    have hpow : ∀ n : Nat, ∀ a b : Rat, 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n := fun n a b ha hab => by
      induction n with
      | zero => simp [Rat.pow_zero]
      | succ j ihj =>
        rw [Rat.pow_succ, Rat.pow_succ]
        have := rat_mul_le_mul_of_nonneg_right ihj (by grind : 0 ≤ a)
        have := Rat.mul_le_mul_of_nonneg_left hab (rat_pow_nonneg (by grind : 0 ≤ b) j)
        grind
    have h2 := hpow (2 ^ m) _ _
      (rat_pow_nonneg (rat_div_nonneg (rat_natCast_nonneg r) (rat_natCast_pos hS)) 2) (sqUp_ge hS r)
    have hexp : (((r : Rat) / (S : Rat)) ^ 2) ^ (2 ^ m) = ((r : Rat) / (S : Rat)) ^ (2 ^ (m + 1)) := by
      have hmul : ∀ a : Rat, ∀ p q : Nat, (a ^ p) ^ q = a ^ (p * q) := fun a p q => by
        induction q with
        | zero => simp [Rat.pow_zero]
        | succ t iht =>
          rw [Rat.pow_succ, iht, Nat.mul_succ]
          have hadd : ∀ u v : Nat, a ^ (u + v) = a ^ u * a ^ v := fun u v => by
            induction v with
            | zero => simp [Rat.pow_zero]
            | succ w ihw => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ihw, Rat.mul_assoc]
          exact (hadd _ _).symm
      rw [hmul, Nat.pow_succ, Nat.mul_comm]
    rw [hexp] at h2
    exact Rat.le_trans h2 (ih (sqUp S r))

private theorem expUpperInt_sound_gen {U E Sh k : Nat} (hU : 0 < U) (hSh : 0 < Sh)
    (hE_eq : E = Sh * U) {t : Nat} (ht : 3 * t ≤ 2 * 2 ^ k * U) :
    let D := 2 * 2 ^ k * U
    let r0 := (E * (D + t) + (D - t) - 1) / (D - t)
    let out := (sqUpIter E k r0 + Sh - 1) / Sh
    U ≤ out ∧ QReal.ofRat ((t : Rat) / (U : Rat)) ≤ ln ((out : Rat) / (U : Rat)) := by
  intro D r0 out
  have hK2 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hE : 0 < E := by rw [hE_eq]; exact Nat.mul_pos hSh hU
  have hDt : 0 < D - t := by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hK2) hU; omega
  have hEr : (0 : Rat) < (E : Rat) := rat_natCast_pos hE
  have hUr : (0 : Rat) < (U : Rat) := rat_natCast_pos hU
  have hSr : (0 : Rat) < (Sh : Rat) := rat_natCast_pos hSh
  have hr0_ge : ((D + t : Nat) : Rat) / ((D - t : Nat) : Rat) ≤ (r0 : Rat) / (E : Rat) := by
    have h2 := rat_div_le_div_of_pos_right (rat_le_ceil_div (E * (D + t)) (D - t) hDt) hEr
    have hlhs : ((E * (D + t) : Nat) : Rat) / ((D - t : Nat) : Rat) / (E : Rat) = ((D + t : Nat) : Rat) / ((D - t : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
          show (E : Rat) * ((D + t : Nat) : Rat) * ((D - t : Nat) : Rat)⁻¹ * (E : Rat)⁻¹ =
            ((D + t : Nat) : Rat) * ((D - t : Nat) : Rat)⁻¹ * ((E : Rat) * (E : Rat)⁻¹) by grind,
          Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rwa [hlhs] at h2
  have hratio_ge1 : (1 : Rat) ≤ ((D + t : Nat) : Rat) / ((D - t : Nat) : Rat) := by
    rw [rat_le_div_iff (rat_natCast_pos hDt), Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by omega)
  have h14 := sqUpIter_ge hE k r0
  have hend : (sqUpIter E k r0 : Rat) / (E : Rat) ≤ (out : Rat) / (U : Rat) := by
    have h2 := rat_div_le_div_of_pos_right (rat_le_ceil_div (sqUpIter E k r0) Sh hSh) hUr
    rwa [rat_div_div (by grind) (by grind), ← Rat.natCast_mul, ← hE_eq] at h2
  have hr0_ge1 : (1 : Rat) ≤ (r0 : Rat) / (E : Rat) := Rat.le_trans hratio_ge1 hr0_ge
  have hpow_ge1 : (1 : Rat) ≤ ((r0 : Rat) / (E : Rat)) ^ (2 ^ k) := by
    suffices ∀ n : Nat, (1 : Rat) ≤ ((r0 : Rat) / (E : Rat)) ^ n from this (2 ^ k)
    intro n; induction n with
    | zero => simp [Rat.pow_zero]
    | succ j ihj => rw [Rat.pow_succ]; have := Rat.mul_le_mul_of_nonneg_left hr0_ge1 (by grind : (0 : Rat) ≤ ((r0 : Rat) / (E : Rat)) ^ j); grind
  have hexp_ge1 : (1 : Rat) ≤ (out : Rat) / (U : Rat) := Rat.le_trans hpow_ge1 (Rat.le_trans h14 hend)
  refine ⟨Rat.natCast_le_natCast.mp (by rwa [rat_le_div_iff hUr, Rat.one_mul] at hexp_ge1), ?_⟩
  let y : Rat := (t : Rat) / (D : Rat)
  have hDpos : (0 : Rat) < (D : Rat) := rat_natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK2) hU)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg t) hDpos
  have hy1 : y ≤ 1 / 3 := by
    rw [rat_div_le_iff hDpos]; have := Rat.natCast_le_natCast.mpr ht; rw [Rat.natCast_mul] at this; grind
  have hratio_eq : (1 + y) / (1 - y) = ((D + t : Nat) : Rat) / ((D - t : Nat) : Rat) := by
    have h1 : (1 : Rat) = (D : Rat) / (D : Rat) := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    have hsub : ((D - t : Nat) : Rat) = (D : Rat) - (t : Rat) := by
      have := congrArg (fun j : Nat => (j : Rat)) (Nat.sub_add_cancel (show t ≤ D by omega))
      rw [Rat.natCast_add] at this; grind
    have hnum : 1 + y = ((D + t : Nat) : Rat) / (D : Rat) := by
      dsimp only [y]; (conv => lhs; arg 1; rw [h1]); rw [rat_div_add_div, Rat.natCast_add]
    have hden' : 1 - y = ((D - t : Nat) : Rat) / (D : Rat) := by
      dsimp only [y]; (conv => lhs; arg 1; rw [h1]); rw [rat_div_sub_div, hsub]
    rw [hnum, hden', rat_div_div_cancel (by grind) (by have := rat_natCast_pos hDt; grind)]
  have hln1 := ln_two_mul_le_of_atanh hy0 hy1; rw [hratio_eq] at hln1
  have hln3 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ k)) (QReal.le_trans hln1 (ln_mono (by grind) hr0_ge))
  rw [← qreal_ofRat_mul, ← ln_pow (by grind) (2 ^ k)] at hln3
  have hln4 := QReal.le_trans hln3 (ln_mono (by grind) (Rat.le_trans h14 hend))
  have hlhs_eq : ((2 ^ k : Nat) : Rat) * (2 * y) = (t : Rat) / (U : Rat) := by
    dsimp only [y]; have hK2r : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos hK2
    have hDeq : (D : Rat) = (2 * ((2 ^ k : Nat) : Rat)) * (U : Rat) := by dsimp only [D]; rw [Rat.natCast_mul, Rat.natCast_mul]; rfl
    rw [hDeq, ← rat_div_div (by grind) (by grind), Rat.div_def, Rat.div_def,
        show ((2 ^ k : Nat) : Rat) * (2 * ((t : Rat) * (2 * ((2 ^ k : Nat) : Rat))⁻¹ * (U : Rat)⁻¹)) =
          ((2 * ((2 ^ k : Nat) : Rat)) * (2 * ((2 ^ k : Nat) : Rat))⁻¹) * ((t : Rat) * (U : Rat)⁻¹) by grind,
        Rat.mul_inv_cancel _ (by grind), Rat.one_mul, ← Rat.div_def]
  rwa [hlhs_eq] at hln4

theorem expUpperInt_sound {t : Nat} (ht : t ≤ 16 * U_scale) :
    U_scale ≤ expUpperInt t ∧
    QReal.ofRat ((t : Rat) / (U_scale : Rat)) ≤ ln ((expUpperInt t : Rat) / (U_scale : Rat)) := by
  have h215 : 2 ^ 15 = 2 * 2 ^ 14 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3t : 3 * t ≤ 2 * 2 ^ 14 * U_scale := by
    have h48 : 48 ≤ 2 * 2 ^ 14 := by decide
    have := Nat.mul_le_mul_right U_scale h48
    omega
  have h := expUpperInt_sound_gen (k := 14) U_scale_pos E_shift_pos E_scale_eq h3t
  simpa only [expUpperInt, h215] using h

/-! ### `logNat`: Certified Bounds for `ln (x : Rat)` for All `x ≥ 1` -/

def log2Floor (x : Nat) : Nat :=
  if h : x < 2 then 0 else 1 + log2Floor (x / 2)
termination_by x

theorem log2Floor_spec {x : Nat} (hx : 1 ≤ x) :
    2 ^ log2Floor x ≤ x ∧ x < 2 * 2 ^ log2Floor x := by
  unfold log2Floor
  split
  · rename_i hlt; simp only [Nat.pow_zero]; omega
  · rename_i hge
    have ⟨h1, h2⟩ := log2Floor_spec (show 1 ≤ x / 2 by omega)
    rw [Nat.pow_add, Nat.pow_one]; omega
termination_by x

def logNat (x : Nat) : Nat × Nat :=
  let k := log2Floor x
  let p := logUnit x (2 ^ k)
  (k * ln2Bounds.1 + p.1, k * ln2Bounds.2 + p.2)

theorem logNat_sound {x : Nat} (hx : 1 ≤ x) :
    QReal.ofRat (((logNat x).1 : Rat) / (U_scale : Rat)) ≤ ln (x : Rat) ∧
    ln (x : Rat) ≤ QReal.ofRat (((logNat x).2 : Rat) / (U_scale : Rat)) := by
  let k := log2Floor x
  have ⟨h1, h2⟩ := log2Floor_spec hx
  have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hp := logUnit_sound h2k h1 (Nat.le_of_lt h2)
  have hln2 := logUnit_sound (n := 2) (d := 1) (by decide) (by decide) (by decide)
  rw [show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 by grind] at hln2
  have hident : ln (x : Rat) = (k : Rat) • ln 2 + ln ((x : Rat) / ((2 ^ k : Nat) : Rat)) := by
    rw [ln_div (rat_natCast_pos (by omega)) (rat_natCast_pos h2k),
        Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl, ln_pow (by decide) k,
        QReal.sub_eq_add_neg, QReal.add_comm (ln (x : Rat)), ← QReal.add_assoc,
        QReal.add_neg_cancel, QReal.zero_add]
  rw [hident]
  have hk1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg k) hln2.1
  have hk2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg k) hln2.2
  rw [← qreal_ofRat_mul] at hk1 hk2
  have ha := QReal.add_le_add hk1 hp.1
  have hb := QReal.add_le_add hk2 hp.2
  rw [← QReal.ofRat_add] at ha hb
  have heq1 : (((logNat x).1 : Rat) / (U_scale : Rat)) =
      (k : Rat) * ((ln2Bounds.1 : Rat) / (U_scale : Rat)) + ((logUnit x (2 ^ k)).1 : Rat) / (U_scale : Rat) := by
    unfold logNat; dsimp only [k]; rw [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  have heq2 : (((logNat x).2 : Rat) / (U_scale : Rat)) =
      (k : Rat) * ((ln2Bounds.2 : Rat) / (U_scale : Rat)) + ((logUnit x (2 ^ k)).2 : Rat) / (U_scale : Rat) := by
    unfold logNat; dsimp only [k]; rw [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  exact ⟨by rwa [heq1], by rwa [heq2]⟩

end ReserveLiftAnalytic

end
