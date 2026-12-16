module

public import ImageCollisionDecay
public import SubtreeBudgetProfile

/-!
# `ImageCollisionBound`: Quantitative Leaf Minority Bound for Depth-1 Image-Collision

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Verifies `rhoIC ^ 154 ≤ 2 ^ (-15)` via exact kernel arithmetic and instantiates
`avgLeafMinority_le_ic` to derive the exact natural-number bound
`2 ^ (R + 18) * totalLeafMinority T x ≤ width D (2 ^ (6 * R))` for
`D = ⌈154(R + 32) / 15⌉`.
-/

@[expose] public section

namespace ImageCollisionBound

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetDecay
open ImageCollisionLog ImageCollisionAll ImageCollisionEnv ImageCollisionDecay

private theorem rat_inv_pow2 (a b : Nat) :
    (((2 ^ a : Nat) : Rat)⁻¹) ^ b = ((2 ^ (a * b) : Nat) : Rat)⁻¹ := by
  induction b with
  | zero => simp [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ, ih, Nat.mul_succ, Nat.pow_add, Rat.natCast_mul]
    have hA := rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (a * k))
    have hB := rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ a)
    have h1 : (((2 ^ (a * k) : Nat) : Rat) * ((2 ^ a : Nat) : Rat)) *
        (((2 ^ (a * k) : Nat) : Rat)⁻¹ * ((2 ^ a : Nat) : Rat)⁻¹) = 1 := by
      calc _ = (((2 ^ (a * k) : Nat) : Rat) * ((2 ^ (a * k) : Nat) : Rat)⁻¹) *
               (((2 ^ a : Nat) : Rat) * ((2 ^ a : Nat) : Rat)⁻¹) := by grind
        _ = 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]; grind
    have h2 := congrArg (fun z => (((2 ^ (a * k) : Nat) : Rat) * ((2 ^ a : Nat) : Rat))⁻¹ * z) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_mul_pos hA hB; grind), Rat.one_mul, Rat.mul_one] at h2
    exact h2

private theorem rat_nat_mul_inv_le {a b c : Nat} (hb : 0 < b) (hc : 0 < c) (h : a * c ≤ b) :
    (a : Rat) * (b : Rat)⁻¹ ≤ (c : Rat)⁻¹ := by
  have hB := rat_natCast_pos hb; have hC := rat_natCast_pos hc
  have hcast := Rat.natCast_le_natCast.mpr h; rw [Rat.natCast_mul] at hcast
  have h1 := rat_mul_le_mul_of_nonneg_right hcast (by have := rat_inv_pos hB; grind : 0 ≤ (b : Rat)⁻¹)
  rw [Rat.mul_inv_cancel _ (by grind)] at h1
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (by have := rat_inv_pos hC; grind : 0 ≤ (c : Rat)⁻¹)
  have hre : (a : Rat) * (c : Rat) * (b : Rat)⁻¹ * (c : Rat)⁻¹ =
      (a : Rat) * (b : Rat)⁻¹ * ((c : Rat) * (c : Rat)⁻¹) := by grind
  rw [hre, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.one_mul] at h2; exact h2

private theorem rat_inv_inv_nat {n : Nat} (hn : 0 < n) : (((n : Rat)⁻¹)⁻¹) = (n : Rat) := by
  have hp := rat_natCast_pos hn
  have h1 := Rat.mul_inv_cancel (n : Rat) (by grind)
  have h2 := congrArg (fun z => ((n : Rat)⁻¹)⁻¹ * z) h1
  rw [Rat.mul_comm (n : Rat), ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_inv_pos hp; grind),
      Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

theorem rhoIC_pow_154_le : rhoIC ^ 154 ≤ ((2 ^ 15 : Nat) : Rat)⁻¹ := by
  have hnat : 9347 ^ 77 * 9347 ^ 77 * 2 ^ 15 ≤ 10000 ^ 77 * 10000 ^ 77 := by decide
  have h154 : rhoIC ^ 154 = ((9347 ^ 77 * 9347 ^ 77 : Nat) : Rat) *
      ((10000 ^ 77 * 10000 ^ 77 : Nat) : Rat)⁻¹ := by
    have hsp : rhoIC ^ 154 = rhoIC ^ 77 * rhoIC ^ 77 := by rw [← SubtreeBudgetProfile.rat_pow_add]
    rw [hsp]; unfold rhoIC
    rw [rat_div_pow 77 (by grind : (0 : Rat) < 10000), Rat.div_def,
        Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow]
    have hp := rat_pow_pos (by grind : (0 : Rat) < 10000) 77
    have hinv2 : ((10000 : Rat) ^ 77 * (10000 : Rat) ^ 77)⁻¹ = ((10000 : Rat) ^ 77)⁻¹ * ((10000 : Rat) ^ 77)⁻¹ := by
      have h1 : ((10000 : Rat) ^ 77 * (10000 : Rat) ^ 77) * (((10000 : Rat) ^ 77)⁻¹ * ((10000 : Rat) ^ 77)⁻¹) = 1 := by
        calc _ = ((10000 : Rat) ^ 77 * ((10000 : Rat) ^ 77)⁻¹) * ((10000 : Rat) ^ 77 * ((10000 : Rat) ^ 77)⁻¹) := by grind
          _ = 1 := by rw [Rat.mul_inv_cancel _ (by grind)]; grind
      have h2 := congrArg (fun z => ((10000 : Rat) ^ 77 * (10000 : Rat) ^ 77)⁻¹ * z) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_mul_pos hp hp; grind), Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [show ((9347 : Nat) : Rat) = 9347 from rfl, show ((10000 : Nat) : Rat) = 10000 from rfl, hinv2]; grind
  rw [h154]
  exact rat_nat_mul_inv_le (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide)) hnat

theorem rhoIC_pow_D_le (R : Nat) :
    rhoIC ^ ((154 * (R + 32) + 14) / 15) ≤ ((2 ^ (R + 32) : Nat) : Rat)⁻¹ := by
  let D := (154 * (R + 32) + 14) / 15
  have hrho0 : 0 ≤ rhoIC := by unfold rhoIC; grind
  have hrho1 : rhoIC ≤ 1 := by unfold rhoIC; grind
  have hpow_mul : ∀ (u : Rat) (a b : Nat), u ^ (a * b) = (u ^ a) ^ b := by
    intro u a b; induction b with
    | zero => simp [Rat.pow_zero]
    | succ k ih => rw [Nat.mul_succ, SubtreeBudgetProfile.rat_pow_add, Rat.pow_succ, ih]
  have hpow_anti : ∀ {a b : Nat}, a ≤ b → rhoIC ^ b ≤ rhoIC ^ a := by
    intro a b hab; induction hab with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      rw [Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrho1 (rat_pow_nonneg hrho0 m)) (by simpa using ih)
  have h15D : 154 * (R + 32) ≤ 15 * D := by dsimp only [D]; omega
  have hle15 : (rhoIC ^ D) ^ 15 ≤ (((2 ^ (R + 32) : Nat) : Rat)⁻¹) ^ 15 := by
    rw [← hpow_mul, Nat.mul_comm D 15]
    refine Rat.le_trans (hpow_anti h15D) ?_
    rw [hpow_mul]
    have h1 := DarbouxLog.rat_pow_le_pow (rat_pow_nonneg hrho0 154) rhoIC_pow_154_le (R + 32)
    rw [rat_inv_pow2 15 (R + 32)] at h1
    rwa [rat_inv_pow2 (R + 32) 15, Nat.mul_comm (R + 32) 15]
  exact Classical.byContradiction fun hgt => by
    have hlt : ((2 ^ (R + 32) : Nat) : Rat)⁻¹ < rhoIC ^ D := by grind
    have hstrict : ∀ (u v : Rat) (n : Nat), 0 < u → u < v → 0 < n → u ^ n < v ^ n := by
      intro u v n hu huv hn; induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa [Rat.pow_one] using huv
        | succ m =>
          have hk := ih (by omega)
          rw [Rat.pow_succ u (m + 1), Rat.pow_succ v (m + 1)]
          have h1 : u ^ (m + 1) * u < v ^ (m + 1) * u := by
            have := rat_mul_pos (by grind : 0 < v ^ (m + 1) - u ^ (m + 1)) hu; grind
          have h2 : v ^ (m + 1) * u < v ^ (m + 1) * v := by
            have := rat_mul_pos (rat_pow_pos (by grind : 0 < v) (m + 1)) (by grind : 0 < v - u); grind
          grind
    have hcontra := hstrict _ _ 15 (rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide)))) hlt (by decide)
    grind

private theorem root_gEnv2_le_four {R D : Nat} (hR : 1 ≤ R)
    {T : Tree D (2 ^ (6 * R))} (hT : ValidTree T) (hok : SubtreeOK_IC R T)
    (x : Fin (width D (2 ^ (6 * R))) → Bool) :
    gEnv2 1 1 (QReal.ofRat (XRat ((weight x : Rat) / (width D (2 ^ (6 * R)) : Rat))))
      (Y0Rat ((weight x : Rat) / (width D (2 ^ (6 * R)) : Rat)) + subtreeCharge T x) ≤
      QReal.ofRat 4 := by
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  have hn_r : (0 : Rat) < (width D (2 ^ (6 * R)) : Rat) := rat_natCast_pos (width_pos hm_pos)
  let p : Rat := (weight x : Rat) / (width D (2 ^ (6 * R)) : Rat)
  have hp0 : 0 ≤ p := rat_div_nonneg (rat_natCast_nonneg _) hn_r
  have hp1 : p ≤ 1 := by rw [rat_div_le_iff hn_r]; have := Rat.natCast_le_natCast.mpr (weight_le _ x); grind
  have hH_le1 : HRat p ≤ QReal.ofRat 1 :=
    QReal.le_trans (HRat_le_ln_two hp0 hp1) (by have := ln_le_sub_one (by grind : (0 : Rat) < 2); rwa [show (2 : Rat) - 1 = 1 by grind] at this)
  have hY0_le : Y0Rat p ≤ QReal.ofRat 1 := by
    unfold Y0Rat
    have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 13 / 25) hH_le1
    rw [← qreal_ofRat_mul, Rat.mul_one] at h1
    have h2 : -QReal.ofRat ((4 / 5 : Rat) * XRat p) ≤ QReal.ofRat 0 := by
      rw [← QReal.ofRat_neg]; exact QReal.ofRat_le_ofRat.mpr (by have := XRat_nonneg hp0 hp1; grind)
    have h3 := QReal.add_le_add h1 h2
    rw [← QReal.sub_eq_add_neg, ← QReal.ofRat_add] at h3
    exact QReal.le_trans h3 (QReal.ofRat_le_ofRat.mpr (by grind))
  have hη_le : ((2 ^ (3 * R) : Nat) : Rat)⁻¹ ≤ 1 / 2 := by
    have h2 : 1 * 2 ≤ 2 ^ (3 * R) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ 3 * R); simpa using this
    simpa [Rat.div_def] using rat_nat_mul_inv_le (a := 1) (b := 2 ^ (3 * R)) (c := 2) (Nat.pow_pos (by decide)) (by decide) h2
  have hC_le : subtreeCharge T x ≤ QReal.ofRat (3 / 2) := by
    have := QReal.le_trans (subtreeCharge_le_of_ok_ic hT hok x) (QReal.add_le_add hH_le1 (QReal.ofRat_le_ofRat.mpr hη_le))
    rwa [← QReal.ofRat_add, show (1 : Rat) + 1 / 2 = 3 / 2 by grind] at this
  have hY_le : Y0Rat p + subtreeCharge T x ≤ QReal.ofRat (5 / 2) := by
    have := QReal.add_le_add hY0_le hC_le
    rwa [← QReal.ofRat_add, show (1 : Rat) + 3 / 2 = 5 / 2 by grind] at this
  refine QReal.le_trans (gEnv2_mono (by grind) (by grind) (QReal.ofRat_le_ofRat.mpr (XRat_le_quarter p)) hY_le) ?_
  unfold gEnv2
  simp only [← qreal_ofRat_mul, ← QReal.ofRat_add, QReal.ofRat_le_ofRat, Rat.pow_succ, Rat.pow_zero]
  grind

private theorem slack_bound_ic {R D : Nat} (hR : 400 ≤ R) :
    let s_cap : Rat := ((2 ^ (R + 30) : Nat) : Rat)
    let t_eta : Rat := ((2 ^ (3 * R / 2) : Nat) : Rat)⁻¹
    let η : QReal := QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹)
    let E_step : QReal :=
      QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
      ((1 / 2 : Rat) * t_eta⁻¹) • ((3 : Rat) • η)
    ((1 - rhoIC ^ D) / (1 - rhoIC)) • E_step ≤
      QReal.ofRat ((1 / 4 : Rat) * ((2 ^ (R + 19) : Nat) : Rat)⁻¹) := by
  let s_cap : Rat := ((2 ^ (R + 30) : Nat) : Rat)
  let t_eta : Rat := ((2 ^ (3 * R / 2) : Nat) : Rat)⁻¹
  have hrho0 : 0 ≤ rhoIC := by unfold rhoIC; grind
  have hcoeff_nn : 0 ≤ (1 - rhoIC ^ D) / (1 - rhoIC) := by
    have h1pow : (1 : Rat) ^ D = 1 := by induction D with | zero => rfl | succ k ih => rw [Rat.pow_succ, ih]; grind
    have h1 : rhoIC ^ D ≤ 1 := by
      have := DarbouxLog.rat_pow_le_pow (a := rhoIC) (b := 1) hrho0 (by unfold rhoIC; grind) D
      rwa [h1pow] at this
    exact rat_div_nonneg (by grind) (by unfold rhoIC; grind)
  have hcoeff_le : (1 - rhoIC ^ D) / (1 - rhoIC) ≤ 16 := by
    have hrhoD_nn : 0 ≤ rhoIC ^ D := rat_pow_nonneg hrho0 D
    rw [rat_div_le_iff (by unfold rhoIC; grind : 0 < 1 - rhoIC)]
    have : (1 : Rat) ≤ 16 * (1 - rhoIC) := by unfold rhoIC; grind
    grind
  have hcap_le : s_cap⁻¹ ≤ ((2 ^ (R + 30) : Nat) : Rat)⁻¹ := Rat.le_refl
  have hs3 : s_cap ^ 3 = ((2 ^ (3 * (R + 30)) : Nat) : Rat) := by
    dsimp only [s_cap]; rw [← Rat.natCast_pow, ← Nat.pow_mul, Nat.mul_comm]
  have ht4 : t_eta ^ 4 = ((2 ^ (4 * (3 * R / 2)) : Nat) : Rat)⁻¹ := by
    dsimp only [t_eta]; rw [rat_inv_pow2 (3 * R / 2) 4, Nat.mul_comm]
  have hterm2 : s_cap ^ 3 * t_eta ^ 4 ≤ ((2 ^ (R + 30) : Nat) : Rat)⁻¹ := by
    rw [hs3, ht4]
    exact rat_nat_mul_inv_le (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have ht_inv : t_eta⁻¹ = ((2 ^ (3 * R / 2) : Nat) : Rat) := rat_inv_inv_nat (Nat.pow_pos (by decide))
  have hterm3 : t_eta⁻¹ * ((2 ^ (3 * R) : Nat) : Rat)⁻¹ ≤ ((2 ^ (R + 30) : Nat) : Rat)⁻¹ := by
    rw [ht_inv]
    exact rat_nat_mul_inv_le (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hgap : 64 * ((2 ^ (R + 30) : Nat) : Rat)⁻¹ ≤ (1 / 4 : Rat) * ((2 ^ (R + 19) : Nat) : Rat)⁻¹ := by
    have h256 := rat_nat_mul_inv_le (a := 256) (b := 2 ^ (R + 30)) (c := 2 ^ (R + 19))
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [show ((256 : Nat) : Rat) = 256 from rfl] at h256; grind
  dsimp only []
  simp only [← qreal_ofRat_mul, ← QReal.ofRat_add, QReal.ofRat_le_ofRat]
  have hnn : (0 : Rat) ≤ ((2 ^ (R + 30) : Nat) : Rat)⁻¹ := by
    have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (R + 30))); grind
  have hE : (3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4 +
      (1 / 2 : Rat) * t_eta⁻¹ * (3 * ((2 ^ (3 * R) : Nat) : Rat)⁻¹) ≤
      4 * ((2 ^ (R + 30) : Nat) : Rat)⁻¹ := by
    have h3 : (1 / 2 : Rat) * t_eta⁻¹ * (3 * ((2 ^ (3 * R) : Nat) : Rat)⁻¹) =
        (3 / 2 : Rat) * (t_eta⁻¹ * ((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by grind
    rw [h3]
    have h2' := Rat.mul_le_mul_of_nonneg_left hterm2 (by grind : (0 : Rat) ≤ 1 / 8)
    have h3' := Rat.mul_le_mul_of_nonneg_left hterm3 (by grind : (0 : Rat) ≤ 3 / 2)
    grind
  have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hE hcoeff_nn)
    (rat_mul_le_mul_of_nonneg_right hcoeff_le (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4) hnn))
  exact Rat.le_trans hprod (by grind)

/-- Exact `Nat` leaf minority bound for every `R ≥ 400` and `D = ⌈154(R + 32) / 15⌉`. -/
theorem totalLeafMinority_bound_ic {R : Nat} (hR : 400 ≤ R)
    {T : Tree ((154 * (R + 32) + 14) / 15) (2 ^ (6 * R))}
    (hT : ValidTree T) (hok : SubtreeOK_IC R T)
    (x : Fin (width ((154 * (R + 32) + 14) / 15) (2 ^ (6 * R))) → Bool) :
    2 ^ (R + 18) * totalLeafMinority T x ≤ width ((154 * (R + 32) + 14) / 15) (2 ^ (6 * R)) := by
  let D := (154 * (R + 32) + 14) / 15
  let s_cap : Rat := ((2 ^ (R + 30) : Nat) : Rat)
  let t_eta : Rat := ((2 ^ (3 * R / 2) : Nat) : Rat)⁻¹
  have hs_cap : 0 < s_cap := rat_natCast_pos (Nat.pow_pos (by decide))
  have ht_eta : 0 < t_eta := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide)))
  have havg := avgLeafMinority_le_ic hT hok x (s := 1) (t := 1) (by grind) (by grind) hs_cap ht_eta
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  have hn_r : (0 : Rat) < (width D (2 ^ (6 * R)) : Rat) := rat_natCast_pos (width_pos hm_pos)
  have hrho0 : 0 ≤ rhoIC := by unfold rhoIC; grind
  have hroot_term : (rhoIC ^ D) • gEnv2 1 1
      (QReal.ofRat (XRat ((weight x : Rat) / (width D (2 ^ (6 * R)) : Rat))))
      (Y0Rat ((weight x : Rat) / (width D (2 ^ (6 * R)) : Rat)) + subtreeCharge T x) ≤
      QReal.ofRat ((1 / 4 : Rat) * ((2 ^ (R + 19) : Nat) : Rat)⁻¹) := by
    have h1 := QReal.smul_le_smul_of_nonneg (rat_pow_nonneg hrho0 D) (root_gEnv2_le_four (by omega) hT hok x)
    rw [← qreal_ofRat_mul] at h1
    refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
    have h2 : rhoIC ^ D * 4 ≤ ((2 ^ (R + 32) : Nat) : Rat)⁻¹ * 4 :=
      rat_mul_le_mul_of_nonneg_right (rhoIC_pow_D_le R) (by grind)
    have h16 := rat_nat_mul_inv_le (a := 16) (b := 2 ^ (R + 32)) (c := 2 ^ (R + 19))
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      (by rw [show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [show ((16 : Nat) : Rat) = 16 from rfl] at h16; grind
  have htotal := QReal.le_trans havg (QReal.add_le_add hroot_term (slack_bound_ic (D := D) hR))
  rw [← QReal.ofRat_add, QReal.ofRat_le_ofRat] at htotal
  have hdouble : ((2 ^ (R + 19) : Nat) : Rat)⁻¹ + ((2 ^ (R + 19) : Nat) : Rat)⁻¹ = ((2 ^ (R + 18) : Nat) : Rat)⁻¹ := by
    have h2 : 2 ^ (R + 19) = 2 ^ (R + 18) * 2 := by rw [show R + 19 = (R + 18) + 1 by omega, Nat.pow_succ]
    rw [h2, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]
    have hA := rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (R + 18))
    have hmul : (((2 ^ (R + 18) : Nat) : Rat) * 2) * ((((2 ^ (R + 18) : Nat) : Rat) * 2)⁻¹ + (((2 ^ (R + 18) : Nat) : Rat) * 2)⁻¹) =
        (((2 ^ (R + 18) : Nat) : Rat) * 2) * ((2 ^ (R + 18) : Nat) : Rat)⁻¹ := by
      rw [Rat.mul_add, Rat.mul_inv_cancel _ (by grind),
          show ((2 ^ (R + 18) : Nat) : Rat) * 2 * ((2 ^ (R + 18) : Nat) : Rat)⁻¹ =
            2 * (((2 ^ (R + 18) : Nat) : Rat) * ((2 ^ (R + 18) : Nat) : Rat)⁻¹) by grind,
          Rat.mul_inv_cancel _ (by grind)]; grind
    have hc := congrArg (fun z => (((2 ^ (R + 18) : Nat) : Rat) * 2)⁻¹ * z) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul,
        ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul] at hc; exact hc
  have hdiv : (totalLeafMinority T x : Rat) / (width D (2 ^ (6 * R)) : Rat) ≤ ((2 ^ (R + 18) : Nat) : Rat)⁻¹ := by
    have : (1 / 4 : Rat) * ((2 ^ (R + 19) : Nat) : Rat)⁻¹ + (1 / 4 : Rat) * ((2 ^ (R + 19) : Nat) : Rat)⁻¹ =
        (1 / 4 : Rat) * ((2 ^ (R + 18) : Nat) : Rat)⁻¹ := by rw [← Rat.mul_add, hdouble]
    grind
  rw [rat_div_le_iff hn_r] at hdiv
  have h18_pos : (0 : Rat) < ((2 ^ (R + 18) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hmul := Rat.mul_le_mul_of_nonneg_left hdiv (by grind : 0 ≤ ((2 ^ (R + 18) : Nat) : Rat))
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.one_mul, ← Rat.natCast_mul] at hmul
  exact Rat.natCast_le_natCast.mp hmul

end ImageCollisionBound

end
