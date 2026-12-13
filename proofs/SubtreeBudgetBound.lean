module

public import SubtreeBudgetDecay

/-!
# `SubtreeBudgetBound`: Quantitative Leaf Minority Bound for Theorem 1

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Verifies `rho ^ 553 ≤ 2 ^ (-50)` via exact kernel arithmetic and instantiates
`avgLeafMinority_le` to derive the exact natural-number bound
`2 ^ (R + 18) * totalLeafMinority T x ≤ width D (2 ^ (4 * R))`.
-/

@[expose] public section

namespace SubtreeBudgetBound

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetEnv SubtreeBudgetDecay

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
        _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
        _ = 1 := by grind
    have hne : ((2 ^ (a * k) : Nat) : Rat) * ((2 ^ a : Nat) : Rat) ≠ 0 := by have := rat_mul_pos hA hB; grind
    have h2 := congrArg (fun z => (((2 ^ (a * k) : Nat) : Rat) * ((2 ^ a : Nat) : Rat))⁻¹ * z) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2; exact h2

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

private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by grind
private theorem rat_not_lt_of_le {a b : Rat} (h1 : a < b) (h2 : b ≤ a) : False := by grind

theorem rho_pow_553_le : rho ^ 553 ≤ ((2 ^ 50 : Nat) : Rat)⁻¹ := by
  have hnat_split : 587 ^ 184 * 587 ^ 184 * 587 ^ 185 * 2 ^ 50 ≤ 625 ^ 184 * 625 ^ 184 * 625 ^ 185 := by decide
  have hdiv : ∀ (u v : Rat) (n : Nat), 0 < v → (u / v) ^ n = u ^ n / v ^ n := by
    intro u v n hv; induction n with
    | zero => simp only [Rat.pow_zero]; grind
    | succ k ih =>
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def]
      have hvk := rat_pow_pos hv k
      have h1 : (v ^ k * v) * ((v ^ k)⁻¹ * v⁻¹) = 1 := by
        calc _ = (v ^ k * (v ^ k)⁻¹) * (v * v⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
          _ = 1 := by grind
      have hne : v ^ k * v ≠ 0 := by have := rat_mul_pos hvk hv; grind
      have h2 := congrArg (fun z => (v ^ k * v)⁻¹ * z) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
      rw [← h2]; grind
  have h553 : rho ^ 553 = ((587 ^ 184 * 587 ^ 184 * 587 ^ 185 : Nat) : Rat) *
      ((625 ^ 184 * 625 ^ 184 * 625 ^ 185 : Nat) : Rat)⁻¹ := by
    have hsplit : rho ^ 553 = rho ^ 184 * rho ^ 184 * rho ^ 185 := by
      rw [← SubtreeBudgetProfile.rat_pow_add, ← SubtreeBudgetProfile.rat_pow_add]
    rw [hsplit]; unfold rho
    rw [hdiv 587 625 184 (by grind), hdiv 587 625 185 (by grind),
        Rat.div_def, Rat.div_def, Rat.natCast_mul, Rat.natCast_mul,
        Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow,
        Rat.natCast_pow, Rat.natCast_pow]
    have h625_184 := rat_pow_pos (by grind : (0 : Rat) < 625) 184
    have h625_185 := rat_pow_pos (by grind : (0 : Rat) < 625) 185
    have hinv3 : ∀ u v w : Rat, 0 < u → 0 < v → 0 < w → (u * v * w)⁻¹ = u⁻¹ * v⁻¹ * w⁻¹ := by
      intro u v w hu hv hw
      have h1 : (u * v * w) * (u⁻¹ * v⁻¹ * w⁻¹) = 1 := by
        calc _ = (u * u⁻¹) * (v * v⁻¹) * (w * w⁻¹) := by grind
          _ = 1 * 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
          _ = 1 := by grind
      have hne : u * v * w ≠ 0 := by have := rat_mul_pos (rat_mul_pos hu hv) hw; grind
      have h2 := congrArg (fun z => (u * v * w)⁻¹ * z) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2; exact h2.symm
    have h587r : ((587 : Nat) : Rat) = 587 := rfl
    have h625r : ((625 : Nat) : Rat) = 625 := rfl
    rw [h587r, h625r, hinv3 _ _ _ h625_184 h625_184 h625_185]; grind
  rw [h553]
  exact rat_nat_mul_inv_le (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide)) hnat_split

private theorem rho_pow_D_le (R : Nat) :
    rho ^ ((553 * (R + 32) + 49) / 50) ≤ ((2 ^ (R + 32) : Nat) : Rat)⁻¹ := by
  let D := (553 * (R + 32) + 49) / 50
  have hrho0 : 0 ≤ rho := by unfold rho; grind
  have hrho1 : rho ≤ 1 := by unfold rho; grind
  have hpow_mul : ∀ (u : Rat) (a b : Nat), u ^ (a * b) = (u ^ a) ^ b := by
    intro u a b; induction b with
    | zero => simp [Rat.pow_zero]
    | succ k ih => rw [Nat.mul_succ, SubtreeBudgetProfile.rat_pow_add, Rat.pow_succ, ih]
  have hpow_anti : ∀ {a b : Nat}, a ≤ b → rho ^ b ≤ rho ^ a := by
    intro a b hab; induction hab with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      rw [Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrho1 (rat_pow_nonneg hrho0 m)) (by simpa using ih)
  have h50D : 553 * (R + 32) ≤ 50 * D := by dsimp only [D]; omega
  have hle50 : (rho ^ D) ^ 50 ≤ (((2 ^ (R + 32) : Nat) : Rat)⁻¹) ^ 50 := by
    rw [← hpow_mul, Nat.mul_comm D 50]
    refine Rat.le_trans (hpow_anti h50D) ?_
    rw [hpow_mul]
    have h1 := DarbouxLog.rat_pow_le_pow (rat_pow_nonneg hrho0 553) rho_pow_553_le (R + 32)
    rw [rat_inv_pow2 50 (R + 32)] at h1
    rw [rat_inv_pow2 (R + 32) 50, Nat.mul_comm (R + 32) 50]
    exact h1
  exact Classical.byContradiction fun hgt => by
    have hlt : ((2 ^ (R + 32) : Nat) : Rat)⁻¹ < rho ^ D := by grind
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
          exact rat_lt_trans h1 h2
    have hcontra := hstrict _ _ 50 (rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide)))) hlt (by decide)
    exact rat_not_lt_of_le hcontra hle50

/-- Exact `Nat` leaf minority bound for every `R ≥ 400` and `D = ⌈553(R + 32) / 50⌉`. -/
theorem totalLeafMinority_bound {R : Nat} (hR : 400 ≤ R)
    {T : Tree ((553 * (R + 32) + 49) / 50) (2 ^ (4 * R))}
    (hT : ValidTree T) (hok : SubtreeOK R T)
    (x : Fin (width ((553 * (R + 32) + 49) / 50) (2 ^ (4 * R))) → Bool) :
    2 ^ (R + 18) * totalLeafMinority T x ≤ width ((553 * (R + 32) + 49) / 50) (2 ^ (4 * R)) := by
  let D := (553 * (R + 32) + 49) / 50
  let t_eta : Rat := ((2 ^ (R / 5) : Nat) : Rat)⁻¹
  have ht_eta : 0 < t_eta := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide)))
  have havg := avgLeafMinority_le hT hok x (t := 1) (t_eta := t_eta) (by grind) ht_eta
  have hm_pos : 0 < 2 ^ (4 * R) := Nat.pow_pos (by decide)
  have hn_pos : 0 < width D (2 ^ (4 * R)) := width_pos hm_pos
  have hn_r : (0 : Rat) < (width D (2 ^ (4 * R)) : Rat) := rat_natCast_pos hn_pos
  have hroot_le4 : gEnv 1 (GRat ((weight x : Rat) / (width D (2 ^ (4 * R)) : Rat)) + lam • subtreeCharge T x) ≤
      QReal.ofRat 4 := by
    let p : Rat := (weight x : Rat) / (width D (2 ^ (4 * R)) : Rat)
    have hp0 : 0 ≤ p := rat_div_nonneg (rat_natCast_nonneg _) hn_r
    have hp1 : p ≤ 1 := by rw [rat_div_le_iff hn_r]; have := Rat.natCast_le_natCast.mpr (SubtreeBudgetWords.weight_le _ x); grind
    have hH_le1 : HRat p ≤ QReal.ofRat 1 :=
      QReal.le_trans (HRat_le_ln_two hp0 hp1) (by have := ln_le_sub_one (by grind : (0 : Rat) < 2); rwa [show (2 : Rat) - 1 = 1 by grind] at this)
    have h2p_le : 2 * p * (1 - p) ≤ 1 / 2 := by
      have : 0 ≤ (2 * p - 1) * (2 * p - 1) := by
        by_cases h : 0 ≤ 2 * p - 1; · exact rat_mul_nonneg h h
        · have := rat_mul_nonneg (by grind : 0 ≤ -(2 * p - 1)) (by grind : 0 ≤ -(2 * p - 1)); grind
      grind
    have hG_le : GRat p ≤ QReal.ofRat (3 / 2) := by
      unfold GRat
      have := QReal.add_le_add hH_le1 (QReal.ofRat_le_ofRat.mpr h2p_le)
      rwa [← QReal.ofRat_add, show (1 : Rat) + 1 / 2 = 3 / 2 by grind] at this
    have hη_le : ((2 ^ (2 * R) : Nat) : Rat)⁻¹ ≤ 1 / 2 := by
      have h2 : 1 * 2 ≤ 2 ^ (2 * R) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ 2 * R); simpa using this
      have := rat_nat_mul_inv_le (a := 1) (b := 2 ^ (2 * R)) (c := 2) (Nat.pow_pos (by decide)) (by decide) h2
      simpa [Rat.div_def] using this
    have hC_le : subtreeCharge T x ≤ QReal.ofRat (3 / 2) := by
      have := QReal.le_trans (subtreeCharge_le_of_ok hT hok x)
        (QReal.add_le_add hH_le1 (QReal.ofRat_le_ofRat.mpr hη_le))
      rwa [← QReal.ofRat_add, show (1 : Rat) + 1 / 2 = 3 / 2 by grind] at this
    have hlam0 : 0 ≤ lam := by unfold lam; grind
    have harg := QReal.add_le_add hG_le (QReal.smul_le_smul_of_nonneg hlam0 hC_le)
    rw [← qreal_ofRat_mul, ← QReal.ofRat_add] at harg
    refine QReal.le_trans (gEnv_mono (by grind) harg) ?_
    unfold gEnv; rw [← qreal_ofRat_mul, ← QReal.ofRat_add, QReal.ofRat_le_ofRat]
    unfold lam; simp only [Rat.pow_succ, Rat.pow_zero]; grind
  have hrhoD := rho_pow_D_le R
  have hrho0 : 0 ≤ rho := by unfold rho; grind
  have hroot_term : (rho ^ D) • gEnv 1 (GRat ((weight x : Rat) / (width D (2 ^ (4 * R)) : Rat)) + lam • subtreeCharge T x) ≤
      QReal.ofRat (((2 ^ (R + 19) : Nat) : Rat)⁻¹) := by
    have h1 := QReal.smul_le_smul_of_nonneg (rat_pow_nonneg hrho0 D) hroot_le4
    rw [← qreal_ofRat_mul] at h1
    refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
    have h2 : rho ^ D * 4 ≤ ((2 ^ (R + 32) : Nat) : Rat)⁻¹ * 4 := rat_mul_le_mul_of_nonneg_right hrhoD (by grind)
    refine Rat.le_trans h2 ?_
    have hnat : 4 * 2 ^ (R + 19) ≤ 2 ^ (R + 32) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have := rat_nat_mul_inv_le (a := 4) (b := 2 ^ (R + 32)) (c := 2 ^ (R + 19))
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hnat
    rwa [Rat.mul_comm, show ((4 : Nat) : Rat) = 4 from rfl] at this
  have hslack_le : ((1 - rho ^ D) / (1 - rho)) • gEnv t_eta (QReal.ofRat (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹)) ≤
      QReal.ofRat (((2 ^ (R + 19) : Nat) : Rat)⁻¹) := by
    unfold gEnv; rw [← qreal_ofRat_mul, ← QReal.ofRat_add, ← qreal_ofRat_mul, QReal.ofRat_le_ofRat]
    have hinv_inv : t_eta⁻¹ = ((2 ^ (R / 5) : Nat) : Rat) := by
      dsimp only [t_eta]
      have hp := rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (R / 5))
      have h1 := Rat.mul_inv_cancel ((2 ^ (R / 5) : Nat) : Rat) (by grind)
      have h2 := congrArg (fun z => (((2 ^ (R / 5) : Nat) : Rat)⁻¹)⁻¹ * z) h1
      have hne : ((2 ^ (R / 5) : Nat) : Rat)⁻¹ ≠ 0 := by have := rat_inv_pos hp; grind
      rw [Rat.mul_comm ((2 ^ (R / 5) : Nat) : Rat), ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    have ht9 : t_eta ^ 9 = ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ := by
      dsimp only [t_eta]; rw [rat_inv_pow2 (R / 5) 9, Nat.mul_comm]
    have hpow_le : ((2 ^ (R / 5) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat)⁻¹ ≤ ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ :=
      rat_nat_mul_inv_le (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have hgap : 64 * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ ≤ ((2 ^ (R + 19) : Nat) : Rat)⁻¹ := by
      have := rat_nat_mul_inv_le (a := 64) (b := 2 ^ (9 * (R / 5))) (c := 2 ^ (R + 19))
        (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        (by rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
      simpa [show ((64 : Nat) : Rat) = 64 from rfl] using this
    have hcoeff : (1 - rho ^ D) / (1 - rho) ≤ 32 := by
      have hrhoD_nn : 0 ≤ rho ^ D := rat_pow_nonneg hrho0 D
      have h1mr : 0 < 1 - rho := by unfold rho; grind
      rw [rat_div_le_iff h1mr]
      have h1 : 1 - rho ^ D ≤ 1 := by grind
      have h2 : (1 : Rat) ≤ 32 * (1 - rho) := by unfold rho; grind
      exact Rat.le_trans h1 h2
    have hcoeff_nn : 0 ≤ (1 - rho ^ D) / (1 - rho) := by
      have h1 : rho ^ D ≤ 1 := by
        have := DarbouxLog.rat_pow_le_pow (a := rho) (b := 1) hrho0 (by unfold rho; grind) D
        simpa [show (1 : Rat) ^ D = 1 by induction D with | zero => rfl | succ k ih => rw [Rat.pow_succ, ih]; grind] using this
      exact rat_div_nonneg (by grind) (by unfold rho; grind)
    rw [hinv_inv, ht9]
    have hinner_le : (9 / 10 : Rat) * ((2 ^ (R / 5) : Nat) : Rat) * (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹) +
        (1 / 10 : Rat) * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ ≤
        2 * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hpow_le (by unfold lam; grind : 0 ≤ (9 / 10 : Rat) * lam)
      have hCnn : (0 : Rat) ≤ ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ := by
        have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (9 * (R / 5)))); grind
      have hrew : (9 / 10 : Rat) * ((2 ^ (R / 5) : Nat) : Rat) * (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹) =
          (9 / 10 : Rat) * lam * (((2 ^ (R / 5) : Nat) : Rat) * ((2 ^ (2 * R) : Nat) : Rat)⁻¹) := by grind
      rw [hrew]
      have h2 : (9 / 10 : Rat) * lam * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ +
          (1 / 10 : Rat) * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ ≤
          2 * ((2 ^ (9 * (R / 5)) : Nat) : Rat)⁻¹ := by
        have hcoef : (9 / 10 : Rat) * lam + 1 / 10 ≤ 2 := by unfold lam; grind
        have := rat_mul_le_mul_of_nonneg_right hcoef hCnn; grind
      grind
    have hprod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hinner_le hcoeff_nn)
      (rat_mul_le_mul_of_nonneg_right hcoeff
        (rat_mul_nonneg (by grind) (by have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (9 * (R / 5)))); grind)))
    exact Rat.le_trans hprod (by grind)
  have htotal := QReal.le_trans havg (QReal.add_le_add hroot_term hslack_le)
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
    have hne : ((2 ^ (R + 18) : Nat) : Rat) * 2 ≠ 0 := by grind
    have hc := congrArg (fun z => (((2 ^ (R + 18) : Nat) : Rat) * 2)⁻¹ * z) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul,
        ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul] at hc; exact hc
  rw [hdouble, rat_div_le_iff hn_r] at htotal
  have h18_pos : (0 : Rat) < ((2 ^ (R + 18) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hmul := Rat.mul_le_mul_of_nonneg_left htotal (by grind : 0 ≤ ((2 ^ (R + 18) : Nat) : Rat))
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.one_mul, ← Rat.natCast_mul] at hmul
  exact Rat.natCast_le_natCast.mp hmul

end SubtreeBudgetBound

end