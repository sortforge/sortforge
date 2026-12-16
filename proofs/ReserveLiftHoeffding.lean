module

public import ReserveLiftAnalytic
public import ReserveLiftOpenMean
public import PolarSweepConc

/-!
# `ReserveLiftHoeffding`: Exact Bernoulli Pinsker, Hoeffding Lemma, and McDiarmid Engine

Pure core Lean 4.35.0.
Proves:
1. `bernoulli_pinsker`: `2 * (q - a)^2 ≤ q * ln(q/a) + (1 - q) * ln((1 - q)/(1 - a))`.
2. `hoeffding_step_exact`: `ln(1 - a + a * r) - a • ln r ≤ lam^2 / 8` for `a ∈ [0, 1]`, `r ≥ 1`, `ln r ≤ lam`.
3. `exp_approx_bounds` & `exists_rat_ln_between`: dense rational approximations to `exp(±C)` in `QReal`.
4. `mcdiarmid_of_mgf`: exact `-2 * s^2 / n` tail bound from a subgaussian MGF family.
-/

@[expose] public section

namespace ReserveLiftHoeffding

open DarbouxLog SubtreeBudgetLog PolarSweepConc ReserveLiftAnalytic ReserveLiftOpenMean

theorem rat_nat_gt (q : Rat) (hq : 0 ≤ q) : ∃ K : Nat, 0 < K ∧ q < (K : Rat) := by
  refine ⟨ratFloorNat q + 1, Nat.succ_pos _, ?_⟩
  have ⟨_, h2⟩ := ratFloorNat_spec hq
  rwa [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]

private theorem pinsker_step {q t0 t1 : Rat}
    (ht0 : 0 < t0) (ht01 : t0 < t1) (ht1q : t1 ≤ q) (hq1 : q < 1) :
    QReal.ofRat (4 * (t1 - t0) * (q - t1)) ≤
      q • (ln t1 - ln t0) + (1 - q) • (ln (1 - t1) - ln (1 - t0)) := by
  have ht1 : 0 < t1 := by grind
  have h1t0 : 0 < 1 - t0 := by grind
  have h1t1 : 0 < 1 - t1 := by grind
  have h1 : QReal.ofRat ((t1 - t0) / t1) ≤ ln t1 - ln t0 := by
    have hle := ln_le_sub_one (rat_div_pos ht0 ht1)
    rw [ln_div ht0 ht1] at hle
    have hneg := qreal_neg_le_neg hle
    rw [← QReal.ofRat_neg, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg, QReal.add_comm, ← QReal.sub_eq_add_neg] at hneg
    have heq : -(t0 / t1 - 1) = (t1 - t0) / t1 := by
      have hself : t1 / t1 = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
      rw [← hself, rat_div_sub_div]; grind
    rwa [heq] at hneg
  have h2 : QReal.ofRat (-((t1 - t0) / (1 - t1))) ≤ ln (1 - t1) - ln (1 - t0) := by
    have hle := ln_le_sub_one (rat_div_pos h1t0 h1t1)
    rw [ln_div h1t0 h1t1] at hle
    have hneg := qreal_neg_le_neg hle
    rw [← QReal.ofRat_neg, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg, QReal.add_comm, ← QReal.sub_eq_add_neg] at hneg
    have heq : -((1 - t0) / (1 - t1) - 1) = -((t1 - t0) / (1 - t1)) := by
      have hself : (1 - t1) / (1 - t1) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
      have hsub : (1 - t0) / (1 - t1) - (1 - t1) / (1 - t1) = (t1 - t0) / (1 - t1) := by
        rw [rat_div_sub_div]; congr 1; grind
      rw [hself] at hsub; rw [hsub]
    rwa [heq] at hneg
  have hcomb := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ q) h1)
    (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - q) h2)
  rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add] at hcomb
  refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hcomb
  have hprod : 0 < t1 * (1 - t1) := rat_mul_pos ht1 h1t1
  have hprod_le : t1 * (1 - t1) ≤ 1 / 4 := by
    by_cases h : 0 ≤ t1 - 1 / 2
    · have := rat_mul_nonneg h h; grind
    · have := rat_mul_nonneg (show 0 ≤ -(t1 - 1 / 2) by grind) (show 0 ≤ -(t1 - 1 / 2) by grind); grind
  have hnum : q * ((t1 - t0) / t1) + (1 - q) * -((t1 - t0) / (1 - t1)) =
      (t1 - t0) * (q - t1) / (t1 * (1 - t1)) := by
    have hm : (q * ((t1 - t0) / t1) + (1 - q) * -((t1 - t0) / (1 - t1))) * (t1 * (1 - t1)) = (t1 - t0) * (q - t1) := by
      rw [Rat.add_mul,
          show q * ((t1 - t0) / t1) * (t1 * (1 - t1)) = q * (((t1 - t0) / t1) * t1) * (1 - t1) by grind,
          rat_div_mul_cancel (by grind),
          show (1 - q) * -((t1 - t0) / (1 - t1)) * (t1 * (1 - t1)) = -(1 - q) * t1 * (((t1 - t0) / (1 - t1)) * (1 - t1)) by grind,
          rat_div_mul_cancel (by grind)]; grind
    have := congrArg (· / (t1 * (1 - t1))) hm
    rwa [rat_mul_div_cancel (by grind)] at this
  rw [hnum, rat_le_div_iff hprod]
  have hnn : 0 ≤ (t1 - t0) * (q - t1) := rat_mul_nonneg (by grind) (by grind)
  have hmul := Rat.mul_le_mul_of_nonneg_left hprod_le hnn; grind

private theorem pinsker_telescope {a q : Rat} (ha0 : 0 < a) (haq : a < q) (hq1 : q < 1) (N : Nat) (hN : 0 < N) :
    QReal.ofRat (2 * (q - a) ^ 2 - 2 * (q - a) ^ 2 / (N : Rat)) ≤
      q • ln (q / a) + (1 - q) • ln ((1 - q) / (1 - a)) := by
  let h := (q - a) / (N : Rat)
  have hNr : (0 : Rat) < (N : Rat) := rat_natCast_pos hN
  have hh : 0 < h := rat_div_pos (by grind) hNr
  let t : Nat → Rat := fun k => a + (k : Rat) * h
  have htN : t N = q := by dsimp only [t, h]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]; grind
  have hsum : ∀ m : Nat, m ≤ N →
      QReal.ofRat (2 * h ^ 2 * ((m : Rat) * (2 * (N : Rat) - (m : Rat) - 1))) ≤
        q • (ln (t m) - ln a) + (1 - q) • (ln (1 - t m) - ln (1 - a)) := by
    intro m; induction m with
    | zero =>
      intro _
      have ht0 : t 0 = a := by dsimp only [t]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
      rw [ht0, QReal.sub_eq_add_neg, QReal.add_neg_cancel, QReal.smul_zero,
          QReal.sub_eq_add_neg, QReal.add_neg_cancel, QReal.smul_zero, QReal.add_zero,
          show ((0 : Nat) : Rat) = 0 from rfl, show 2 * h ^ 2 * (0 * (2 * (N : Rat) - 0 - 1)) = 0 by grind]
      exact QReal.le_refl _
    | succ k ih =>
      intro hk
      have htk0 : 0 < t k := by have := rat_mul_nonneg (rat_natCast_nonneg k) (by grind : 0 ≤ h); dsimp only [t]; grind
      have htk1 : t k < t (k + 1) := by dsimp only [t]; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
      have htkq : t (k + 1) ≤ q := by
        rw [← htN]; dsimp only [t]
        have := rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (by grind : 0 ≤ h); grind
      have hadd := QReal.add_le_add (ih (by omega)) (pinsker_step htk0 htk1 htkq hq1)
      rw [← QReal.ofRat_add] at hadd
      have hdiff_t : t (k + 1) - t k = h := by dsimp only [t]; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
      have hq_sub : q - t (k + 1) = ((N : Rat) - ((k : Rat) + 1)) * h := by
        rw [← htN]; dsimp only [t]; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
      have hlhs : 2 * h ^ 2 * ((k : Rat) * (2 * (N : Rat) - (k : Rat) - 1)) + 4 * (t (k + 1) - t k) * (q - t (k + 1)) =
          2 * h ^ 2 * (((k + 1 : Nat) : Rat) * (2 * (N : Rat) - ((k + 1 : Nat) : Rat) - 1)) := by
        rw [hdiff_t, hq_sub, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
      have hrhs : (q • (ln (t k) - ln a) + (1 - q) • (ln (1 - t k) - ln (1 - a))) +
          (q • (ln (t (k + 1)) - ln (t k)) + (1 - q) • (ln (1 - t (k + 1)) - ln (1 - t k))) =
          q • (ln (t (k + 1)) - ln a) + (1 - q) • (ln (1 - t (k + 1)) - ln (1 - a)) := by
        have htel : ∀ x y z : QReal, (y - x) + (z - y) = z - x := fun x y z => by
          simp only [QReal.sub_eq_add_neg]
          have : (y + -x) + (z + -y) = (z + -x) + (y + -y) := by ac_rfl
          rw [this, QReal.add_neg_cancel, QReal.add_zero]
        have hre : (q • (ln (t k) - ln a) + (1 - q) • (ln (1 - t k) - ln (1 - a))) +
            (q • (ln (t (k + 1)) - ln (t k)) + (1 - q) • (ln (1 - t (k + 1)) - ln (1 - t k))) =
            (q • (ln (t k) - ln a) + q • (ln (t (k + 1)) - ln (t k))) +
            ((1 - q) • (ln (1 - t k) - ln (1 - a)) + (1 - q) • (ln (1 - t (k + 1)) - ln (1 - t k))) := by ac_rfl
        rw [hre, ← QReal.smul_add, ← QReal.smul_add, htel, htel]
      rwa [hlhs, hrhs] at hadd
  have hfin := hsum N (Nat.le_refl N)
  rw [htN, ← ln_div (by grind) ha0, ← ln_div (by grind) (by grind)] at hfin
  have hlhs_fin : 2 * h ^ 2 * ((N : Rat) * (2 * (N : Rat) - (N : Rat) - 1)) =
      2 * (q - a) ^ 2 - 2 * (q - a) ^ 2 / (N : Rat) := by
    have hNne : (N : Rat) ≠ 0 := by grind
    have hhN : h * (N : Rat) = q - a := rat_div_mul_cancel hNne
    have hh2N2 : h ^ 2 * (N : Rat) ^ 2 = (q - a) ^ 2 := by
      rw [show h ^ 2 * (N : Rat) ^ 2 = (h * (N : Rat)) * (h * (N : Rat)) by grind, hhN]; grind
    have hh2N : h ^ 2 * (N : Rat) = (q - a) ^ 2 / (N : Rat) := by
      rw [← hh2N2, show h ^ 2 * (N : Rat) ^ 2 = (h ^ 2 * (N : Rat)) * (N : Rat) by grind, rat_mul_div_cancel hNne]
    rw [show 2 * h ^ 2 * ((N : Rat) * (2 * (N : Rat) - (N : Rat) - 1)) =
        2 * (h ^ 2 * (N : Rat) ^ 2) - 2 * (h ^ 2 * (N : Rat)) by grind, hh2N2, hh2N]
    rw [Rat.div_def, Rat.div_def]; grind
  rwa [hlhs_fin] at hfin

theorem bernoulli_pinsker {a q : Rat} (ha0 : 0 < a) (haq : a ≤ q) (hq1 : q < 1) :
    QReal.ofRat (2 * (q - a) ^ 2) ≤ q • ln (q / a) + (1 - q) • ln ((1 - q) / (1 - a)) := by
  by_cases heq : a = q
  · subst heq
    have h1 : a / a = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    have h2 : (1 - a) / (1 - a) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    rw [h1, h2, ln_one, QReal.smul_zero, QReal.smul_zero, QReal.add_zero, show 2 * (a - a) ^ 2 = 0 by grind]
    exact QReal.le_refl _
  · refine qreal_le_of_forall_pos fun ε hε => ?_
    obtain ⟨N, hN, hNgt⟩ := rat_nat_gt (2 * (q - a) ^ 2 / ε)
      (rat_div_nonneg (rat_mul_nonneg (by decide) (rat_pow_nonneg (by grind) 2)) hε)
    have htel := pinsker_telescope ha0 (by grind) hq1 N hN
    have hrem : 2 * (q - a) ^ 2 / (N : Rat) ≤ ε := by
      rw [rat_div_le_iff (rat_natCast_pos hN)]
      have h1 := (rat_div_le_iff hε).mp (by grind : 2 * (q - a) ^ 2 / ε ≤ (N : Rat)); grind
    have hle : QReal.ofRat (2 * (q - a) ^ 2) ≤ QReal.ofRat (2 * (q - a) ^ 2 - 2 * (q - a) ^ 2 / (N : Rat)) + QReal.ofRat ε := by
      rw [← QReal.ofRat_add]; exact QReal.ofRat_le_ofRat.mpr (by grind)
    exact QReal.le_trans hle (QReal.add_le_add htel (QReal.le_refl _))

theorem hoeffding_step_exact {a r lam : Rat}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 ≤ r) (hlam : ln r ≤ QReal.ofRat lam) :
    ln (1 - a + a * r) - a • ln r ≤ QReal.ofRat (lam ^ 2 / 8) := by
  have hlam2 : (0 : Rat) ≤ lam ^ 2 / 8 := by
    have : 0 ≤ lam * lam := by
      by_cases h : 0 ≤ lam; · exact rat_mul_nonneg h h
      · have := rat_mul_nonneg (show 0 ≤ -lam by grind) (show 0 ≤ -lam by grind); grind
    grind
  by_cases ha_eq0 : a = 0
  · subst ha_eq0; rw [show (1 : Rat) - 0 + 0 * r = 1 by grind, ln_one, QReal.zero_smul, QReal.sub_eq_add_neg, QReal.add_neg_cancel]
    exact QReal.ofRat_le_ofRat.mpr (by grind)
  · by_cases ha_eq1 : a = 1
    · subst ha_eq1; rw [show (1 : Rat) - 1 + 1 * r = r by grind, QReal.one_smul, QReal.sub_eq_add_neg, QReal.add_neg_cancel]
      exact QReal.ofRat_le_ofRat.mpr (by grind)
    · let y := 1 - a + a * r
      have hy : 0 < y := by have := rat_mul_nonneg ha0 (by grind : 0 ≤ r); dsimp only [y]; grind
      let q := a * r / y
      have hq_ge : a ≤ q := by
        dsimp only [q]; rw [rat_le_div_iff hy]; dsimp only [y]
        have := rat_mul_nonneg (rat_mul_nonneg ha0 (by grind : 0 ≤ 1 - a)) (by grind : 0 ≤ r - 1); grind
      have h1mq : 1 - q = (1 - a) / y := by
        have h1 : (1 : Rat) = y / y := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
        dsimp only [q]; conv => lhs; arg 1; rw [h1]
        rw [rat_div_sub_div]; congr 1; dsimp only [y]; grind
      have hq1 : q < 1 := by have := rat_div_pos (by grind : 0 < 1 - a) hy; grind
      have hpin := bernoulli_pinsker (by grind : 0 < a) hq_ge hq1
      have hqa : q / a = r / y := by
        dsimp only [q]; rw [rat_div_div (by grind) (by grind), Rat.mul_comm y a, rat_mul_div_mul_left ha_eq0 (by grind)]
      have h1qa : (1 - q) / (1 - a) = 1 / y := by
        rw [h1mq, rat_div_div (by grind) (by grind), Rat.mul_comm y (1 - a),
            show (1 - a) / ((1 - a) * y) = ((1 - a) * 1) / ((1 - a) * y) by grind,
            rat_mul_div_mul_left (by grind) (by grind)]
      rw [hqa, h1qa, ln_div (by grind) hy, ln_div (by decide) hy, ln_one,
          QReal.sub_eq_add_neg 0, QReal.zero_add, QReal.smul_sub, QReal.smul_neg] at hpin
      have hkl : q • ln r - q • ln y + -((1 - q) • ln y) = q • ln r - ln y := by
        simp only [QReal.sub_eq_add_neg]
        rw [QReal.add_assoc, ← QReal.neg_add, ← QReal.add_smul, show q + (1 - q) = 1 by grind, QReal.one_smul]
      rw [hkl] at hpin
      have hvar : ln y - a • ln r ≤ (q - a) • ln r - QReal.ofRat (2 * (q - a) ^ 2) := by
        have h1 := QReal.add_le_add hpin (QReal.le_refl (ln y - a • ln r - QReal.ofRat (2 * (q - a) ^ 2)))
        have hl : QReal.ofRat (2 * (q - a) ^ 2) + (ln y - a • ln r - QReal.ofRat (2 * (q - a) ^ 2)) = ln y - a • ln r := by
          simp only [QReal.sub_eq_add_neg]
          have : QReal.ofRat (2 * (q - a) ^ 2) + (ln y + -(a • ln r) + -QReal.ofRat (2 * (q - a) ^ 2)) =
              (ln y + -(a • ln r)) + (QReal.ofRat (2 * (q - a) ^ 2) + -QReal.ofRat (2 * (q - a) ^ 2)) := by ac_rfl
          rw [this, QReal.add_neg_cancel, QReal.add_zero]
        have hr' : (q • ln r - ln y) + (ln y - a • ln r - QReal.ofRat (2 * (q - a) ^ 2)) =
            (q - a) • ln r - QReal.ofRat (2 * (q - a) ^ 2) := by
          simp only [QReal.sub_eq_add_neg]
          have : (q • ln r + -ln y) + (ln y + -(a • ln r) + -QReal.ofRat (2 * (q - a) ^ 2)) =
              (q • ln r + -(a • ln r)) + (-ln y + ln y) + -QReal.ofRat (2 * (q - a) ^ 2) := by ac_rfl
          rw [this, QReal.neg_add_cancel, QReal.add_zero, ← QReal.neg_smul, ← QReal.add_smul]; congr 2; grind
        rwa [hl, hr'] at h1
      have hlam_step := qreal_sub_le_sub (QReal.smul_le_smul_of_nonneg (show 0 ≤ q - a by grind) hlam)
        (QReal.le_refl (QReal.ofRat (2 * (q - a) ^ 2)))
      rw [← qreal_ofRat_mul, ← QReal.ofRat_sub] at hlam_step
      refine QReal.le_trans (QReal.le_trans hvar hlam_step) (QReal.ofRat_le_ofRat.mpr ?_)
      have hsq : 0 ≤ (q - a - lam / 4) * (q - a - lam / 4) := by
        by_cases h : 0 ≤ q - a - lam / 4; · exact rat_mul_nonneg h h
        · have := rat_mul_nonneg (show 0 ≤ -(q - a - lam / 4) by grind) (show 0 ≤ -(q - a - lam / 4) by grind); grind
      grind

/-! ### Section 2: Dense Rational Approximations to `exp(±C)` & McDiarmid Engine -/

theorem exp_approx_bounds {t : Rat} {K : Nat} (ht : 0 ≤ t) (hK : 0 < K) :
    let r := (1 + t / (K : Rat)) ^ K
    1 ≤ r ∧ ln r ≤ QReal.ofRat t ∧ QReal.ofRat (t - t ^ 2 / (2 * (K : Rat))) ≤ ln r := by
  intro r
  have hKr : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hu0 : 0 ≤ t / (K : Rat) := rat_div_nonneg ht hKr
  have h1u : (1 : Rat) ≤ 1 + t / (K : Rat) := by grind
  have hr1 : (1 : Rat) ≤ r := by
    have := rat_pow_mono_exp h1u (Nat.zero_le K); rwa [Rat.pow_zero] at this
  have hln_eq : ln r = (K : Rat) • ln (1 + t / (K : Rat)) := ln_pow (by grind) K
  have hub : ln r ≤ QReal.ofRat t := by
    rw [hln_eq]
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg K) (ln_le_sub_one (by grind : 0 < 1 + t / (K : Rat)))
    rw [← qreal_ofRat_mul, show (K : Rat) * (1 + t / (K : Rat) - 1) = (t / (K : Rat)) * (K : Rat) by grind,
        rat_div_mul_cancel (by grind)] at h1
    exact h1
  have hlb : QReal.ofRat (t - t ^ 2 / (2 * (K : Rat))) ≤ ln r := by
    rw [hln_eq]
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg K) (ln_one_add_ge_quad hu0)
    rw [← qreal_ofRat_mul] at h1
    have heq : (K : Rat) * (t / (K : Rat) - (t / (K : Rat)) ^ 2 / 2) = t - t ^ 2 / (2 * (K : Rat)) := by
      have hKne : (K : Rat) ≠ 0 := by grind
      have h1' : (K : Rat) * (t / (K : Rat)) = t := by rw [Rat.mul_comm, rat_div_mul_cancel hKne]
      have h2' : (K : Rat) * ((t / (K : Rat)) ^ 2 / 2) = t ^ 2 / (2 * (K : Rat)) := by
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        have hinv : (2 * (K : Rat))⁻¹ = 2⁻¹ * (K : Rat)⁻¹ := by
          have := congrArg (· * (2 * (K : Rat))⁻¹) (show (2 * (K : Rat)) * (2⁻¹ * (K : Rat)⁻¹) = 1 by
            rw [show (2 * (K : Rat)) * (2⁻¹ * (K : Rat)⁻¹) = (2 * 2⁻¹) * ((K : Rat) * (K : Rat)⁻¹) by grind,
                Rat.mul_inv_cancel _ (by decide), Rat.mul_inv_cancel _ hKne, Rat.mul_one])
          rw [Rat.mul_comm (2 * (K : Rat)), Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one, Rat.one_mul] at this
          exact this.symm
        have : (K : Rat) * ((t * (K : Rat)⁻¹) ^ 2 * 2⁻¹) = t ^ 2 * ((K : Rat) * (K : Rat)⁻¹) * (2 * (K : Rat))⁻¹ := by
          rw [hinv]; grind
        rw [this, Rat.mul_inv_cancel _ hKne, Rat.mul_one]
      rw [show (K : Rat) * (t / (K : Rat) - (t / (K : Rat)) ^ 2 / 2) =
          (K : Rat) * (t / (K : Rat)) - (K : Rat) * ((t / (K : Rat)) ^ 2 / 2) by grind, h1', h2']
    rwa [heq] at h1
  exact ⟨hr1, hub, hlb⟩

theorem exists_rat_ln_between {C ε : Rat} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ α : Rat, 0 < α ∧ QReal.ofRat (-C) ≤ ln α ∧ ln α ≤ QReal.ofRat (-C + ε) := by
  obtain ⟨K, hK, hKgt⟩ := rat_nat_gt (C ^ 2 / (2 * ε))
    (rat_div_nonneg (rat_pow_nonneg hC 2) (by grind))
  have ⟨hr1, hub, hlb⟩ := exp_approx_bounds hC hK
  let r := (1 + C / (K : Rat)) ^ K
  refine ⟨r⁻¹, rat_inv_pos (by grind), ?_, ?_⟩
  · rw [ln_inv (by grind)]; have := qreal_neg_le_neg hub; rwa [← QReal.ofRat_neg] at this
  · rw [ln_inv (by grind)]
    have hneg := qreal_neg_le_neg hlb
    rw [← QReal.ofRat_neg] at hneg
    refine QReal.le_trans hneg (QReal.ofRat_le_ofRat.mpr ?_)
    have h1 : C ^ 2 / (2 * (K : Rat)) ≤ ε := by
      rw [rat_div_le_iff (by have := rat_natCast_pos hK; grind : 0 < 2 * (K : Rat))]
      have h2 := (rat_div_le_iff (by grind : 0 < 2 * ε)).mp (by grind : C ^ 2 / (2 * ε) ≤ (K : Rat)); grind
    grind

theorem mcdiarmid_of_mgf {p μ s : Rat} {n T : Nat} (hn : 0 < n) (hp : 0 < p)
    (hs : 0 ≤ s) (hT : μ + s ≤ (T : Rat))
    (hmgf : ∀ r lam : Rat, 1 ≤ r → ln r ≤ QReal.ofRat lam →
      ln (p * r ^ T) ≤ μ • ln r + QReal.ofRat ((n : Rat) * (lam ^ 2 / 8))) :
    ln p ≤ QReal.ofRat (-2 * s ^ 2 / (n : Rat)) := by
  have hnr : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
  let t : Rat := 4 * s / (n : Rat)
  have ht0 : 0 ≤ t := rat_div_nonneg (by grind) hnr
  refine qreal_le_of_forall_pos fun ε hε => ?_
  obtain ⟨K, hK, hKgt⟩ := rat_nat_gt (s * t ^ 2 / (2 * ε))
    (rat_div_nonneg (rat_mul_nonneg hs (rat_pow_nonneg ht0 2)) (by grind))
  have ⟨hr1, hub, hlb⟩ := exp_approx_bounds ht0 hK
  let r := (1 + t / (K : Rat)) ^ K
  have hln := hmgf r t hr1 hub
  rw [ln_mul hp (rat_pow_pos (by grind) T), ln_pow (by grind) T] at hln
  have hsub : ln p ≤ -(((T : Rat) - μ) • ln r) + QReal.ofRat ((n : Rat) * (t ^ 2 / 8)) := by
    have h1 := QReal.add_le_add hln (QReal.le_refl (-((T : Rat) • ln r)))
    rw [QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero] at h1
    have hrew : μ • ln r + QReal.ofRat ((n : Rat) * (t ^ 2 / 8)) + -((T : Rat) • ln r) =
        -(((T : Rat) - μ) • ln r) + QReal.ofRat ((n : Rat) * (t ^ 2 / 8)) := by
      have : μ • ln r + QReal.ofRat ((n : Rat) * (t ^ 2 / 8)) + -((T : Rat) • ln r) =
          (μ • ln r + -((T : Rat) • ln r)) + QReal.ofRat ((n : Rat) * (t ^ 2 / 8)) := by ac_rfl
      rw [this, ← QReal.neg_smul, ← QReal.add_smul, ← QReal.neg_smul]; congr 2; grind
    rwa [hrew] at h1
  have hs_le : QReal.ofRat (s * (t - t ^ 2 / (2 * (K : Rat)))) ≤ ((T : Rat) - μ) • ln r := by
    have hq1 : QReal.ofRat (s * (t - t ^ 2 / (2 * (K : Rat)))) ≤ s • ln r := by
      rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg hs hlb
    have hq2 : s • ln r ≤ ((T : Rat) - μ) • ln r := by
      have hnn := QReal.smul_le_smul_of_nonneg (show 0 ≤ (T : Rat) - μ - s by grind) (ln_nonneg hr1)
      rw [QReal.smul_zero] at hnn
      have hdiff' : ((T : Rat) - μ) • ln r - s • ln r = ((T : Rat) - μ - s) • ln r := by
        rw [QReal.sub_eq_add_neg, ← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      rw [← hdiff'] at hnn; exact qreal_sub_nonneg_iff.mp hnn
    exact QReal.le_trans hq1 hq2
  have hfin := QReal.le_trans hsub (QReal.add_le_add (by have := qreal_neg_le_neg hs_le; rwa [← QReal.ofRat_neg] at this) (QReal.le_refl _))
  rw [← QReal.ofRat_add] at hfin
  rw [← QReal.ofRat_add]
  refine QReal.le_trans hfin (QReal.ofRat_le_ofRat.mpr ?_)
  have hrem : s * (t ^ 2 / (2 * (K : Rat))) ≤ ε := by
    have h1 : s * t ^ 2 / (2 * (K : Rat)) ≤ ε := by
      rw [rat_div_le_iff (by have := rat_natCast_pos hK; grind : 0 < 2 * (K : Rat))]
      have h2 := (rat_div_le_iff (by grind : 0 < 2 * ε)).mp (by grind : s * t ^ 2 / (2 * ε) ≤ (K : Rat)); grind
    rwa [show s * (t ^ 2 / (2 * (K : Rat))) = s * t ^ 2 / (2 * (K : Rat)) by rw [Rat.div_def, Rat.div_def]; grind]
  have hopt : -s * t + (n : Rat) * (t ^ 2 / 8) = -2 * s ^ 2 / (n : Rat) := by
    have hne : (n : Rat) ≠ 0 := by grind
    have h1 : t * (n : Rat) = 4 * s := rat_div_mul_cancel hne
    have h2 : (n : Rat) * (t ^ 2 / 8) = 2 * s ^ 2 / (n : Rat) := by
      have hm : (n : Rat) * (t ^ 2 / 8) * (n : Rat) = 2 * s ^ 2 := by
        rw [show (n : Rat) * (t ^ 2 / 8) * (n : Rat) = (t * (n : Rat)) * (t * (n : Rat)) / 8 by rw [Rat.div_def, Rat.div_def]; grind, h1]; grind
      have := congrArg (· / (n : Rat)) hm; rwa [rat_mul_div_cancel hne] at this
    have h3 : -s * t = -4 * s ^ 2 / (n : Rat) := by dsimp only [t]; rw [Rat.div_def, Rat.div_def]; grind
    rw [h3, h2, rat_div_add_div]; grind
  grind

end ReserveLiftHoeffding

end
