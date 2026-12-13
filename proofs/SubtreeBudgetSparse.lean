module

public import SubtreeBudgetLog

/-!
# `SubtreeBudgetSparse`: Dual Inequality on the Sparse Region `0 ≤ p ≤ 2⁻¹⁶`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves `lemma_dual_sparse`: for every rational `0 ≤ p ≤ 1 / 65536` and `0 ≤ d ≤ p`,
with `a = 7 / 20` and `b = 0`, we have `(1 + a)⁻⁹ + (1 + b)⁻⁹ ≤ 2 ρ¹⁰` and `0 ≤ BRat p d a b`.
-/

@[expose] public section

namespace SubtreeBudgetSparse

open DarbouxLog SubtreeBudgetLog

/-! ### Dual Multiplier Admissibility for `(a, b) = (7/20, 0)` -/

theorem sparse_weights_valid :
    ((1 + (7 / 20 : Rat)) ^ 9)⁻¹ + ((1 + (0 : Rat)) ^ 9)⁻¹ ≤ 2 * rho ^ 10 := by
  unfold rho
  have hnat : (20 ^ 9 + 27 ^ 9) * 625 ^ 10 ≤ 2 * 587 ^ 10 * 27 ^ 9 := by decide
  have hcast : (((20 ^ 9 + 27 ^ 9) * 625 ^ 10 : Nat) : Rat) ≤
      ((2 * 587 ^ 10 * 27 ^ 9 : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
  have hl : ((1 + (7 / 20 : Rat)) ^ 9)⁻¹ + ((1 + (0 : Rat)) ^ 9)⁻¹ =
      ((20 ^ 9 + 27 ^ 9 : Nat) : Rat) / ((27 ^ 9 : Nat) : Rat) := by
    have h1 : (1 + (7 / 20 : Rat)) ^ 9 = ((27 ^ 9 : Nat) : Rat) / ((20 ^ 9 : Nat) : Rat) := by
      have : (1 + (7 / 20 : Rat)) = (27 : Rat) / (20 : Rat) := by grind
      rw [this]; grind
    grind
  have hr : 2 * (587 / 625 : Rat) ^ 10 =
      ((2 * 587 ^ 10 : Nat) : Rat) / ((625 ^ 10 : Nat) : Rat) := by grind
  rw [hl, hr]
  have hd1 : (0 : Rat) < ((27 ^ 9 : Nat) : Rat) := rat_natCast_pos (by decide)
  have hd2 : (0 : Rat) < ((625 ^ 10 : Nat) : Rat) := rat_natCast_pos (by decide)
  rw [rat_div_le_iff hd1, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (((625 ^ 10 : Nat) : Rat)⁻¹),
      ← Rat.mul_assoc, ← Rat.div_def, rat_le_div_iff hd2]
  rw [Rat.natCast_mul, Rat.natCast_mul] at hcast; exact hcast

/-! ### Elementary Scaling and Boundary Lemmas -/

theorem hRat_mul_pos {p u : Rat} (hp : 0 < p) (hu : 0 ≤ u) :
    hRat (p * u) = p • (u • (-ln p) + hRat u) := by
  by_cases huz : u = 0
  · subst huz
    rw [show p * 0 = 0 by grind, hRat_zero, QReal.zero_smul, QReal.zero_add, QReal.smul_zero]
  · have hup : 0 < u := by grind
    have hpu : 0 < p * u := rat_mul_pos hp hup
    unfold hRat
    simp only [hpu, hup, ↓reduceIte]
    rw [ln_mul hp hup, QReal.smul_add, QReal.smul_add, QReal.smul_smul, QReal.smul_smul,
        QReal.smul_neg, ← QReal.neg_smul]
    congr 1; congr 1; grind

theorem hRat_one_sub_ge {x : Rat} (hx1 : x < 1) :
    QReal.ofRat (x * (1 - x)) ≤ hRat (1 - x) := by
  have hpos : 0 < 1 - x := by grind
  unfold hRat; simp only [hpos, ↓reduceIte]
  have hln := ln_le_sub_one hpos
  rw [show 1 - x - 1 = -x by grind] at hln
  have hneg := qreal_neg_le_neg hln
  rw [← QReal.ofRat_neg, show - -x = x by grind] at hneg
  have hmul := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 - x) hneg
  rw [← qreal_ofRat_mul, QReal.smul_neg, ← QReal.neg_smul, Rat.mul_comm (1 - x) x] at hmul
  exact hmul

theorem HRat_scale_ge {p u : Rat} (hp : 0 < p) (hu : 0 ≤ u) (hpu : p * u < 1) :
    p • (u • (-ln p) + hRat u + QReal.ofRat (u * (1 - p * u))) ≤ HRat (p * u) := by
  unfold HRat
  rw [hRat_mul_pos hp hu, QReal.smul_add, QReal.smul_add, ← qreal_ofRat_mul]
  have h2 := hRat_one_sub_ge hpu
  rw [show p * (u * (1 - p * u)) = p * u * (1 - p * u) by grind]
  exact QReal.add_le_add (QReal.le_refl _) h2

theorem HRat_scale_le {p u : Rat} (hp : 0 < p) (hu : 0 ≤ u) (hpu : p * u ≤ 1) :
    HRat (p * u) ≤ p • (u • (-ln p) + hRat u + QReal.ofRat u) := by
  unfold HRat
  rw [hRat_mul_pos hp hu, QReal.smul_add, QReal.smul_add, ← qreal_ofRat_mul, QReal.smul_add]
  have h2 := hRat_le_one_sub (x := 1 - p * u) (by grind)
  rw [show 1 - (1 - p * u) = p * u by grind] at h2
  exact QReal.add_le_add (QReal.le_refl _) h2

theorem JRat_scale_le {p z : Rat} (hp : 0 < p) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hp2 : p * (1 + z) ≤ 1) :
    JRat p (p * z) ≤
      p • (((1 - z) + 2 * z) • (-ln p) + hRat (1 - z) + (2 : Rat) • hRat z
        + QReal.ofRat (1 + z)) := by
  unfold JRat
  have he : p - p * z = p * (1 - z) := by grind
  have hs : p + p * z = p * (1 + z) := by grind
  rw [he, hs, hRat_mul_pos hp (by grind : 0 ≤ 1 - z), hRat_mul_pos hp hz0]
  have htail := hRat_le_one_sub (x := 1 - p * (1 + z)) (by grind)
  rw [show 1 - (1 - p * (1 + z)) = p * (1 + z) by grind] at htail
  have hsum := QReal.add_le_add
    (QReal.le_refl (p • ((1 - z) • -ln p + hRat (1 - z)) + (2 : Rat) • (p • (z • -ln p + hRat z))))
    htail
  have hrhs :
      p • ((1 - z) • -ln p + hRat (1 - z)) + (2 : Rat) • (p • (z • -ln p + hRat z)) +
        QReal.ofRat (p * (1 + z)) =
      p • (((1 - z) + 2 * z) • (-ln p) + hRat (1 - z) + (2 : Rat) • hRat z
        + QReal.ofRat (1 + z)) := by
    simp only [QReal.smul_add, QReal.smul_smul, ← qreal_ofRat_mul, QReal.add_smul]
    have h1 : (2 * (p * z)) • -ln p = (p * (2 * z)) • -ln p := by congr 1; grind
    have h2 : (2 * p) • hRat z = (p * 2) • hRat z := by congr 1; grind
    rw [h1, h2]; ac_rfl
  rwa [hrhs] at hsum

/-- Tangency of `t ln t` at `t = 2`: for `1 ≤ t ≤ 2` (`e = 2 - t`),
    `(2 : Rat) • ln 2 - (2 - t) • (QReal.ofRat 1 + ln 2) ≤ t • ln t`. -/
theorem t_ln_t_ge {t : Rat} (ht1 : 1 ≤ t) :
    (2 : Rat) • ln 2 - (2 - t) • (QReal.ofRat 1 + ln 2) ≤ t • ln t := by
  have ht0 : 0 < t := by grind
  have h2t : 0 < 2 / t := rat_div_pos (by grind) ht0
  have hle := ln_le_sub_one h2t
  rw [ln_div (by grind) ht0] at hle
  have hmul := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ t) hle
  rw [QReal.smul_sub, ← qreal_ofRat_mul,
      show t * (2 / t - 1) = 2 - t by
        rw [Rat.div_def]; have := Rat.mul_inv_cancel t (by grind); grind] at hmul
  -- `t • ln 2 - t • ln t ≤ ofRat (2 - t)`
  have h1 := QReal.add_le_add hmul (QReal.le_refl (t • ln t - QReal.ofRat (2 - t)))
  have hl : t • ln 2 - t • ln t + (t • ln t - QReal.ofRat (2 - t)) =
      (2 : Rat) • ln 2 - (2 - t) • (QReal.ofRat 1 + ln 2) := by
    rw [QReal.smul_add, ← qreal_ofRat_mul, show (2 - t) * 1 = 2 - t by grind]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add]
    have hln : (2 : Rat) • ln 2 + -((2 - t) • ln 2) = t • ln 2 := by
      rw [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
    have hcan : -(t • ln t) + t • ln t = 0 := by rw [QReal.add_comm, QReal.add_neg_cancel]
    calc t • ln 2 + -(t • ln t) + (t • ln t + -QReal.ofRat (2 - t))
        = t • ln 2 + (-(t • ln t) + t • ln t) + -QReal.ofRat (2 - t) := by ac_rfl
      _ = t • ln 2 + -QReal.ofRat (2 - t) := by rw [hcan, QReal.add_zero]
      _ = (2 : Rat) • ln 2 + -((2 - t) • ln 2) + -QReal.ofRat (2 - t) := by rw [hln]
      _ = (2 : Rat) • ln 2 + (-QReal.ofRat (2 - t) + -((2 - t) • ln 2)) := by ac_rfl
  have hr : QReal.ofRat (2 - t) + (t • ln t - QReal.ofRat (2 - t)) = t • ln t := by
    rw [QReal.sub_eq_add_neg, QReal.add_comm (t • ln t), ← QReal.add_assoc,
        QReal.add_neg_cancel, QReal.zero_add]
  rwa [hl, hr] at h1

theorem neg_ln_p_ge {p : Rat} (hp0 : 0 < p) (hp1 : p ≤ 1 / 65536) :
    QReal.ofRat (32 / 3) ≤ -ln p := by
  have hpow : (2 : Rat) ^ 16 = 65536 := by decide +kernel
  have h1 : (2 : Rat) ^ 16 ≤ p⁻¹ := by
    rw [hpow]
    have hmul := rat_mul_le_mul_of_nonneg_right hp1 (by have := rat_inv_pos hp0; grind : 0 ≤ p⁻¹)
    rw [Rat.mul_inv_cancel p (by grind)] at hmul
    have h2 := Rat.mul_le_mul_of_nonneg_left hmul (by grind : (0 : Rat) ≤ 65536)
    grind
  have hln := ln_mono (by grind : (0 : Rat) < 2 ^ 16) h1
  rw [ln_pow (by grind) 16, ln_inv hp0] at hln
  have h2 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 16) ln_two_ge_two_thirds
  rw [← qreal_ofRat_mul, show (16 : Rat) * (2 / 3) = 32 / 3 by grind] at h2
  exact QReal.le_trans h2 hln

/-! ### Main Sparse-Region Theorem -/

/-- Dual inequality on `0 ≤ p ≤ 2⁻¹⁶`: with `(a, b) = (7/20, 0)`, `0 ≤ BRat p d a b`. -/
theorem BRat_sparse_nonneg {p d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 65536)
    (hd0 : 0 ≤ d) (hdp : d ≤ p) :
    (0 : QReal) ≤ BRat p d (7 / 20) 0 := by
  by_cases hpz : p = 0
  · subst hpz
    have hdz : d = 0 := by grind
    subst hdz
    rw [BRat_expand]
    simp only [show (0 - 0 : Rat) = 0 by grind, show (0 + 0 : Rat) = 0 by grind,
               HRat_zero, JRat, hRat_zero, show (1 - 0 : Rat) = 1 by grind, hRat_one,
               QReal.smul_zero, QReal.zero_add]
    have hpoly : (4 * 0 * 0 + 2 * (7 / 20) * (0 * 0 - 0) + 2 * 0 * (0 * 0 - 0) : Rat) = 0 := by grind
    rw [hpoly, QReal.sub_eq_add_neg, QReal.sub_eq_add_neg, QReal.sub_eq_add_neg,
        qreal_neg_zero, QReal.zero_add, QReal.zero_add, QReal.zero_add,
        show QReal.ofRat 0 = (0 : QReal) from rfl, QReal.zero_add]
    exact QReal.le_refl 0
  have hpp : 0 < p := by grind
  let z := d / p
  let e := 1 - z
  let t := 1 + z
  have hz0 : 0 ≤ z := rat_div_nonneg hd0 hpp
  have hz1 : z ≤ 1 := by rw [rat_div_le_iff hpp]; grind
  have he0 : 0 ≤ e := by grind
  have ht1 : 1 ≤ t := by grind
  have ht2 : t ≤ 2 := by grind
  have hd_eq : d = p * z := by rw [show z = d / p from rfl, Rat.mul_comm, rat_div_mul_cancel (by grind)]
  have hl_eq : p - d = p * e := by rw [hd_eq]; grind
  have hs_eq : p + d = p * t := by rw [hd_eq]; grind
  have h1 : QReal.ofRat (32 / 3) ≤ -ln p := neg_ln_p_ge hpp hp1
  have hHp := HRat_scale_ge (u := 1) hpp (by grind) (by grind)
  rw [show p * 1 = p by grind, QReal.one_smul, hRat_one, QReal.add_zero,
      show 1 * (1 - p) = 1 - p by grind] at hHp
  have hJ := JRat_scale_le hpp hz0 hz1 (by grind)
  have hHl := HRat_scale_le (u := e) hpp he0 (by grind)
  have hHs := HRat_scale_le (u := t) hpp (by grind) (by grind)
  -- Assemble `p • core ≤ BRat p d (7/20) 0`
  rw [BRat_expand, hl_eq, hs_eq, hd_eq]
  have hcore_le :
      p • ((14 / 25 * e) • (-ln p) - (81 / 25 : Rat) • hRat e + t • ln t
           - (14 / 5 : Rat) • hRat z - QReal.ofRat ((7 / 50) * e + (24 / 5) * p)) ≤
      (24 / 5 : Rat) • HRat p - (7 / 5 : Rat) • JRat p (p * z)
      - (1 + 12 / 5 * (7 / 20) : Rat) • HRat (p * e)
      - (1 + 12 / 5 * 0 : Rat) • HRat (p * t)
      + QReal.ofRat (4 * (p * z) * (p * z) + 2 * (7 / 20) * ((p * e) * (p * e) - p * e)
          + 2 * 0 * ((p * t) * (p * t) - p * t)) := by
    have hA := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 24 / 5) hHp
    have hB := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 7 / 5) hJ)
    have hC := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 + 12 / 5 * (7 / 20)) hHl)
    have hD := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 + 12 / 5 * 0) hHs)
    have hE : QReal.ofRat (-(7 / 10) * (p * e)) ≤
        QReal.ofRat (4 * (p * z) * (p * z) + 2 * (7 / 20) * ((p * e) * (p * e) - p * e)
          + 2 * 0 * ((p * t) * (p * t) - p * t)) := by
      refine QReal.ofRat_le_ofRat.mpr ?_
      have hsq1 : 0 ≤ (p * z) * (p * z) := rat_mul_nonneg (rat_mul_nonneg hp0 hz0) (rat_mul_nonneg hp0 hz0)
      have hsq2 : 0 ≤ (p * e) * (p * e) := rat_mul_nonneg (rat_mul_nonneg hp0 he0) (rat_mul_nonneg hp0 he0)
      grind
    have hcomb := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add hA hB) hC) hD) hE
    have hht : hRat t = -(t • ln t) := by
      unfold hRat; simp only [show (0 : Rat) < t by grind, ↓reduceIte, QReal.neg_smul]
    have hlhs :
        p • ((14 / 25 * e) • (-ln p) - (81 / 25 : Rat) • hRat e + t • ln t
             - (14 / 5 : Rat) • hRat z - QReal.ofRat ((7 / 50) * e + (24 / 5) * p)) =
        (24 / 5 : Rat) • (p • (-ln p + QReal.ofRat (1 - p)))
        + -((7 / 5 : Rat) • (p • ((e + 2 * z) • -ln p + hRat e + (2 : Rat) • hRat z + QReal.ofRat t)))
        + -((1 + 12 / 5 * (7 / 20) : Rat) • (p • (e • -ln p + hRat e + QReal.ofRat e)))
        + -((1 + 12 / 5 * 0 : Rat) • (p • (t • -ln p + hRat t + QReal.ofRat t)))
        + QReal.ofRat (-(7 / 10) * (p * e)) := by
      rw [hht]
      simp only [QReal.smul_add, QReal.smul_smul, QReal.smul_neg,
                 ← qreal_ofRat_mul, QReal.sub_eq_add_neg, QReal.neg_add, ← QReal.neg_smul]
      have hw :
          (24 / 5 * -p) • ln p + (-(7 / 5 * (p * -(e + 2 * z)))) • ln p +
          (-((1 + 12 / 5 * (7 / 20)) * (p * -e))) • ln p + (-((1 + 12 / 5 * 0) * (p * -t))) • ln p =
          (p * -(14 / 25 * e)) • ln p := by
        simp only [← QReal.add_smul]; congr 1; grind
      have hhe :
          (-(7 / 5 * p)) • hRat e + (-((1 + 12 / 5 * (7 / 20)) * p)) • hRat e =
          (p * -(81 / 25)) • hRat e := by
        rw [← QReal.add_smul]; congr 1; grind
      have hhz : (-(7 / 5 * (p * 2))) • hRat z = (p * -(14 / 5)) • hRat z := by
        congr 1; grind
      have htl : (-((1 + 12 / 5 * 0) * (p * -t))) • ln t = (p * t) • ln t := by congr 1; grind
      have hof :
          QReal.ofRat (24 / 5 * (p * (1 - p)))
          + -QReal.ofRat (7 / 5 * (p * t))
          + -QReal.ofRat ((1 + 12 / 5 * (7 / 20)) * (p * e))
          + -QReal.ofRat ((1 + 12 / 5 * 0) * (p * t))
          + QReal.ofRat (-(7 / 10) * (p * e)) =
          -QReal.ofRat (p * ((7 / 50) * e + (24 / 5) * p)) := by
        simp only [← QReal.ofRat_neg, ← QReal.ofRat_add]; congr 1; grind
      rw [← hw, ← hhe, ← hhz, ← htl, ← hof]; ac_rfl
    rw [hlhs]; simpa only [QReal.sub_eq_add_neg] using hcomb
  -- Bound the inner bracket ≥ 0
  have hcore_pos :
      (0 : QReal) ≤
        (14 / 25 * e) • (-ln p) - (81 / 25 : Rat) • hRat e + t • ln t
        - (14 / 5 : Rat) • hRat z - QReal.ofRat ((7 / 50) * e + (24 / 5) * p) := by
    have b1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 14 / 25 * e) h1
    have b2 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 81 / 25) (hRat_le_three_eighths he0))
    have b3 : QReal.ofRat (4 / 3 - 2 * e) ≤ t • ln t := by
      have ht := t_ln_t_ge ht1
      have h2e : 2 - t = e := by grind
      rw [h2e] at ht
      have hl1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) ln_two_ge_two_thirds
      have hl2 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg he0
        (QReal.add_le_add (QReal.le_refl (QReal.ofRat 1)) ln_two_le_one))
      have hcomb := QReal.add_le_add hl1 hl2
      rw [← qreal_ofRat_mul, ← QReal.ofRat_add, ← qreal_ofRat_mul,
          ← QReal.ofRat_neg, ← QReal.ofRat_add] at hcomb
      have heq : (2 : Rat) * (2 / 3) + -(e * (1 + 1)) = 4 / 3 - 2 * e := by grind
      rw [heq] at hcomb
      exact QReal.le_trans hcomb ht
    have b4 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 14 / 5) (hRat_le_one_sub hz0))
    have b5 : -QReal.ofRat ((7 / 50) * e + (24 / 5) * (1 / 65536)) ≤
        -QReal.ofRat ((7 / 50) * e + (24 / 5) * p) :=
      qreal_neg_le_neg (QReal.ofRat_le_ofRat.mpr (by grind))
    have hsum := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add b1 b2) b3) b4) b5
    have hnum : (0 : QReal) ≤
        (14 / 25 * e) • QReal.ofRat (32 / 3)
        + -((81 / 25 : Rat) • QReal.ofRat (3 / 8))
        + QReal.ofRat (4 / 3 - 2 * e)
        + -((14 / 5 : Rat) • QReal.ofRat (1 - z))
        + -QReal.ofRat ((7 / 50) * e + (24 / 5) * (1 / 65536)) := by
      simp only [← qreal_ofRat_mul, ← QReal.ofRat_neg, ← QReal.ofRat_add]
      exact QReal.ofRat_le_ofRat.mpr (by grind)
    exact QReal.le_trans hnum (by simpa only [QReal.sub_eq_add_neg] using hsum)
  have hmul := QReal.smul_le_smul_of_nonneg hp0 hcore_pos
  rw [QReal.smul_zero] at hmul
  exact QReal.le_trans hmul hcore_le

end SubtreeBudgetSparse

end
