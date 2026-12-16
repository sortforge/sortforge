module

public import SubtreeBudgetSparse

/-!
# `ImageCollisionLog`: Potential Components, Concavity, and 8-Term AM-GM

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines the contraction ratio `rho = 9347 / 10000`, the two-factor potential
components `XRat p = p * (1 - p)` and `Y0Rat p = (13/25) H(p) - (4/5) XRat p`,
and proves elementary positivity, symmetry, concavity, `B ≥ 0`, `H(p)/p`
antitonicity, and 8-term / 7-term AM-GM on `Rat`.
-/

@[expose] public section

namespace ImageCollisionLog

open DarbouxLog SubtreeBudgetLog SubtreeBudgetSparse

/-- Contraction ratio `ρ = 9347 / 10000`. -/
def rhoIC : Rat := 9347 / 10000

/-- Variance factor `X(p) = p (1 - p)`. -/
def XRat (p : Rat) : Rat := p * (1 - p)

/-- Entropy-deficit base factor `Y_0(p) = (13/25) H(p) - (4/5) p(1 - p)`. -/
def Y0Rat (p : Rat) : QReal :=
  (13 / 25 : Rat) • HRat p - QReal.ofRat ((4 / 5 : Rat) * XRat p)

theorem XRat_nonneg {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ XRat p :=
  rat_mul_nonneg hp0 (by grind)

theorem XRat_symm (p : Rat) : XRat (1 - p) = XRat p := by
  unfold XRat; grind

theorem XRat_le_quarter (p : Rat) : XRat p ≤ 1 / 4 := by
  unfold XRat
  have : 0 ≤ (2 * p - 1) * (2 * p - 1) := by
    by_cases h : 0 ≤ 2 * p - 1; · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -(2 * p - 1)) (by grind : 0 ≤ -(2 * p - 1)); grind
  grind

theorem XRat_ge_half_min {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (1 / 2 : Rat) * min p (1 - p) ≤ XRat p := by
  unfold XRat; by_cases h : p ≤ 1 - p
  · rw [show min p (1 - p) = p by simp [min, h]]
    have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 / 2 ≤ 1 - p) hp0; grind
  · rw [show min p (1 - p) = 1 - p by simp [min, h]]
    have := rat_mul_le_mul_of_nonneg_right (by grind : 1 / 2 ≤ p) (by grind : 0 ≤ 1 - p); grind

theorem XRat_concave {x y θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * XRat x + θ * XRat y ≤ XRat ((1 - θ) * x + θ * y) := by
  unfold XRat
  have hsq : 0 ≤ (x - y) * (x - y) := by
    by_cases h : 0 ≤ x - y; · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -(x - y)) (by grind : 0 ≤ -(x - y)); grind
  have := rat_mul_nonneg (rat_mul_nonneg hθ0 (by grind : 0 ≤ 1 - θ)) hsq; grind

theorem hRat_ge_XRat {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : QReal.ofRat (XRat x) ≤ hRat x := by
  by_cases h0 : x = 0
  · subst h0; unfold XRat; rw [hRat_zero]; simp only [Rat.zero_mul]; exact QReal.le_refl _
  · have h := hRat_one_sub_ge (by grind : 1 - x < 1); rw [show 1 - (1 - x) = x by grind] at h
    unfold XRat; rwa [show x * (1 - x) = (1 - x) * x by grind]

theorem HRat_ge_two_XRat {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QReal.ofRat (2 * XRat p) ≤ HRat p := by
  unfold HRat
  have h2 := hRat_ge_XRat (by grind : 0 ≤ 1 - p) (by grind : 1 - p ≤ 1); rw [XRat_symm] at h2
  have hsum := QReal.add_le_add (hRat_ge_XRat hp0 hp1) h2
  rwa [← QReal.ofRat_add, show XRat p + XRat p = 2 * XRat p by grind] at hsum

theorem Y0Rat_ge {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QReal.ofRat ((6 / 25 : Rat) * XRat p) ≤ Y0Rat p := by
  unfold Y0Rat
  have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 13 / 25) (HRat_ge_two_XRat hp0 hp1)
  rw [← qreal_ofRat_mul] at h1
  have h2 := qreal_sub_le_sub h1 (QReal.le_refl (QReal.ofRat ((4 / 5 : Rat) * XRat p)))
  rwa [← QReal.ofRat_sub, show (13 / 25 : Rat) * (2 * XRat p) - (4 / 5 : Rat) * XRat p = (6 / 25 : Rat) * XRat p by grind] at h2

theorem Y0Rat_nonneg {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (0 : QReal) ≤ Y0Rat p :=
  QReal.le_trans (QReal.ofRat_le_ofRat.mpr (rat_mul_nonneg (by grind) (XRat_nonneg hp0 hp1)))
    (Y0Rat_ge hp0 hp1)

theorem Y0Rat_symm (p : Rat) : Y0Rat (1 - p) = Y0Rat p := by
  unfold Y0Rat; rw [HRat_symm p, XRat_symm]

/-- Depth-1 child-budget cap `B(p, d) = J(p, d) - 2 d ln 2` is always nonnegative. -/
theorem B_nonneg {p d : Rat} (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) :
    (0 : QReal) ≤ JRat p d - (2 * d) • ln 2 := by
  unfold JRat
  have hl : (0 : QReal) ≤ hRat (p - d) := hRat_nonneg (by grind) (by grind)
  have hr : (0 : QReal) ≤ hRat (1 - (p + d)) := hRat_nonneg (by grind) (by grind)
  have hmid : (0 : QReal) ≤ (2 : Rat) • hRat d - (2 * d) • ln 2 := by
    by_cases hdz : d = 0
    · subst hdz; rw [hRat_zero, QReal.smul_zero, show (2 : Rat) * 0 = 0 by grind,
        QReal.zero_smul, QReal.sub_eq_add_neg, qreal_neg_zero, QReal.add_zero]
      exact QReal.le_refl 0
    · have hdp_pos : 0 < d := by grind
      have h2d_pos : 0 < 2 * d := by grind
      have h2d_le1 : 2 * d ≤ 1 := by grind
      have hln_le : ln (2 * d) ≤ 0 := by
        have h := ln_mono h2d_pos h2d_le1; rwa [ln_one] at h
      have hneg := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 2 * d) (qreal_neg_le_neg hln_le)
      rw [qreal_neg_zero, QReal.smul_zero] at hneg
      have heq : (2 * d) • -ln (2 * d) = (2 : Rat) • hRat d - (2 * d) • ln 2 := by
        unfold hRat; simp only [hdp_pos, ↓reduceIte]
        rw [ln_mul (by grind : (0 : Rat) < 2) hdp_pos, QReal.neg_add, QReal.smul_add,
            QReal.smul_neg, QReal.smul_neg, QReal.smul_smul,
            show (2 : Rat) * -d = -(2 * d) by grind, QReal.neg_smul,
            QReal.sub_eq_add_neg, QReal.add_comm]
      rwa [heq] at hneg
  have h1 := QReal.add_le_add (QReal.add_le_add hl hmid) hr
  rw [QReal.zero_add, QReal.zero_add] at h1
  have hrew : hRat (p - d) + ((2 : Rat) • hRat d - (2 * d) • ln 2) + hRat (1 - (p + d)) =
      hRat (p - d) + (2 : Rat) • hRat d + hRat (1 - (p + d)) - (2 * d) • ln 2 := by
    simp only [QReal.sub_eq_add_neg]; ac_rfl
  rwa [hrew] at h1

/-- Antitonicity of `H(p) / p` on `(0, 1]`: for `0 < p ≤ q ≤ 1`, `q⁻¹ • H(q) ≤ p⁻¹ • H(p)`. -/
theorem HRat_div_p_anti {p q : Rat} (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    q⁻¹ • HRat q ≤ p⁻¹ • HRat p := by
  have hq0 : 0 < q := by grind
  let θ := p / q
  have hθ0 : 0 ≤ θ := rat_div_nonneg (by grind) hq0
  have hθ1 : θ ≤ 1 := by rw [rat_div_le_iff hq0]; grind
  have hconc := HRat_concave (p0 := 0) (p1 := q) (t := θ) (by grind) (by grind) (by grind) hq1 hθ0 hθ1
  rw [HRat_zero, QReal.smul_zero, QReal.zero_add] at hconc
  have hpt : (1 - θ) * 0 + θ * q = p := by
    dsimp only [θ]; rw [Rat.mul_zero, Rat.zero_add, rat_div_mul_cancel (by grind)]
  rw [hpt] at hconc
  have hmul := QReal.smul_le_smul_of_nonneg (by have := rat_inv_pos hp0; grind : 0 ≤ p⁻¹) hconc
  rw [QReal.smul_smul] at hmul
  have hsimp : p⁻¹ * θ = q⁻¹ := by
    dsimp only [θ]; rw [Rat.div_def, ← Rat.mul_assoc, Rat.inv_mul_cancel p (by grind), Rat.one_mul]
  rwa [hsimp] at hmul

/-- Tangent lower bound for convex `t ln t`: for `t, tc > 0`, `t (ln tc + 1) - tc ≤ t ln t`. -/
theorem t_ln_t_tangent {t tc : Rat} (ht : 0 < t) (htc : 0 < tc) :
    t • (ln tc + QReal.ofRat 1) - QReal.ofRat tc ≤ t • ln t := by
  have hle := ln_le_sub_one (rat_div_pos htc ht); rw [ln_div htc ht] at hle
  have hm := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ t) hle
  rw [QReal.smul_sub, ← qreal_ofRat_mul,
      show t * (tc / t - 1) = tc - t by rw [Rat.div_def]; have := Rat.mul_inv_cancel t (by grind); grind] at hm
  have h1 := QReal.add_le_add hm (QReal.le_refl (t • ln t - QReal.ofRat (tc - t)))
  have hl : t • ln tc - t • ln t + (t • ln t - QReal.ofRat (tc - t)) =
      t • (ln tc + QReal.ofRat 1) - QReal.ofRat tc := by
    rw [QReal.smul_add, ← qreal_ofRat_mul, show t * 1 = t by grind]; simp only [QReal.sub_eq_add_neg]
    have hcan : -(t • ln t) + t • ln t = 0 := by rw [QReal.add_comm, QReal.add_neg_cancel]
    have hof : -QReal.ofRat (tc - t) = QReal.ofRat t + -QReal.ofRat tc := by
      rw [← QReal.ofRat_neg, ← QReal.ofRat_neg, ← QReal.ofRat_add]; congr 1; grind
    calc _ = t • ln tc + (-(t • ln t) + t • ln t) + -QReal.ofRat (tc - t) := by ac_rfl
      _ = t • ln tc + QReal.ofRat t + -QReal.ofRat tc := by rw [hcan, QReal.add_zero, hof]; ac_rfl
  have hr : QReal.ofRat (tc - t) + (t • ln t - QReal.ofRat (tc - t)) = t • ln t := by
    rw [QReal.sub_eq_add_neg, QReal.add_comm (t • ln t), ← QReal.add_assoc, QReal.add_neg_cancel, QReal.zero_add]
  rwa [hl, hr] at h1

private theorem amgm2_sq {x y : Rat} : 4 * x * y ≤ (x + y) ^ 2 := by
  have hsq : 0 ≤ (x - y) * (x - y) := by
    by_cases h : 0 ≤ x - y
    · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -(x - y)) (by grind : 0 ≤ -(x - y)); grind
  rw [Rat.pow_succ, Rat.pow_one]; grind

private theorem rat_sq_le_sq {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hx) (rat_mul_le_mul_of_nonneg_right h (by grind))

private theorem amgm4_31 {a c : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    256 * (a ^ 3 * c) ≤ (3 * a + c) ^ 4 := by
  have h1 : 4 * (2 * a) * (a + c) ≤ (3 * a + c) ^ 2 := by
    have := amgm2_sq (x := 2 * a) (y := a + c); rwa [show 2 * a + (a + c) = 3 * a + c by grind] at this
  have h2 : 4 * a * c ≤ (a + c) ^ 2 := amgm2_sq
  have h1sq := rat_sq_le_sq
    (rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4) (by grind : 0 ≤ 2 * a)) (by grind : 0 ≤ a + c)) h1
  have h1sq' : 64 * a ^ 2 * (a + c) ^ 2 ≤ (3 * a + c) ^ 4 := by
    have hpow4 : ((3 * a + c) ^ 2) ^ 2 = (3 * a + c) ^ 4 := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hl : (4 * (2 * a) * (a + c)) ^ 2 = 64 * a ^ 2 * (a + c) ^ 2 := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    rwa [hl, hpow4] at h1sq
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (rat_mul_nonneg (by grind : (0 : Rat) ≤ 64) (rat_pow_nonneg ha 2))
  have hl3 : 64 * a ^ 2 * (4 * a * c) = 256 * (a ^ 3 * c) := by
    simp only [Rat.pow_succ, Rat.pow_zero]; grind
  exact Rat.le_trans (by rwa [hl3] at h3) h1sq'

/-- 8-term AM-GM on `Rat`: `8^8 * a^3 * b^4 * c ≤ (3a + 4b + c)^8` for `a, b, c ≥ 0`. -/
theorem amgm8_rat {a b c : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (8 : Rat) ^ 8 * (a ^ 3 * b ^ 4 * c) ≤ (3 * a + 4 * b + c) ^ 8 := by
  have h1 : 4 * (3 * a + c) * (4 * b) ≤ (3 * a + 4 * b + c) ^ 2 := by
    have := amgm2_sq (x := 3 * a + c) (y := 4 * b)
    rwa [show 3 * a + c + 4 * b = 3 * a + 4 * b + c by grind] at this
  have hnn1 : 0 ≤ 4 * (3 * a + c) * (4 * b) :=
    rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4) (by grind : 0 ≤ 3 * a + c)) (by grind : 0 ≤ 4 * b)
  have h2 := rat_sq_le_sq hnn1 h1
  have h3 := rat_sq_le_sq (rat_pow_nonneg hnn1 2) h2
  have hrhs : (((3 * a + 4 * b + c) ^ 2) ^ 2) ^ 2 = (3 * a + 4 * b + c) ^ 8 := by
    simp only [Rat.pow_succ, Rat.pow_zero]; grind
  have hlhs : ((4 * (3 * a + c) * (4 * b)) ^ 2) ^ 2 = 65536 * (3 * a + c) ^ 4 * b ^ 4 := by
    simp only [Rat.pow_succ, Rat.pow_zero]; grind
  rw [hlhs, hrhs] at h3
  have h4 := rat_mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (amgm4_31 ha hc) (by grind : (0 : Rat) ≤ 65536))
    (rat_pow_nonneg hb 4)
  have heq : 65536 * (256 * (a ^ 3 * c)) * b ^ 4 = (8 : Rat) ^ 8 * (a ^ 3 * b ^ 4 * c) := by
    have h8 : (8 : Rat) ^ 8 = 16777216 := by decide
    rw [h8]; grind
  exact Rat.le_trans (by rwa [heq] at h4) h3

/-- 7-term AM-GM on `Rat`: if `α, β ≥ 0` and `3 α + 4 β = 7`, then `α^3 * β^4 ≤ 1`. -/
theorem amgm7_rat {α β : Rat} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 3 * α + 4 * β = 7) :
    α ^ 3 * β ^ 4 ≤ 1 := by
  have h := amgm8_rat hα hβ (by grind : (0 : Rat) ≤ 1)
  rw [show 3 * α + 4 * β + 1 = 8 by grind, Rat.mul_one] at h
  have hpos : (0 : Rat) < (8 : Rat) ^ 8 := rat_pow_pos (by grind) 8
  have hm := Rat.mul_le_mul_of_nonneg_left h (by have := rat_inv_pos hpos; grind : 0 ≤ ((8 : Rat) ^ 8)⁻¹)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul] at hm
  exact hm

/-- Exact expansion of the `Y`-margin in terms of `H`, `J`, `ln 2`, and `X`. -/
theorem AY_expand (p d v0 v1 a b u : Rat) :
    (2 : Rat) • (Y0Rat p + IRat p d) -
      (v0 • Y0Rat (p - d) + v1 • Y0Rat (p + d) + a • HRat (p - d) + b • HRat (p + d) +
        u • (JRat p d - (2 * d) • ln 2)) =
    (76 / 25 : Rat) • HRat p + -((1 + u) • JRat p d)
      + -(((13 / 25 : Rat) * v0 + a) • HRat (p - d))
      + -(((13 / 25 : Rat) * v1 + b) • HRat (p + d))
      + (2 * u * d) • ln 2
      + QReal.ofRat ((4 / 5 : Rat) * (v0 * XRat (p - d) + v1 * XRat (p + d) - 2 * XRat p)) := by
  unfold Y0Rat IRat
  simp only [QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_neg, QReal.smul_smul,
             QReal.neg_add, QReal.neg_neg, ← qreal_ofRat_mul, ← QReal.neg_smul]
  have r1 : (2 * (13 / 25) : Rat) • HRat p + (2 : Rat) • HRat p = (76 / 25 : Rat) • HRat p := by
    rw [← QReal.add_smul]; congr 1; grind
  have r2 : (2 * -(1 / 2) : Rat) • JRat p d + (-u) • JRat p d = (-(1 + u)) • JRat p d := by
    rw [← QReal.add_smul]; congr 1; grind
  have r3 : (-(v0 * (13 / 25))) • HRat (p - d) + (-a) • HRat (p - d) =
      (-((13 / 25 : Rat) * v0 + a)) • HRat (p - d) := by
    rw [← QReal.add_smul]; congr 1; grind
  have r4 : (-(v1 * (13 / 25))) • HRat (p + d) + (-b) • HRat (p + d) =
      (-((13 / 25 : Rat) * v1 + b)) • HRat (p + d) := by
    rw [← QReal.add_smul]; congr 1; grind
  have r5 : (-(u * -(2 * d))) • ln 2 = (2 * u * d) • ln 2 := by congr 1; grind
  have r6 : -QReal.ofRat (2 * (4 / 5 * XRat p)) + QReal.ofRat (v0 * (4 / 5 * XRat (p - d))) +
      QReal.ofRat (v1 * (4 / 5 * XRat (p + d))) =
      QReal.ofRat (4 / 5 * (v0 * XRat (p - d) + v1 * XRat (p + d) - 2 * XRat p)) := by
    simp only [← QReal.ofRat_neg, ← QReal.ofRat_add]; congr 1; grind
  rw [← r1, ← r2, ← r3, ← r4, ← r5, ← r6]; ac_rfl

/-- Converting `0 ≤ A - B` in `QReal` to `B ≤ A`. -/
theorem qreal_le_of_sub_nonneg {A B : QReal} (h : (0 : QReal) ≤ A - B) : B ≤ A := by
  have hadd := QReal.add_le_add h (QReal.le_refl B)
  rw [QReal.zero_add, QReal.sub_eq_add_neg, QReal.add_assoc, QReal.add_comm (-B),
      QReal.add_neg_cancel, QReal.add_zero] at hadd
  exact hadd

theorem rat_div_pow {u v : Rat} (n : Nat) (hv : 0 < v) : (u / v) ^ n = u ^ n / v ^ n := by
  induction n with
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

theorem rat_inv_div {u v : Rat} (hu : 0 < u) (hv : 0 < v) : (u / v)⁻¹ = v / u := by
  have hmul : (u / v) * (v / u) = 1 := by
    rw [Rat.div_def, Rat.div_def]
    calc u * v⁻¹ * (v * u⁻¹) = (u * u⁻¹) * (v⁻¹ * v) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel u (by grind), Rat.inv_mul_cancel v (by grind)]
      _ = 1 := by grind
  have huv : u / v ≠ 0 := by have := rat_div_pos hu hv; grind
  have h1 := congrArg (fun z => (u / v)⁻¹ * z) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ huv, Rat.one_mul, Rat.mul_one] at h1
  exact h1.symm

private theorem rat_w3v4_div {M w v : Nat} (hM : 0 < M) :
    ((w : Rat) / (M : Rat)) ^ 3 * ((v : Rat) / (M : Rat)) ^ 4 =
      ((w ^ 3 * v ^ 4 : Nat) : Rat) / ((M ^ 7 : Nat) : Rat) := by
  have hMr : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
  rw [rat_div_pow 3 hMr, rat_div_pow 4 hMr, Rat.div_def, Rat.div_def, Rat.div_def,
      Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow, Rat.natCast_pow]
  have hm7 : (M : Rat) ^ 3 * (M : Rat) ^ 4 = (M : Rat) ^ 7 := by
    simp only [Rat.pow_succ, Rat.pow_zero]; grind
  have h1 : (M : Rat) ^ 7 * (((M : Rat) ^ 3)⁻¹ * ((M : Rat) ^ 4)⁻¹) = 1 := by
    rw [← hm7]
    calc _ = ((M : Rat) ^ 3 * ((M : Rat) ^ 3)⁻¹) * ((M : Rat) ^ 4 * ((M : Rat) ^ 4)⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by have := rat_pow_pos hMr 3; grind),
                          Rat.mul_inv_cancel _ (by have := rat_pow_pos hMr 4; grind)]
      _ = 1 := by grind
  have h2 := congrArg (fun z => ((M : Rat) ^ 7)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_pow_pos hMr 7; grind), Rat.one_mul, Rat.mul_one] at h2
  calc _ = ((w : Rat) ^ 3 * (v : Rat) ^ 4) * (((M : Rat) ^ 3)⁻¹ * ((M : Rat) ^ 4)⁻¹) := by grind
    _ = _ := by rw [h2]

private theorem rat_cross_sum_le {M A B P Q : Rat}
    (hA : 0 < A) (hB : 0 < B) (hQ : 0 < Q) (h : M * (A + B) * Q ≤ 2 * P * A * B) :
    M / A + M / B ≤ 2 * (P / Q) := by
  have hden := rat_mul_pos (rat_mul_pos hA hB) hQ
  have hA' := rat_div_mul_cancel (a := M) (b := A) (by grind)
  have hB' := rat_div_mul_cancel (a := M) (b := B) (by grind)
  have hQ' := rat_div_mul_cancel (a := P) (b := Q) (by grind)
  have hL : (M / A + M / B) * (A * B * Q) = M * (A + B) * Q := by
    rw [Rat.add_mul]
    have t1 : M / A * (A * B * Q) = M * B * Q := by calc _ = (M / A * A) * (B * Q) := by grind
      _ = _ := by rw [hA']; grind
    have t2 : M / B * (A * B * Q) = M * A * Q := by calc _ = (M / B * B) * (A * Q) := by grind
      _ = _ := by rw [hB']; grind
    rw [t1, t2]; grind
  have hR : 2 * (P / Q) * (A * B * Q) = 2 * P * A * B := by
    calc _ = 2 * (P / Q * Q) * (A * B) := by grind
      _ = _ := by rw [hQ']; grind
  have hmul : (M / A + M / B) * (A * B * Q) ≤ 2 * (P / Q) * (A * B * Q) := by rw [hL, hR]; exact h
  have hm := rat_mul_le_mul_of_nonneg_right hmul (by have := rat_inv_pos hden; grind : 0 ≤ (A * B * Q)⁻¹)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hm; exact hm

/-- Weight admissibility from natural-number cross-multiplication. -/
theorem weights_nat_sound {M w0 w1 v0 v1 : Nat}
    (hM : 0 < M) (hw0 : 0 < w0) (hw1 : 0 < w1) (hv0 : 0 < v0) (hv1 : 0 < v1)
    (h : M ^ 7 * (w0 ^ 3 * v0 ^ 4 + w1 ^ 3 * v1 ^ 4) * 10000 ^ 8 ≤
         2 * 9347 ^ 8 * (w0 ^ 3 * v0 ^ 4) * (w1 ^ 3 * v1 ^ 4)) :
    (((w0 : Rat) / (M : Rat)) ^ 3 * ((v0 : Rat) / (M : Rat)) ^ 4)⁻¹ +
    (((w1 : Rat) / (M : Rat)) ^ 3 * ((v1 : Rat) / (M : Rat)) ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8 := by
  have hA : (0 : Rat) < ((w0 ^ 3 * v0 ^ 4 : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (Nat.pow_pos hw0) (Nat.pow_pos hv0))
  have hB : (0 : Rat) < ((w1 ^ 3 * v1 ^ 4 : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (Nat.pow_pos hw1) (Nat.pow_pos hv1))
  have hM7 : (0 : Rat) < ((M ^ 7 : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos hM)
  rw [rat_w3v4_div hM, rat_w3v4_div hM, rat_inv_div hA hM7, rat_inv_div hB hM7]
  unfold rhoIC; rw [rat_div_pow 8 (by grind : (0 : Rat) < 10000)]
  have hcast := Rat.natCast_le_natCast.mpr h
  have h9347 : ((9347 ^ 8 : Nat) : Rat) = (9347 : Rat) ^ 8 := by rw [Rat.natCast_pow]; rfl
  have h10000 : ((10000 ^ 8 : Nat) : Rat) = (10000 : Rat) ^ 8 := by rw [Rat.natCast_pow]; rfl
  have hcast' : ((M ^ 7 : Nat) : Rat) * (((w0 ^ 3 * v0 ^ 4 : Nat) : Rat) + ((w1 ^ 3 * v1 ^ 4 : Nat) : Rat)) * (10000 : Rat) ^ 8 ≤
      2 * (9347 : Rat) ^ 8 * ((w0 ^ 3 * v0 ^ 4 : Nat) : Rat) * ((w1 ^ 3 * v1 ^ 4 : Nat) : Rat) := by
    simp only [Rat.natCast_mul, Rat.natCast_add, h9347, h10000] at hcast ⊢
    simpa [show ((2 : Nat) : Rat) = 2 from rfl] using hcast
  exact rat_cross_sum_le hA hB (rat_pow_pos (by grind : (0 : Rat) < 10000) 8) hcast'

end ImageCollisionLog

end
