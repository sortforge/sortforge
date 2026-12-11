module

public import DarbouxLog

/-!
# `EntropyVariancePotential`: Elementary Proof of the `1.2450` Entropy–Variance Single-Gate Inequality

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).

Defines the nat-scale potential
  `phiNat(p) := h2(p) + (49 / 50) * p * (1 - p) * ln 2`
where `h2(p) = -p ln p - (1 - p) ln(1 - p)` and `phiNat(1/2) = (249 / 200) * ln 2 = 1.2450 * ln 2`.

Proves:
1. `phiNat_concave`: `phiNat` is concave on `[0, 1]` (2-line Gibbs inequality, zero derivatives).
2. `phiNat_indep_gate`: for all `p, q ∈ [0, 1]`,
     `phiNat p + phiNat q - phiNat (p * q) - phiNat (p + q - p * q) ≤ (p + q - 2 * p * q) • ln 2`
   via the exact erasure + mutual information identity, Binary Pinsker, Jensen on `a^{k-1}+b^{k-1}`,
   and two elementary 1D algebraic checks (`s ≤ 1/2` and `s ≥ 1/2`).
3. `phiNat_fkg_gate`: lifts `r = p * q` to all `r ∈ [p * q, min p q]` by concavity.
4. `h2_le_linear_T`: `h2 q ≤ q * (T - 1) + 1 / T` for `q ∈ [0, 1/2]` and `T ≥ 1`.
-/

@[expose] public section

namespace EntropyVariancePotential

open DarbouxLog

/-! ### Part 1: Binary Entropy `h2` and the Entropy–Variance Potential `phiNat` -/

def h2 (p : Rat) : QReal := (-p) • ln p + (-(1 - p)) • ln (1 - p)

def phiNat (p : Rat) : QReal := h2 p + ((49 / 50 : Rat) * p * (1 - p)) • ln 2

theorem h2_zero : h2 0 = 0 := by
  unfold h2
  rw [show (-0 : Rat) = 0 by grind, show (1 - 0 : Rat) = 1 by grind,
      ln_one, QReal.zero_smul, QReal.smul_zero, QReal.add_zero]

theorem h2_one : h2 1 = 0 := by
  unfold h2
  rw [show (1 - 1 : Rat) = 0 by grind, show (-0 : Rat) = 0 by grind,
      ln_one, QReal.smul_zero, QReal.zero_smul, QReal.add_zero]

theorem h2_symm (p : Rat) : h2 (1 - p) = h2 p := by
  unfold h2
  rw [show 1 - (1 - p) = p by grind, QReal.add_comm]

theorem h2_half : h2 (1 / 2) = ln 2 := by
  unfold h2
  rw [show (1 - 1 / 2 : Rat) = 1 / 2 by grind, ← QReal.add_smul,
      show (-(1 / 2) + -(1 / 2) : Rat) = -1 by grind,
      show (1 / 2 : Rat) = (2 : Rat)⁻¹ by grind, ln_inv (by grind),
      QReal.neg_smul, QReal.smul_neg, QReal.one_smul, QReal.neg_neg]

theorem phiNat_zero : phiNat 0 = 0 := by
  unfold phiNat; rw [h2_zero, show (49 / 50 : Rat) * 0 * (1 - 0) = 0 by grind,
    QReal.zero_smul, QReal.add_zero]

theorem phiNat_one : phiNat 1 = 0 := by
  unfold phiNat; rw [h2_one, show (49 / 50 : Rat) * 1 * (1 - 1) = 0 by grind,
    QReal.zero_smul, QReal.add_zero]

theorem phiNat_symm (p : Rat) : phiNat (1 - p) = phiNat p := by
  unfold phiNat; rw [h2_symm, show (49 / 50 : Rat) * (1 - p) * (1 - (1 - p)) = (49 / 50) * p * (1 - p) by grind]

instance : Std.Associative (α := QReal) (· + ·) := ⟨QReal.add_assoc⟩
instance : Std.Commutative (α := QReal) (· + ·) := ⟨QReal.add_comm⟩

theorem phiNat_half : phiNat (1 / 2) = (249 / 200 : Rat) • ln 2 := by
  unfold phiNat
  rw [h2_half]
  calc ln 2 + ((49 / 50 : Rat) * (1 / 2) * (1 - 1 / 2)) • ln 2
      = (1 : Rat) • ln 2 + ((49 / 50 : Rat) * (1 / 2) * (1 - 1 / 2)) • ln 2 := by rw [QReal.one_smul]
    _ = (1 + (49 / 50 : Rat) * (1 / 2) * (1 - 1 / 2)) • ln 2 := by rw [QReal.add_smul]
    _ = (249 / 200 : Rat) • ln 2 := by congr 1; grind

/-! ### Part 2: Concavity via Gibbs' Inequality (Zero Derivatives) -/

/-- For `p ∈ [0, 1]` and `m ∈ (0, 1)`, `h2 p ≤ (-p) • ln m + (-(1 - p)) • ln (1 - m)`. -/
theorem h2_le_cross_entropy {p m : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm0 : 0 < m) (hm1 : m < 1) :
    h2 p ≤ (-p) • ln m + (-(1 - p)) • ln (1 - m) := by
  -- Equivalent to: `p • ln (m / p) + (1 - p) • ln ((1 - m) / (1 - p)) ≤ 0`,
  -- which is one line from `ln u ≤ u - 1`!
  by_cases hpz : p = 0
  · subst hpz
    rw [h2_zero, show (-0 : Rat) = 0 by grind, show (-(1 - 0) : Rat) = -1 by grind,
        QReal.zero_smul, QReal.zero_add, QReal.neg_smul, QReal.one_smul]
    have hle := ln_le_sub_one (by grind : 0 < 1 - m)
    have hle0 : ln (1 - m) ≤ 0 := QReal.le_trans hle (QReal.ofRat_le_ofRat.mpr (by grind))
    have hneg := QReal.neg_le_neg hle0
    simpa [show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel]] using hneg
  by_cases hpo : p = 1
  · subst hpo
    rw [h2_one, show (-(1 - 1) : Rat) = 0 by grind, QReal.zero_smul, QReal.add_zero,
        QReal.neg_smul, QReal.one_smul]
    have hle := ln_le_sub_one hm0
    have hle0 : ln m ≤ 0 := QReal.le_trans hle (QReal.ofRat_le_ofRat.mpr (by grind))
    have hneg := QReal.neg_le_neg hle0
    simpa [show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel]] using hneg
  have hp_pos : 0 < p := by grind
  have h1p_pos : 0 < 1 - p := by grind
  have h1 : p • ln (m / p) ≤ QReal.ofRat (m - p) := by
    have h := QReal.smul_le_smul_of_nonneg hp0 (ln_le_sub_one (rat_div_pos hm0 hp_pos))
    rw [QReal.ofRat_smul] at h
    have heq : p * (m / p - 1) = m - p := by
      calc p * (m / p - 1) = (m / p) * p - p := by grind
        _ = m - p := by rw [rat_div_mul_cancel (by grind)]
    rwa [heq] at h
  have h2_bound : (1 - p) • ln ((1 - m) / (1 - p)) ≤ QReal.ofRat (p - m) := by
    have h := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - p)
      (ln_le_sub_one (rat_div_pos (by grind : 0 < 1 - m) h1p_pos))
    rw [QReal.ofRat_smul] at h
    have heq : (1 - p) * ((1 - m) / (1 - p) - 1) = p - m := by
      calc (1 - p) * ((1 - m) / (1 - p) - 1) = ((1 - m) / (1 - p)) * (1 - p) - (1 - p) := by grind
        _ = (1 - m) - (1 - p) := by rw [rat_div_mul_cancel (by grind)]
        _ = p - m := by grind
    rwa [heq] at h
  have hsum := QReal.add_le_add h1 h2_bound
  rw [← QReal.ofRat_add, show (m - p) + (p - m) = 0 by grind] at hsum
  rw [ln_div hm0 hp_pos, ln_div (by grind) h1p_pos, QReal.smul_sub, QReal.smul_sub] at hsum
  -- hsum : (p • ln m - p • ln p) + ((1-p) • ln (1-m) - (1-p) • ln (1-p)) ≤ 0
  have hrew : (p • ln m - p • ln p) + ((1 - p) • ln (1 - m) - (1 - p) • ln (1 - p)) =
      h2 p - ((-p) • ln m + (-(1 - p)) • ln (1 - m)) := by
    unfold h2
    simp only [QReal.sub_eq_add_neg, QReal.neg_smul, QReal.neg_add, QReal.neg_neg]
    ac_rfl
  rw [hrew] at hsum
  have hle := QReal.le_add_of_sub_le hsum
  change h2 p ≤ (0 : QReal) + ((-p) • ln m + (-(1 - p)) • ln (1 - m)) at hle
  rwa [QReal.zero_add] at hle

theorem h2_concave {p q θ : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • h2 p + (1 - θ) • h2 q ≤ h2 (θ * p + (1 - θ) * q) := by
  let m : Rat := θ * p + (1 - θ) * q
  change θ • h2 p + (1 - θ) • h2 q ≤ h2 m
  by_cases hm0 : m = 0
  · have hθp : θ * p = 0 := by
      have a := rat_mul_nonneg hθ0 hp0
      have b := rat_mul_nonneg (by grind : 0 ≤ 1 - θ) hq0; grind
    have hθq : (1 - θ) * q = 0 := by grind
    have h1 : θ • h2 p = 0 := by
      by_cases hθz : θ = 0
      · rw [hθz, QReal.zero_smul]
      · have hpz : p = 0 := by
          have := congrArg (θ⁻¹ * ·) hθp
          rwa [← Rat.mul_assoc, Rat.inv_mul_cancel θ hθz, Rat.one_mul, Rat.mul_zero] at this
        rw [hpz, h2_zero, QReal.smul_zero]
    have h2' : (1 - θ) • h2 q = 0 := by
      by_cases hθo : 1 - θ = 0
      · rw [hθo, QReal.zero_smul]
      · have hqz : q = 0 := by
          have := congrArg ((1 - θ)⁻¹ * ·) hθq
          rwa [← Rat.mul_assoc, Rat.inv_mul_cancel (1 - θ) hθo, Rat.one_mul, Rat.mul_zero] at this
        rw [hqz, h2_zero, QReal.smul_zero]
    rw [hm0, h2_zero, h1, h2', QReal.add_zero]; exact QReal.le_refl 0
  by_cases hm1 : m = 1
  · have h1m : 1 - m = θ * (1 - p) + (1 - θ) * (1 - q) := by grind
    have hθp : θ * (1 - p) = 0 := by
      have a := rat_mul_nonneg hθ0 (by grind : 0 ≤ 1 - p)
      have b := rat_mul_nonneg (by grind : 0 ≤ 1 - θ) (by grind : 0 ≤ 1 - q); grind
    have hθq : (1 - θ) * (1 - q) = 0 := by grind
    have h1 : θ • h2 p = 0 := by
      by_cases hθz : θ = 0
      · rw [hθz, QReal.zero_smul]
      · have hpo : p = 1 := by
          have := congrArg (θ⁻¹ * ·) hθp
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel θ hθz, Rat.one_mul, Rat.mul_zero] at this
          grind
        rw [hpo, h2_one, QReal.smul_zero]
    have h2' : (1 - θ) • h2 q = 0 := by
      by_cases hθo : 1 - θ = 0
      · rw [hθo, QReal.zero_smul]
      · have hqo : q = 1 := by
          have := congrArg ((1 - θ)⁻¹ * ·) hθq
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel (1 - θ) hθo, Rat.one_mul, Rat.mul_zero] at this
          grind
        rw [hqo, h2_one, QReal.smul_zero]
    rw [hm1, h2_one, h1, h2', QReal.add_zero]; exact QReal.le_refl 0
  have hm_nn : 0 ≤ m := by
    have a := rat_mul_nonneg hθ0 hp0
    have b := rat_mul_nonneg (by grind : 0 ≤ 1 - θ) hq0; grind
  have hm_le : m ≤ 1 := by
    have a := Rat.mul_le_mul_of_nonneg_left hp1 hθ0
    have b := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : 0 ≤ 1 - θ); grind
  have hm_pos : 0 < m := by grind
  have hm_lt1 : m < 1 := by grind
  have hp_le := QReal.smul_le_smul_of_nonneg hθ0 (h2_le_cross_entropy hp0 hp1 hm_pos hm_lt1)
  have hq_le := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - θ) (h2_le_cross_entropy hq0 hq1 hm_pos hm_lt1)
  have hsum := QReal.add_le_add hp_le hq_le
  have hrew : θ • ((-p) • ln m + (-(1 - p)) • ln (1 - m)) +
      (1 - θ) • ((-q) • ln m + (-(1 - q)) • ln (1 - m)) = h2 m := by
    simp only [QReal.smul_add, QReal.smul_smul]
    calc (θ * -p) • ln m + (θ * -(1 - p)) • ln (1 - m) +
         (((1 - θ) * -q) • ln m + ((1 - θ) * -(1 - q)) • ln (1 - m))
        = ((θ * -p) • ln m + ((1 - θ) * -q) • ln m) +
          ((θ * -(1 - p)) • ln (1 - m) + ((1 - θ) * -(1 - q)) • ln (1 - m)) := by
            rw [QReal.add_assoc, ← QReal.add_assoc ((θ * -(1 - p)) • ln (1 - m)),
                QReal.add_comm ((θ * -(1 - p)) • ln (1 - m)) (((1 - θ) * -q) • ln m),
                QReal.add_assoc, ← QReal.add_assoc]
      _ = (-m) • ln m + (-(1 - m)) • ln (1 - m) := by
            rw [← QReal.add_smul, ← QReal.add_smul]
            congr 1
            · congr 1; grind
            · congr 1; grind
      _ = h2 m := rfl
  rwa [hrew] at hsum

theorem phiNat_concave {p q θ : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ • phiNat p + (1 - θ) • phiNat q ≤ phiNat (θ * p + (1 - θ) * q) := by
  let m : Rat := θ * p + (1 - θ) * q
  unfold phiNat
  rw [QReal.smul_add, QReal.smul_add, QReal.smul_smul, QReal.smul_smul]
  have hrew : (θ • h2 p + (θ * ((49 / 50 : Rat) * p * (1 - p))) • ln 2) +
      ((1 - θ) • h2 q + ((1 - θ) * ((49 / 50 : Rat) * q * (1 - q))) • ln 2) =
      (θ • h2 p + (1 - θ) • h2 q) +
      (θ * ((49 / 50 : Rat) * p * (1 - p)) + (1 - θ) * ((49 / 50 : Rat) * q * (1 - q))) • ln 2 := by
    rw [QReal.add_smul]
    rw [QReal.add_assoc, ← QReal.add_assoc ((θ * ((49 / 50 : Rat) * p * (1 - p))) • ln 2),
        QReal.add_comm ((θ * ((49 / 50 : Rat) * p * (1 - p))) • ln 2) ((1 - θ) • h2 q),
        QReal.add_assoc, ← QReal.add_assoc]
  rw [hrew]
  refine QReal.add_le_add (h2_concave hp0 hp1 hq0 hq1 hθ0 hθ1) ?_
  have hquad : θ * ((49 / 50 : Rat) * p * (1 - p)) + (1 - θ) * ((49 / 50 : Rat) * q * (1 - q)) ≤
      (49 / 50 : Rat) * m * (1 - m) := by
    have hdiff : (49 / 50 : Rat) * m * (1 - m) -
        (θ * ((49 / 50 : Rat) * p * (1 - p)) + (1 - θ) * ((49 / 50 : Rat) * q * (1 - q))) =
        (49 / 50 : Rat) * (θ * (1 - θ)) * (p - q) ^ 2 := by grind
    have hnn : 0 ≤ (49 / 50 : Rat) * (θ * (1 - θ)) * (p - q) ^ 2 :=
      rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_mul_nonneg hθ0 (by grind))) (by
        rw [show (p - q) ^ 2 = (p - q) * (p - q) by grind]
        by_cases h : 0 ≤ p - q
        · exact rat_mul_nonneg h h
        · rw [show (p - q) * (p - q) = (-(p - q)) * (-(p - q)) by grind]
          exact rat_mul_nonneg (by grind) (by grind))
    grind
  have hln2 : 0 ≤ ln 2 := ln_nonneg (by grind)
  have hsub := QReal.smul_le_smul_of_nonneg (by grind :
    0 ≤ (49 / 50 : Rat) * m * (1 - m) -
      (θ * ((49 / 50 : Rat) * p * (1 - p)) + (1 - θ) * ((49 / 50 : Rat) * q * (1 - q)))) hln2
  rw [QReal.smul_zero, QReal.sub_smul] at hsub
  exact QReal.sub_nonneg_iff.mp hsub

/-! ### Part 3: Elementary Single-Gate Inequality `F_{phiNat}(p, q) ≥ 0` -/

/-- Pure algebra: `a^k + b^k ≥ 2 * ((a + b) / 2)^k` for `a, b ≥ 0` and `k ≤ 5`. -/
private theorem pow_add_pow_ge_mid (k : Nat) (hk : k ≤ 5) {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ((a + b) / 2) ^ k ≤ a ^ k + b ^ k := by
  let m : Rat := (a + b) / 2
  let d : Rat := (a - b) / 2
  have ha' : a = m + d := by grind
  have hb' : b = m - d := by grind
  have hm : 0 ≤ m := rat_div_nonneg (by grind) (by grind)
  have hd2 : 0 ≤ d ^ 2 := by
    rw [show d ^ 2 = d * d by grind]
    by_cases h : 0 ≤ d
    · exact rat_mul_nonneg h h
    · rw [show d * d = (-d) * (-d) by grind]; exact rat_mul_nonneg (by grind) (by grind)
  have hm2 : 0 ≤ m ^ 2 := rat_pow_nonneg hm 2
  have hm3 : 0 ≤ m ^ 3 := rat_pow_nonneg hm 3
  have hd4 : 0 ≤ d ^ 4 := by
    rw [show d ^ 4 = (d ^ 2) ^ 2 by grind]; exact rat_pow_nonneg hd2 2
  rw [ha', hb']
  match k with
  | 0 => grind
  | 1 => grind
  | 2 =>
    have : (m + d) ^ 2 + (m - d) ^ 2 - 2 * m ^ 2 = 2 * d ^ 2 := by grind
    grind
  | 3 =>
    have : (m + d) ^ 3 + (m - d) ^ 3 - 2 * m ^ 3 = 6 * m * d ^ 2 := by grind
    have := rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 6) hm) hd2
    grind
  | 4 =>
    have : (m + d) ^ 4 + (m - d) ^ 4 - 2 * m ^ 4 = 12 * m ^ 2 * d ^ 2 + 2 * d ^ 4 := by grind
    have t1 := rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 12) hm2) hd2
    grind
  | 5 =>
    have : (m + d) ^ 5 + (m - d) ^ 5 - 2 * m ^ 5 = 20 * m ^ 3 * d ^ 2 + 10 * m * d ^ 4 := by grind
    have t1 := rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 20) hm3) hd2
    have t2 := rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 10) hm) hd4
    grind
  | k + 6 => omega

/-- Exact erasure + mutual information identity in nat-scale for interior `(p, q) ∈ (0, 1)^2`. -/
private theorem h2_erasure_identity {p q : Rat} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let a := (1 - p) * (1 - q)
    let b := p * q
    let s := p + q - 2 * p * q
    let t := (a * b) / s
    s • ln 2 - h2 p - h2 q + h2 b + h2 (1 - a) =
      (s • (((1 + (p - q) / s) / 2) • ln (1 + (p - q) / s) +
            ((1 - (p - q) / s) / 2) • ln (1 - (p - q) / s))) +
      ((-a) • ln (1 - b) + (-b) • ln (1 - a) + (-s) • ln (1 + t)) := by
  intro a b s t
  have ha0 : 0 < a := rat_mul_pos (by grind) (by grind)
  have hb0 : 0 < b := rat_mul_pos hp0 hq0
  have hx1 : 0 < p * (1 - q) := rat_mul_pos hp0 (by grind)
  have hx2 : 0 < (1 - p) * q := rat_mul_pos (by grind) hq0
  have hs0 : 0 < s := by
    have : s = p * (1 - q) + (1 - p) * q := by grind
    grind
  have h1a : 0 < 1 - a := by
    have : 1 - a = b + s := by grind
    grind
  have h1b : 0 < 1 - b := by
    have : 1 - b = a + s := by grind
    grind
  have h1p : (1 + (p - q) / s) / 2 = p * (1 - q) / s := by
    have hmul : ((1 + (p - q) / s) / 2) * s = p * (1 - q) := by
      have : (1 + (p - q) / s) * s = s + (p - q) := by
        calc (1 + (p - q) / s) * s = s + ((p - q) / s) * s := by grind
          _ = s + (p - q) := by rw [rat_div_mul_cancel (by grind)]
      calc ((1 + (p - q) / s) / 2) * s = ((1 + (p - q) / s) * s) / 2 := by rw [Rat.div_def, Rat.div_def]; grind
        _ = (s + (p - q)) / 2 := by rw [this]
        _ = p * (1 - q) := by rw [Rat.div_def]; grind
    have h2 := congrArg (· / s) hmul
    rwa [rat_mul_div_cancel (by grind)] at h2
  have h1m : (1 - (p - q) / s) / 2 = (1 - p) * q / s := by
    have hmul : ((1 - (p - q) / s) / 2) * s = (1 - p) * q := by
      have : (1 - (p - q) / s) * s = s - (p - q) := by
        calc (1 - (p - q) / s) * s = s - ((p - q) / s) * s := by grind
          _ = s - (p - q) := by rw [rat_div_mul_cancel (by grind)]
      calc ((1 - (p - q) / s) / 2) * s = ((1 - (p - q) / s) * s) / 2 := by rw [Rat.div_def, Rat.div_def]; grind
        _ = (s - (p - q)) / 2 := by rw [this]
        _ = (1 - p) * q := by rw [Rat.div_def]; grind
    have h2 := congrArg (· / s) hmul
    rwa [rat_mul_div_cancel (by grind)] at h2
  have h1pt : 1 + t = ((1 - a) * (1 - b)) / s := by
    have hmul : (1 + t) * s = (1 - a) * (1 - b) := by
      calc (1 + (a * b) / s) * s = s + ((a * b) / s) * s := by grind
        _ = s + a * b := by rw [rat_div_mul_cancel (by grind)]
        _ = (1 - a) * (1 - b) := by grind
    have h2 := congrArg (· / s) hmul
    rwa [rat_mul_div_cancel (by grind)] at h2
  have h2p : 1 + (p - q) / s = 2 * (p * (1 - q) / s) := by grind
  have h2m : 1 - (p - q) / s = 2 * ((1 - p) * q / s) := by grind
  -- Expand ln of products/quotients on both sides so both equal the exact same linear combination of
  -- {ln 2, ln p, ln(1-p), ln q, ln(1-q), ln(1-a), ln(1-b), ln s}!
  have hln_b : ln b = ln p + ln q := ln_mul hp0 hq0
  have hln_a : ln a = ln (1 - p) + ln (1 - q) := ln_mul (by grind) (by grind)
  have hln_2p : ln (1 + (p - q) / s) = ln 2 + ln p + ln (1 - q) - ln s := by
    rw [h2p, ln_mul (by grind) (rat_div_pos hx1 hs0), ln_div hx1 hs0, ln_mul hp0 (by grind)]
    simp only [QReal.sub_eq_add_neg, QReal.add_assoc]
  have hln_2m : ln (1 - (p - q) / s) = ln 2 + ln (1 - p) + ln q - ln s := by
    rw [h2m, ln_mul (by grind) (rat_div_pos hx2 hs0), ln_div hx2 hs0, ln_mul (by grind) hq0]
    simp only [QReal.sub_eq_add_neg, QReal.add_assoc]
  have hln_1pt : ln (1 + t) = ln (1 - a) + ln (1 - b) - ln s := by
    rw [h1pt, ln_div (rat_mul_pos h1a h1b) hs0, ln_mul h1a h1b]
  -- Simplify LHS to a canonical sum over the 7 basis elements
  have hLHS :
      s • ln 2 - h2 p - h2 q + h2 b + h2 (1 - a) =
        s • ln 2 + (p * (1 - q)) • ln p + ((1 - p) * q) • ln (1 - p) +
        ((1 - p) * q) • ln q + (p * (1 - q)) • ln (1 - q) +
        (-(1 - b)) • ln (1 - b) + (-(1 - a)) • ln (1 - a) := by
    unfold h2
    rw [show 1 - (1 - a) = a by grind, hln_a, hln_b]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_smul, QReal.smul_add, QReal.neg_neg]
    -- Collect coefficients of each basis element cleanly!
    have collect : ∀ (x1 x2 x3 x4 x5 x6 x7 : QReal),
        s • x1 + (p • x2 + (1 - p) • x3) + (q • x4 + (1 - q) • x5) +
          (-(b • x2) + -(b • x4) + -((1 - b) • x6)) +
          (-((1 - a) • x7) + (-(a • x3) + -(a • x5))) =
        s • x1 + (p * (1 - q)) • x2 + ((1 - p) * q) • x3 + ((1 - p) * q) • x4 +
        (p * (1 - q)) • x5 + -((1 - b) • x6) + -((1 - a) • x7) := by
      intro x1 x2 x3 x4 x5 x6 x7
      have hp' : (p * (1 - q)) • x2 = p • x2 + -(b • x2) := by
        rw [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      have h1p' : ((1 - p) * q) • x3 = (1 - p) • x3 + -(a • x3) := by
        rw [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      have hq' : ((1 - p) * q) • x4 = q • x4 + -(b • x4) := by
        rw [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      have h1q' : (p * (1 - q)) • x5 = (1 - q) • x5 + -(a • x5) := by
        rw [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
      rw [hp', h1p', hq', h1q']
      ac_rfl
    exact collect (ln 2) (ln p) (ln (1 - p)) (ln q) (ln (1 - q)) (ln (1 - b)) (ln (1 - a))
  have hRHS :
      (s • (((1 + (p - q) / s) / 2) • ln (1 + (p - q) / s) +
            ((1 - (p - q) / s) / 2) • ln (1 - (p - q) / s))) +
      ((-a) • ln (1 - b) + (-b) • ln (1 - a) + (-s) • ln (1 + t)) =
        s • ln 2 + (p * (1 - q)) • ln p + ((1 - p) * q) • ln (1 - p) +
        ((1 - p) * q) • ln q + (p * (1 - q)) • ln (1 - q) +
        (-(1 - b)) • ln (1 - b) + (-(1 - a)) • ln (1 - a) := by
    rw [h1p, h1m, hln_2p, hln_2m, hln_1pt]
    simp only [QReal.smul_add, QReal.smul_smul, QReal.sub_eq_add_neg, QReal.smul_neg]
    have hsp1 : s * (p * (1 - q) / s) = p * (1 - q) := by
      rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have hsp2 : s * ((1 - p) * q / s) = (1 - p) * q := by
      rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    rw [hsp1, hsp2]
    have hlin : ∀ (x1 x2 x3 x4 x5 x6 x7 x8 : QReal),
        (((p * (1 - q)) • x1 + (p * (1 - q)) • x2 + (p * (1 - q)) • x5 + -((p * (1 - q)) • x8)) +
         (((1 - p) * q) • x1 + ((1 - p) * q) • x3 + ((1 - p) * q) • x4 + -(((1 - p) * q) • x8))) +
        ((-a) • x6 + (-b) • x7 + ((-s) • x7 + (-s) • x6 + -((-s) • x8))) =
        s • x1 + (p * (1 - q)) • x2 + ((1 - p) * q) • x3 + ((1 - p) * q) • x4 +
        (p * (1 - q)) • x5 + (-(1 - b)) • x6 + (-(1 - a)) • x7 := by
      intro x1 x2 x3 x4 x5 x6 x7 x8
      have hs_eq : p * (1 - q) + (1 - p) * q = s := by grind
      have h6_eq : -a + -s = -(1 - b) := by grind
      have h7_eq : -b + -s = -(1 - a) := by grind
      have hx8 : -((p * (1 - q)) • x8) + -(((1 - p) * q) • x8) + -((-s) • x8) = 0 := by
        rw [QReal.neg_smul, QReal.neg_neg, ← QReal.neg_add, ← QReal.add_smul, hs_eq, QReal.neg_add_cancel]
      have hx1 : s • x1 = (p * (1 - q)) • x1 + ((1 - p) * q) • x1 := by
        rw [← QReal.add_smul, hs_eq]
      have hx6 : (-(1 - b)) • x6 = (-a) • x6 + (-s) • x6 := by
        rw [← QReal.add_smul, h6_eq]
      have hx7 : (-(1 - a)) • x7 = (-b) • x7 + (-s) • x7 := by
        rw [← QReal.add_smul, h7_eq]
      rw [hx1, hx6, hx7]
      calc (((p * (1 - q)) • x1 + (p * (1 - q)) • x2 + (p * (1 - q)) • x5 + -((p * (1 - q)) • x8)) +
            (((1 - p) * q) • x1 + ((1 - p) * q) • x3 + ((1 - p) * q) • x4 + -(((1 - p) * q) • x8))) +
           ((-a) • x6 + (-b) • x7 + ((-s) • x7 + (-s) • x6 + -((-s) • x8)))
          = (((p * (1 - q)) • x1 + ((1 - p) * q) • x1) + (p * (1 - q)) • x2 +
             ((1 - p) * q) • x3 + ((1 - p) * q) • x4 + (p * (1 - q)) • x5 +
             ((-a) • x6 + (-s) • x6) + ((-b) • x7 + (-s) • x7)) +
            (-((p * (1 - q)) • x8) + -(((1 - p) * q) • x8) + -((-s) • x8)) := by ac_rfl
        _ = ((p * (1 - q)) • x1 + ((1 - p) * q) • x1) + (p * (1 - q)) • x2 +
             ((1 - p) * q) • x3 + ((1 - p) * q) • x4 + (p * (1 - q)) • x5 +
             ((-a) • x6 + (-s) • x6) + ((-b) • x7 + (-s) • x7) := by rw [hx8, QReal.add_zero]
    exact hlin (ln 2) (ln p) (ln (1 - p)) (ln q) (ln (1 - q)) (ln (1 - b)) (ln (1 - a)) (ln s)
  rw [hLHS, hRHS]

/-- Pure-algebraic 1D lower bound: for `s ∈ (0, 1)`, `t ∈ (0, min(s/4, (1-s)^2/(4s))]`,
    `2 * ∑_{k=1}^6 ((1-s)/2)^{k-1}/k - 1 - 2/s + 1/(2t) + t/2 - t^2/3 ≥ 20869/15360`. -/
private theorem g6_lower_bound {s t : Rat} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (ht_s : t ≤ s / 4) (ht_am : t ≤ (1 - s) ^ 2 / (4 * s)) :
    (20869 / 15360 : Rat) ≤
      2 * (1 + ((1 - s) / 2) / 2 + ((1 - s) / 2) ^ 2 / 3 + ((1 - s) / 2) ^ 3 / 4 +
           ((1 - s) / 2) ^ 4 / 5 + ((1 - s) / 2) ^ 5 / 6)
      - 1 - 2 / s + 1 / (2 * t) + t / 2 - t ^ 2 / 3 := by
  -- Step A: `h_poly(t) = 1/(2t) + t/2 - t^2/3` is decreasing on `(0, 1/8]`.
  have hdec : ∀ t1 t2 : Rat, 0 < t1 → t1 ≤ t2 → t2 ≤ 1 / 8 →
      1 / (2 * t2) + t2 / 2 - t2 ^ 2 / 3 ≤ 1 / (2 * t1) + t1 / 2 - t1 ^ 2 / 3 := by
    intro t1 t2 ht1 h12 ht2
    have h2t1 : 0 < 2 * t1 := by grind
    have h2t2 : 0 < 2 * t2 := by grind
    have hdiff : (1 / (2 * t1) + t1 / 2 - t1 ^ 2 / 3) - (1 / (2 * t2) + t2 / 2 - t2 ^ 2 / 3) =
        (t2 - t1) * (1 / (2 * t1 * t2) - 1 / 2 + (t1 + t2) / 3) := by
      have hsub : 1 / (2 * t1) - 1 / (2 * t2) = (t2 - t1) / (2 * t1 * t2) := by
        have hmul : (1 / (2 * t1) - 1 / (2 * t2)) * (2 * t1 * t2) = t2 - t1 := by
          have hdist : (1 / (2 * t1) - 1 / (2 * t2)) * (2 * t1 * t2) =
              1 / (2 * t1) * (2 * t1 * t2) - 1 / (2 * t2) * (2 * t1 * t2) := by grind
          rw [hdist]
          have c1 : 1 / (2 * t1) * (2 * t1 * t2) = t2 := by
            calc 1 / (2 * t1) * (2 * t1 * t2) = (1 / (2 * t1) * (2 * t1)) * t2 := by grind
              _ = t2 := by rw [rat_div_mul_cancel (by grind), Rat.one_mul]
          have c2 : 1 / (2 * t2) * (2 * t1 * t2) = t1 := by
            calc 1 / (2 * t2) * (2 * t1 * t2) = (1 / (2 * t2) * (2 * t2)) * t1 := by grind
              _ = t1 := by rw [rat_div_mul_cancel (by grind), Rat.one_mul]
          rw [c1, c2]
        have h2 := congrArg (· / (2 * t1 * t2)) hmul
        rwa [rat_mul_div_cancel (by have := rat_mul_pos h2t1 (by grind : 0 < t2); grind)] at h2
      rw [show (1 / (2 * t1) + t1 / 2 - t1 ^ 2 / 3) - (1 / (2 * t2) + t2 / 2 - t2 ^ 2 / 3) =
          (1 / (2 * t1) - 1 / (2 * t2)) + (t1 / 2 - t2 / 2 + (t2 ^ 2 / 3 - t1 ^ 2 / 3)) by grind, hsub]
      rw [Rat.div_def, Rat.div_def]; grind
    have hprod : 2 * t1 * t2 ≤ 1 / 32 := by
      have h1 := rat_mul_le_mul_of_nonneg_right (by grind : t1 ≤ 1 / 8) (by grind : 0 ≤ t2)
      have h2 := Rat.mul_le_mul_of_nonneg_left ht2 (by grind : (0 : Rat) ≤ 1 / 8)
      grind
    have hinv : (32 : Rat) ≤ 1 / (2 * t1 * t2) := by
      rw [rat_le_div_iff (rat_mul_pos h2t1 (by grind : 0 < t2))]; grind
    have hfac : 0 ≤ 1 / (2 * t1 * t2) - 1 / 2 + (t1 + t2) / 3 := by grind
    have hnn := rat_mul_nonneg (by grind : 0 ≤ t2 - t1) hfac
    grind
  by_cases hs : s ≤ 1 / 2
  · -- Case 1: `s ≤ 1 / 2`, plug `t2 = s / 4 ≤ 1 / 8`!
    have ht2 := hdec t (s / 4) ht0 ht_s (by grind)
    have hcan : 1 / (2 * (s / 4)) - 2 / s = 0 := by
      rw [show 2 * (s / 4) = s / 2 by rw [Rat.div_def, Rat.div_def]; grind]
      have hmul : (1 / (s / 2)) * s = 2 := by
        calc (1 / (s / 2)) * s = ((1 / (s / 2)) * (s / 2)) * 2 := by rw [Rat.div_def]; grind
          _ = 2 := by rw [rat_div_mul_cancel (by grind), Rat.one_mul]
      have h1 : 1 / (s / 2) = 2 / s := by
        have h2 := congrArg (· / s) hmul
        rwa [rat_mul_div_cancel (by grind)] at h2
      rw [h1]; grind
    -- Set `u = 1/2 - s ≥ 0`: exact positive polynomial!
    let u : Rat := 1 / 2 - s
    have hu : 0 ≤ u := by grind
    have hpoly :
        (2 * (1 + ((1 - s) / 2) / 2 + ((1 - s) / 2) ^ 2 / 3 + ((1 - s) / 2) ^ 3 / 4 +
              ((1 - s) / 2) ^ 4 / 5 + ((1 - s) / 2) ^ 5 / 6)
         - 1 + (s / 4) / 2 - (s / 4) ^ 2 / 3) - 20869 / 15360 =
        (4801 / 7680 : Rat) * u + (557 / 1920) * u ^ 2 + (133 / 960) * u ^ 3 +
        (49 / 960) * u ^ 4 + (1 / 96) * u ^ 5 := by
      have hs_u : s = 1 / 2 - u := by grind
      rw [hs_u]; grind
    have hu2 := rat_pow_nonneg hu 2
    have hu3 := rat_pow_nonneg hu 3
    have hu4 := rat_pow_nonneg hu 4
    have hu5 := rat_pow_nonneg hu 5
    have hnn : 0 ≤ (4801 / 7680 : Rat) * u + (557 / 1920) * u ^ 2 + (133 / 960) * u ^ 3 +
        (49 / 960) * u ^ 4 + (1 / 96) * u ^ 5 := by
      have t1 := rat_mul_nonneg (by grind : (0 : Rat) ≤ 4801 / 7680) hu
      have t2 := rat_mul_nonneg (by grind : (0 : Rat) ≤ 557 / 1920) hu2
      have t3 := rat_mul_nonneg (by grind : (0 : Rat) ≤ 133 / 960) hu3
      have t4 := rat_mul_nonneg (by grind : (0 : Rat) ≤ 49 / 960) hu4
      have t5 := rat_mul_nonneg (by grind : (0 : Rat) ≤ 1 / 96) hu5
      grind
    grind
  · -- Case 2: `1/2 < s < 1`, plug `t2 = (1 - s)^2 / (4 * s) ≤ 1 / 8`, set `w = 2 * s - 1 ∈ (0, 1)`!
    let tmax : Rat := (1 - s) ^ 2 / (4 * s)
    let w : Rat := 2 * s - 1
    have hw0 : 0 < w := by grind
    have hw1 : w < 1 := by grind
    have h1ms : 0 < 1 - s := by grind
    have htmax_pos : 0 < tmax := rat_div_pos (rat_pow_pos h1ms 2) (by grind)
    have htmax_le : tmax ≤ 1 / 8 := by
      clear hdec
      rw [rat_div_le_iff (by grind : 0 < 4 * s)]
      have : (1 / 8 : Rat) * (4 * s) - (1 - s) ^ 2 = (2 * s - 1) * (2 - s) / 2 := by grind
      have hnn := rat_div_nonneg (rat_mul_nonneg (by grind : 0 ≤ 2 * s - 1) (by grind : 0 ≤ 2 - s)) (by grind : (0 : Rat) < 2)
      grind
    have ht2 := hdec t tmax ht0 ht_am htmax_le
    clear hdec
    -- Step B1: Bernoulli `(1 - w)^k ≥ 1 - k * w` for `k = 1..5` gives series drop ≤ `(1867 / 5120) * w ≤ w`!
    have hbern : ∀ k : Nat, (1 : Rat) - (k : Rat) * w ≤ (1 - w) ^ k := by
      intro k
      induction k with
      | zero => rw [Rat.pow_zero, show ((0 : Nat) : Rat) = 0 from rfl]; grind
      | succ m ih =>
        rw [Rat.pow_succ, Rat.natCast_add]
        have h1 := rat_mul_le_mul_of_nonneg_right ih (by grind : 0 ≤ 1 - w)
        have h2 : (1 - (m : Rat) * w) * (1 - w) = 1 - ((m : Rat) + 1) * w + (m : Rat) * w ^ 2 := by grind
        have h3 := rat_mul_nonneg (rat_natCast_nonneg m) (rat_pow_nonneg (by grind : 0 ≤ w) 2)
        grind
    have hx_eq : (1 - s) / 2 = (1 / 4 : Rat) * (1 - w) := by grind
    have hpow_mul : ∀ k : Nat, ((1 / 4 : Rat) * (1 - w)) ^ k = (1 / 4 : Rat) ^ k * (1 - w) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ m ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind
    have hser_drop :
        2 * (1 + (1 / 4 : Rat) / 2 + (1 / 4) ^ 2 / 3 + (1 / 4) ^ 3 / 4 + (1 / 4) ^ 4 / 5 + (1 / 4) ^ 5 / 6) - w ≤
        2 * (1 + ((1 - s) / 2) / 2 + ((1 - s) / 2) ^ 2 / 3 + ((1 - s) / 2) ^ 3 / 4 +
             ((1 - s) / 2) ^ 4 / 5 + ((1 - s) / 2) ^ 5 / 6) := by
      rw [hx_eq]
      have b1 := hbern 1; have b2 := hbern 2; have b3 := hbern 3; have b4 := hbern 4; have b5 := hbern 5
      have p1 := hpow_mul 1; have p2 := hpow_mul 2; have p3 := hpow_mul 3
      have p4 := hpow_mul 4; have p5 := hpow_mul 5
      rw [p2, p3, p4, p5]
      grind
    -- Step B2: `tmax / 2 - tmax ^ 2 / 3 ≥ 11 / 192 - w`:
    --   `1/8 - tmax = w * (3 - w) / (8 * (1 + w)) ≤ w`, and `(t0/2 - t0^2/3) - (tmax/2 - tmax^2/3) ≤ (1/2)*(t0 - tmax) ≤ w`.
    have htmax_drop : (11 / 192 : Rat) - w ≤ tmax / 2 - tmax ^ 2 / 3 := by
      have hgap : (1 / 8 : Rat) - tmax ≤ w := by
        have h1 : (1 / 8 : Rat) - tmax = w * (3 - w) / (8 * (1 + w)) := by
          have hmul : ((1 / 8 : Rat) - (1 - s) ^ 2 / (4 * s)) * (8 * (1 + w)) = w * (3 - w) := by
            have h4s : 4 * s = 2 * (1 + w) := by grind
            have h1ms2 : (1 - s) ^ 2 = (1 - w) ^ 2 / 4 := by grind
            have hterm : ((1 - s) ^ 2 / (4 * s)) * (8 * (1 + w)) = (1 - w) ^ 2 := by
              calc ((1 - s) ^ 2 / (4 * s)) * (8 * (1 + w))
                  = (((1 - s) ^ 2 / (4 * s)) * (4 * s)) * 4 := by grind
                _ = (1 - s) ^ 2 * 4 := by rw [rat_div_mul_cancel (by grind)]
                _ = (1 - w) ^ 2 := by grind
            have hdist : ((1 / 8 : Rat) - (1 - s) ^ 2 / (4 * s)) * (8 * (1 + w)) =
                (1 / 8 : Rat) * (8 * (1 + w)) - ((1 - s) ^ 2 / (4 * s)) * (8 * (1 + w)) := by grind
            rw [hdist, hterm]; grind
          have h2 := congrArg (· / (8 * (1 + w))) hmul
          rwa [rat_mul_div_cancel (by grind)] at h2
        rw [h1, rat_div_le_iff (by grind : 0 < 8 * (1 + w))]
        have hw2 : 0 ≤ w ^ 2 := rat_pow_nonneg (by grind : 0 ≤ w) 2
        grind
      have hdiff : (11 / 192 : Rat) - (tmax / 2 - tmax ^ 2 / 3) =
          ((1 / 8 : Rat) - tmax) * (1 / 2 - (1 / 8 + tmax) / 3) := by grind
      have hslope : (1 / 2 : Rat) - (1 / 8 + tmax) / 3 ≤ 1 := by grind
      have hle := Rat.mul_le_mul_of_nonneg_left hslope (by grind : 0 ≤ (1 / 8 : Rat) - tmax)
      grind
    -- Step B3: Bias gain `1 / (2 * tmax) - 2 / s ≥ 8 * w`!
    have hbias : 8 * w ≤ 1 / (2 * tmax) - 2 / s := by
      have h1 : 1 / (2 * tmax) = 2 * s / (1 - s) ^ 2 := by
        have hmul : (1 / (2 * tmax)) * (1 - s) ^ 2 = 2 * s := by
          have h2t : 2 * tmax = (1 - s) ^ 2 / (2 * s) := by
            simp only [tmax]; rw [Rat.div_def, Rat.div_def]
            have : (4 * s)⁻¹ = (2 * s)⁻¹ * (2 : Rat)⁻¹ := by
              have hm : (4 * s) * ((2 * s)⁻¹ * (2 : Rat)⁻¹) = 1 := by
                calc (4 * s) * ((2 * s)⁻¹ * (2 : Rat)⁻¹)
                    = ((2 * s) * (2 * s)⁻¹) * (2 * (2 : Rat)⁻¹) := by grind
                  _ = 1 * 1 := by rw [Rat.mul_inv_cancel (2 * s) (by grind), Rat.mul_inv_cancel 2 (by grind)]
                  _ = 1 := by simp
              have h2 := congrArg ((4 * s)⁻¹ * ·) hm
              simpa [← Rat.mul_assoc, Rat.inv_mul_cancel (4 * s) (by grind)] using h2.symm
            rw [this]; grind
          rw [h2t]
          calc (1 / ((1 - s) ^ 2 / (2 * s))) * (1 - s) ^ 2
              = (1 / ((1 - s) ^ 2 / (2 * s)) * ((1 - s) ^ 2 / (2 * s))) * (2 * s) := by
                  rw [Rat.mul_assoc, rat_div_mul_cancel (by grind)]
            _ = 2 * s := by rw [rat_div_mul_cancel (by have := rat_div_pos (rat_pow_pos h1ms 2) (by grind : 0 < 2 * s); grind), Rat.one_mul]
        have h2 := congrArg (· / (1 - s) ^ 2) hmul
        rwa [rat_mul_div_cancel (by have := rat_pow_pos h1ms 2; grind)] at h2
      rw [h1]
      have hden : 0 < s * (1 - s) ^ 2 := rat_mul_pos hs0 (rat_pow_pos h1ms 2)
      have hsub : 2 * s / (1 - s) ^ 2 - 2 / s = 2 * (2 * s - 1) / (s * (1 - s) ^ 2) := by
        have hmul : (2 * s / (1 - s) ^ 2 - 2 / s) * (s * (1 - s) ^ 2) = 2 * (2 * s - 1) := by
          have hdist : (2 * s / (1 - s) ^ 2 - 2 / s) * (s * (1 - s) ^ 2) =
              2 * s / (1 - s) ^ 2 * (s * (1 - s) ^ 2) - 2 / s * (s * (1 - s) ^ 2) := by grind
          rw [hdist]
          have c1 : 2 * s / (1 - s) ^ 2 * (s * (1 - s) ^ 2) = 2 * s * s := by
            calc 2 * s / (1 - s) ^ 2 * (s * (1 - s) ^ 2)
                = (2 * s / (1 - s) ^ 2 * (1 - s) ^ 2) * s := by grind
              _ = 2 * s * s := by rw [rat_div_mul_cancel (by have := rat_pow_pos h1ms 2; grind)]
          have c2 : 2 / s * (s * (1 - s) ^ 2) = 2 * (1 - s) ^ 2 := by
            calc 2 / s * (s * (1 - s) ^ 2) = (2 / s * s) * (1 - s) ^ 2 := by grind
              _ = 2 * (1 - s) ^ 2 := by rw [rat_div_mul_cancel (by grind)]
          rw [c1, c2]; grind
        have h2 := congrArg (· / (s * (1 - s) ^ 2)) hmul
        rwa [rat_mul_div_cancel (by grind)] at h2
      rw [hsub, rat_le_div_iff hden]
      have hs1ms2 : s * (1 - s) ^ 2 ≤ 1 / 4 := by
        have h1 : (1 - s) ^ 2 ≤ 1 / 4 := by
          have := rat_mul_le_mul_of_nonneg_right (by grind : 1 - s ≤ 1 / 2) (by grind : 0 ≤ 1 - s)
          grind
        have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ s)
        grind
      have hmul := Rat.mul_le_mul_of_nonneg_left hs1ms2 (by grind : 0 ≤ 8 * w)
      grind
    -- Combine B1 + B2 + B3: `8*w - w - w = 6*w ≥ 0`!
    have hval : 2 * (1 + (1 / 4 : Rat) / 2 + (1 / 4) ^ 2 / 3 + (1 / 4) ^ 3 / 4 +
        (1 / 4) ^ 4 / 5 + (1 / 4) ^ 5 / 6) - 1 + 11 / 192 = 20869 / 15360 := by grind
    grind

/-- **Main 2D Single-Gate Inequality:**
    For all `p, q ∈ [0, 1]`, `phiNat p + phiNat q - phiNat (p * q) - phiNat (p + q - p * q) ≤ (p + q - 2 * p * q) • ln 2`. -/
theorem phiNat_indep_gate {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    phiNat p + phiNat q - phiNat (p * q) - phiNat (p + q - p * q) ≤ (p + q - 2 * p * q) • ln 2 := by
  -- Boundary cases: one of p, q is 0 or 1.
  by_cases hpz : p = 0
  · subst hpz
    rw [phiNat_zero, show (0 : Rat) * q = 0 by grind, show (0 + q - 0 : Rat) = q by grind,
        show (0 + q - 2 * 0 * q : Rat) = q by grind, phiNat_zero, QReal.zero_add]
    simp only [QReal.sub_eq_add_neg]
    rw [show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel],
        QReal.add_zero, QReal.add_neg_cancel]
    have hnn := QReal.smul_le_smul_of_nonneg hq0 (ln_nonneg (by grind : (1 : Rat) ≤ 2))
    rwa [QReal.smul_zero] at hnn
  by_cases hpo : p = 1
  · subst hpo
    rw [phiNat_one, show (1 : Rat) * q = q by grind, show (1 + q - q : Rat) = 1 by grind,
        show (1 + q - 2 * 1 * q : Rat) = 1 - q by grind, phiNat_one, QReal.zero_add,
        QReal.sub_self, QReal.sub_eq_add_neg,
        show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel],
        QReal.add_zero]
    have hnn := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - q) (ln_nonneg (by grind : (1 : Rat) ≤ 2))
    rwa [QReal.smul_zero] at hnn
  by_cases hqz : q = 0
  · subst hqz
    rw [phiNat_zero, show p * (0 : Rat) = 0 by grind, show (p + 0 - 0 : Rat) = p by grind,
        show (p + 0 - 2 * p * 0 : Rat) = p by grind, phiNat_zero, QReal.add_zero]
    simp only [QReal.sub_eq_add_neg]
    rw [show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel],
        QReal.add_zero, QReal.add_neg_cancel]
    have hnn := QReal.smul_le_smul_of_nonneg hp0 (ln_nonneg (by grind : (1 : Rat) ≤ 2))
    rwa [QReal.smul_zero] at hnn
  by_cases hqo : q = 1
  · subst hqo
    rw [phiNat_one, show p * (1 : Rat) = p by grind, show (p + 1 - p : Rat) = 1 by grind,
        show (p + 1 - 2 * p * 1 : Rat) = 1 - p by grind, phiNat_one, QReal.add_zero,
        QReal.sub_self, QReal.sub_eq_add_neg,
        show -(0 : QReal) = 0 from by rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel],
        QReal.add_zero]
    have hnn := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - p) (ln_nonneg (by grind : (1 : Rat) ≤ 2))
    rwa [QReal.smul_zero] at hnn
  -- Interior case: `0 < p < 1`, `0 < q < 1`.
  have hp_pos : 0 < p := by grind
  have hp_lt : p < 1 := by grind
  have hq_pos : 0 < q := by grind
  have hq_lt : q < 1 := by grind
  let a : Rat := (1 - p) * (1 - q)
  let b : Rat := p * q
  let s : Rat := p + q - 2 * p * q
  let D : Rat := a * b
  let t : Rat := D / s
  have ha0 : 0 < a := rat_mul_pos (by grind) (by grind)
  have hb0 : 0 < b := rat_mul_pos hp_pos hq_pos
  have ha1 : a < 1 := by
    have := Rat.mul_lt_mul_of_pos_left (by grind : 1 - q < 1) (by grind : 0 < 1 - p); grind
  have hb1 : b < 1 := by
    have := Rat.mul_lt_mul_of_pos_left hq_lt hp_pos; grind
  have hs0 : 0 < s := by
    have : s = p * (1 - q) + (1 - p) * q := by grind
    have t1 := rat_mul_pos hp_pos (by grind : 0 < 1 - q)
    have t2 := rat_mul_pos (by grind : 0 < 1 - p) hq_pos
    grind
  have hs1 : s < 1 := by
    have : 1 - s = a + b := by grind
    grind
  have hD0 : 0 < D := rat_mul_pos ha0 hb0
  have ht0 : 0 < t := rat_div_pos hD0 hs0
  -- Exact quadratic identity: `(49/50) * (p(1-p) + q(1-q) - b(1-b) - (1-a)a) = (49/25) * D`.
  have hquad_id :
      (49 / 50 : Rat) * p * (1 - p) + (49 / 50) * q * (1 - q) -
      (49 / 50) * b * (1 - b) - (49 / 50) * (p + q - b) * (1 - (p + q - b)) =
      (49 / 25 : Rat) * D := by grind
  -- Equivalent goal: `(49 / 25) * D • ln 2 ≤ s • ln 2 - h2 p - h2 q + h2 b + h2 (1 - a)`.
  suffices hmain : ((49 / 25 : Rat) * D) • ln 2 ≤ s • ln 2 - h2 p - h2 q + h2 b + h2 (1 - a) by
    have hpa : p + q - p * q = 1 - a := by grind
    rw [← hpa] at hmain
    have hdiff : (s • ln 2) - (phiNat p + phiNat q - phiNat b - phiNat (p + q - b)) =
        (s • ln 2 - h2 p - h2 q + h2 b + h2 (p + q - b)) - ((49 / 25 : Rat) * D) • ln 2 := by
      unfold phiNat
      rw [← hquad_id]
      simp only [QReal.sub_smul, QReal.add_smul, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
      ac_rfl
    exact QReal.sub_nonneg_iff.mp (by rw [hdiff]; exact QReal.sub_nonneg_iff.mpr hmain)
  -- Use `h2_erasure_identity`!
  rw [h2_erasure_identity hp_pos hp_lt hq_pos hq_lt]
  -- Bound 1: Binary Pinsker on `x = |p - q| / s ∈ [0, 1)`!
  have hpinsk : QReal.ofRat (D * (1 / (2 * t) - 2 / s)) ≤
      s • (((1 + (p - q) / s) / 2) • ln (1 + (p - q) / s) +
           ((1 - (p - q) / s) / 2) • ln (1 - (p - q) / s)) := by
    let u : Rat := (p - q) / s
    have hsym : ((1 + u) / 2) • ln (1 + u) + ((1 - u) / 2) • ln (1 - u) =
        ((1 + u.abs) / 2) • ln (1 + u.abs) + ((1 - u.abs) / 2) • ln (1 - u.abs) := by
      rw [rat_abs_eq]
      by_cases hu : u < 0
      · simp only [hu, ↓reduceIte, show 1 + -u = 1 - u by grind, show 1 - -u = 1 + u by grind]
        rw [QReal.add_comm]
      · simp only [hu, ↓reduceIte]
    have hu_abs_lt : u.abs < 1 := by
      rw [rat_abs_lt_iff]
      have h1 : -(s) < p - q := by
        have : s + (p - q) = 2 * p * (1 - q) := by grind
        have := rat_mul_pos hp_pos (by grind : 0 < 1 - q); grind
      have h2 : p - q < s := by
        have : s - (p - q) = 2 * (1 - p) * q := by grind
        have := rat_mul_pos (by grind : 0 < 1 - p) hq_pos; grind
      constructor
      · have := Rat.mul_lt_mul_of_pos_right h1 (rat_inv_pos hs0)
        rw [Rat.neg_mul, Rat.mul_inv_cancel s (by grind), ← Rat.div_def] at this; exact this
      · have := Rat.mul_lt_mul_of_pos_right h2 (rat_inv_pos hs0)
        rw [← Rat.div_def, Rat.mul_inv_cancel s (by grind)] at this; exact this
    have hbp := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ s)
      (binary_pinsker (rat_abs_nonneg u) hu_abs_lt)
    rw [QReal.ofRat_smul] at hbp
    rw [← hsym] at hbp
    have heq : s * (u.abs ^ 2 / 2) = D * (1 / (2 * t) - 2 / s) := by
      have habs2 : u.abs ^ 2 = u ^ 2 := by
        rw [rat_abs_eq]; by_cases hu : u < 0 <;> simp [hu] <;> grind
      rw [habs2]
      have hu2 : u ^ 2 = (p - q) ^ 2 / s ^ 2 := by
        simp only [u]; rw [Rat.div_def, Rat.div_def]
        have : (s ^ 2)⁻¹ = s⁻¹ * s⁻¹ := by
          have hm : (s ^ 2) * (s⁻¹ * s⁻¹) = 1 := by
            calc s ^ 2 * (s⁻¹ * s⁻¹) = (s * s⁻¹) * (s * s⁻¹) := by grind
              _ = 1 * 1 := by rw [Rat.mul_inv_cancel s (by grind)]
              _ = 1 := by simp
          have h2 := congrArg ((s ^ 2)⁻¹ * ·) hm
          simpa [← Rat.mul_assoc, Rat.inv_mul_cancel (s ^ 2) (by have := rat_pow_pos hs0 2; grind)] using h2.symm
        rw [this]; grind
      have hpq2 : (p - q) ^ 2 = s ^ 2 - 4 * D := by grind
      have h1 : s * ((s ^ 2 - 4 * D) / s ^ 2 / 2) = (s ^ 2 - 4 * D) / (2 * s) := by
        have hmul : s * ((s ^ 2 - 4 * D) / s ^ 2 / 2) * (2 * s) = s ^ 2 - 4 * D := by
          calc s * ((s ^ 2 - 4 * D) / s ^ 2 / 2) * (2 * s)
              = (((s ^ 2 - 4 * D) / s ^ 2 / 2) * 2) * s ^ 2 := by grind
            _ = ((s ^ 2 - 4 * D) / s ^ 2) * s ^ 2 := by rw [rat_div_mul_cancel (by grind)]
            _ = s ^ 2 - 4 * D := rat_div_mul_cancel (by have := rat_pow_pos hs0 2; grind)
        have h2 := congrArg (· / (2 * s)) hmul
        rwa [rat_mul_div_cancel (by grind)] at h2
      have h2 : D * (1 / (2 * t) - 2 / s) = (s ^ 2 - 4 * D) / (2 * s) := by
        have hmul : D * (1 / (2 * t) - 2 / s) * (2 * s) = s ^ 2 - 4 * D := by
          have h2t : 2 * t = 2 * D / s := by simp only [t]; rw [Rat.div_def, Rat.div_def]; grind
          have hdist : D * (1 / (2 * t) - 2 / s) * (2 * s) =
              D * (1 / (2 * t)) * (2 * s) - D * (2 / s) * (2 * s) := by grind
          rw [hdist]
          have c1 : D * (1 / (2 * t)) * (2 * s) = s ^ 2 := by
            have h2ts : (2 * t) * s = 2 * D := by
              rw [h2t, rat_div_mul_cancel (by grind)]
            calc D * (1 / (2 * t)) * (2 * s)
                = (1 / (2 * t) * (2 * D)) * s := by grind
              _ = (1 / (2 * t) * ((2 * t) * s)) * s := by rw [← h2ts]
              _ = (1 / (2 * t) * (2 * t)) * s ^ 2 := by grind
              _ = s ^ 2 := by rw [rat_div_mul_cancel (by grind), Rat.one_mul]
          have c2 : D * (2 / s) * (2 * s) = 4 * D := by
            calc D * (2 / s) * (2 * s) = 2 * D * ((2 / s) * s) := by grind
              _ = 4 * D := by rw [rat_div_mul_cancel (by grind)]; grind
          rw [c1, c2]
        have h3 := congrArg (· / (2 * s)) hmul
        rwa [rat_mul_div_cancel (by grind)] at h3
      rw [hu2, hpq2, h1, h2]
    rwa [heq] at hbp
  -- Bound 2: `(-a) • ln (1 - b) + (-b) • ln (1 - a) ≥ D * ∑_{k=1}^6 (a^{k-1} + b^{k-1})/k`
  --   and Jensen `a^{k-1} + b^{k-1} ≥ 2 * ((1 - s)/2)^{k-1}`!
  have hlog_ab : QReal.ofRat (D * (2 * (1 + ((1 - s) / 2) / 2 + ((1 - s) / 2) ^ 2 / 3 +
      ((1 - s) / 2) ^ 3 / 4 + ((1 - s) / 2) ^ 4 / 5 + ((1 - s) / 2) ^ 5 / 6))) ≤
      (-a) • ln (1 - b) + (-b) • ln (1 - a) := by
    have hlb := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ a) (neg_ln_one_sub_ge_sum6 (by grind : 0 ≤ b) hb1)
    have hla := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ b) (neg_ln_one_sub_ge_sum6 (by grind : 0 ≤ a) ha1)
    rw [QReal.ofRat_smul, QReal.smul_neg, ← QReal.neg_smul] at hlb hla
    have hsum := QReal.add_le_add hlb hla
    rw [← QReal.ofRat_add] at hsum
    refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hsum
    have hab_s : a + b = 1 - s := by grind
    have j1 := pow_add_pow_ge_mid 1 (by omega) (by grind : 0 ≤ a) (by grind : 0 ≤ b)
    have j2 := pow_add_pow_ge_mid 2 (by omega) (by grind : 0 ≤ a) (by grind : 0 ≤ b)
    have j3 := pow_add_pow_ge_mid 3 (by omega) (by grind : 0 ≤ a) (by grind : 0 ≤ b)
    have j4 := pow_add_pow_ge_mid 4 (by omega) (by grind : 0 ≤ a) (by grind : 0 ≤ b)
    have j5 := pow_add_pow_ge_mid 5 (by omega) (by grind : 0 ≤ a) (by grind : 0 ≤ b)
    rw [hab_s] at j1 j2 j3 j4 j5
    have hfactor : a * (b + b ^ 2 / 2 + b ^ 3 / 3 + b ^ 4 / 4 + b ^ 5 / 5 + b ^ 6 / 6) +
        b * (a + a ^ 2 / 2 + a ^ 3 / 3 + a ^ 4 / 4 + a ^ 5 / 5 + a ^ 6 / 6) =
        D * (2 + (a + b) / 2 + (a ^ 2 + b ^ 2) / 3 + (a ^ 3 + b ^ 3) / 4 +
             (a ^ 4 + b ^ 4) / 5 + (a ^ 5 + b ^ 5) / 6) := by grind
    rw [hfactor]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (by grind : 0 ≤ D)
    grind
  -- Bound 3: `(-s) • ln (1 + t) ≥ D * (-1 + t/2 - t^2/3)`!
  have hlog_t : QReal.ofRat (D * (-1 + t / 2 - t ^ 2 / 3)) ≤ (-s) • ln (1 + t) := by
    have h := QReal.neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ s) (ln_one_add_le_cubic (by grind : 0 ≤ t)))
    rw [QReal.ofRat_smul, ← QReal.ofRat_neg, ← QReal.neg_smul] at h
    have heq : -(s * (t - t ^ 2 / 2 + t ^ 3 / 3)) = D * (-1 + t / 2 - t ^ 2 / 3) := by
      have hst : s * t = D := by simp only [t]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
      calc -(s * (t - t ^ 2 / 2 + t ^ 3 / 3))
          = (s * t) * (-1 + t / 2 - t ^ 2 / 3) := by grind
        _ = D * (-1 + t / 2 - t ^ 2 / 3) := by rw [hst]
    rwa [heq] at h
  -- Combine all three bounds + `g6_lower_bound` + `ln_two_upper_1245`!
  have ht_s : t ≤ s / 4 := by
    simp only [t]; rw [rat_div_le_iff hs0]
    have hpq2 : s ^ 2 - 4 * D = (p - q) ^ 2 := by grind
    have hsq : 0 ≤ (p - q) ^ 2 := by
      rw [show (p - q) ^ 2 = (p - q) * (p - q) by grind]
      by_cases h : 0 ≤ p - q
      · exact rat_mul_nonneg h h
      · rw [show (p - q) * (p - q) = (-(p - q)) * (-(p - q)) by grind]
        exact rat_mul_nonneg (by grind) (by grind)
    grind
  have ht_am : t ≤ (1 - s) ^ 2 / (4 * s) := by
    simp only [t]; rw [rat_div_le_iff hs0]
    have hmul : (1 - s) ^ 2 / (4 * s) * s = (1 - s) ^ 2 / 4 := by
      have h1 : (1 - s) ^ 2 / (4 * s) * s * 4 = (1 - s) ^ 2 := by
        calc (1 - s) ^ 2 / (4 * s) * s * 4 = (1 - s) ^ 2 / (4 * s) * (4 * s) := by grind
          _ = (1 - s) ^ 2 := rat_div_mul_cancel (by grind)
      have h2 := congrArg (· / 4) h1
      rwa [rat_mul_div_cancel (by grind)] at h2
    rw [hmul]
    have ham : (1 - s) ^ 2 - 4 * D = (a - b) ^ 2 := by grind
    have hsq : 0 ≤ (a - b) ^ 2 := by
      rw [show (a - b) ^ 2 = (a - b) * (a - b) by grind]
      by_cases h : 0 ≤ a - b
      · exact rat_mul_nonneg h h
      · rw [show (a - b) * (a - b) = (-(a - b)) * (-(a - b)) by grind]
        exact rat_mul_nonneg (by grind) (by grind)
    grind
  have hg6 := g6_lower_bound hs0 hs1 ht0 ht_s ht_am
  have hln2_ub := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ D) ln_two_upper_1245
  rw [QReal.smul_smul, QReal.ofRat_smul, Rat.mul_comm D (49 / 25)] at hln2_ub
  have hcomb := QReal.add_le_add hpinsk (QReal.add_le_add hlog_ab hlog_t)
  rw [← QReal.ofRat_add, ← QReal.ofRat_add] at hcomb
  have hD_g6 : D * (20869 / 15360 : Rat) ≤
      D * (1 / (2 * t) - 2 / s) +
      (D * (2 * (1 + ((1 - s) / 2) / 2 + ((1 - s) / 2) ^ 2 / 3 + ((1 - s) / 2) ^ 3 / 4 +
            ((1 - s) / 2) ^ 4 / 5 + ((1 - s) / 2) ^ 5 / 6)) +
       D * (-1 + t / 2 - t ^ 2 / 3)) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hg6 (by grind : 0 ≤ D)
    grind
  exact QReal.le_trans hln2_ub (QReal.le_trans (QReal.ofRat_le_ofRat.mpr hD_g6) hcomb)

/-! ### Part 4: Lifting to Positively Correlated Inputs (`r ∈ [p * q, min p q]`) -/

/-- **Single-Gate FKG Potential Inequality:**
    For all `p, q ∈ [0, 1]` and `p * q ≤ r ≤ min p q`,
    `phiNat p + phiNat q - phiNat r - phiNat (p + q - r) ≤ (p + q - 2 * r) • ln 2`. -/
theorem phiNat_fkg_gate {p q r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr_lo : p * q ≤ r) (hr_p : r ≤ p) (hr_q : r ≤ q) :
    phiNat p + phiNat q - phiNat r - phiNat (p + q - r) ≤ (p + q - 2 * r) • ln 2 := by
  let m : Rat := if p ≤ q then p else q
  have hm_le_p : m ≤ p := by simp only [m]; grind
  have hm_le_q : m ≤ q := by simp only [m]; grind
  have hr_le_m : r ≤ m := by simp only [m]; grind
  have hm_ge_pq : p * q ≤ m := by grind
  -- At the upper endpoint `r = m`: `{m, p + q - m} = {p, q}` and `p + q - 2*m = |p - q| ≥ 0`.
  have hend_hi : phiNat p + phiNat q - phiNat m - phiNat (p + q - m) ≤ (p + q - 2 * m) • ln 2 := by
    have hzero : phiNat p + phiNat q - phiNat m - phiNat (p + q - m) = 0 := by
      by_cases hpq : p ≤ q
      · have hm' : m = p := by simp [m, hpq]
        rw [hm', show p + q - p = q by grind]
        simp only [QReal.sub_eq_add_neg]
        calc phiNat p + phiNat q + -phiNat p + -phiNat q
            = (phiNat p + -phiNat p) + (phiNat q + -phiNat q) := by ac_rfl
          _ = 0 := by rw [QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.add_zero]
      · have hm' : m = q := by simp [m, hpq]
        rw [hm', show p + q - q = p by grind]
        simp only [QReal.sub_eq_add_neg]
        calc phiNat p + phiNat q + -phiNat q + -phiNat p
            = (phiNat p + -phiNat p) + (phiNat q + -phiNat q) := by ac_rfl
          _ = 0 := by rw [QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.add_zero]
    rw [hzero]
    have hnn := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ p + q - 2 * m) (ln_nonneg (by grind : (1 : Rat) ≤ 2))
    rwa [QReal.smul_zero] at hnn
  by_cases hdeg : m = p * q
  · have hrm : r = m := by grind
    rwa [hrm]
  have hden : 0 < m - p * q := by grind
  let θ : Rat := (m - r) / (m - p * q)
  have hθ0 : 0 ≤ θ := rat_div_nonneg (by grind) hden
  have hθ1 : θ ≤ 1 := by rw [rat_div_le_iff hden]; grind
  have hr_comb : θ * (p * q) + (1 - θ) * m = r := by
    have hmul : (θ * (p * q) + (1 - θ) * m) * (m - p * q) = r * (m - p * q) := by
      have hθm : θ * (m - p * q) = m - r := rat_div_mul_cancel (by grind)
      calc (θ * (p * q) + (1 - θ) * m) * (m - p * q)
          = (θ * (m - p * q)) * (p * q - m) + m * (m - p * q) := by grind
        _ = (m - r) * (p * q - m) + m * (m - p * q) := by rw [hθm]
        _ = r * (m - p * q) := by grind
    have h2 := congrArg (· / (m - p * q)) hmul
    rwa [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at h2
  have hs_comb : θ * (p + q - p * q) + (1 - θ) * (p + q - m) = p + q - r := by grind
  have hpq0 : 0 ≤ p * q := rat_mul_nonneg hp0 hq0
  have hpq1 : p * q ≤ 1 := by
    have := rat_mul_le_mul_of_nonneg_right hp1 hq0; grind
  have hm0 : 0 ≤ m := by grind
  have hm1 : m ≤ 1 := by grind
  have hspq0 : 0 ≤ p + q - p * q := by grind
  have hspq1 : p + q - p * q ≤ 1 := by
    have := rat_mul_nonneg (by grind : 0 ≤ 1 - p) (by grind : 0 ≤ 1 - q); grind
  have hsm0 : 0 ≤ p + q - m := by grind
  have hsm1 : p + q - m ≤ 1 := by simp only [m]; grind
  have hc1 := phiNat_concave hpq0 hpq1 hm0 hm1 hθ0 hθ1
  rw [hr_comb] at hc1
  have hc2 := phiNat_concave hspq0 hspq1 hsm0 hsm1 hθ0 hθ1
  rw [hs_comb] at hc2
  have hend_lo := QReal.smul_le_smul_of_nonneg hθ0 (phiNat_indep_gate hp0 hp1 hq0 hq1)
  have hend_hi' := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - θ) hend_hi
  have hcomb := QReal.add_le_add hend_lo hend_hi'
  -- Rearrange: `hcomb` gives
  --   `phiNat p + phiNat q - (θ • phiNat(pq) + (1-θ) • phiNat m) - (θ • phiNat(p+q-pq) + (1-θ) • phiNat(p+q-m)) ≤ (p+q-2r) • ln 2`,
  -- and `hc1`, `hc2` replace the two subtracted convex combinations with `phiNat r` and `phiNat (p + q - r)`!
  have hrhs : θ • ((p + q - 2 * p * q) • ln 2) + (1 - θ) • ((p + q - 2 * m) • ln 2) =
      (p + q - 2 * r) • ln 2 := by
    rw [QReal.smul_smul, QReal.smul_smul, ← QReal.add_smul]
    congr 1; grind
  have hlhs :
      θ • (phiNat p + phiNat q - phiNat (p * q) - phiNat (p + q - p * q)) +
      (1 - θ) • (phiNat p + phiNat q - phiNat m - phiNat (p + q - m)) =
      (phiNat p + phiNat q) -
      (θ • phiNat (p * q) + (1 - θ) • phiNat m) -
      (θ • phiNat (p + q - p * q) + (1 - θ) • phiNat (p + q - m)) := by
    simp only [QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_neg, QReal.neg_add]
    have hpp : θ • phiNat p + (1 - θ) • phiNat p = phiNat p := by
      rw [← QReal.add_smul, show θ + (1 - θ) = 1 by grind, QReal.one_smul]
    have hqq : θ • phiNat q + (1 - θ) • phiNat q = phiNat q := by
      rw [← QReal.add_smul, show θ + (1 - θ) = 1 by grind, QReal.one_smul]
    calc (θ • phiNat p + θ • phiNat q + -(θ • phiNat (p * q)) + -(θ • phiNat (p + q - p * q))) +
         ((1 - θ) • phiNat p + (1 - θ) • phiNat q + -((1 - θ) • phiNat m) + -((1 - θ) • phiNat (p + q - m)))
        = (θ • phiNat p + (1 - θ) • phiNat p) + (θ • phiNat q + (1 - θ) • phiNat q) +
          (-(θ • phiNat (p * q)) + -((1 - θ) • phiNat m)) +
          (-(θ • phiNat (p + q - p * q)) + -((1 - θ) • phiNat (p + q - m))) := by ac_rfl
      _ = phiNat p + phiNat q + (-(θ • phiNat (p * q)) + -((1 - θ) • phiNat m)) +
          (-(θ • phiNat (p + q - p * q)) + -((1 - θ) • phiNat (p + q - m))) := by rw [hpp, hqq]
  rw [hlhs, hrhs] at hcomb
  have hdrop : phiNat p + phiNat q - phiNat r - phiNat (p + q - r) ≤
      (phiNat p + phiNat q) -
      (θ • phiNat (p * q) + (1 - θ) • phiNat m) -
      (θ • phiNat (p + q - p * q) + (1 - θ) • phiNat (p + q - m)) := by
    simp only [QReal.sub_eq_add_neg]
    exact QReal.add_le_add (QReal.add_le_add (QReal.le_refl _) (QReal.neg_le_neg hc1)) (QReal.neg_le_neg hc2)
  exact QReal.le_trans hdrop hcomb

/-! ### Part 5: Two-Line Output Entropy Bound `h2(q) ≤ q * (T - 1) + 1 / T` -/

/-- For all `q ∈ [0, 1/2]` and every integer `T ≥ 1`:
    `h2 q ≤ q * (T - 1) + 1 / T`. (Literally three applications of `ln u ≤ u - 1`!) -/
theorem h2_le_linear_T {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) {T : Nat} (hT : 1 ≤ T) :
    h2 q ≤ QReal.ofRat (q * (((T - 1 : Nat) : Rat)) + 1 / (T : Rat)) := by
  have hTpos : (0 : Rat) < (T : Rat) := rat_natCast_pos (by omega)
  have hTm1 : ((T - 1 : Nat) : Rat) = (T : Rat) - 1 := by
    have hadd : T - 1 + 1 = T := Nat.sub_add_cancel hT
    have := congrArg (fun n : Nat => (n : Rat)) hadd
    rw [Rat.natCast_add] at this; grind
  rw [hTm1]
  by_cases hqz : q = 0
  · subst hqz; rw [h2_zero]
    exact QReal.ofRat_le_ofRat.mpr (by have := rat_div_pos (by grind : (0 : Rat) < 1) hTpos; grind)
  have hqpos : 0 < q := by grind
  have h1q : 0 < 1 - q := by grind
  -- Term 1: `-(1 - q) ln(1 - q) = (1 - q) ln(1/(1-q)) ≤ (1 - q)*(1/(1-q) - 1) = q`.
  have t1 : (-(1 - q)) • ln (1 - q) ≤ QReal.ofRat q := by
    rw [QReal.neg_smul, ← QReal.smul_neg, ← ln_inv h1q]
    have h := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - q) (ln_le_sub_one (rat_inv_pos h1q))
    rw [QReal.ofRat_smul] at h
    have heq : (1 - q) * ((1 - q)⁻¹ - 1) = q := by
      calc (1 - q) * ((1 - q)⁻¹ - 1) = (1 - q) * (1 - q)⁻¹ - (1 - q) := by grind
        _ = 1 - (1 - q) := by rw [Rat.mul_inv_cancel (1 - q) (by grind)]
        _ = q := by grind
    rwa [heq] at h
  -- Term 2: `-q ln q = q ln T + q ln (1 / (T * q)) ≤ q * (T - 1) + (1 / T - q)`.
  have t2 : (-q) • ln q ≤ QReal.ofRat (q * ((T : Rat) - 1) + (1 / (T : Rat) - q)) := by
    rw [QReal.neg_smul, ← QReal.smul_neg, ← ln_inv hqpos]
    have hfac : q⁻¹ = (T : Rat) * (1 / ((T : Rat) * q)) := by
      have hmul : q⁻¹ * ((T : Rat) * q) = (T : Rat) := by
        calc q⁻¹ * ((T : Rat) * q) = (q⁻¹ * q) * (T : Rat) := by grind
          _ = (T : Rat) := by rw [Rat.inv_mul_cancel q (by grind), Rat.one_mul]
      have h2 := congrArg (· / ((T : Rat) * q)) hmul
      rw [rat_mul_div_cancel (by have := rat_mul_pos hTpos hqpos; grind)] at h2
      rw [Rat.div_def] at h2 ⊢; grind
    have hinv_pos : 0 < 1 / ((T : Rat) * q) := rat_div_pos (by grind : (0 : Rat) < 1) (rat_mul_pos hTpos hqpos)
    rw [hfac, ln_mul hTpos hinv_pos, QReal.smul_add]
    have ha := QReal.smul_le_smul_of_nonneg hq0 (ln_le_sub_one hTpos)
    have hb := QReal.smul_le_smul_of_nonneg hq0 (ln_le_sub_one hinv_pos)
    rw [QReal.ofRat_smul] at ha
    rw [QReal.ofRat_smul] at hb
    have hsum := QReal.add_le_add ha hb
    rw [← QReal.ofRat_add] at hsum
    have heq : q * ((T : Rat) - 1) + q * (1 / ((T : Rat) * q) - 1) =
        q * ((T : Rat) - 1) + (1 / (T : Rat) - q) := by
      have hqt : q * (1 / ((T : Rat) * q)) = 1 / (T : Rat) := by
        have hmul : q * (1 / ((T : Rat) * q)) * (T : Rat) = 1 := by
          calc q * (1 / ((T : Rat) * q)) * (T : Rat) = 1 / ((T : Rat) * q) * ((T : Rat) * q) := by grind
            _ = 1 := rat_div_mul_cancel (by have := rat_mul_pos hTpos hqpos; grind)
        have h2 := congrArg (· / (T : Rat)) hmul
        rwa [rat_mul_div_cancel (by grind)] at h2
      calc q * ((T : Rat) - 1) + q * (1 / ((T : Rat) * q) - 1)
          = q * ((T : Rat) - 1) + (q * (1 / ((T : Rat) * q)) - q) := by grind
        _ = q * ((T : Rat) - 1) + (1 / (T : Rat) - q) := by rw [hqt]
    rwa [heq] at hsum
  unfold h2
  have hsum := QReal.add_le_add t2 t1
  rw [← QReal.ofRat_add] at hsum
  have heq : q * ((T : Rat) - 1) + (1 / (T : Rat) - q) + q = q * ((T : Rat) - 1) + 1 / (T : Rat) := by grind
  rwa [heq] at hsum

end EntropyVariancePotential
