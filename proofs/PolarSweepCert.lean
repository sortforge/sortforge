module

public import SubtreeBudgetAtanh

/-!
# `PolarSweepCert`: Exact Rational & Exponent Certificates for `paper/polar_sweep.tex`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves the `m = 64` numerical bounds for `PolarSweep`:
1. `ln2Lo_le_ln2`: `69314718 / 100000000 ≤ ln 2` (via `2 * atanh(1/7) + atanh(1/17)`).
2. `two_mul_treePrice_lt_four_b`: `2 * treePrice < 4 * b`.
3. `stepPrice_div_b_lt`: `P_64 / b < 1.79434975` and `4 * A * P_64 < 2^111 * b`.
4. `total_rate_lt`: `1.79434975 * (R + 1) + 2^15 * d + 2^111 * b ≤ 1.79435 * R` for `R ≥ 2^208`.
-/

@[expose] public section

namespace PolarSweepCert

open DarbouxLog SubtreeBudgetLog SubtreeBudgetAtanh

def m0 : Nat := 64
def b0 : Nat := 2 ^ 64
def g0 : Nat := 2 ^ 64
def J0 : Nat := 2 ^ 32
def h0 : Nat := b0 + 2 * m0
def K0 : Nat := 2 ^ h0
def d0 : Nat := 8 * b0 * (h0 + 1)
def t0 : Nat := (b0 + 6) / 4
def A0 : Nat := 4096 * g0 * J0

def ln2Lo : Rat := 69314718 / 100000000
def gammaLo : Rat := 1 - 1 / (2 * ln2Lo)
def treePrice : Rat := (((h0 : Rat) + 3 * 131072) / gammaLo + 12 * ((m0 + 1 : Nat) : Rat) * (1 + 524288)) / 2
def stepPrice : Rat := 2 * ((m0 + 2 : Nat) : Rat) + ((2 + 264 * t0 : Nat) : Rat) / (J0 : Rat) + (1 + 8 / (J0 : Rat)) * treePrice

theorem ln2Lo_gt_half : (1 / 2 : Rat) < ln2Lo := by unfold ln2Lo; grind

theorem ln2Lo_le_ln2 : QReal.ofRat ln2Lo ≤ ln 2 := by
  have h43 : QReal.ofRat (atanhPoly (1 / 7)) ≤ ln (4 / 3 : Rat) := by
    have := atanhPoly_le_ln (y := 1 / 7) (by grind) (by grind)
    rwa [show (1 + 1 / 7 : Rat) / (1 - 1 / 7) = 4 / 3 by grind] at this
  have h98 : QReal.ofRat (atanhPoly (1 / 17)) ≤ ln (9 / 8 : Rat) := by
    have := atanhPoly_le_ln (y := 1 / 17) (by grind) (by grind)
    rwa [show (1 + 1 / 17 : Rat) / (1 - 1 / 17) = 9 / 8 by grind] at this
  have h2eq : (2 : Rat) = (4 / 3 : Rat) * ((4 / 3 : Rat) * (9 / 8 : Rat)) := by grind
  have hln2 : ln (2 : Rat) = ln (4 / 3 : Rat) + (ln (4 / 3 : Rat) + ln (9 / 8 : Rat)) := by
    conv => lhs; rw [h2eq]
    rw [ln_mul (by grind) (by grind), ln_mul (by grind) (by grind)]
  have hsum : QReal.ofRat (2 * atanhPoly (1 / 7) + atanhPoly (1 / 17)) ≤ ln 2 := by
    rw [hln2, show 2 * atanhPoly (1 / 7) + atanhPoly (1 / 17) = atanhPoly (1 / 7) + (atanhPoly (1 / 7) + atanhPoly (1 / 17)) by grind,
        QReal.ofRat_add, QReal.ofRat_add]
    exact QReal.add_le_add h43 (QReal.add_le_add h43 h98)
  refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hsum
  have h7 : (69314718 / 100000000 : Rat) ≤ 2 * (2 * (1 / 7 + (1 / 7) ^ 3 / 3 + (1 / 7) ^ 5 / 5 + (1 / 7) ^ 7 / 7 + (1 / 7) ^ 9 / 9 + (1 / 7) ^ 11 / 11)) +
      2 * (1 / 17 + (1 / 17) ^ 3 / 3 + (1 / 17) ^ 5 / 5 + (1 / 17) ^ 7 / 7 + (1 / 17) ^ 9 / 9 + (1 / 17) ^ 11 / 11) := by
    -- Reduce powers explicitly via Nat/Int arithmetic for instant verification.
    have hp7 : (2876820724 : Rat) / 10000000000 ≤ atanhPoly (1 / 7) := by
      unfold atanhPoly
      have h1 : (1 / 7 : Rat) ^ 3 = 1 / 343 := by grind
      have h2 : (1 / 7 : Rat) ^ 5 = 1 / 16807 := by grind
      have h3 : (1 / 7 : Rat) ^ 7 = 1 / 823543 := by grind
      have h4 : (1 / 7 : Rat) ^ 9 = 1 / 40353607 := by grind
      have h5 : (1 / 7 : Rat) ^ 11 = 1 / 1977326743 := by grind
      rw [h1, h2, h3, h4, h5]; grind
    have hp17 : (1177830356 : Rat) / 10000000000 ≤ atanhPoly (1 / 17) := by
      unfold atanhPoly
      have h1 : (1 / 17 : Rat) ^ 3 = 1 / 4913 := by grind
      have h2 : (1 / 17 : Rat) ^ 5 = 1 / 1419857 := by grind
      have h3 : (1 / 17 : Rat) ^ 7 = 1 / 410338673 := by grind
      have h4 : (1 / 17 : Rat) ^ 9 = 1 / 118587876497 := by grind
      have h5 : (1 / 17 : Rat) ^ 11 = 1 / 34271896307633 := by grind
      rw [h1, h2, h3, h4, h5]; grind
    unfold atanhPoly at hp7 hp17; grind
  exact h7

theorem b0_val : b0 = 18446744073709551616 := by decide
theorem J0_val : J0 = 4294967296 := by decide
theorem h0_val : h0 = 18446744073709551744 := by decide
theorem t0_val : t0 = 4611686018427387905 := by decide
theorem d0_val : d0 = 2722258935367507726744036743522402959360 := by decide
theorem A0_val : A0 = 324518553658426726783156020576256 := by decide
theorem four_t0_ge : b0 + 3 ≤ 4 * t0 := by rw [b0_val, t0_val]; omega

theorem two_mul_treePrice_lt_four_b : 2 * treePrice < 4 * (b0 : Rat) := by
  unfold treePrice gammaLo ln2Lo m0; rw [h0_val, b0_val]; grind

theorem stepPrice_div_b_lt : stepPrice / (b0 : Rat) < 179434975 / 100000000 := by
  unfold stepPrice treePrice gammaLo ln2Lo m0; rw [h0_val, b0_val, J0_val, t0_val]; grind

theorem four_A_stepPrice_lt : 4 * (A0 : Rat) * stepPrice < ((2 ^ 111 * b0 : Nat) : Rat) := by
  have h111 : 2 ^ 111 * b0 = 47890485652059026823698344598447161988085597568237568 := by decide
  rw [h111]; unfold stepPrice treePrice gammaLo ln2Lo m0; rw [h0_val, J0_val, t0_val, A0_val]; grind

theorem total_rate_le {R : Nat} (hR : 2 ^ 208 ≤ R) :
    (179434975 / 100000000 : Rat) * ((R + 1 : Nat) : Rat) + ((2 ^ 15 * d0 : Nat) : Rat) + ((2 ^ 111 * b0 : Nat) : Rat) ≤
      (179435 / 100000 : Rat) * (R : Rat) := by
  have hR208 : 411376139330301510538742295639337626245683966408394965837152256 ≤ R := by
    have : 2 ^ 208 = 411376139330301510538742295639337626245683966408394965837152256 := by decide
    omega
  have hR_rat : (411376139330301510538742295639337626245683966408394965837152256 : Rat) ≤ (R : Rat) :=
    Rat.natCast_le_natCast.mpr hR208
  have hd_val : 2 ^ 15 * d0 = 89202980794122493189948596011742100172308480 := by rw [d0_val]
  have hb_val : 2 ^ 111 * b0 = 47890485652059026823698344598447161988085597568237568 := by decide
  rw [hd_val, hb_val, Rat.natCast_add]; grind

/-- Exponent separation inequalities for `m = 64` (used in Lemma 3). -/
theorem step_exp_bounds :
    2 * b0 + 130 ≤ d0 ∧
    110 + 6 + b0 ≤ h0 ∧
    b0 + 12 ≤ d0 - b0 ∧
    2 ^ 20 ≤ d0 - 2 * b0 - 120 := by
  rw [b0_val, h0_val, d0_val]; omega

end PolarSweepCert

end
