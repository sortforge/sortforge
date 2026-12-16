module

public import ImageCollisionLog
public import SubtreeBudgetNegLog

/-!
# `ImageCollisionSparse`: Dual Inequality on the Sparse Region `0 ≤ p ≤ 2⁻¹⁵`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves `lemma_dual_sparse`: for every rational `0 ≤ p ≤ 1 / 32768` and `0 ≤ d ≤ p`,
one of 7 explicit dyadic `z = d / p` interval witnesses satisfies the full Depth-1
image-collision dual inequality at `ρ = 9347 / 10000`.
-/

@[expose] public section

namespace ImageCollisionSparse

open DarbouxLog SubtreeBudgetLog SubtreeBudgetSparse SubtreeBudgetNegLog ImageCollisionLog

/-- Rational lower bound for `ln 2` from `SubtreeBudgetNegLog.ln2Bounds`. -/
def ln2LoRat : Rat := (186065246 : Rat) / (268435456 : Rat)

/-- Dual witness predicate for Depth-1 image-collision at `(p, d)`. -/
def DualWitness (p d : Rat) : Prop :=
  ∃ w0 w1 v0 v1 a b u : Rat,
    0 < w0 ∧ 0 < w1 ∧ 0 < v0 ∧ 0 < v1 ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧
    v0 ≤ 1 + a + u ∧ v1 ≤ 1 + b + u ∧
    (w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8 ∧
    w0 * XRat (p - d) + w1 * XRat (p + d) ≤ 2 * XRat p ∧
    v0 • Y0Rat (p - d) + v1 • Y0Rat (p + d) + a • HRat (p - d) + b • HRat (p + d) +
      u • (JRat p d - (2 * d) • ln 2) ≤ (2 : Rat) • (Y0Rat p + IRat p d)

theorem ln2LoRat_le : QReal.ofRat ln2LoRat ≤ ln 2 := by
  have h := (logUnit_sound (n := 2) (d := 1) (by decide) (by decide) (by decide)).1
  rw [show (logUnit 2 1).1 = 186065246 by decide, show U_scale = 268435456 by decide,
      show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 by grind] at h; exact h

theorem neg_ln_p_ge_15 {p : Rat} (hp0 : 0 < p) (hp1 : p ≤ 1 / 32768) :
    QReal.ofRat (15 * ln2LoRat) ≤ -ln p := by
  have hpow : (2 : Rat) ^ 15 = 32768 := by decide +kernel
  have h1 : (2 : Rat) ^ 15 ≤ p⁻¹ := by
    rw [hpow]; have hm := rat_mul_le_mul_of_nonneg_right hp1 (by have := rat_inv_pos hp0; grind : 0 ≤ p⁻¹)
    rw [Rat.mul_inv_cancel p (by grind)] at hm
    have := Rat.mul_le_mul_of_nonneg_left hm (by grind : (0 : Rat) ≤ 32768); grind
  have hln := ln_mono (by rw [hpow]; grind : (0 : Rat) < 2 ^ 15) h1
  rw [ln_pow (by grind) 15, ln_inv hp0] at hln
  have h2 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 15) ln2LoRat_le
  rw [← qreal_ofRat_mul] at h2; exact QReal.le_trans h2 hln

theorem hRat_le_tan_grid {x : Rat} {c : Nat} {nlHi : Int}
    (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ S_grid) (hnl : (negLog c).2 = nlHi) :
    hRat x ≤ QReal.ofRat (x * ((nlHi : Rat) / (268435456 : Rat) - 1) + (c : Rat) / (1073741824 : Rat)) := by
  have ht := hRat_tangent hx (rat_div_pos (rat_natCast_pos hc0) (rat_natCast_pos (by decide : 0 < S_grid)))
  have hns := (negLog_sound hc0 hc1).2; rw [hnl, show U_scale = 268435456 by decide] at hns
  have hsub := qreal_sub_le_sub hns (QReal.le_refl (QReal.ofRat 1)); rw [← QReal.ofRat_sub] at hsub
  have hm := QReal.smul_le_smul_of_nonneg hx hsub; rw [← qreal_ofRat_mul] at hm
  have ha := QReal.add_le_add hm (QReal.le_refl (QReal.ofRat ((c : Rat) / (S_grid : Rat))))
  rw [← QReal.ofRat_add, show S_grid = 1073741824 by decide] at ha; exact QReal.le_trans ht ha

theorem t_ln_t_ge_grid {t : Rat} {n d lnLo : Nat} (ht : 0 < t)
    (hd : 0 < d) (hdn : d ≤ n) (hn2 : n ≤ 2 * d) (hlo : (logUnit n d).1 = lnLo) :
    QReal.ofRat (t * ((lnLo : Rat) / (268435456 : Rat) + 1) - (n : Rat) / (d : Rat)) ≤ t • ln t := by
  have htng := t_ln_t_tangent ht (rat_div_pos (rat_natCast_pos (by omega : 0 < n)) (rat_natCast_pos hd))
  have hl := (logUnit_sound hd hdn hn2).1; rw [hlo, show U_scale = 268435456 by decide] at hl
  have hadd := QReal.add_le_add hl (QReal.le_refl (QReal.ofRat 1)); rw [← QReal.ofRat_add] at hadd
  have hm := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ t) hadd; rw [← qreal_ofRat_mul] at hm
  have hsub := qreal_sub_le_sub hm (QReal.le_refl (QReal.ofRat ((n : Rat) / (d : Rat))))
  rw [← QReal.ofRat_sub] at hsub; exact QReal.le_trans hsub htng

private theorem affine_nonneg_on_seg {z0 z1 z A B : Rat}
    (hz0 : z0 ≤ z) (hz1 : z ≤ z1) (h0 : 0 ≤ A * z0 + B) (h1 : 0 ≤ A * z1 + B) : 0 ≤ A * z + B := by
  by_cases heq : z0 = z1
  · rw [show z = z0 by grind]; exact h0
  · have hlen : 0 < z1 - z0 := by grind
    let θ := (z - z0) / (z1 - z0)
    have hθ0 : 0 ≤ θ := rat_div_nonneg (by grind) hlen
    have hθ1 : θ ≤ 1 := by rw [rat_div_le_iff hlen]; grind
    have hz_eq : z = (1 - θ) * z0 + θ * z1 := by have := rat_div_mul_cancel (a := z - z0) (b := z1 - z0) (by grind); grind
    have hlin : A * z + B = (1 - θ) * (A * z0 + B) + θ * (A * z1 + B) := by rw [hz_eq]; grind
    rw [hlin]; have := rat_mul_nonneg (by grind : 0 ≤ 1 - θ) h0; have := rat_mul_nonneg hθ0 h1; grind

/-- Linear-in-`z` lower bound on the scaled `A_Y / p` core over `[z0, z1]` for `p ≤ 2⁻¹⁵`. -/
def sparseYBound (v0 v1 a b u : Rat) (ecN zcN tcN tcD : Nat) (nlEc nlZc : Int) (lnTc : Nat) (z : Rat) : Rat :=
  let e := 1 - z; let t := 1 + z
  let cJ := 1 + u; let cL := (13 / 25 : Rat) * v0 + a; let cR := (13 / 25 : Rat) * v1 + b
  let kLnp := (76 / 25 : Rat) - cJ * t - cL * e - cR * t
  let pmax : Rat := 1 / 32768
  kLnp * (15 * ln2LoRat)
    - (cJ + cL) * (e * ((nlEc : Rat) / 268435456 - 1) + (ecN : Rat) / 1073741824)
    - 2 * cJ * (z * ((nlZc : Rat) / 268435456 - 1) + (zcN : Rat) / 1073741824)
    + cR * (t * ((lnTc : Rat) / 268435456 + 1) - (tcN : Rat) / (tcD : Rat))
    + 2 * u * z * ln2LoRat
    + (76 / 25 : Rat) * (1 - pmax) - cJ * t - cL * e - cR * t
    + (4 / 5 : Rat) * (v0 * e + v1 * t - 2 - (v0 + 4 * v1) * pmax)

private theorem sparseYBound_affine (v0 v1 a b u : Rat) (ecN zcN tcN tcD : Nat) (nlEc nlZc : Int) (lnTc : Nat) :
    ∃ A B : Rat, ∀ z : Rat, sparseYBound v0 v1 a b u ecN zcN tcN tcD nlEc nlZc lnTc z = A * z + B := by
  let cJ := 1 + u; let cL := (13 / 25 : Rat) * v0 + a; let cR := (13 / 25 : Rat) * v1 + b
  let rEc := (nlEc : Rat) / 268435456; let rZc := (nlZc : Rat) / 268435456; let rTc := (lnTc : Rat) / 268435456
  let ecR := (ecN : Rat) / 1073741824; let zcR := (zcN : Rat) / 1073741824
  let tcR := (tcN : Rat) / (tcD : Rat); let pmax : Rat := 1 / 32768
  refine ⟨(-cJ + cL - cR) * (15 * ln2LoRat) + (cJ + cL) * (rEc - 1) - 2 * cJ * (rZc - 1)
            + cR * (rTc + 1) + 2 * u * ln2LoRat - cJ + cL - cR + (4 / 5 : Rat) * (-v0 + v1),
          ((76 / 25 : Rat) - cJ - cL - cR) * (15 * ln2LoRat)
            - (cJ + cL) * (rEc - 1 + ecR) - 2 * cJ * zcR + cR * (rTc + 1 - tcR)
            + (76 / 25 : Rat) * (1 - pmax) - cJ - cL - cR
            + (4 / 5 : Rat) * (v0 + v1 - 2 - (v0 + 4 * v1) * pmax),
          fun z => by unfold sparseYBound; grind⟩

private theorem sparse_x_ineq {p d z0 z1 w0 w1 : Rat}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 32768) (hz0 : z0 ≤ d / p) (hz1 : d / p ≤ z1)
    (hw0 : 0 < w0) (hw1 : 0 < w1)
    (hax0 : 0 ≤ 2 - w0 * (1 - z0) - w1 * (1 + z0) - 2 * (1 / 32768))
    (hax1 : 0 ≤ 2 - w0 * (1 - z1) - w1 * (1 + z1) - 2 * (1 / 32768)) :
    w0 * XRat (p - d) + w1 * XRat (p + d) ≤ 2 * XRat p := by
  let z := d / p; let e := 1 - z; let t := 1 + z
  have hd : d = p * z := by dsimp only [z]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
  have hlin : 0 ≤ 2 - w0 * e - w1 * t - 2 * (1 / 32768) := by
    have h := affine_nonneg_on_seg (A := w0 - w1) (B := 2 - w0 - w1 - 2 * (1 / 32768)) hz0 hz1 (by grind) (by grind)
    grind
  have hsq1 : 0 ≤ w0 * (e * e) := rat_mul_nonneg (by grind) (by
    by_cases h : 0 ≤ e; · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -e) (by grind : 0 ≤ -e); grind)
  have hsq2 : 0 ≤ w1 * (t * t) := rat_mul_nonneg (by grind) (by
    by_cases h : 0 ≤ t; · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -t) (by grind : 0 ≤ -t); grind)
  have h1 : -2 * (1 / 32768 : Rat) ≤ p * (w0 * (e * e) + w1 * (t * t) - 2) := by
    have := rat_mul_nonneg (by grind : 0 ≤ p) (by grind : 0 ≤ w0 * (e * e) + w1 * (t * t)); grind
  have hmul := rat_mul_nonneg (by grind : 0 ≤ p) (by grind : 0 ≤ (2 - w0 * e - w1 * t) + p * (w0 * (e * e) + w1 * (t * t) - 2))
  unfold XRat; rw [hd]; grind

private theorem sparse_y_poly_ge {p z v0 v1 a b u : Rat}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 32768) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hv0 : 0 < v0) (hv1 : 0 < v1) :
    let e := 1 - z; let t := 1 + z
    let cJ := 1 + u; let cL := (13 / 25 : Rat) * v0 + a; let cR := (13 / 25 : Rat) * v1 + b
    (76 / 25 : Rat) * (1 - 1 / 32768) - cJ * t - cL * e - cR * t
      + (4 / 5 : Rat) * (v0 * e + v1 * t - 2 - (v0 + 4 * v1) * (1 / 32768)) ≤
    (76 / 25 : Rat) * (1 - p) - cJ * t - cL * e - cR * t
      + (4 / 5 : Rat) * (v0 * e * (1 - p * e) + v1 * t * (1 - p * t) - 2 * (1 - p)) := by
  let e := 1 - z; let t := 1 + z
  have he2 : e * e ≤ 1 := by
    have := rat_mul_le_mul_of_nonneg_right (by grind : e ≤ 1) (by grind : 0 ≤ e); grind
  have ht2 : t * t ≤ 4 := by
    have := rat_mul_le_mul_of_nonneg_right (by grind : t ≤ 2) (by grind : 0 ≤ t); grind
  have hpe : p * (e * e) ≤ 1 / 32768 := by
    have := Rat.mul_le_mul_of_nonneg_left he2 (by grind : 0 ≤ p); grind
  have hpt : p * (t * t) ≤ 4 * (1 / 32768) := by
    have := Rat.mul_le_mul_of_nonneg_left ht2 (by grind : 0 ≤ p); grind
  have hv0e := Rat.mul_le_mul_of_nonneg_left hpe (by grind : 0 ≤ v0)
  have hv1t := Rat.mul_le_mul_of_nonneg_left hpt (by grind : 0 ≤ v1)
  grind

private theorem sparse_y_core {p z v0 v1 a b u : Rat} {ecN zcN tcN tcD : Nat} {nlEc nlZc : Int} {lnTc : Nat}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 32768) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hv0 : 0 < v0) (hv1 : 0 < v1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hec0 : 0 < ecN) (hec1 : ecN ≤ S_grid) (hzc0 : 0 < zcN) (hzc1 : zcN ≤ S_grid)
    (htcD : 0 < tcD) (htc1 : tcD ≤ tcN) (htc2 : tcN ≤ 2 * tcD)
    (hnlEc : (negLog ecN).2 = nlEc) (hnlZc : (negLog zcN).2 = nlZc) (hlnTc : (logUnit tcN tcD).1 = lnTc)
    (hk : 0 ≤ (76 / 25 : Rat) - (1 + u) * (1 + z) - ((13 / 25 : Rat) * v0 + a) * (1 - z)
        - ((13 / 25 : Rat) * v1 + b) * (1 + z))
    (hy : 0 ≤ sparseYBound v0 v1 a b u ecN zcN tcN tcD nlEc nlZc lnTc z) :
    v0 • Y0Rat (p - p * z) + v1 • Y0Rat (p + p * z) +
      a • HRat (p - p * z) + b • HRat (p + p * z) +
      u • (JRat p (p * z) - (2 * (p * z)) • ln 2) ≤
    (2 : Rat) • (Y0Rat p + IRat p (p * z)) := by
  let e := 1 - z; let t := 1 + z
  let cJ := 1 + u; let cL := (13 / 25 : Rat) * v0 + a; let cR := (13 / 25 : Rat) * v1 + b
  have hpt_le1 : p * t ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_left (by grind : t ≤ 2) (by grind : 0 ≤ p); grind
  have hpe_le1 : p * e ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_left (by grind : e ≤ 1) (by grind : 0 ≤ p); grind
  have hHp := HRat_scale_ge (u := 1) hp0 (by grind) (by grind)
  rw [show p * 1 = p by grind, QReal.one_smul, hRat_one, QReal.add_zero, show 1 * (1 - p) = 1 - p by grind] at hHp
  have hJ := JRat_scale_le hp0 hz0 hz1 hpt_le1
  have hHl := HRat_scale_le (u := e) hp0 (by grind) hpe_le1
  have hHr := HRat_scale_le (u := t) hp0 (by grind) hpt_le1
  have hcore_pos : (0 : QReal) ≤
      ((76 / 25 : Rat) - cJ * t - cL * e - cR * t) • (-ln p)
      + -((cJ + cL) • hRat e) + -((2 * cJ) • hRat z) + cR • (t • ln t) + (2 * u * z) • ln 2
      + QReal.ofRat ((76 / 25 : Rat) * (1 - p) - cJ * t - cL * e - cR * t
          + (4 / 5 : Rat) * (v0 * e * (1 - p * e) + v1 * t * (1 - p * t) - 2 * (1 - p))) := by
    have hsum := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add
      (QReal.smul_le_smul_of_nonneg hk (neg_ln_p_ge_15 hp0 hp1))
      (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ cJ + cL) (hRat_le_tan_grid (by grind : 0 ≤ e) hec0 hec1 hnlEc))))
      (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 2 * cJ) (hRat_le_tan_grid hz0 hzc0 hzc1 hnlZc))))
      (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ cR) (t_ln_t_ge_grid (by grind : 0 < t) htcD htc1 htc2 hlnTc)))
      (QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind : 0 ≤ 2 * u) hz0) ln2LoRat_le))
      (QReal.ofRat_le_ofRat.mpr (sparse_y_poly_ge (a := a) (b := b) (u := u) hp0 hp1 hz0 hz1 hv0 hv1))
    refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr hy) (QReal.le_trans ?_ hsum)
    simp only [← qreal_ofRat_mul, ← QReal.ofRat_neg, ← QReal.ofRat_add]
    exact QReal.ofRat_le_ofRat.mpr (by unfold sparseYBound; dsimp only [e, t, cJ, cL, cR]; grind)
  have hscaled := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ p) hcore_pos
  rw [QReal.smul_zero] at hscaled
  have hcomb2 := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add
    (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 76 / 25) hHp)
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ cJ) hJ)))
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ cL) hHl)))
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ cR) hHr)))
    (QReal.le_refl ((2 * u * (p * z)) • ln 2)))
    (QReal.le_refl (QReal.ofRat ((4 / 5 : Rat) * (v0 * XRat (p * e) + v1 * XRat (p * t) - 2 * XRat p))))
  have hht : hRat t = -(t • ln t) := by
    unfold hRat; simp only [show (0 : Rat) < t by grind, ↓reduceIte, QReal.neg_smul]
  have hmatch :
      p • (((76 / 25 : Rat) - cJ * t - cL * e - cR * t) • (-ln p)
          + -((cJ + cL) • hRat e) + -((2 * cJ) • hRat z) + cR • (t • ln t) + (2 * u * z) • ln 2
          + QReal.ofRat ((76 / 25 : Rat) * (1 - p) - cJ * t - cL * e - cR * t
              + (4 / 5 : Rat) * (v0 * e * (1 - p * e) + v1 * t * (1 - p * t) - 2 * (1 - p)))) =
      (76 / 25 : Rat) • (p • (-ln p + QReal.ofRat (1 - p)))
        + -(cJ • (p • (((1 - z) + 2 * z) • -ln p + hRat (1 - z) + (2 : Rat) • hRat z + QReal.ofRat (1 + z))))
        + -(cL • (p • (e • -ln p + hRat e + QReal.ofRat e)))
        + -(cR • (p • (t • -ln p + hRat t + QReal.ofRat t)))
        + (2 * u * (p * z)) • ln 2
        + QReal.ofRat ((4 / 5 : Rat) * (v0 * XRat (p * e) + v1 * XRat (p * t) - 2 * XRat p)) := by
    rw [hht]; simp only [QReal.smul_add, QReal.smul_smul, QReal.smul_neg, ← qreal_ofRat_mul, QReal.neg_add, ← QReal.neg_smul]
    have h1 : (76 / 25 * -p) • ln p + (-(cJ * (p * -(e + 2 * z)))) • ln p +
        (-(cL * (p * -e))) • ln p + (-(cR * (p * -t))) • ln p =
        (p * -((76 / 25 : Rat) - cJ * t - cL * e - cR * t)) • ln p := by simp only [← QReal.add_smul]; congr 1; grind
    have h2 : (-(cJ * p)) • hRat e + (-(cL * p)) • hRat e = (p * -(cJ + cL)) • hRat e := by rw [← QReal.add_smul]; congr 1; grind
    have h3 : (-(cJ * (p * 2))) • hRat z = (p * -(2 * cJ)) • hRat z := by congr 1; grind
    have h4 : (-(cR * (p * -t))) • ln t = (p * (cR * t)) • ln t := by congr 1; grind
    have h5 : (2 * u * (p * z)) • ln 2 = (p * (2 * u * z)) • ln 2 := by congr 1; grind
    have h6 : QReal.ofRat (76 / 25 * (p * (1 - p))) + -QReal.ofRat (cJ * (p * (1 + z)))
        + -QReal.ofRat (cL * (p * e)) + -QReal.ofRat (cR * (p * t))
        + QReal.ofRat (4 / 5 * (v0 * XRat (p * e) + v1 * XRat (p * t) - 2 * XRat p)) =
        QReal.ofRat (p * (76 / 25 * (1 - p) - cJ * t - cL * e - cR * t
          + 4 / 5 * (v0 * e * (1 - p * e) + v1 * t * (1 - p * t) - 2 * (1 - p)))) := by
      simp only [← QReal.ofRat_neg, ← QReal.ofRat_add]; congr 1; unfold XRat; grind
    rw [show (1 - z : Rat) = e from rfl, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]; ac_rfl
  refine qreal_le_of_sub_nonneg ?_
  rw [AY_expand, show p - p * z = p * e by grind, show p + p * z = p * t by grind]
  exact QReal.le_trans hscaled (by rw [hmatch]; exact hcomb2)

private def sparseNatOk (w0N w1N v0N v1N aN bN uN ecN zcN tcN tcD lnTc : Nat) (nlEc nlZc : Int) : Bool :=
  decide (0 < w0N) && decide (0 < w1N) && decide (0 < v0N) && decide (0 < v1N) &&
  decide (v0N ≤ 1000 + aN + uN) && decide (v1N ≤ 1000 + bN + uN) &&
  decide (1000 ^ 7 * (w0N ^ 3 * v0N ^ 4 + w1N ^ 3 * v1N ^ 4) * 10000 ^ 8 ≤
          2 * 9347 ^ 8 * (w0N ^ 3 * v0N ^ 4) * (w1N ^ 3 * v1N ^ 4)) &&
  decide (0 < ecN) && decide (ecN ≤ S_grid) && decide (0 < zcN) && decide (zcN ≤ S_grid) &&
  decide (0 < tcD) && decide (tcD ≤ tcN) && decide (tcN ≤ 2 * tcD) &&
  decide ((negLog ecN).2 = nlEc) && decide ((negLog zcN).2 = nlZc) && decide ((logUnit tcN tcD).1 = lnTc)

private theorem sparse_interval_ok {p d z0 z1 : Rat}
    {w0N w1N v0N v1N aN bN uN ecN zcN tcN tcD lnTc : Nat} {nlEc nlZc : Int}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 32768) (hd0 : 0 ≤ d) (hdp : d ≤ p)
    (hz0 : z0 ≤ d / p) (hz1 : d / p ≤ z1)
    (hnat : sparseNatOk w0N w1N v0N v1N aN bN uN ecN zcN tcN tcD lnTc nlEc nlZc = true)
    (hax0 : 0 ≤ 2 - ((w0N : Rat) / 1000) * (1 - z0) - ((w1N : Rat) / 1000) * (1 + z0) - 2 * (1 / 32768))
    (hax1 : 0 ≤ 2 - ((w0N : Rat) / 1000) * (1 - z1) - ((w1N : Rat) / 1000) * (1 + z1) - 2 * (1 / 32768))
    (hk0 : 0 ≤ (76 / 25 : Rat) - (1 + (uN : Rat) / 1000) * (1 + z0)
        - ((13 / 25 : Rat) * ((v0N : Rat) / 1000) + (aN : Rat) / 1000) * (1 - z0)
        - ((13 / 25 : Rat) * ((v1N : Rat) / 1000) + (bN : Rat) / 1000) * (1 + z0))
    (hk1 : 0 ≤ (76 / 25 : Rat) - (1 + (uN : Rat) / 1000) * (1 + z1)
        - ((13 / 25 : Rat) * ((v0N : Rat) / 1000) + (aN : Rat) / 1000) * (1 - z1)
        - ((13 / 25 : Rat) * ((v1N : Rat) / 1000) + (bN : Rat) / 1000) * (1 + z1))
    (hy0 : 0 ≤ sparseYBound ((v0N : Rat) / 1000) ((v1N : Rat) / 1000) ((aN : Rat) / 1000) ((bN : Rat) / 1000)
        ((uN : Rat) / 1000) ecN zcN tcN tcD nlEc nlZc lnTc z0)
    (hy1 : 0 ≤ sparseYBound ((v0N : Rat) / 1000) ((v1N : Rat) / 1000) ((aN : Rat) / 1000) ((bN : Rat) / 1000)
        ((uN : Rat) / 1000) ecN zcN tcN tcD nlEc nlZc lnTc z1) : DualWitness p d := by
  unfold sparseNatOk at hnat; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0, hw1⟩, hv0⟩, hv1⟩, hv0l⟩, hv1l⟩, hwok⟩, hec0⟩, hec1⟩,
    hzc0⟩, hzc1⟩, htcD⟩, htc1⟩, htc2⟩, hnlEc⟩, hnlZc⟩, hlnTc⟩ := hnat
  let w0 : Rat := (w0N : Rat) / 1000; let w1 : Rat := (w1N : Rat) / 1000
  let v0 : Rat := (v0N : Rat) / 1000; let v1 : Rat := (v1N : Rat) / 1000
  let a : Rat := (aN : Rat) / 1000; let b : Rat := (bN : Rat) / 1000; let u : Rat := (uN : Rat) / 1000
  have hv0r : v0 ≤ 1 + a + u := by
    have := Rat.natCast_le_natCast.mpr hv0l; simp only [Rat.natCast_add] at this; dsimp only [v0, a, u]; grind
  have hv1r : v1 ≤ 1 + b + u := by
    have := Rat.natCast_le_natCast.mpr hv1l; simp only [Rat.natCast_add] at this; dsimp only [v1, b, u]; grind
  let z := d / p
  have hd_eq : d = p * z := by dsimp only [z]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
  have hk_z : 0 ≤ (76 / 25 : Rat) - (1 + u) * (1 + z) - ((13 / 25 : Rat) * v0 + a) * (1 - z)
      - ((13 / 25 : Rat) * v1 + b) * (1 + z) := by
    let cJ := 1 + u; let cL := (13 / 25 : Rat) * v0 + a; let cR := (13 / 25 : Rat) * v1 + b
    have h := affine_nonneg_on_seg (A := -cJ + cL - cR) (B := (76 / 25 : Rat) - cJ - cL - cR)
      hz0 hz1 (by dsimp only [cJ, cL, cR]; grind) (by dsimp only [cJ, cL, cR]; grind)
    dsimp only [cJ, cL, cR] at h; grind
  have hy_z : 0 ≤ sparseYBound v0 v1 a b u ecN zcN tcN tcD nlEc nlZc lnTc z := by
    obtain ⟨A, B, hAB⟩ := sparseYBound_affine v0 v1 a b u ecN zcN tcN tcD nlEc nlZc lnTc
    rw [hAB]; exact affine_nonneg_on_seg hz0 hz1 (by rw [← hAB]; exact hy0) (by rw [← hAB]; exact hy1)
  refine ⟨w0, w1, v0, v1, a, b, u,
    rat_div_pos (rat_natCast_pos hw0) (by grind), rat_div_pos (rat_natCast_pos hw1) (by grind),
    rat_div_pos (rat_natCast_pos hv0) (by grind), rat_div_pos (rat_natCast_pos hv1) (by grind),
    rat_div_nonneg (rat_natCast_nonneg aN) (by grind), rat_div_nonneg (rat_natCast_nonneg bN) (by grind),
    rat_div_nonneg (rat_natCast_nonneg uN) (by grind), hv0r, hv1r,
    weights_nat_sound (M := 1000) (by decide) hw0 hw1 hv0 hv1 hwok,
    sparse_x_ineq hp0 hp1 hz0 hz1 (rat_div_pos (rat_natCast_pos hw0) (by grind))
      (rat_div_pos (rat_natCast_pos hw1) (by grind)) hax0 hax1, ?_⟩
  rw [hd_eq]
  exact sparse_y_core hp0 hp1 (rat_div_nonneg hd0 hp0) (by rw [rat_div_le_iff hp0]; grind)
    (rat_div_pos (rat_natCast_pos hv0) (by grind)) (rat_div_pos (rat_natCast_pos hv1) (by grind))
    (rat_div_nonneg (rat_natCast_nonneg aN) (by grind)) (rat_div_nonneg (rat_natCast_nonneg bN) (by grind))
    (rat_div_nonneg (rat_natCast_nonneg uN) (by grind)) hec0 hec1 hzc0 hzc1 htcD htc1 htc2 hnlEc hnlZc hlnTc hk_z hy_z

/-- Dual inequality on the sparse region `0 ≤ p ≤ 2⁻¹⁵`. -/
theorem lemma_dual_sparse {p d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 32768)
    (hd0 : 0 ≤ d) (hdp : d ≤ p) : DualWitness p d := by
  by_cases hpz : p = 0
  · subst hpz; have hdz : d = 0 := by grind
    subst hdz
    refine ⟨(999 : Rat) / 1000, (1000 : Rat) / 1000, (1265 : Rat) / 1000, (1080 : Rat) / 1000,
      185 / 1000, 0, 80 / 1000, by grind, by grind, by grind, by grind, by grind, by grind, by grind,
      by grind, by grind, weights_nat_sound (M := 1000) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      by unfold XRat; grind, ?_⟩
    simp only [show (0 - 0 : Rat) = 0 by grind, show (0 + 0 : Rat) = 0 by grind, Y0Rat, IRat, JRat, HRat_zero,
      XRat, hRat_zero, show (1 - 0 : Rat) = 1 by grind, hRat_one, Rat.zero_mul, Rat.mul_zero, QReal.zero_smul,
      QReal.smul_zero, QReal.zero_add, QReal.sub_eq_add_neg, qreal_neg_zero, show QReal.ofRat 0 = (0 : QReal) from rfl]
    exact QReal.le_refl 0
  have hpp : 0 < p := by grind
  let z := d / p
  have hz0 : 0 ≤ z := rat_div_nonneg hd0 hpp
  have hz1 : z ≤ 1 := by rw [rat_div_le_iff hpp]; grind
  by_cases c0 : z ≤ 1 / 2
  · exact sparse_interval_ok (z0 := 0) (z1 := 1 / 2) (w0N := 999) (w1N := 1000) (v0N := 1265) (v1N := 1080)
      (aN := 185) (bN := 0) (uN := 80) (ecN := 3 * 2 ^ 28) (zcN := 2 ^ 28) (tcN := 5) (tcD := 4)
      (nlEc := 77224217) (nlZc := 372130848) (lnTc := 59899638) hpp hp1 hd0 hdp hz0 c0 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  by_cases c1 : z ≤ 11 / 16
  · exact sparse_interval_ok (z0 := 1 / 2) (z1 := 11 / 16) (w0N := 999) (w1N := 1000) (v0N := 1375) (v1N := 1032)
      (aN := 343) (bN := 0) (uN := 32) (ecN := 13 * 2 ^ 25) (zcN := 19 * 2 ^ 25) (tcN := 51) (tcD := 32)
      (nlEc := 241803342) (nlZc := 139934725) (lnTc := 125115005) hpp hp1 hd0 hdp (by grind) c1 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  by_cases c2 : z ≤ 3 / 4
  · exact sparse_interval_ok (z0 := 11 / 16) (z1 := 3 / 4) (w0N := 1204) (w1N := 962) (v0N := 1285) (v1N := 1042)
      (aN := 243) (bN := 0) (uN := 42) (ecN := 9 * 2 ^ 25) (zcN := 23 * 2 ^ 25) (tcN := 55) (tcD := 32)
      (nlEc := 340513709) (nlZc := 88648726) (lnTc := 145383909) hpp hp1 hd0 hdp (by grind) c2 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  by_cases c3 : z ≤ 25 / 32
  · exact sparse_interval_ok (z0 := 3 / 4) (z1 := 25 / 32) (w0N := 1293) (w1N := 958) (v0N := 1265) (v1N := 1038)
      (aN := 227) (bN := 0) (uN := 38) (ecN := 15 * 2 ^ 24) (zcN := 49 * 2 ^ 24) (tcN := 113) (tcD := 64)
      (nlEc := 389455432) (nlZc := 71689270) (lnTc := 152606822) hpp hp1 hd0 hdp (by grind) c3 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  by_cases c4 : z ≤ 13 / 16
  · exact sparse_interval_ok (z0 := 25 / 32) (z1 := 13 / 16) (w0N := 1292) (w1N := 964) (v0N := 1285) (v1N := 1030)
      (aN := 255) (bN := 0) (uN := 30) (ecN := 13 * 2 ^ 24) (zcN := 51 * 2 ^ 24) (tcN := 115) (tcD := 64)
      (nlEc := 427868766) (nlZc := 60950419) (lnTc := 157316336) hpp hp1 hd0 hdp (by grind) c4 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  by_cases c5 : z ≤ 29 / 32
  · exact sparse_interval_ok (z0 := 13 / 16) (z1 := 29 / 32) (w0N := 1212) (w1N := 978) (v0N := 1430) (v1N := 1010)
      (aN := 420) (bN := 0) (uN := 10) (ecN := 9 * 2 ^ 24) (zcN := 55 * 2 ^ 24) (tcN := 119) (tcD := 64)
      (nlEc := 526579133) (nlZc := 40681515) (lnTc := 166494506) hpp hp1 hd0 hdp (by grind) c5 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)
  · exact sparse_interval_ok (z0 := 29 / 32) (z1 := 1) (w0N := 1487) (w1N := 976) (v0N := 1435) (v1N := 1000)
      (aN := 435) (bN := 0) (uN := 0) (ecN := 3 * 2 ^ 24) (zcN := 61 * 2 ^ 24) (tcN := 125) (tcD := 64)
      (nlEc := 821485913) (nlZc := 12887538) (lnTc := 179698899) hpp hp1 hd0 hdp (by grind) hz1 (by decide)
      (by grind) (by grind) (by grind) (by grind) (by unfold sparseYBound ln2LoRat; grind) (by unfold sparseYBound ln2LoRat; grind)

end ImageCollisionSparse

end
