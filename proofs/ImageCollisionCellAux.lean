module

public import ImageCollisionCell

/-!
# `ImageCollisionCellAux`: Bilinear Interpolation and `klo`/`khi` Slope Bounds

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides bilinear trapezoid interpolation for `axLoFn`, `axHiFn`, and `ayLoFn`, plus
the combined-mode slope bounds `klo_khi_bounds` on `(3/4) * YMax(p, d) / XRat p`.
-/

@[expose] public section

namespace ImageCollisionCellAux

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNegLog ImageCollisionLog ImageCollisionSparse ImageCollisionCert ImageCollisionCell

/-! ### Bilinear Trapezoid Interpolation -/

def bilin (θ φ v00 v01 v10 v11 : Rat) : Rat :=
  (1 - φ) * (1 - θ) * v00 + φ * (1 - θ) * v01 + (1 - φ) * θ * v10 + φ * θ * v11

theorem bilin_nonneg {θ φ v00 v01 v10 v11 : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (h00 : 0 ≤ v00) (h01 : 0 ≤ v01) (h10 : 0 ≤ v10) (h11 : 0 ≤ v11) :
    0 ≤ bilin θ φ v00 v01 v10 v11 := by
  unfold bilin
  have := rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) (by grind : 0 ≤ 1 - θ)) h00
  have := rat_mul_nonneg (rat_mul_nonneg hφ0 (by grind : 0 ≤ 1 - θ)) h01
  have := rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) hθ0) h10
  have := rat_mul_nonneg (rat_mul_nonneg hφ0 hθ0) h11; grind

theorem bilin_pos {θ φ v00 v01 v10 v11 : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (h00 : 0 < v00) (h01 : 0 < v01) (h10 : 0 < v10) (h11 : 0 < v11) :
    0 < bilin θ φ v00 v01 v10 v11 := by
  unfold bilin
  have := rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) (by grind : 0 ≤ 1 - θ)) (by grind : 0 ≤ v00)
  have := rat_mul_nonneg (rat_mul_nonneg hφ0 (by grind : 0 ≤ 1 - θ)) (by grind : 0 ≤ v01)
  have := rat_mul_nonneg (rat_mul_nonneg (by grind : 0 ≤ 1 - φ) hθ0) (by grind : 0 ≤ v10)
  have := rat_mul_nonneg (rat_mul_nonneg hφ0 hθ0) (by grind : 0 ≤ v11)
  by_cases hθp : 0 < θ <;> by_cases hφp : 0 < φ
  · have := rat_mul_pos (rat_mul_pos hφp hθp) h11; grind
  · have := rat_mul_pos (rat_mul_pos (by grind : 0 < 1 - φ) hθp) h10; grind
  · have := rat_mul_pos (rat_mul_pos hφp (by grind : 0 < 1 - θ)) h01; grind
  · have := rat_mul_pos (rat_mul_pos (by grind : 0 < 1 - φ) (by grind : 0 < 1 - θ)) h00; grind

theorem bilin_XRat_le {θ φ x00 x01 x10 x11 : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    bilin θ φ (XRat x00) (XRat x01) (XRat x10) (XRat x11) ≤ XRat (bilin θ φ x00 x01 x10 x11) := by
  have h0 := Rat.mul_le_mul_of_nonneg_left (XRat_concave hφ0 hφ1 (x := x00) (y := x01)) (by grind : 0 ≤ 1 - θ)
  have h1 := Rat.mul_le_mul_of_nonneg_left (XRat_concave hφ0 hφ1 (x := x10) (y := x11)) hθ0
  have h2 := XRat_concave hθ0 hθ1 (x := (1 - φ) * x00 + φ * x01) (y := (1 - φ) * x10 + φ * x11)
  rw [show (1 - θ) * ((1 - φ) * x00 + φ * x01) + θ * ((1 - φ) * x10 + φ * x11) =
      bilin θ φ x00 x01 x10 x11 by unfold bilin; grind] at h2
  unfold bilin at h2 ⊢; grind

theorem axLoFn_bilin (p0 p1 lc rc w0 w1 : Nat) (θ φ z0r z1r : Rat) :
    let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat)
    let p := (1 - θ) * p0r + θ * p1r; let d := ((1 - φ) * z0r + φ * z1r) * p
    axLoFn p0 p1 lc rc w0 w1 θ p d = bilin θ φ
      (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z0r)) (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z1r))
      (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z0r)) (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z1r)) := by
  unfold axLoFn xpLin bilin; grind

theorem axHiFn_bilin {pc w0 w1 : Nat} {θ φ p0r p1r z0r z1r : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    let p := (1 - θ) * p0r + θ * p1r; let d := ((1 - φ) * z0r + φ * z1r) * p
    axHiFn pc w0 w1 p d ≤ bilin θ φ
      (axHiFn pc w0 w1 p0r (p0r * z0r)) (axHiFn pc w0 w1 p0r (p0r * z1r))
      (axHiFn pc w0 w1 p1r (p1r * z0r)) (axHiFn pc w0 w1 p1r (p1r * z1r)) := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hl := Rat.mul_le_mul_of_nonneg_left (bilin_XRat_le hθ0 hθ1 hφ0 hφ1 (x00 := p0r - p0r * z0r)
    (x01 := p0r - p0r * z1r) (x10 := p1r - p1r * z0r) (x11 := p1r - p1r * z1r)) (rat_div_nonneg (rat_natCast_nonneg w0) hM)
  have hr := Rat.mul_le_mul_of_nonneg_left (bilin_XRat_le hθ0 hθ1 hφ0 hφ1 (x00 := p0r + p0r * z0r)
    (x01 := p0r + p0r * z1r) (x10 := p1r + p1r * z0r) (x11 := p1r + p1r * z1r)) (rat_div_nonneg (rat_natCast_nonneg w1) hM)
  rw [show bilin θ φ (p0r - p0r * z0r) (p0r - p0r * z1r) (p1r - p1r * z0r) (p1r - p1r * z1r) =
      ((1 - θ) * p0r + θ * p1r) - ((1 - φ) * z0r + φ * z1r) * ((1 - θ) * p0r + θ * p1r) by unfold bilin; grind] at hl
  rw [show bilin θ φ (p0r + p0r * z0r) (p0r + p0r * z1r) (p1r + p1r * z0r) (p1r + p1r * z1r) =
      ((1 - θ) * p0r + θ * p1r) + ((1 - φ) * z0r + φ * z1r) * ((1 - θ) * p0r + θ * p1r) by unfold bilin; grind] at hr
  unfold axHiFn; unfold bilin at hl hr ⊢; grind

private theorem ayLoFn_lin_bilin (e0 e1 cJ cL cR cD ml cl msl csl mr cr msr csr md cd pcr θ φ p0r p1r z0r z1r : Rat) :
    let F := fun t x y => (76 / 25 : Rat) * ((1 - t) * e0 + t * e1)
      - cJ * ((x - y) * ml + cl + (1 - (x + y)) * msr + csr + 2 * (y * md + cd))
      - cL * ((x - y) * ml + cl + (1 - (x - y)) * msl + csl)
      - cR * ((x + y) * mr + cr + (1 - (x + y)) * msr + csr) + cD * y + (4 / 5 : Rat) * (2 * (pcr * (2 * x - pcr) - x))
    let p := (1 - θ) * p0r + θ * p1r; let d := ((1 - φ) * z0r + φ * z1r) * p
    F θ p d = bilin θ φ (F 0 p0r (p0r * z0r)) (F 0 p0r (p0r * z1r)) (F 1 p1r (p1r * z0r)) (F 1 p1r (p1r * z1r)) := by
  unfold bilin; grind

theorem ayLoFn_bilin {p0 p1 pc dc lc rc v0 v1 : Nat} {θ φ z0r z1r : Rat}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat)
    let p := (1 - θ) * p0r + θ * p1r; let d := ((1 - φ) * z0r + φ * z1r) * p
    bilin θ φ
      (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z1r))
      (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z1r)) ≤
    ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat)
  have hl := Rat.mul_le_mul_of_nonneg_left (bilin_XRat_le hθ0 hθ1 hφ0 hφ1 (x00 := p0r - p0r * z0r)
    (x01 := p0r - p0r * z1r) (x10 := p1r - p1r * z0r) (x11 := p1r - p1r * z1r))
    (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4 / 5) (rat_div_nonneg (rat_natCast_nonneg v0) hM))
  have hr := Rat.mul_le_mul_of_nonneg_left (bilin_XRat_le hθ0 hθ1 hφ0 hφ1 (x00 := p0r + p0r * z0r)
    (x01 := p0r + p0r * z1r) (x10 := p1r + p1r * z0r) (x11 := p1r + p1r * z1r))
    (rat_mul_nonneg (by grind : (0 : Rat) ≤ 4 / 5) (rat_div_nonneg (rat_natCast_nonneg v1) hM))
  rw [show bilin θ φ (p0r - p0r * z0r) (p0r - p0r * z1r) (p1r - p1r * z0r) (p1r - p1r * z1r) =
      ((1 - θ) * p0r + θ * p1r) - ((1 - φ) * z0r + φ * z1r) * ((1 - θ) * p0r + θ * p1r) by unfold bilin; grind] at hl
  rw [show bilin θ φ (p0r + p0r * z0r) (p0r + p0r * z1r) (p1r + p1r * z0r) (p1r + p1r * z1r) =
      ((1 - θ) * p0r + θ * p1r) + ((1 - φ) * z0r + φ * z1r) * ((1 - θ) * p0r + θ * p1r) by unfold bilin; grind] at hr
  have hlin := ayLoFn_lin_bilin
    ((entropyLo p0 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) ((entropyLo p1 : Rat) / ((S_grid : Rat) * (U_scale : Rat)))
    (1 + (derivedU v0 v1 : Rat) / (M_wt : Rat))
    ((13 / 25 : Rat) * ((v0 : Rat) / (M_wt : Rat)) + (derivedA v0 v1 : Rat) / (M_wt : Rat))
    ((13 / 25 : Rat) * ((v1 : Rat) / (M_wt : Rat)) + (derivedB v0 v1 : Rat) / (M_wt : Rat))
    (2 * ((derivedU v0 v1 : Rat) / (M_wt : Rat)) * ((ln2Bounds.1 : Rat) / (U_scale : Rat)))
    (((negLog lc).2 : Rat) / (U_scale : Rat) - 1) ((lc : Rat) / (S_grid : Rat))
    (((negLog (S_grid - lc)).2 : Rat) / (U_scale : Rat) - 1) (((S_grid - lc : Nat) : Rat) / (S_grid : Rat))
    (((negLog rc).2 : Rat) / (U_scale : Rat) - 1) ((rc : Rat) / (S_grid : Rat))
    (((negLog (S_grid - rc)).2 : Rat) / (U_scale : Rat) - 1) (((S_grid - rc : Nat) : Rat) / (S_grid : Rat))
    (((negLog dc).2 : Rat) / (U_scale : Rat) - 1) ((dc : Rat) / (S_grid : Rat))
    ((pc : Rat) / (S_grid : Rat)) θ φ p0r p1r z0r z1r
  have hent : ∀ t : Rat, ((1 - t) * (entropyLo p0 : Rat) + t * (entropyLo p1 : Rat)) / ((S_grid : Rat) * (U_scale : Rat)) =
      (1 - t) * ((entropyLo p0 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) +
      t * ((entropyLo p1 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) := fun t => by simp only [Rat.div_def]; grind
  dsimp only [] at hlin ⊢; unfold ayLoFn affTan; unfold bilin at hl hr hlin ⊢; simp only [hent]; grind

/-! ### Combined-Mode `klo`/`khi` Slope Bounds -/

def YMax (p d : Rat) : QReal := Y0Rat p + HRat p - d • ln 2

private theorem kbound_alg {S U pA pB zA eA lnA : Rat}
    (hS : 0 < S) (hU : 0 < U) (hpA : 0 < pA) (hSpB : 0 < S - pB) :
    (3 * (38 * S * eA - 25 * pA * zA * lnA) - 60 * pA * (S - pB) * U) / (100 * pA * (S - pB) * U) =
    (3 / 4 : Rat) * (1 - pB / S)⁻¹ * ((38 / 25 : Rat) * (pA / S)⁻¹ * (eA / (S * U)) - (zA / S) * (lnA / U)) - 3 / 5 := by
  have h1m : 1 - pB / S = (S - pB) / S := by
    have := Rat.mul_inv_cancel S (by grind); simp only [Rat.div_def]; grind
  rw [h1m, rat_inv_div hSpB hS, rat_inv_div hpA hS]
  have hden : 0 < 100 * pA * (S - pB) * U := rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 100) hpA) hSpB) hU
  have hinvSU := rat_inv_mul (a := S) (b := U) (by grind) (by grind)
  have := Rat.mul_inv_cancel S (by grind); have := Rat.mul_inv_cancel U (by grind)
  have := Rat.mul_inv_cancel pA (by grind); have := Rat.mul_inv_cancel (S - pB) (by grind)
  have hmul : ((3 / 4 : Rat) * (S / (S - pB)) * ((38 / 25 : Rat) * (S / pA) * (eA / (S * U)) - (zA / S) * (lnA / U)) - 3 / 5) *
      (100 * pA * (S - pB) * U) = 3 * (38 * S * eA - 25 * pA * zA * lnA) - 60 * pA * (S - pB) * U := by
    simp only [Rat.div_def, hinvSU]; grind
  have h1 := congrArg (fun z => z * (100 * pA * (S - pB) * U)⁻¹) hmul
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h1; rw [Rat.div_def]; exact h1.symm

private theorem YMax_core {p d : Rat} (hpp : 0 < p) (h1mp : 0 < 1 - p) :
    ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d =
    ((3 / 4 : Rat) * (1 - p)⁻¹) • ((38 / 25 : Rat) • (p⁻¹ • HRat p) - (d / p) • ln 2) - QReal.ofRat (3 / 5) := by
  unfold YMax Y0Rat XRat; rw [rat_inv_mul (by grind) (by grind)]
  simp only [QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_neg, QReal.smul_smul, ← qreal_ofRat_mul, ← QReal.neg_smul]
  have h1 : (3 / 4 * (p⁻¹ * (1 - p)⁻¹) * (13 / 25)) • HRat p + (3 / 4 * (p⁻¹ * (1 - p)⁻¹)) • HRat p =
      (3 / 4 * (1 - p)⁻¹ * (38 / 25 * p⁻¹)) • HRat p := by rw [← QReal.add_smul]; congr 1; grind
  have h2 : -QReal.ofRat (3 / 4 * (p⁻¹ * (1 - p)⁻¹) * (4 / 5 * (p * (1 - p)))) = -QReal.ofRat (3 / 5) := by
    have := Rat.inv_mul_cancel p (by grind); have := Rat.inv_mul_cancel (1 - p) (by grind); congr 2; grind
  have h3 : (3 / 4 * (p⁻¹ * (1 - p)⁻¹) * -d) • ln 2 = (3 / 4 * (1 - p)⁻¹ * -(d / p)) • ln 2 := by
    rw [Rat.div_def]; congr 1; grind
  rw [← h2, ← h3, ← h1]; ac_rfl

private theorem rat_inv_anti {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hab (by have := rat_inv_pos ha; grind : 0 ≤ a⁻¹)
  have h2 := rat_mul_le_mul_of_nonneg_right h1 (by have := rat_inv_pos hb; grind : 0 ≤ b⁻¹)
  rw [Rat.inv_mul_cancel a (by grind), Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel b (by grind), Rat.mul_one] at h2; exact h2

private theorem nat_sub_cast {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel h); rw [Rat.natCast_add] at this; grind

private theorem klo_khi_rat_bounds {p0 p1 z0 z1 : Nat} {p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 ≤ S_grid / 2)
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : p * ((z0 : Rat) / (S_grid : Rat)) ≤ d) (hd_hi : d ≤ p * ((z1 : Rat) / (S_grid : Rat)))
    (hnumLo : 0 ≤ 3 * (38 * (S_grid : Int) * entropyLo p1 - 25 * (p1 : Int) * (z1 : Int) * (ln2Bounds.2 : Int))
        - 60 * (p1 : Int) * ((S_grid - p0 : Nat) : Int) * (U_scale : Int)) :
    QReal.ofRat ((3 * (38 * (S_grid : Rat) * (entropyLo p1 : Rat) - 25 * (p1 : Rat) * (z1 : Rat) * (ln2Bounds.2 : Rat))
        - 60 * (p1 : Rat) * ((S_grid : Rat) - (p0 : Rat)) * (U_scale : Rat)) /
        (100 * (p1 : Rat) * ((S_grid : Rat) - (p0 : Rat)) * (U_scale : Rat))) ≤
      ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ∧
    ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ≤
      QReal.ofRat ((3 * (38 * (S_grid : Rat) * (entropyHi p0 : Rat) - 25 * (p0 : Rat) * (z0 : Rat) * (ln2Bounds.1 : Rat))
        - 60 * (p0 : Rat) * ((S_grid : Rat) - (p1 : Rat)) * (U_scale : Rat)) /
        (100 * (p0 : Rat) * ((S_grid : Rat) - (p1 : Rat)) * (U_scale : Rat))) := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hp0r : (0 : Rat) < (p0 : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos hp0) hS
  have hp1r : (0 : Rat) < (p1 : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos (by omega)) hS
  have hp1_le : (p1 : Rat) / (S_grid : Rat) ≤ 1 / 2 := by
    rw [rat_div_le_iff hS]; have := Rat.natCast_le_natCast.mpr (by omega : 2 * p1 ≤ S_grid); rw [Rat.natCast_mul] at this; grind
  have hpp : 0 < p := by grind
  have h1mp : 0 < 1 - p := by grind
  have hSp0 := nat_sub_cast (by omega : p0 ≤ S_grid); have hSp1 := nat_sub_cast (by omega : p1 ≤ S_grid)
  let A_lo : Rat := (38 / 25 : Rat) * ((p1 : Rat) / (S_grid : Rat))⁻¹ * ((entropyLo p1 : Rat) / ((S_grid : Rat) * (U_scale : Rat)))
      - ((z1 : Rat) / (S_grid : Rat)) * ((ln2Bounds.2 : Rat) / (U_scale : Rat))
  let A_hi : Rat := (38 / 25 : Rat) * ((p0 : Rat) / (S_grid : Rat))⁻¹ * ((entropyHi p0 : Rat) / ((S_grid : Rat) * (U_scale : Rat)))
      - ((z0 : Rat) / (S_grid : Rat)) * ((ln2Bounds.1 : Rat) / (U_scale : Rat))
  have hln2_nn : (0 : QReal) ≤ ln 2 := QReal.le_trans (QReal.ofRat_le_ofRat.mpr (rat_div_nonneg (rat_natCast_nonneg _) hU)) ln2Bounds_sound.1
  have hdp_lo : (z0 : Rat) / (S_grid : Rat) ≤ d / p := by rw [rat_le_div_iff hpp]; grind
  have hdp_hi : d / p ≤ (z1 : Rat) / (S_grid : Rat) := by rw [rat_div_le_iff hpp]; grind
  have hB_lo : QReal.ofRat A_lo ≤ (38 / 25 : Rat) • (p⁻¹ • HRat p) - (d / p) • ln 2 := by
    have hH := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 38 / 25) (QReal.le_trans
      (QReal.smul_le_smul_of_nonneg (by have := rat_inv_pos hp1r; grind : 0 ≤ ((p1 : Rat) / (S_grid : Rat))⁻¹)
        (entropy_bounds_sound (by omega : 0 < p1) (by omega)).1) (HRat_div_p_anti hpp hp_hi (by grind)))
    have hL1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (z1 : Rat) / (S_grid : Rat) - d / p) hln2_nn
    rw [QReal.smul_zero, QReal.sub_smul] at hL1
    have hsub := qreal_sub_le_sub hH (QReal.le_trans (qreal_le_of_sub_nonneg hL1)
      (QReal.smul_le_smul_of_nonneg (rat_div_nonneg (rat_natCast_nonneg z1) hS) ln2Bounds_sound.2))
    simp only [← qreal_ofRat_mul, ← QReal.ofRat_sub] at hsub; dsimp only [A_lo]; rwa [Rat.mul_assoc]
  have hB_hi : (38 / 25 : Rat) • (p⁻¹ • HRat p) - (d / p) • ln 2 ≤ QReal.ofRat A_hi := by
    have hH := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 38 / 25) (QReal.le_trans (HRat_div_p_anti hp0r hp_lo (by grind))
      (QReal.smul_le_smul_of_nonneg (by have := rat_inv_pos hp0r; grind : 0 ≤ ((p0 : Rat) / (S_grid : Rat))⁻¹)
        (entropy_bounds_sound hp0 (by omega)).2))
    have hL1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ d / p - (z0 : Rat) / (S_grid : Rat)) hln2_nn
    rw [QReal.smul_zero, QReal.sub_smul] at hL1
    have hsub := qreal_sub_le_sub hH (QReal.le_trans
      (QReal.smul_le_smul_of_nonneg (rat_div_nonneg (rat_natCast_nonneg z0) hS) ln2Bounds_sound.1) (qreal_le_of_sub_nonneg hL1))
    simp only [← qreal_ofRat_mul, ← QReal.ofRat_sub] at hsub; dsimp only [A_hi]; rwa [Rat.mul_assoc]
  have hSp0p : (0 : Rat) < (S_grid : Rat) - (p0 : Rat) := by rw [← hSp0]; exact rat_natCast_pos (by omega)
  have hSp1p : (0 : Rat) < (S_grid : Rat) - (p1 : Rat) := by rw [← hSp1]; exact rat_natCast_pos (by omega)
  rw [kbound_alg hS hU (rat_natCast_pos (by omega : 0 < p1)) hSp0p,
      kbound_alg hS hU (rat_natCast_pos hp0) hSp1p, YMax_core hpp h1mp]
  have hA_lo_nn : 0 ≤ A_lo := by
    have hc := Rat.intCast_le_intCast.mpr hnumLo
    have hc' : (0 : Rat) ≤ 3 * (38 * (S_grid : Rat) * (entropyLo p1 : Rat) - 25 * (p1 : Rat) * (z1 : Rat) * (ln2Bounds.2 : Rat))
        - 60 * (p1 : Rat) * ((S_grid : Rat) - (p0 : Rat)) * (U_scale : Rat) := by
      simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, hSp0] at hc; grind
    have hdiv := rat_div_nonneg hc' (rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 100) (rat_natCast_pos (by omega : 0 < p1))) hSp0p) hU)
    rw [kbound_alg hS hU (rat_natCast_pos (by omega : 0 < p1)) hSp0p] at hdiv
    have hinv0 := rat_inv_pos (by grind : 0 < 1 - (p0 : Rat) / (S_grid : Rat))
    by_cases h : 0 ≤ A_lo; · exact h
    · exfalso; have := rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 3 / 4) hinv0) (by grind : 0 < -A_lo); dsimp only [A_lo] at this; grind
  have hA_hi_nn : 0 ≤ A_hi := QReal.ofRat_le_ofRat.mp (QReal.le_trans (QReal.ofRat_le_ofRat.mpr hA_lo_nn) (QReal.le_trans hB_lo hB_hi))
  have h1mpi : 0 ≤ (1 - p)⁻¹ := by have := rat_inv_pos h1mp; grind
  constructor
  · have h1 := QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 3 / 4) h1mpi) hB_lo; rw [← qreal_ofRat_mul] at h1
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (rat_inv_anti h1mp (by grind : 1 - p ≤ 1 - (p0 : Rat) / (S_grid : Rat))) (by grind : (0 : Rat) ≤ 3 / 4)) hA_lo_nn
    have h3 := qreal_sub_le_sub (QReal.le_trans (QReal.ofRat_le_ofRat.mpr h2) h1) (QReal.le_refl (QReal.ofRat (3 / 5))); rwa [← QReal.ofRat_sub] at h3
  · have h1 := QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 3 / 4) h1mpi) hB_hi; rw [← qreal_ofRat_mul] at h1
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (rat_inv_anti (by grind : 0 < 1 - (p1 : Rat) / (S_grid : Rat)) (by grind : 1 - (p1 : Rat) / (S_grid : Rat) ≤ 1 - p)) (by grind : (0 : Rat) ≤ 3 / 4)) hA_hi_nn
    have h3 := qreal_sub_le_sub (QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr h2)) (QReal.le_refl (QReal.ofRat (3 / 5))); rwa [← QReal.ofRat_sub] at h3

theorem klo_khi_bounds {p0 p1 z0 z1 : Nat} {p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 ≤ S_grid / 2)
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : p * ((z0 : Rat) / (S_grid : Rat)) ≤ d) (hd_hi : d ≤ p * ((z1 : Rat) / (S_grid : Rat)))
    (hnumLo : 0 ≤ 3 * (38 * (S_grid : Int) * entropyLo p1 - 25 * (p1 : Int) * (z1 : Int) * (ln2Bounds.2 : Int))
        - 60 * (p1 : Int) * ((S_grid - p0 : Nat) : Int) * (U_scale : Int))
    (hnumHi : 0 ≤ 3 * (38 * (S_grid : Int) * entropyHi p0 - 25 * (p0 : Int) * (z0 : Int) * (ln2Bounds.1 : Int))
        - 60 * (p0 : Int) * ((S_grid - p1 : Nat) : Int) * (U_scale : Int)) :
    let numLo : Int := 3 * (38 * (S_grid : Int) * entropyLo p1 - 25 * (p1 : Int) * (z1 : Int) * (ln2Bounds.2 : Int))
        - 60 * (p1 : Int) * ((S_grid - p0 : Nat) : Int) * (U_scale : Int)
    let denLo : Nat := 100 * p1 * (S_grid - p0) * U_scale
    let numHi : Int := 3 * (38 * (S_grid : Int) * entropyHi p0 - 25 * (p0 : Int) * (z0 : Int) * (ln2Bounds.1 : Int))
        - 60 * (p0 : Int) * ((S_grid - p1 : Nat) : Int) * (U_scale : Int)
    let denHi : Nat := 100 * p0 * (S_grid - p1) * U_scale
    QReal.ofRat ((((numLo.toNat * K_scale) / denLo : Nat) : Rat) / (K_scale : Rat)) ≤ ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ∧
    ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ≤ QReal.ofRat ((((numHi.toNat * K_scale + denHi - 1) / denHi : Nat) : Rat) / (K_scale : Rat)) := by
  have ⟨hlo, hhi⟩ := klo_khi_rat_bounds hp0 hp_ord hp1 hp_lo hp_hi hd_lo hd_hi hnumLo
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hK : (0 : Rat) < (K_scale : Rat) := rat_natCast_pos (by decide)
  have hSp0 : ((S_grid - p0 : Nat) : Rat) = (S_grid : Rat) - (p0 : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (by omega : p0 ≤ S_grid)); rw [Rat.natCast_add] at this; grind
  have hSp1 : ((S_grid - p1 : Nat) : Rat) = (S_grid : Rat) - (p1 : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (by omega : p1 ≤ S_grid)); rw [Rat.natCast_add] at this; grind
  have hcross : ∀ a b c d : Rat, 0 < b → 0 < d → a * d ≤ c * b → a / b ≤ c / d := fun a b c d hb hd h => by
    rw [rat_div_le_iff hb, show c / d * b = (c * b) / d by simp only [Rat.div_def]; grind, rat_le_div_iff hd]; exact h
  intro numLo denLo numHi denHi; constructor
  · refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hlo
    have hdiv := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self (numLo.toNat * K_scale) denLo)
    have hlo_eq : ((numLo.toNat : Nat) : Rat) = (numLo : Rat) := by rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hnumLo]
    simp only [Rat.natCast_mul] at hdiv; rw [hlo_eq] at hdiv
    dsimp only [numLo, denLo] at hdiv
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul, hSp0] at hdiv
    have hdpos : (0 : Rat) < 100 * (p1 : Rat) * ((S_grid : Rat) - (p0 : Rat)) * (U_scale : Rat) := by
      rw [← hSp0]; exact rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 100) (rat_natCast_pos (by omega : 0 < p1))) (rat_natCast_pos (by omega))) hU
    exact hcross _ _ _ _ hK hdpos (by grind)
  · refine QReal.le_trans hhi (QReal.ofRat_le_ofRat.mpr ?_)
    have hdenHi_pos : 0 < denHi := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp0) (by omega)) (by decide)
    have hceil : numHi.toNat * K_scale ≤ ((numHi.toNat * K_scale + denHi - 1) / denHi) * denHi := by
      have hm := Nat.div_add_mod (numHi.toNat * K_scale + denHi - 1) denHi
      have hl := Nat.mod_lt (numHi.toNat * K_scale + denHi - 1) hdenHi_pos; rw [Nat.mul_comm] at hm; omega
    have hc := Rat.natCast_le_natCast.mpr hceil
    have hhi_eq : ((numHi.toNat : Nat) : Rat) = (numHi : Rat) := by rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hnumHi]
    simp only [Rat.natCast_mul] at hc; rw [hhi_eq] at hc
    dsimp only [numHi, denHi] at hc
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_mul, hSp1] at hc
    have hdpos : (0 : Rat) < 100 * (p0 : Rat) * ((S_grid : Rat) - (p1 : Rat)) * (U_scale : Rat) := by
      rw [← hSp1]; exact rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 100) (rat_natCast_pos hp0)) (rat_natCast_pos (by omega))) hU
    exact hcross _ _ _ _ hdpos hK (by grind)

theorem inv_scale_w3v4 {α β w v : Rat} (hα : 0 < α) (hβ : 0 < β) (hw : 0 < w) (hv : 0 < v) :
    ((α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4)⁻¹ = α ^ 3 * β ^ 4 * (w ^ 3 * v ^ 4)⁻¹ := by
  have h1 : ((α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4) * (α ^ 3 * β ^ 4 * (w ^ 3 * v ^ 4)⁻¹) = 1 := by
    have hwv := Rat.mul_inv_cancel (w ^ 3 * v ^ 4) (by have := rat_mul_pos (rat_pow_pos hw 3) (rat_pow_pos hv 4); grind)
    have := Rat.inv_mul_cancel α (by grind); have := Rat.inv_mul_cancel β (by grind)
    have hpow : (α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4 * (α ^ 3 * β ^ 4) = w ^ 3 * v ^ 4 := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    calc _ = ((α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4 * (α ^ 3 * β ^ 4)) * (w ^ 3 * v ^ 4)⁻¹ := by grind
      _ = (w ^ 3 * v ^ 4) * (w ^ 3 * v ^ 4)⁻¹ := by rw [hpow]
      _ = 1 := hwv
  have hne : (α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4 ≠ 0 := by
    have := rat_mul_pos (rat_pow_pos (rat_mul_pos (rat_inv_pos hα) hw) 3) (rat_pow_pos (rat_mul_pos (rat_inv_pos hβ) hv) 4); grind
  have h2 := congrArg (fun z => ((α⁻¹ * w) ^ 3 * (β⁻¹ * v) ^ 4)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2; exact h2.symm

theorem rescale_AY_eq {v0 v1 a b u p d AX δ β : Rat}
    (hβ : β ≠ 0) (hβ_def : β = 1 - (3 / 4 : Rat) * δ) (hcoef : -(3 / 2 : Rat) * δ = AX * ((3 / 4 : Rat) * (XRat p)⁻¹)) :
    β • AYRat (β⁻¹ * v0) (β⁻¹ * v1) (β⁻¹ * a) (β⁻¹ * b) (β⁻¹ * (u + (3 / 4 : Rat) * δ)) p d =
    AYRat v0 v1 a b u p d + AX • (((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d) := by
  have hbb := Rat.mul_inv_cancel β hβ
  unfold AYRat YMax IRat
  simp only [QReal.sub_eq_add_neg, QReal.smul_add, QReal.smul_smul, QReal.neg_add, ← QReal.neg_smul]
  rw [show β * -(β⁻¹ * v0) = -v0 by grind, show β * -(β⁻¹ * v1) = -v1 by grind,
      show β * -(β⁻¹ * a) = -a by grind, show β * -(β⁻¹ * b) = -b by grind,
      show β * -(β⁻¹ * (u + 3 / 4 * δ)) = -(u + 3 / 4 * δ) by grind,
      show β * -(β⁻¹ * (u + 3 / 4 * δ) * -(2 * d)) = (u + 3 / 4 * δ) * (2 * d) by grind]
  have r1 : (2 : Rat) • Y0Rat p + (AX * (3 / 4 * (XRat p)⁻¹)) • Y0Rat p = (β * 2) • Y0Rat p := by
    rw [← QReal.add_smul]; congr 1; rw [← hcoef, hβ_def]; grind
  have r2 : (2 : Rat) • HRat p + (AX * (3 / 4 * (XRat p)⁻¹)) • HRat p = (β * 2) • HRat p := by
    rw [← QReal.add_smul]; congr 1; rw [← hcoef, hβ_def]; grind
  have r3 : (2 * -(1 / 2) : Rat) • JRat p d + (-u) • JRat p d =
      (β * (2 * -(1 / 2))) • JRat p d + (-(u + 3 / 4 * δ)) • JRat p d := by
    rw [← QReal.add_smul, ← QReal.add_smul]; congr 1; rw [hβ_def]; grind
  have r4 : (-(u * -(2 * d))) • ln 2 + (AX * (3 / 4 * (XRat p)⁻¹ * -d)) • ln 2 = ((u + 3 / 4 * δ) * (2 * d)) • ln 2 := by
    rw [← QReal.add_smul]; congr 1; rw [show AX * (3 / 4 * (XRat p)⁻¹ * -d) = -(AX * (3 / 4 * (XRat p)⁻¹)) * d by grind, ← hcoef]; grind
  rw [← r1, ← r2, ← r4]
  calc _ = ((2 : Rat) • Y0Rat p + (AX * (3 / 4 * (XRat p)⁻¹)) • Y0Rat p)
      + ((2 : Rat) • HRat p + (AX * (3 / 4 * (XRat p)⁻¹)) • HRat p)
      + ((β * (2 * -(1 / 2))) • JRat p d + (-(u + 3 / 4 * δ)) • JRat p d)
      + ((-v0) • Y0Rat (p - d) + (-v1) • Y0Rat (p + d) + (-a) • HRat (p - d) + (-b) • HRat (p + d))
      + ((-(u * -(2 * d))) • ln 2 + (AX * (3 / 4 * (XRat p)⁻¹ * -d)) • ln 2) := by ac_rfl
    _ = _ := by rw [← r3]; ac_rfl

theorem bilin_lin (a b θ φ x00 x01 x10 x11 y00 y01 y10 y11 : Rat) :
    bilin θ φ (a * x00 + b * y00) (a * x01 + b * y01) (a * x10 + b * y10) (a * x11 + b * y11) =
    a * bilin θ φ x00 x01 x10 x11 + b * bilin θ φ y00 y01 y10 y11 := by unfold bilin; grind

theorem bilin_sub (a b θ φ x00 x01 x10 x11 y00 y01 y10 y11 : Rat) :
    bilin θ φ (a * x00 - b * y00) (a * x01 - b * y01) (a * x10 - b * y10) (a * x11 - b * y11) =
    a * bilin θ φ x00 x01 x10 x11 - b * bilin θ φ y00 y01 y10 y11 := by unfold bilin; grind

end ImageCollisionCellAux

end
