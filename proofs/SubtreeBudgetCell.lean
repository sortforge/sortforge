module

public import SubtreeBudgetCert

/-!
# `SubtreeBudgetCell`: Affine Lower-Bound Soundness for Certificate Cells

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves soundness of `weightsOk`, `entropyLo`, `affTan`, and `affMargin_le_BRat`
connecting the integer certificate checker in `SubtreeBudgetCert` to `BRat` in `QReal`.
-/

@[expose] public section

namespace SubtreeBudgetCell

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNegLog SubtreeBudgetCert

private theorem rat_div_pow (u v : Rat) (n : Nat) (hv : 0 < v) : (u / v) ^ n = u ^ n / v ^ n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def]
    have hv0 : v ≠ 0 := by grind
    have hvk0 : v ^ k ≠ 0 := by have := rat_pow_pos hv k; grind
    have hinv : (v ^ k * v)⁻¹ = (v ^ k)⁻¹ * v⁻¹ := by
      have hmul : (v ^ k * v) * ((v ^ k)⁻¹ * v⁻¹) = 1 := by
        calc (v ^ k * v) * ((v ^ k)⁻¹ * v⁻¹)
            = (v ^ k * (v ^ k)⁻¹) * (v * v⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hvk0, Rat.mul_inv_cancel _ hv0]
          _ = 1 := by grind
      have h1 := congrArg (fun z => (v ^ k * v)⁻¹ * z) hmul
      have hvkv : v ^ k * v ≠ 0 := by have := rat_mul_pos (rat_pow_pos hv k) hv; grind
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hvkv, Rat.one_mul, Rat.mul_one] at h1
      exact h1.symm
    rw [hinv]; grind

private theorem rat_inv_div (u v : Rat) (hu : 0 < u) (hv : 0 < v) : (u / v)⁻¹ = v / u := by
  have hmul : (u / v) * (v / u) = 1 := by
    rw [Rat.div_def, Rat.div_def]
    calc u * v⁻¹ * (v * u⁻¹) = (u * u⁻¹) * (v⁻¹ * v) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel u (by grind), Rat.inv_mul_cancel v (by grind)]
      _ = 1 := by grind
  have huv : u / v ≠ 0 := by have := rat_div_pos hu hv; grind
  have h1 := congrArg (fun z => (u / v)⁻¹ * z) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ huv, Rat.one_mul, Rat.mul_one] at h1
  exact h1.symm

theorem rat_inv_SU : ((S_grid : Rat) * (U_scale : Rat))⁻¹ = (S_grid : Rat)⁻¹ * (U_scale : Rat)⁻¹ := by
  have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hUpos : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hmul : ((S_grid : Rat) * (U_scale : Rat)) * ((S_grid : Rat)⁻¹ * (U_scale : Rat)⁻¹) = 1 := by
    calc _ = ((S_grid : Rat) * (S_grid : Rat)⁻¹) * ((U_scale : Rat) * (U_scale : Rat)⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
      _ = 1 := by grind
  have hsu : (S_grid : Rat) * (U_scale : Rat) ≠ 0 := by have := rat_mul_pos hSpos hUpos; grind
  have h := congrArg (fun z => ((S_grid : Rat) * (U_scale : Rat))⁻¹ * z) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hsu, Rat.one_mul, Rat.mul_one] at h
  exact h.symm

private theorem rat_weights_helper {M A B P Q : Rat}
    (hA : 0 < A) (hB : 0 < B) (hQ : 0 < Q) (h : M * (A + B) * Q ≤ 2 * P * A * B) :
    M / A + M / B ≤ 2 * (P / Q) := by
  have hden : 0 < A * B * Q := rat_mul_pos (rat_mul_pos hA hB) hQ
  have h1 : (M / A + M / B) * (A * B * Q) = M * (A + B) * Q := by
    have hA' := rat_div_mul_cancel (a := M) (b := A) (by grind)
    have hB' := rat_div_mul_cancel (a := M) (b := B) (by grind)
    rw [Rat.add_mul]
    have t1 : M / A * (A * B * Q) = M * B * Q := by
      calc M / A * (A * B * Q) = (M / A * A) * (B * Q) := by grind
        _ = M * (B * Q) := by rw [hA']
        _ = M * B * Q := by grind
    have t2 : M / B * (A * B * Q) = M * A * Q := by
      calc M / B * (A * B * Q) = (M / B * B) * (A * Q) := by grind
        _ = M * (A * Q) := by rw [hB']
        _ = M * A * Q := by grind
    rw [t1, t2]; grind
  have h2 : 2 * (P / Q) * (A * B * Q) = 2 * P * A * B := by
    have hQ' := rat_div_mul_cancel (a := P) (b := Q) (by grind)
    calc 2 * (P / Q) * (A * B * Q) = 2 * (P / Q * Q) * (A * B) := by grind
      _ = 2 * P * (A * B) := by rw [hQ']
      _ = 2 * P * A * B := by grind
  have hmul : (M / A + M / B) * (A * B * Q) ≤ 2 * (P / Q) * (A * B * Q) := by
    rw [h1, h2]; exact h
  have hinv := rat_mul_le_mul_of_nonneg_right hmul
    (by have := rat_inv_pos hden; grind : 0 ≤ (A * B * Q)⁻¹)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hinv
  exact hinv

theorem weightsOk_sound {a b : Nat} (h : weightsOk a b = true) :
    ((1 + (a : Rat) / (M_wt : Rat)) ^ 9)⁻¹ + ((1 + (b : Rat) / (M_wt : Rat)) ^ 9)⁻¹ ≤
      2 * rho ^ 10 := by
  unfold weightsOk at h
  have hnat : M_wt ^ 9 * ((M_wt + a) ^ 9 + (M_wt + b) ^ 9) * 625 ^ 10 ≤
      2 * 587 ^ 10 * (M_wt + a) ^ 9 * (M_wt + b) ^ 9 := by
    have := of_decide_eq_true h; simpa [Nat.mul_assoc] using this
  have hcast :
      (M_wt : Rat) ^ 9 * (((M_wt + a : Nat) : Rat) ^ 9 + ((M_wt + b : Nat) : Rat) ^ 9) * (625 : Rat) ^ 10 ≤
      2 * (587 : Rat) ^ 10 * ((M_wt + a : Nat) : Rat) ^ 9 * ((M_wt + b : Nat) : Rat) ^ 9 := by
    have hc := Rat.natCast_le_natCast.mpr hnat
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow] at hc
    simp only [Rat.natCast_add]
    exact hc
  have hMpos : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hApos : (0 : Rat) < ((M_wt + a : Nat) : Rat) := rat_natCast_pos (by unfold M_wt; omega)
  have hBpos : (0 : Rat) < ((M_wt + b : Nat) : Rat) := rat_natCast_pos (by unfold M_wt; omega)
  have hM9 : (0 : Rat) < (M_wt : Rat) ^ 9 := rat_pow_pos hMpos 9
  have hA9 : (0 : Rat) < ((M_wt + a : Nat) : Rat) ^ 9 := rat_pow_pos hApos 9
  have hB9 : (0 : Rat) < ((M_wt + b : Nat) : Rat) ^ 9 := rat_pow_pos hBpos 9
  have h625 : (0 : Rat) < (625 : Rat) ^ 10 := rat_pow_pos (by grind) 10
  have h1a : 1 + (a : Rat) / (M_wt : Rat) = ((M_wt + a : Nat) : Rat) / (M_wt : Rat) := by
    rw [Rat.natCast_add, show (1 : Rat) = (M_wt : Rat) / (M_wt : Rat) by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_add_div]
  have h1b : 1 + (b : Rat) / (M_wt : Rat) = ((M_wt + b : Nat) : Rat) / (M_wt : Rat) := by
    rw [Rat.natCast_add, show (1 : Rat) = (M_wt : Rat) / (M_wt : Rat) by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_add_div]
  rw [h1a, h1b, rat_div_pow _ _ 9 hMpos, rat_div_pow _ _ 9 hMpos,
      rat_inv_div _ _ hA9 hM9, rat_inv_div _ _ hB9 hM9]
  unfold rho; rw [rat_div_pow (587 : Rat) (625 : Rat) 10 (by grind)]
  exact rat_weights_helper hA9 hB9 h625 hcast

theorem entropyLo_sound {x : Nat} (hx0 : 0 < x) (hx1 : x < S_grid) :
    QReal.ofRat ((entropyLo x : Rat) / ((S_grid : Rat) * (U_scale : Rat))) ≤
      HRat ((x : Rat) / (S_grid : Rat)) := by
  have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have h1 := (negLog_sound hx0 (by omega)).1
  have h2 := (negLog_sound (x := S_grid - x) (by omega) (by omega)).1
  have hx_pos : (0 : Rat) < (x : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos hx0) hSpos
  have h1mx : 1 - (x : Rat) / (S_grid : Rat) = ((S_grid - x : Nat) : Rat) / (S_grid : Rat) := by
    have : (S_grid - x) + x = S_grid := by omega
    have hc := congrArg (fun k : Nat => (k : Rat)) this; rw [Rat.natCast_add] at hc
    rw [show (1 : Rat) = (S_grid : Rat) / (S_grid : Rat) by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]; congr 1; grind
  have h1mx_pos : (0 : Rat) < ((S_grid - x : Nat) : Rat) / (S_grid : Rat) :=
    rat_div_pos (rat_natCast_pos (by omega)) hSpos
  unfold HRat hRat; rw [h1mx]; simp only [hx_pos, h1mx_pos, ↓reduceIte]
  have hm1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (x : Rat) / (S_grid : Rat)) h1
  have hm2 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((S_grid - x : Nat) : Rat) / (S_grid : Rat)) h2
  rw [← qreal_ofRat_mul, QReal.smul_neg, ← QReal.neg_smul] at hm1 hm2
  have hsum := QReal.add_le_add hm1 hm2
  rw [← QReal.ofRat_add] at hsum
  have heq : (entropyLo x : Rat) / ((S_grid : Rat) * (U_scale : Rat)) =
      (x : Rat) / (S_grid : Rat) * (((negLog x).1 : Rat) / (U_scale : Rat)) +
      ((S_grid - x : Nat) : Rat) / (S_grid : Rat) * (((negLog (S_grid - x)).1 : Rat) / (U_scale : Rat)) := by
    unfold entropyLo
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_SU]; grind
  rwa [heq]

/-- Rational affine tangent upper bound for `h(x)` centered at grid point `c / S_grid`. -/
def affTan (x : Rat) (c : Nat) : Rat :=
  x * (((negLog c).2 : Rat) / (U_scale : Rat) - 1) + (c : Rat) / (S_grid : Rat)

theorem hRat_le_affTan {x : Rat} {c : Nat} (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ S_grid) :
    hRat x ≤ QReal.ofRat (affTan x c) := by
  have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hc_pos : (0 : Rat) < (c : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos hc0) hSpos
  have ht := hRat_tangent hx hc_pos
  have hnl := (negLog_sound hc0 hc1).2
  have hsub := qreal_sub_le_sub hnl (QReal.le_refl (QReal.ofRat 1))
  rw [← QReal.ofRat_sub] at hsub
  have hmul := QReal.smul_le_smul_of_nonneg hx hsub
  rw [← qreal_ofRat_mul] at hmul
  have hadd := QReal.add_le_add hmul (QReal.le_refl (QReal.ofRat ((c : Rat) / (S_grid : Rat))))
  rw [← QReal.ofRat_add] at hadd
  exact QReal.le_trans ht hadd

theorem affTan_grid (xN c : Nat) :
    affTan ((xN : Rat) / (S_grid : Rat)) c =
      (tangentWith xN c (negLog c).2 : Rat) / ((S_grid : Rat) * (U_scale : Rat)) := by
  have hUpos : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  unfold affTan tangentWith
  rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_sub,
      Rat.intCast_natCast, Rat.intCast_natCast, Rat.intCast_natCast]
  have hUU : (U_scale : Rat) * (U_scale : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_SU]; grind

/-- Affine lower bound for `BRat p d (a / M_wt) (b / M_wt)` on cell `[p0, p1] × [z0, z1]`. -/
def affMargin (p0 p1 pc dc a b : Nat) (θ p d : Rat) : Rat :=
  let S : Rat := (S_grid : Rat)
  let U : Rat := (U_scale : Rat)
  let ar : Rat := (a : Rat) / (M_wt : Rat)
  let br : Rat := (b : Rat) / (M_wt : Rat)
  let l := p - d
  let r := p + d
  let lc := pc - dc
  let rc := pc + dc
  let entP := ((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) / (S * U)
  let t_l := affTan l lc
  let t_sl := affTan (1 - l) (S_grid - lc)
  let t_r := affTan r rc
  let t_sr := affTan (1 - r) (S_grid - rc)
  let t_d := affTan d dc
  let joint := t_l + t_sr + 2 * t_d
  let dcr : Rat := (dc : Rat) / S
  let lcr : Rat := (lc : Rat) / S
  let rcr : Rat := (rc : Rat) / S
  (24 / 5) * entP - (7 / 5) * joint - (1 + (12 / 5) * ar) * (t_l + t_sl)
    - (1 + (12 / 5) * br) * (t_r + t_sr)
    + 4 * (dcr * (2 * d - dcr)) + 2 * ar * (lcr * (2 * l - lcr) - l)
    + 2 * br * (rcr * (2 * r - rcr) - r)

theorem affMargin_le_BRat {p0 p1 pc dc a b : Nat} {θ p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 < S_grid)
    (hdc0 : 0 < dc) (hdcp : dc < pc) (hpcd : pc + dc < S_grid)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p = (1 - θ) * ((p0 : Rat) / (S_grid : Rat)) + θ * ((p1 : Rat) / (S_grid : Rat)))
    (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) :
    QReal.ofRat (affMargin p0 p1 pc dc a b θ p d) ≤
      BRat p d ((a : Rat) / (M_wt : Rat)) ((b : Rat) / (M_wt : Rat)) := by
  have hSpos : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hp0_le1 : (p0 : Rat) / (S_grid : Rat) ≤ 1 := by
    rw [rat_div_le_iff hSpos]; have := Rat.natCast_le_natCast.mpr (by omega : p0 ≤ S_grid); grind
  have hp1_le1 : (p1 : Rat) / (S_grid : Rat) ≤ 1 := by
    rw [rat_div_le_iff hSpos]; have := Rat.natCast_le_natCast.mpr (by omega : p1 ≤ S_grid); grind
  have hHp : QReal.ofRat (((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) /
      ((S_grid : Rat) * (U_scale : Rat))) ≤ HRat p := by
    rw [hp_eq]
    have hconc := HRat_concave (rat_div_nonneg (rat_natCast_nonneg p0) hSpos) hp0_le1
      (rat_div_nonneg (rat_natCast_nonneg p1) hSpos) hp1_le1 hθ0 hθ1
    have he0 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - θ) (entropyLo_sound hp0 (by omega))
    have he1 := QReal.smul_le_smul_of_nonneg hθ0 (entropyLo_sound (by omega : 0 < p1) hp1)
    have hsum := QReal.le_trans (QReal.add_le_add he0 he1) hconc
    rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add] at hsum
    have heq : ((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) / ((S_grid : Rat) * (U_scale : Rat)) =
        (1 - θ) * ((entropyLo p0 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) +
        θ * ((entropyLo p1 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    rwa [heq]
  have htl := hRat_le_affTan (by grind : 0 ≤ p - d) (c := pc - dc) (by omega) (by omega)
  have htsl := hRat_le_affTan (by grind : 0 ≤ 1 - (p - d)) (c := S_grid - (pc - dc)) (by omega) (by omega)
  have htr := hRat_le_affTan (by grind : 0 ≤ p + d) (c := pc + dc) (by omega) (by omega)
  have htsr := hRat_le_affTan (by grind : 0 ≤ 1 - (p + d)) (c := S_grid - (pc + dc)) (by omega) (by omega)
  have htd := hRat_le_affTan hd0 (c := dc) hdc0 (by omega)
  have hJ : JRat p d ≤ QReal.ofRat (affTan (p - d) (pc - dc) + affTan (1 - (p + d)) (S_grid - (pc + dc)) + 2 * affTan d dc) := by
    unfold JRat
    have h2d := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) htd
    rw [← qreal_ofRat_mul] at h2d
    have h1 := QReal.add_le_add (QReal.add_le_add htl h2d) htsr
    rw [← QReal.ofRat_add, ← QReal.ofRat_add] at h1
    have heq : affTan (p - d) (pc - dc) + 2 * affTan d dc + affTan (1 - (p + d)) (S_grid - (pc + dc)) =
        affTan (p - d) (pc - dc) + affTan (1 - (p + d)) (S_grid - (pc + dc)) + 2 * affTan d dc := by grind
    rwa [heq] at h1
  have hHl : HRat (p - d) ≤ QReal.ofRat (affTan (p - d) (pc - dc) + affTan (1 - (p - d)) (S_grid - (pc - dc))) := by
    unfold HRat; rw [QReal.ofRat_add]; exact QReal.add_le_add htl htsl
  have hHr : HRat (p + d) ≤ QReal.ofRat (affTan (p + d) (pc + dc) + affTan (1 - (p + d)) (S_grid - (pc + dc))) := by
    unfold HRat; rw [QReal.ofRat_add]; exact QReal.add_le_add htr htsr
  have hsq : ∀ x c : Rat, c * (2 * x - c) ≤ x * x := fun x c => by
    have : 0 ≤ (x - c) * (x - c) := by
      by_cases h : 0 ≤ x - c
      · exact rat_mul_nonneg h h
      · have := rat_mul_nonneg (by grind : 0 ≤ -(x - c)) (by grind : 0 ≤ -(x - c)); grind
    grind
  have har : 0 ≤ (a : Rat) / (M_wt : Rat) := rat_div_nonneg (rat_natCast_nonneg a) (rat_natCast_pos (by decide))
  have hbr : 0 ≤ (b : Rat) / (M_wt : Rat) := rat_div_nonneg (rat_natCast_nonneg b) (rat_natCast_pos (by decide))
  have hpoly :
      4 * ((dc : Rat) / (S_grid : Rat) * (2 * d - (dc : Rat) / (S_grid : Rat))) +
      2 * ((a : Rat) / (M_wt : Rat)) * (((pc - dc : Nat) : Rat) / (S_grid : Rat) * (2 * (p - d) - ((pc - dc : Nat) : Rat) / (S_grid : Rat)) - (p - d)) +
      2 * ((b : Rat) / (M_wt : Rat)) * (((pc + dc : Nat) : Rat) / (S_grid : Rat) * (2 * (p + d) - ((pc + dc : Nat) : Rat) / (S_grid : Rat)) - (p + d)) ≤
      4 * d * d + 2 * ((a : Rat) / (M_wt : Rat)) * ((p - d) * (p - d) - (p - d)) +
      2 * ((b : Rat) / (M_wt : Rat)) * ((p + d) * (p + d) - (p + d)) := by
    have s1 := hsq d ((dc : Rat) / (S_grid : Rat))
    have s2a : ((pc - dc : Nat) : Rat) / (S_grid : Rat) * (2 * (p - d) - ((pc - dc : Nat) : Rat) / (S_grid : Rat)) - (p - d) ≤
        (p - d) * (p - d) - (p - d) := by
      have := hsq (p - d) (((pc - dc : Nat) : Rat) / (S_grid : Rat)); grind
    have s2 := Rat.mul_le_mul_of_nonneg_left s2a (by grind : 0 ≤ 2 * ((a : Rat) / (M_wt : Rat)))
    have s3a : ((pc + dc : Nat) : Rat) / (S_grid : Rat) * (2 * (p + d) - ((pc + dc : Nat) : Rat) / (S_grid : Rat)) - (p + d) ≤
        (p + d) * (p + d) - (p + d) := by
      have := hsq (p + d) (((pc + dc : Nat) : Rat) / (S_grid : Rat)); grind
    have s3 := Rat.mul_le_mul_of_nonneg_left s3a (by grind : 0 ≤ 2 * ((b : Rat) / (M_wt : Rat)))
    grind
  rw [BRat_expand]
  have t1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 24 / 5) hHp
  have t2 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 7 / 5) hJ)
  have t3 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 + 12 / 5 * ((a : Rat) / (M_wt : Rat))) hHl)
  have t4 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 + 12 / 5 * ((b : Rat) / (M_wt : Rat))) hHr)
  have t5 := QReal.ofRat_le_ofRat.mpr hpoly
  have hsum := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add t1 t2) t3) t4) t5
  simp only [← qreal_ofRat_mul, ← QReal.ofRat_neg, ← QReal.ofRat_add] at hsum
  refine QReal.le_trans ?_ (by simpa only [QReal.sub_eq_add_neg] using hsum)
  refine QReal.ofRat_le_ofRat.mpr ?_
  unfold affMargin; dsimp only []
  have hsub_def : ∀ x y : Rat, x - y = x + -y := fun x y => by grind
  simp only [hsub_def]
  rw [show ∀ x1 x2 x3 x4 x5 x6 x7 : Rat,
      x1 + x2 + x3 + x4 + x5 + x6 + x7 = x1 + x2 + x3 + x4 + (x5 + x6 + x7) from
      fun _ _ _ _ _ _ _ => by grind]
  exact Rat.le_refl

theorem vertex_alg {M S U a b eP tl tsl tr tsr td d l r dc lc rc : Rat}
    (hM : M ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0) :
    ((24 * 5⁻¹) * (eP * (S⁻¹ * U⁻¹))
      - (7 * 5⁻¹) * (tl * (S⁻¹ * U⁻¹) + tsr * (S⁻¹ * U⁻¹) + 2 * (td * (S⁻¹ * U⁻¹)))
      - (1 + (12 * 5⁻¹) * (a * M⁻¹)) * (tl * (S⁻¹ * U⁻¹) + tsl * (S⁻¹ * U⁻¹))
      - (1 + (12 * 5⁻¹) * (b * M⁻¹)) * (tr * (S⁻¹ * U⁻¹) + tsr * (S⁻¹ * U⁻¹))
      + 4 * (dc * S⁻¹ * (2 * (d * S⁻¹) - dc * S⁻¹))
      + 2 * (a * M⁻¹) * (lc * S⁻¹ * (2 * (l * S⁻¹) - lc * S⁻¹) - l * S⁻¹)
      + 2 * (b * M⁻¹) * (rc * S⁻¹ * (2 * (r * S⁻¹) - rc * S⁻¹) - r * S⁻¹)) *
      (5 * M * (S * S) * U) =
    (24 * M * eP - 7 * M * (tl + tsr + 2 * td)
      - (5 * M + 12 * a) * (tl + tsl) - (5 * M + 12 * b) * (tr + tsr)) * S
    + (20 * M * (dc * (2 * d - dc))
      + 10 * a * (lc * (2 * l - lc) - S * l)
      + 10 * b * (rc * (2 * r - rc) - S * r)) * U := by
  have hMi : M * M⁻¹ = 1 := Rat.mul_inv_cancel M hM
  have hSi : S * S⁻¹ = 1 := Rat.mul_inv_cancel S hS
  have hUi : U * U⁻¹ = 1 := Rat.mul_inv_cancel U hU
  grind

theorem aff_lin_decomp (e0 e1 ml cl msl csl mr cr msr csr md cd dcr lcr rcr ar br : Rat) :
    ∃ A B C D : Rat, ∀ t x y : Rat,
      let l := x - y; let r := x + y
      let tl := l * ml + cl; let tsl := (1 - l) * msl + csl
      let tr := r * mr + cr; let tsr := (1 - r) * msr + csr; let td := y * md + cd
      (24 / 5) * ((1 - t) * e0 + t * e1) - (7 / 5) * (tl + tsr + 2 * td)
        - (1 + (12 / 5) * ar) * (tl + tsl) - (1 + (12 / 5) * br) * (tr + tsr)
        + 4 * (dcr * (2 * y - dcr)) + 2 * ar * (lcr * (2 * l - lcr) - l)
        + 2 * br * (rcr * (2 * r - rcr) - r) =
      A * t + B * x + C * y + D := by
  refine ⟨(24 / 5) * (e1 - e0),
    -(7 / 5) * (ml - msr) - (1 + (12 / 5) * ar) * (ml - msl) - (1 + (12 / 5) * br) * (mr - msr)
      + 2 * ar * (2 * lcr - 1) + 2 * br * (2 * rcr - 1),
    -(7 / 5) * (-ml - msr + 2 * md) - (1 + (12 / 5) * ar) * (-ml + msl) - (1 + (12 / 5) * br) * (mr - msr)
      + 8 * dcr - 2 * ar * (2 * lcr - 1) + 2 * br * (2 * rcr - 1),
    (24 / 5) * e0 - (7 / 5) * (cl + msr + csr + 2 * cd)
      - (1 + (12 / 5) * ar) * (cl + msl + csl) - (1 + (12 / 5) * br) * (cr + msr + csr)
      - 4 * dcr * dcr - 2 * ar * lcr * lcr - 2 * br * rcr * rcr,
    fun t x y => by grind⟩

end SubtreeBudgetCell

end
