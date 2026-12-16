module

public import ImageCollisionCert
public import ImageCollisionLog
public import ImageCollisionSparse

/-!
# `ImageCollisionCell`: Cell Bounds and Vertex Scaling

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Connects the executable integer vertex expressions in `ImageCollisionCert` (`weightsOk`,
`axLoVert`, `axHiVert`, `ayVert`) to the continuous dual margins `AXRat` and `AYRat`
on dyadic trapezoid cells `[p0/S, p1/S] × [z0/S, z1/S]`.
-/

@[expose] public section

namespace ImageCollisionCell

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNegLog ImageCollisionLog ImageCollisionCert

theorem rat_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hmul : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb]
      _ = 1 := by grind
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (fun z => a⁻¹ * z) h
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1; exact hb h1
  have h := congrArg (fun z => (a * b)⁻¹ * z) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h; exact h.symm

theorem rat_sq_tangent (x c : Rat) : c * (2 * x - c) ≤ x * x := by
  have : 0 ≤ (x - c) * (x - c) := by
    by_cases h : 0 ≤ x - c; · exact rat_mul_nonneg h h
    · have := rat_mul_nonneg (by grind : 0 ≤ -(x - c)) (by grind : 0 ≤ -(x - c)); grind
  grind

theorem weightsOk_sound {w0 w1 v0 v1 : Nat} (h : weightsOk w0 w1 v0 v1 = true) :
    0 < w0 ∧ 0 < w1 ∧ 0 < v0 ∧ 0 < v1 ∧
    (((w0 : Rat) / (M_wt : Rat)) ^ 3 * ((v0 : Rat) / (M_wt : Rat)) ^ 4)⁻¹ +
    (((w1 : Rat) / (M_wt : Rat)) ^ 3 * ((v1 : Rat) / (M_wt : Rat)) ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8 := by
  unfold weightsOk at h; split at h
  · exact absurd h (by decide)
  · rename_i hnz; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnz
    exact ⟨by omega, by omega, by omega, by omega,
      weights_nat_sound (by decide) (by omega) (by omega) (by omega) (by omega) (of_decide_eq_true h)⟩

theorem derived_le (v0 v1 : Nat) :
    (v0 : Rat) / (M_wt : Rat) ≤
      1 + (derivedA v0 v1 : Rat) / (M_wt : Rat) + (derivedU v0 v1 : Rat) / (M_wt : Rat) ∧
    (v1 : Rat) / (M_wt : Rat) ≤
      1 + (derivedB v0 v1 : Rat) / (M_wt : Rat) + (derivedU v0 v1 : Rat) / (M_wt : Rat) := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have step : ∀ v x u : Nat, v ≤ M_wt + x + u →
      (v : Rat) / (M_wt : Rat) ≤ 1 + (x : Rat) / (M_wt : Rat) + (u : Rat) / (M_wt : Rat) := fun v x u hle => by
    have hc := Rat.natCast_le_natCast.mpr hle; simp only [Rat.natCast_add] at hc
    have := rat_mul_le_mul_of_nonneg_right hc (by have := rat_inv_pos hM; grind : 0 ≤ (M_wt : Rat)⁻¹)
    have := Rat.mul_inv_cancel (M_wt : Rat) (by grind); simp only [Rat.div_def]; grind
  exact ⟨step v0 _ _ (by unfold derivedA derivedU; dsimp only []; split <;> split <;> omega),
         step v1 _ _ (by unfold derivedB derivedU; dsimp only []; split <;> split <;> omega)⟩

theorem ln2Bounds_sound :
    QReal.ofRat ((ln2Bounds.1 : Rat) / (U_scale : Rat)) ≤ ln 2 ∧
    ln 2 ≤ QReal.ofRat ((ln2Bounds.2 : Rat) / (U_scale : Rat)) := by
  have h := logUnit_sound (n := 2) (d := 1) (by decide) (by decide) (by decide)
  rwa [show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 by grind] at h

theorem grid_one_sub {x : Nat} (hx : x ≤ S_grid) :
    1 - (x : Rat) / (S_grid : Rat) = ((S_grid - x : Nat) : Rat) / (S_grid : Rat) := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hc := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel hx); rw [Rat.natCast_add] at hc
  have := Rat.mul_inv_cancel (S_grid : Rat) (by grind); simp only [Rat.div_def]; grind

theorem grid_sub_nat {x y : Nat} (hyx : y ≤ x) :
    (x : Rat) / (S_grid : Rat) - (y : Rat) / (S_grid : Rat) = ((x - y : Nat) : Rat) / (S_grid : Rat) := by
  have hc := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel hyx)
  rw [Rat.natCast_add] at hc; rw [rat_div_sub_div]; congr 1; grind

theorem grid_add_nat (x y : Nat) :
    (x : Rat) / (S_grid : Rat) + (y : Rat) / (S_grid : Rat) = ((x + y : Nat) : Rat) / (S_grid : Rat) := by
  rw [rat_div_add_div, Rat.natCast_add]

theorem grid_d_le {pN zN : Nat} (hz1 : zN ≤ S_grid) : (pN * zN) / S_grid ≤ pN :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm S_grid pN]; exact Nat.mul_le_mul_left pN hz1)

theorem grid_d_eq {pN zN : Nat} (hrem : (pN * zN) % S_grid = 0) :
    (((pN * zN) / S_grid : Nat) : Rat) / (S_grid : Rat) =
      ((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat)) := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hmul : ((pN * zN) / S_grid) * S_grid = pN * zN := by
    have := Nat.div_add_mod (pN * zN) S_grid; rw [hrem, Nat.add_zero, Nat.mul_comm] at this; exact this
  have hc := congrArg (fun k : Nat => (k : Rat)) hmul; rw [Rat.natCast_mul, Rat.natCast_mul] at hc
  have := Rat.mul_inv_cancel (S_grid : Rat) (by grind); simp only [Rat.div_def]; grind

theorem entropy_bounds_sound {x : Nat} (hx0 : 0 < x) (hx1 : x < S_grid) :
    QReal.ofRat ((entropyLo x : Rat) / ((S_grid : Rat) * (U_scale : Rat))) ≤
      HRat ((x : Rat) / (S_grid : Rat)) ∧
    HRat ((x : Rat) / (S_grid : Rat)) ≤
      QReal.ofRat ((entropyHi x : Rat) / ((S_grid : Rat) * (U_scale : Rat))) := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have h1 := negLog_sound hx0 (by omega); have h2 := negLog_sound (x := S_grid - x) (by omega) (by omega)
  have hxp : (0 : Rat) < (x : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos hx0) hS
  have h1p : (0 : Rat) < ((S_grid - x : Nat) : Rat) / (S_grid : Rat) := rat_div_pos (rat_natCast_pos (by omega)) hS
  have hinv := rat_inv_mul (a := (S_grid : Rat)) (b := (U_scale : Rat)) (by grind) (by grind)
  have hlin : ∀ a b : Int, (((x : Int) * a + ((S_grid - x : Nat) : Int) * b : Int) : Rat) /
      ((S_grid : Rat) * (U_scale : Rat)) =
      (x : Rat) / (S_grid : Rat) * ((a : Rat) / (U_scale : Rat)) +
      ((S_grid - x : Nat) : Rat) / (S_grid : Rat) * ((b : Rat) / (U_scale : Rat)) := fun a b => by
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, hinv]; grind
  unfold HRat hRat; rw [grid_one_sub (by omega)]; simp only [hxp, h1p, ↓reduceIte]
  constructor
  · have m1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (x : Rat) / (S_grid : Rat)) h1.1
    have m2 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((S_grid - x : Nat) : Rat) / (S_grid : Rat)) h2.1
    rw [← qreal_ofRat_mul, QReal.smul_neg, ← QReal.neg_smul] at m1 m2
    have hsum := QReal.add_le_add m1 m2; rw [← QReal.ofRat_add] at hsum; unfold entropyLo; rwa [hlin]
  · have m1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (x : Rat) / (S_grid : Rat)) h1.2
    have m2 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((S_grid - x : Nat) : Rat) / (S_grid : Rat)) h2.2
    rw [← qreal_ofRat_mul, QReal.smul_neg, ← QReal.neg_smul] at m1 m2
    have hsum := QReal.add_le_add m1 m2; rw [← QReal.ofRat_add] at hsum; unfold entropyHi; rwa [hlin]

/-- Rational affine tangent upper bound for `h(x)` centered at `c / S_grid`. -/
def affTan (x : Rat) (c : Nat) : Rat :=
  x * (((negLog c).2 : Rat) / (U_scale : Rat) - 1) + (c : Rat) / (S_grid : Rat)

theorem hRat_le_affTan {x : Rat} {c : Nat} (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ S_grid) :
    hRat x ≤ QReal.ofRat (affTan x c) := by
  have ht := hRat_tangent hx (rat_div_pos (rat_natCast_pos hc0) (rat_natCast_pos (by decide : 0 < S_grid)))
  have hsub := qreal_sub_le_sub (negLog_sound hc0 hc1).2 (QReal.le_refl (QReal.ofRat 1))
  rw [← QReal.ofRat_sub] at hsub
  have hm := QReal.smul_le_smul_of_nonneg hx hsub; rw [← qreal_ofRat_mul] at hm
  have ha := QReal.add_le_add hm (QReal.le_refl (QReal.ofRat ((c : Rat) / (S_grid : Rat))))
  rw [← QReal.ofRat_add] at ha; exact QReal.le_trans ht ha

theorem affTan_grid (xN c : Nat) :
    affTan ((xN : Rat) / (S_grid : Rat)) c =
      (tangentWith xN c (negLog c).2 : Rat) / ((S_grid : Rat) * (U_scale : Rat)) := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hinv := rat_inv_mul (a := (S_grid : Rat)) (b := (U_scale : Rat)) (by grind) (by grind)
  have := Rat.mul_inv_cancel (U_scale : Rat) (by grind)
  unfold affTan tangentWith
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast, Rat.div_def, hinv]; grind

def xpLin (p0 p1 : Nat) (θ : Rat) : Rat :=
  (1 - θ) * XRat ((p0 : Rat) / (S_grid : Rat)) + θ * XRat ((p1 : Rat) / (S_grid : Rat))

def AXRat (w0 w1 p d : Rat) : Rat :=
  2 * XRat p - w0 * XRat (p - d) - w1 * XRat (p + d)

def AYRat (v0 v1 a b u p d : Rat) : QReal :=
  (2 : Rat) • (Y0Rat p + IRat p d) -
    (v0 • Y0Rat (p - d) + v1 • Y0Rat (p + d) + a • HRat (p - d) + b • HRat (p + d) +
      u • (JRat p d - (2 * d) • ln 2))

def axLoFn (p0 p1 lc rc w0 w1 : Nat) (θ p d : Rat) : Rat :=
  let S : Rat := (S_grid : Rat); let M : Rat := (M_wt : Rat)
  2 * xpLin p0 p1 θ
    + ((w0 : Rat) / M) * ((lc : Rat) / S * (2 * (p - d) - (lc : Rat) / S) - (p - d))
    + ((w1 : Rat) / M) * ((rc : Rat) / S * (2 * (p + d) - (rc : Rat) / S) - (p + d))

def axHiFn (pc w0 w1 : Nat) (p d : Rat) : Rat :=
  let S : Rat := (S_grid : Rat); let M : Rat := (M_wt : Rat)
  2 * (p - (pc : Rat) / S * (2 * p - (pc : Rat) / S))
    - ((w0 : Rat) / M) * XRat (p - d) - ((w1 : Rat) / M) * XRat (p + d)

def ayLoFn (p0 p1 pc dc lc rc v0 v1 : Nat) (θ p d : Rat) : Rat :=
  let S : Rat := (S_grid : Rat); let U : Rat := (U_scale : Rat); let M : Rat := (M_wt : Rat)
  let ur := (derivedU v0 v1 : Rat) / M; let ar := (derivedA v0 v1 : Rat) / M; let br := (derivedB v0 v1 : Rat) / M
  let v0r := (v0 : Rat) / M; let v1r := (v1 : Rat) / M; let l := p - d; let r := p + d; let pcr := (pc : Rat) / S
  let entP := ((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) / (S * U)
  let tl := affTan l lc; let tsl := affTan (1 - l) (S_grid - lc)
  let tr := affTan r rc; let tsr := affTan (1 - r) (S_grid - rc); let td := affTan d dc
  (76 / 25 : Rat) * entP - (1 + ur) * (tl + tsr + 2 * td)
    - ((13 / 25 : Rat) * v0r + ar) * (tl + tsl) - ((13 / 25 : Rat) * v1r + br) * (tr + tsr)
    + 2 * ur * d * ((ln2Bounds.1 : Rat) / U)
    + (4 / 5 : Rat) * (2 * (pcr * (2 * p - pcr) - p) + v0r * XRat l + v1r * XRat r)

theorem axLoFn_le_AXRat {p0 p1 lc rc w0 w1 : Nat} {θ p d : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p = (1 - θ) * ((p0 : Rat) / (S_grid : Rat)) + θ * ((p1 : Rat) / (S_grid : Rat))) :
    axLoFn p0 p1 lc rc w0 w1 θ p d ≤ AXRat ((w0 : Rat) / (M_wt : Rat)) ((w1 : Rat) / (M_wt : Rat)) p d := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hx : xpLin p0 p1 θ ≤ XRat p := by rw [hp_eq]; exact XRat_concave hθ0 hθ1
  have hl := Rat.mul_le_mul_of_nonneg_left
    (by have := rat_sq_tangent (p - d) ((lc : Rat) / (S_grid : Rat)); unfold XRat; grind :
      (lc : Rat) / (S_grid : Rat) * (2 * (p - d) - (lc : Rat) / (S_grid : Rat)) - (p - d) ≤ -XRat (p - d))
    (rat_div_nonneg (rat_natCast_nonneg w0) hM)
  have hr := Rat.mul_le_mul_of_nonneg_left
    (by have := rat_sq_tangent (p + d) ((rc : Rat) / (S_grid : Rat)); unfold XRat; grind :
      (rc : Rat) / (S_grid : Rat) * (2 * (p + d) - (rc : Rat) / (S_grid : Rat)) - (p + d) ≤ -XRat (p + d))
    (rat_div_nonneg (rat_natCast_nonneg w1) hM)
  unfold axLoFn AXRat; grind

theorem AXRat_le_axHiFn {pc w0 w1 : Nat} {p d : Rat} :
    AXRat ((w0 : Rat) / (M_wt : Rat)) ((w1 : Rat) / (M_wt : Rat)) p d ≤ axHiFn pc w0 w1 p d := by
  have := rat_sq_tangent p ((pc : Rat) / (S_grid : Rat)); unfold AXRat axHiFn XRat; grind

theorem ayLoFn_le_AYRat {p0 p1 pc dc lc rc v0 v1 : Nat} {θ p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 < S_grid)
    (hdc0 : 0 < dc) (hlc0 : 0 < lc) (hlc1 : lc < S_grid) (hrc0 : 0 < rc) (hrc1 : rc < S_grid)
    (hdc1 : dc ≤ S_grid) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hp_eq : p = (1 - θ) * ((p0 : Rat) / (S_grid : Rat)) + θ * ((p1 : Rat) / (S_grid : Rat)))
    (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) :
    QReal.ofRat (ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d) ≤
      AYRat ((v0 : Rat) / (M_wt : Rat)) ((v1 : Rat) / (M_wt : Rat))
        ((derivedA v0 v1 : Rat) / (M_wt : Rat)) ((derivedB v0 v1 : Rat) / (M_wt : Rat))
        ((derivedU v0 v1 : Rat) / (M_wt : Rat)) p d := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hHp : QReal.ofRat (((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) /
      ((S_grid : Rat) * (U_scale : Rat))) ≤ HRat p := by
    rw [hp_eq]
    have hle : ∀ n : Nat, n ≤ S_grid → (n : Rat) / (S_grid : Rat) ≤ 1 := fun n hn => by
      rw [rat_div_le_iff hS]; have := Rat.natCast_le_natCast.mpr hn; grind
    have hc := HRat_concave (rat_div_nonneg (rat_natCast_nonneg p0) hS) (hle p0 (by omega))
      (rat_div_nonneg (rat_natCast_nonneg p1) hS) (hle p1 (by omega)) hθ0 hθ1
    have hsum := QReal.le_trans (QReal.add_le_add
      (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - θ) (entropy_bounds_sound hp0 (by omega)).1)
      (QReal.smul_le_smul_of_nonneg hθ0 (entropy_bounds_sound (by omega : 0 < p1) hp1).1)) hc
    rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add] at hsum
    rwa [show ((1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat)) / ((S_grid : Rat) * (U_scale : Rat)) =
        (1 - θ) * ((entropyLo p0 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) +
        θ * ((entropyLo p1 : Rat) / ((S_grid : Rat) * (U_scale : Rat))) by simp only [Rat.div_def]; grind]
  have htl := hRat_le_affTan (by grind : 0 ≤ p - d) hlc0 (by omega)
  have htsl := hRat_le_affTan (by grind : 0 ≤ 1 - (p - d)) (c := S_grid - lc) (by omega) (by omega)
  have htr := hRat_le_affTan (by grind : 0 ≤ p + d) hrc0 (by omega)
  have htsr := hRat_le_affTan (by grind : 0 ≤ 1 - (p + d)) (c := S_grid - rc) (by omega) (by omega)
  have hJ : JRat p d ≤ QReal.ofRat (affTan (p - d) lc + affTan (1 - (p + d)) (S_grid - rc) + 2 * affTan d dc) := by
    unfold JRat; have h2d := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) (hRat_le_affTan hd0 hdc0 hdc1)
    rw [← qreal_ofRat_mul] at h2d
    have h1 := QReal.add_le_add (QReal.add_le_add htl h2d) htsr; rw [← QReal.ofRat_add, ← QReal.ofRat_add] at h1
    rwa [show affTan (p - d) lc + 2 * affTan d dc + affTan (1 - (p + d)) (S_grid - rc) =
        affTan (p - d) lc + affTan (1 - (p + d)) (S_grid - rc) + 2 * affTan d dc by grind] at h1
  have hHl : HRat (p - d) ≤ QReal.ofRat (affTan (p - d) lc + affTan (1 - (p - d)) (S_grid - lc)) := by
    unfold HRat; rw [QReal.ofRat_add]; exact QReal.add_le_add htl htsl
  have hHr : HRat (p + d) ≤ QReal.ofRat (affTan (p + d) rc + affTan (1 - (p + d)) (S_grid - rc)) := by
    unfold HRat; rw [QReal.ofRat_add]; exact QReal.add_le_add htr htsr
  have hu := rat_div_nonneg (rat_natCast_nonneg (derivedU v0 v1)) hM
  have ha := rat_div_nonneg (rat_natCast_nonneg (derivedA v0 v1)) hM
  have hb := rat_div_nonneg (rat_natCast_nonneg (derivedB v0 v1)) hM
  have hv0 := rat_div_nonneg (rat_natCast_nonneg v0) hM; have hv1 := rat_div_nonneg (rat_natCast_nonneg v1) hM
  have hpoly : (4 / 5 : Rat) * (2 * ((pc : Rat) / (S_grid : Rat) * (2 * p - (pc : Rat) / (S_grid : Rat)) - p)
        + (v0 : Rat) / (M_wt : Rat) * XRat (p - d) + (v1 : Rat) / (M_wt : Rat) * XRat (p + d)) ≤
      (4 / 5 : Rat) * ((v0 : Rat) / (M_wt : Rat) * XRat (p - d) + (v1 : Rat) / (M_wt : Rat) * XRat (p + d) - 2 * XRat p) := by
    have := rat_sq_tangent p ((pc : Rat) / (S_grid : Rat)); unfold XRat; grind
  unfold AYRat; rw [AY_expand]
  have hsum := QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add (QReal.add_le_add
    (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 76 / 25) hHp)
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 + (derivedU v0 v1 : Rat) / (M_wt : Rat)) hJ)))
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 13 / 25 * ((v0 : Rat) / (M_wt : Rat)) + (derivedA v0 v1 : Rat) / (M_wt : Rat)) hHl)))
    (qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 13 / 25 * ((v1 : Rat) / (M_wt : Rat)) + (derivedB v0 v1 : Rat) / (M_wt : Rat)) hHr)))
    (QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind : 0 ≤ 2 * ((derivedU v0 v1 : Rat) / (M_wt : Rat))) hd0) ln2Bounds_sound.1))
    (QReal.ofRat_le_ofRat.mpr hpoly)
  simp only [← qreal_ofRat_mul, ← QReal.ofRat_neg, ← QReal.ofRat_add] at hsum
  refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) hsum; unfold ayLoFn; dsimp only []; grind

theorem axLoFn_vert {p0 p1 pN zN lc rc w0 w1 : Nat} {θ : Rat}
    (hpN : (θ = 0 ∧ pN = p0) ∨ (θ = 1 ∧ pN = p1)) (hp1 : pN ≤ S_grid / 2) (hz1 : zN ≤ S_grid)
    (hrem : (pN * zN) % S_grid = 0) :
    axLoFn p0 p1 lc rc w0 w1 θ ((pN : Rat) / (S_grid : Rat))
      (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) =
    (axLoVert pN zN lc rc w0 w1 : Rat) / ((M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat))) := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hxp : xpLin p0 p1 θ = ((pN : Rat) / (S_grid : Rat)) * (((S_grid - pN : Nat) : Rat) / (S_grid : Rat)) := by
    unfold xpLin XRat
    rcases hpN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (1 - 0 : Rat) = 1 by grind, Rat.one_mul, Rat.zero_mul, Rat.add_zero, grid_one_sub (by omega)]
    · rw [show (1 - 1 : Rat) = 0 by grind, Rat.zero_mul, Rat.one_mul, Rat.zero_add, grid_one_sub (by omega)]
  have hinv := rat_inv_mul (a := (M_wt : Rat)) (b := (S_grid : Rat) * (S_grid : Rat)) (by grind) (by have := rat_mul_pos hS hS; grind)
  have hinvS := rat_inv_mul (a := (S_grid : Rat)) (b := (S_grid : Rat)) (by grind) (by grind)
  have := Rat.mul_inv_cancel (M_wt : Rat) (by grind); have := Rat.mul_inv_cancel (S_grid : Rat) (by grind)
  rw [← grid_d_eq hrem]; unfold axLoFn axLoVert; dsimp only []
  rw [hxp, grid_sub_nat (grid_d_le hz1), grid_add_nat]
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, hinv, hinvS]; grind

theorem axHiFn_vert {pN zN pc w0 w1 : Nat} (hp1 : pN ≤ S_grid / 2) (hz1 : zN ≤ S_grid)
    (hrem : (pN * zN) % S_grid = 0) :
    axHiFn pc w0 w1 ((pN : Rat) / (S_grid : Rat))
      (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) =
    (axHiVert pN zN pc w0 w1 : Rat) / ((M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat))) := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hdle := grid_d_le (pN := pN) hz1
  have hl_le : pN - (pN * zN) / S_grid ≤ S_grid := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have hr_le : pN + (pN * zN) / S_grid ≤ S_grid := by omega
  have hinv := rat_inv_mul (a := (M_wt : Rat)) (b := (S_grid : Rat) * (S_grid : Rat)) (by grind) (by have := rat_mul_pos hS hS; grind)
  have hinvS := rat_inv_mul (a := (S_grid : Rat)) (b := (S_grid : Rat)) (by grind) (by grind)
  have := Rat.mul_inv_cancel (M_wt : Rat) (by grind); have := Rat.mul_inv_cancel (S_grid : Rat) (by grind)
  rw [← grid_d_eq hrem]; unfold axHiFn axHiVert XRat; dsimp only []
  rw [grid_sub_nat hdle, grid_add_nat, grid_one_sub hl_le, grid_one_sub hr_le]
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.div_def, hinv, hinvS]; grind

private theorem ay_vert_alg {M S U u a b v0 v1 eP tl tsl tr tsr td d p l r sl sr pc ln2 : Rat}
    (hM : M ≠ 0) (hS : S ≠ 0) (hU : U ≠ 0) :
    ((76 * 25⁻¹) * (eP * (S⁻¹ * U⁻¹))
      - (1 + u * M⁻¹) * (tl * (S⁻¹ * U⁻¹) + tsr * (S⁻¹ * U⁻¹) + 2 * (td * (S⁻¹ * U⁻¹)))
      - ((13 * 25⁻¹) * (v0 * M⁻¹) + a * M⁻¹) * (tl * (S⁻¹ * U⁻¹) + tsl * (S⁻¹ * U⁻¹))
      - ((13 * 25⁻¹) * (v1 * M⁻¹) + b * M⁻¹) * (tr * (S⁻¹ * U⁻¹) + tsr * (S⁻¹ * U⁻¹))
      + 2 * (u * M⁻¹) * (d * S⁻¹) * (ln2 * U⁻¹)
      + (4 * 5⁻¹) * (2 * (pc * S⁻¹ * (2 * (p * S⁻¹) - pc * S⁻¹) - p * S⁻¹)
          + v0 * M⁻¹ * (l * S⁻¹ * (sl * S⁻¹)) + v1 * M⁻¹ * (r * S⁻¹ * (sr * S⁻¹)))) *
      (25 * M * (S * S) * U) =
    (76 * M * eP - 25 * (M + u) * (tl + tsr + 2 * td)
      - (13 * v0 + 25 * a) * (tl + tsl) - (13 * v1 + 25 * b) * (tr + tsr) + 50 * u * d * ln2) * S
    + 20 * (2 * M * (pc * (2 * p - pc) - S * p) + v0 * l * sl + v1 * r * sr) * U := by
  have := Rat.mul_inv_cancel M hM; have := Rat.mul_inv_cancel S hS; have := Rat.mul_inv_cancel U hU; grind

theorem ayLoFn_vert {p0 p1 pN zN pc dc lc rc w0 w1 v0 v1 : Nat} {θ : Rat}
    (hpN : (θ = 0 ∧ pN = p0) ∨ (θ = 1 ∧ pN = p1)) (hp1 : pN ≤ S_grid / 2) (hz1 : zN ≤ S_grid)
    (hrem : (pN * zN) % S_grid = 0) :
    ayLoFn p0 p1 pc dc lc rc v0 v1 θ ((pN : Rat) / (S_grid : Rat))
      (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) =
    (ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN)
      (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 : Rat) /
      (25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat)) := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hden := rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 25) hM) (rat_mul_pos hS hS)) hU
  have hdle := grid_d_le (pN := pN) hz1
  have hl_le : pN - (pN * zN) / S_grid ≤ S_grid := Nat.le_trans (Nat.sub_le _ _) (by omega)
  have hr_le : pN + (pN * zN) / S_grid ≤ S_grid := by omega
  have hent : (1 - θ) * (entropyLo p0 : Rat) + θ * (entropyLo p1 : Rat) = (entropyLo pN : Rat) := by
    rcases hpN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind
  have hinvSU := rat_inv_mul (a := (S_grid : Rat)) (b := (U_scale : Rat)) (by grind) (by grind)
  suffices hmul : ayLoFn p0 p1 pc dc lc rc v0 v1 θ ((pN : Rat) / (S_grid : Rat))
      (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) *
      (25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat)) =
      (ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN)
        (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 : Rat) by
    have h1 := congrArg (fun z => z * (25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat))⁻¹) hmul
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at h1; rw [Rat.div_def]; exact h1
  rw [← grid_d_eq hrem]; unfold ayLoFn ayVert XRat; dsimp only []
  rw [hent, grid_sub_nat hdle, grid_add_nat, grid_one_sub hl_le, grid_one_sub hr_le,
      affTan_grid, affTan_grid, affTan_grid, affTan_grid, affTan_grid]
  simp only [Rat.div_def, hinvSU]; rw [ay_vert_alg (by grind) (by grind) (by grind)]
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_add, Rat.natCast_mul]
  grind

end ImageCollisionCell

end
