module

public import ImageCollisionLog

/-!
# `ImageCollisionEnv`: Two-Parameter Variational Envelope `gEnv2`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines the 2-parameter variational upper envelope for `X ^ (3/8) * Y ^ (4/8)`:
`gEnv2 s t X Y = (3/8) s⁻¹ X + (4/8) t⁻¹ Y + (1/8) s^3 t^4`,
and proves monotonicity (`gEnv2_mono`), leaf base bound (`gEnv2_base`),
Hölder contraction (`gEnv2_holder`), and slack absorption (`gEnv2_add_slack`).
-/

@[expose] public section

namespace ImageCollisionEnv

open DarbouxLog SubtreeBudgetLog ImageCollisionLog

/-- Two-parameter variational upper envelope for `X ^ (3/8) * Y ^ (4/8)`. -/
def gEnv2 (s t : Rat) (X Y : QReal) : QReal :=
  ((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y + QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4)

theorem gEnv2_mono {s t : Rat} (hs : 0 < s) (ht : 0 < t)
    {X1 X2 Y1 Y2 : QReal} (hX : X1 ≤ X2) (hY : Y1 ≤ Y2) :
    gEnv2 s t X1 Y1 ≤ gEnv2 s t X2 Y2 := by
  unfold gEnv2
  have hcs : 0 ≤ (3 / 8 : Rat) * s⁻¹ := rat_mul_nonneg (by grind) (by have := rat_inv_pos hs; grind)
  have hct : 0 ≤ (4 / 8 : Rat) * t⁻¹ := rat_mul_nonneg (by grind) (by have := rat_inv_pos ht; grind)
  exact QReal.add_le_add
    (QReal.add_le_add (QReal.smul_le_smul_of_nonneg hcs hX) (QReal.smul_le_smul_of_nonneg hct hY))
    (QReal.le_refl _)

private theorem rat_sq_lt_sq {u v : Rat} (hu : 0 ≤ u) (huv : u < v) : u ^ 2 < v ^ 2 := by
  rw [Rat.pow_succ, Rat.pow_one, Rat.pow_succ, Rat.pow_one]
  have hv : 0 < v := by grind
  have h1 : u * u ≤ u * v := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt huv) hu
  have h2 : u * v < v * v := by
    have := rat_mul_pos (by grind : 0 < v - u) hv; grind
  grind

private theorem rat_le_of_pow8_le {u v : Rat} (hv : 0 ≤ v) (h : u ^ 8 ≤ v ^ 8) : u ≤ v := by
  by_cases hle : u ≤ v
  · exact hle
  · exfalso
    have h2 : v ^ 2 < u ^ 2 := rat_sq_lt_sq hv (by grind)
    have h4 : (v ^ 2) ^ 2 < (u ^ 2) ^ 2 := rat_sq_lt_sq (rat_pow_nonneg hv 2) h2
    have h8 : ((v ^ 2) ^ 2) ^ 2 < ((u ^ 2) ^ 2) ^ 2 := rat_sq_lt_sq (rat_pow_nonneg (rat_pow_nonneg hv 2) 2) h4
    have hv8 : ((v ^ 2) ^ 2) ^ 2 = v ^ 8 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hu8 : ((u ^ 2) ^ 2) ^ 2 = u ^ 8 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    rw [hv8, hu8] at h8; grind

private theorem rat_inv_le_of_le {u v : Rat} (hu : 0 < u) (huv : u ≤ v) : v⁻¹ ≤ u⁻¹ := by
  have hv : 0 < v := by grind
  have h1 := rat_mul_le_mul_of_nonneg_right huv (by have := rat_inv_pos hv; grind : 0 ≤ v⁻¹)
  rw [Rat.mul_inv_cancel _ (by grind)] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := rat_inv_pos hu; grind : 0 ≤ u⁻¹)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h2
  exact h2

private theorem rat_inv_mul_eq {u v : Rat} (hu : 0 < u) (hv : 0 < v) :
    (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  have h1 : (u * v) * (u⁻¹ * v⁻¹) = 1 := by
    calc _ = (u * u⁻¹) * (v * v⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
      _ = 1 := by grind
  have hne : u * v ≠ 0 := by have := rat_mul_pos hu hv; grind
  have h2 := congrArg (fun z => (u * v)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

private theorem rat_mul_pow (a b : Rat) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

private theorem rat_inv_pow {v : Rat} (hv : 0 < v) (n : Nat) : (v⁻¹) ^ n = (v ^ n)⁻¹ := by
  induction n with
  | zero => simp only [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ, ih, rat_inv_mul_eq (rat_pow_pos hv k) hv]

private theorem rat_pow_le_pow {u v : Rat} (hu : 0 ≤ u) (huv : u ≤ v) (n : Nat) : u ^ n ≤ v ^ n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right ih hu)
      (Rat.mul_le_mul_of_nonneg_left huv (rat_pow_nonneg (by grind) k))

private theorem qreal_smul_le_of_le {a b : Rat} {x : QReal} (hab : a ≤ b) (hx : 0 ≤ x) :
    a • x ≤ b • x := by
  have h := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ b - a) hx
  rw [QReal.smul_zero] at h
  have h1 := QReal.add_le_add (QReal.le_refl (a • x)) h
  rw [QReal.add_zero, ← QReal.add_smul, show a + (b - a) = b by grind] at h1
  exact h1

theorem gEnv2_base {p s t : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s) (ht : 0 < t) :
    QReal.ofRat ((1 / 4 : Rat) * min p (1 - p)) ≤ gEnv2 s t (QReal.ofRat (XRat p)) (Y0Rat p) := by
  let m : Rat := min p (1 - p)
  have hmin : m = if p ≤ 1 - p then p else 1 - p := rfl
  have hm0 : 0 ≤ m := by rw [hmin]; split <;> grind
  have hm_half : m ≤ 1 / 2 := by rw [hmin]; split <;> grind
  have hX : QReal.ofRat ((1 / 2 : Rat) * m) ≤ QReal.ofRat (XRat p) :=
    QReal.ofRat_le_ofRat.mpr (XRat_ge_half_min hp0 hp1)
  have hY : QReal.ofRat ((3 / 25 : Rat) * m) ≤ Y0Rat p :=
    QReal.le_trans
      (QReal.ofRat_le_ofRat.mpr (by have := XRat_ge_half_min hp0 hp1; grind))
      (Y0Rat_ge hp0 hp1)
  refine QReal.le_trans ?_ (gEnv2_mono hs ht hX hY)
  unfold gEnv2
  rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add, ← QReal.ofRat_add, QReal.ofRat_le_ofRat]
  let a : Rat := s⁻¹ * ((1 / 2 : Rat) * m)
  let b : Rat := t⁻¹ * ((3 / 25 : Rat) * m)
  let c : Rat := s ^ 3 * t ^ 4
  have ha : 0 ≤ a := rat_mul_nonneg (by have := rat_inv_pos hs; grind) (by grind)
  have hb : 0 ≤ b := rat_mul_nonneg (by have := rat_inv_pos ht; grind) (by grind)
  have hc : 0 ≤ c := rat_mul_nonneg (rat_pow_nonneg (by grind) 3) (rat_pow_nonneg (by grind) 4)
  have ham := amgm8_rat ha hb hc
  have hprod : a ^ 3 * b ^ 4 * c = (81 / 3125000 : Rat) * m ^ 7 := by
    dsimp only [a, b, c]
    rw [rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_mul_pow, rat_inv_pow hs 3, rat_inv_pow ht 4]
    have hs3 := Rat.inv_mul_cancel (s ^ 3) (by have := rat_pow_pos hs 3; grind)
    have ht4 := Rat.inv_mul_cancel (t ^ 4) (by have := rat_pow_pos ht 4; grind)
    have hconst : (1 / 2 : Rat) ^ 3 * (3 / 25 : Rat) ^ 4 = 81 / 3125000 := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hm7 : m ^ 3 * m ^ 4 = m ^ 7 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    calc _ = ((s ^ 3)⁻¹ * s ^ 3) * ((t ^ 4)⁻¹ * t ^ 4) * (((1 / 2 : Rat) ^ 3 * (3 / 25 : Rat) ^ 4) * (m ^ 3 * m ^ 4)) := by grind
      _ = 1 * 1 * ((81 / 3125000 : Rat) * m ^ 7) := by rw [hs3, ht4, hconst, hm7]
      _ = (81 / 3125000 : Rat) * m ^ 7 := by grind
  rw [hprod] at ham
  have h2m8 : (2 * m) ^ 8 ≤ (8 : Rat) ^ 8 * ((81 / 3125000 : Rat) * m ^ 7) := by
    rw [rat_mul_pow, Rat.pow_succ m 7]
    have h1 : (2 : Rat) ^ 8 * (m ^ 7 * m) ≤ (2 : Rat) ^ 8 * (m ^ 7 * (1 / 2)) :=
      Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hm_half (rat_pow_nonneg hm0 7)) (rat_pow_nonneg (by grind) 8)
    have hcoef : (2 : Rat) ^ 8 * (1 / 2) ≤ (8 : Rat) ^ 8 * (81 / 3125000) := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have h2 := rat_mul_le_mul_of_nonneg_right hcoef (rat_pow_nonneg hm0 7)
    calc (2 : Rat) ^ 8 * (m ^ 7 * m) ≤ (2 : Rat) ^ 8 * (m ^ 7 * (1 / 2)) := h1
      _ = ((2 : Rat) ^ 8 * (1 / 2)) * m ^ 7 := by grind
      _ ≤ ((8 : Rat) ^ 8 * (81 / 3125000)) * m ^ 7 := h2
      _ = (8 : Rat) ^ 8 * ((81 / 3125000 : Rat) * m ^ 7) := by grind
  have hlin : 2 * m ≤ 3 * a + 4 * b + c :=
    rat_le_of_pow8_le (by grind) (Rat.le_trans h2m8 ham)
  dsimp only [a, b, c] at hlin; grind

private theorem gEnv2_holder_const {s t w0 w1 v0 v1 : Rat}
    (hs : 0 < s) (ht : 0 < t)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hv0 : 0 < v0) (hv1 : 0 < v1)
    (hwt : (w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8) :
    (1 / 2 : Rat) *
      ((1 / 8 : Rat) * (s / (rhoIC * w0)) ^ 3 * (t / (rhoIC * v0)) ^ 4 +
       (1 / 8 : Rat) * (s / (rhoIC * w1)) ^ 3 * (t / (rhoIC * v1)) ^ 4) ≤
      rhoIC * ((1 / 8 : Rat) * s ^ 3 * t ^ 4) := by
  have hrho : 0 < rhoIC := by unfold rhoIC; grind
  have hterm : ∀ w v : Rat, 0 < w → 0 < v →
      (s / (rhoIC * w)) ^ 3 * (t / (rhoIC * v)) ^ 4 =
        s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹ * (w ^ 3 * v ^ 4)⁻¹ := fun w v hw hv => by
    rw [rat_div_pow 3 (rat_mul_pos hrho hw), rat_div_pow 4 (rat_mul_pos hrho hv),
        Rat.div_def, Rat.div_def, rat_mul_pow, rat_mul_pow,
        rat_inv_mul_eq (rat_pow_pos hrho 3) (rat_pow_pos hw 3),
        rat_inv_mul_eq (rat_pow_pos hrho 4) (rat_pow_pos hv 4),
        rat_inv_mul_eq (rat_pow_pos hw 3) (rat_pow_pos hv 4)]
    have hr7 : (rhoIC ^ 3)⁻¹ * (rhoIC ^ 4)⁻¹ = (rhoIC ^ 7)⁻¹ := by
      rw [← rat_inv_mul_eq (rat_pow_pos hrho 3) (rat_pow_pos hrho 4)]
      congr 1; simp only [Rat.pow_succ, Rat.pow_zero]; grind
    calc _ = s ^ 3 * t ^ 4 * ((rhoIC ^ 3)⁻¹ * (rhoIC ^ 4)⁻¹) * ((w ^ 3)⁻¹ * (v ^ 4)⁻¹) := by grind
      _ = s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹ * ((w ^ 3)⁻¹ * (v ^ 4)⁻¹) := by rw [hr7]
  rw [Rat.mul_assoc (1 / 8 : Rat), Rat.mul_assoc (1 / 8 : Rat),
      hterm w0 v0 hw0 hv0, hterm w1 v1 hw1 hv1]
  have hrho7 := rat_pow_pos hrho 7
  have hc : 0 ≤ (1 / 16 : Rat) * (s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹) :=
    rat_mul_nonneg (by grind)
      (rat_mul_nonneg (rat_mul_nonneg (rat_pow_nonneg (by grind) 3) (rat_pow_nonneg (by grind) 4))
        (by have := rat_inv_pos hrho7; grind))
  have hle := Rat.mul_le_mul_of_nonneg_left hwt hc
  have hkill : (rhoIC ^ 7)⁻¹ * rhoIC ^ 8 = rhoIC := by
    rw [Rat.pow_succ rhoIC 7, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
  have hL : (1 / 2 : Rat) *
      ((1 / 8 : Rat) * (s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹ * (w0 ^ 3 * v0 ^ 4)⁻¹) +
       (1 / 8 : Rat) * (s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹ * (w1 ^ 3 * v1 ^ 4)⁻¹)) =
      (1 / 16 : Rat) * (s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹) * ((w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹) := by grind
  have hR : (1 / 16 : Rat) * (s ^ 3 * t ^ 4 * (rhoIC ^ 7)⁻¹) * (2 * rhoIC ^ 8) =
      rhoIC * ((1 / 8 : Rat) * s ^ 3 * t ^ 4) := by
    calc _ = (1 / 8 : Rat) * s ^ 3 * t ^ 4 * ((rhoIC ^ 7)⁻¹ * rhoIC ^ 8) := by grind
      _ = (1 / 8 : Rat) * s ^ 3 * t ^ 4 * rhoIC := by rw [hkill]
      _ = rhoIC * ((1 / 8 : Rat) * s ^ 3 * t ^ 4) := by grind
  rw [hL, ← hR]; exact hle

private theorem holder_lin_part {c u w0 w1 : Rat} (hc : 0 ≤ c) (hu : 0 < u)
    {Z0 Z1 Z : QReal} (hZ : w0 • Z0 + w1 • Z1 ≤ (2 : Rat) • Z) :
    (1 / 2 : Rat) • ((c * (rhoIC * w0 * u⁻¹)) • Z0 + (c * (rhoIC * w1 * u⁻¹)) • Z1) ≤
      rhoIC • ((c * u⁻¹) • Z) := by
  have hrho : 0 < rhoIC := by unfold rhoIC; grind
  have hcoef : 0 ≤ (1 / 2 : Rat) * (c * rhoIC * u⁻¹) :=
    rat_mul_nonneg (by grind) (rat_mul_nonneg (rat_mul_nonneg hc (by grind)) (by have := rat_inv_pos hu; grind))
  have hsc := QReal.smul_le_smul_of_nonneg hcoef hZ
  simp only [QReal.smul_add, QReal.smul_smul] at hsc ⊢
  have e1 : (1 / 2 : Rat) * (c * (rhoIC * w0 * u⁻¹)) = (1 / 2 : Rat) * (c * rhoIC * u⁻¹) * w0 := by grind
  have e2 : (1 / 2 : Rat) * (c * (rhoIC * w1 * u⁻¹)) = (1 / 2 : Rat) * (c * rhoIC * u⁻¹) * w1 := by grind
  have e3 : rhoIC * (c * u⁻¹) = (1 / 2 : Rat) * (c * rhoIC * u⁻¹) * 2 := by grind
  rwa [e1, e2, e3]

theorem gEnv2_holder {s t w0 w1 v0 v1 : Rat}
    (hs : 0 < s) (ht : 0 < t)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hv0 : 0 < v0) (hv1 : 0 < v1)
    (hwt : (w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8)
    {X0 X1 X Y0 Y1 Y : QReal}
    (hX : w0 • X0 + w1 • X1 ≤ (2 : Rat) • X)
    (hY : v0 • Y0 + v1 • Y1 ≤ (2 : Rat) • Y) :
    (1 / 2 : Rat) • (gEnv2 (s / (rhoIC * w0)) (t / (rhoIC * v0)) X0 Y0 +
                      gEnv2 (s / (rhoIC * w1)) (t / (rhoIC * v1)) X1 Y1) ≤
      rhoIC • gEnv2 s t X Y := by
  have hrho : 0 < rhoIC := by unfold rhoIC; grind
  have hinv_div_mul : ∀ u v : Rat, 0 < u → 0 < v → (u / v)⁻¹ = v * u⁻¹ := fun u v hu hv => by
    rw [rat_inv_div hu hv, Rat.div_def]
  unfold gEnv2
  rw [hinv_div_mul s (rhoIC * w0) hs (rat_mul_pos hrho hw0),
      hinv_div_mul s (rhoIC * w1) hs (rat_mul_pos hrho hw1),
      hinv_div_mul t (rhoIC * v0) ht (rat_mul_pos hrho hv0),
      hinv_div_mul t (rhoIC * v1) ht (rat_mul_pos hrho hv1)]
  have hpartX := holder_lin_part (c := 3 / 8) (by grind) hs hX
  have hpartY := holder_lin_part (c := 4 / 8) (by grind) ht hY
  have hpartC : (1 / 2 : Rat) •
      (QReal.ofRat ((1 / 8 : Rat) * (s / (rhoIC * w0)) ^ 3 * (t / (rhoIC * v0)) ^ 4) +
       QReal.ofRat ((1 / 8 : Rat) * (s / (rhoIC * w1)) ^ 3 * (t / (rhoIC * v1)) ^ 4)) ≤
      rhoIC • QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) := by
    rw [← QReal.ofRat_add, ← qreal_ofRat_mul, ← qreal_ofRat_mul, QReal.ofRat_le_ofRat]
    exact gEnv2_holder_const hs ht hw0 hw1 hv0 hv1 hwt
  have hsum := QReal.add_le_add (QReal.add_le_add hpartX hpartY) hpartC
  rw [← QReal.smul_add, ← QReal.smul_add, ← QReal.smul_add, ← QReal.smul_add] at hsum
  have hre : ∀ a1 b1 c1 a2 b2 c2 : QReal,
      (a1 + b1 + c1) + (a2 + b2 + c2) = (a1 + a2) + (b1 + b2) + (c1 + c2) := fun _ _ _ _ _ _ => by ac_rfl
  rwa [hre]

private theorem gEnv2_add_slack_le {s t s_cap t_eta : Rat}
    (hs : 0 < s) (ht : 0 < t) (hs_cap : 0 < s_cap) (ht_eta : 0 < t_eta)
    (hlt : ¬t_eta ≤ t) (hsc : s ≤ s_cap) {X Y δ : QReal} (hY0 : 0 ≤ Y) :
    gEnv2 s t_eta X (Y + δ) ≤
      gEnv2 s t X Y + QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
        ((1 / 2 : Rat) * t_eta⁻¹) • δ := by
  have hsc_inv : 0 < s_cap⁻¹ := rat_inv_pos hs_cap
  have hst_nn : 0 ≤ (1 / 8 : Rat) * s ^ 3 * t ^ 4 :=
    rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_pow_nonneg (by grind) 3)) (rat_pow_nonneg (by grind) 4)
  have hY_le : ((4 / 8 : Rat) * t_eta⁻¹) • Y ≤ ((4 / 8 : Rat) * t⁻¹) • Y :=
    qreal_smul_le_of_le (by have := rat_inv_le_of_le ht (by grind : t ≤ t_eta); grind) hY0
  have hδ_eq : ((4 / 8 : Rat) * t_eta⁻¹) • δ = ((1 / 2 : Rat) * t_eta⁻¹) • δ := by congr 1; grind
  unfold gEnv2; rw [QReal.smul_add, hδ_eq]
  have hC_le : QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t_eta ^ 4) ≤
      QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) +
      QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) := by
    rw [← QReal.ofRat_add, QReal.ofRat_le_ofRat]
    have hmul := rat_mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (rat_pow_le_pow (by grind) hsc 3) (by grind : (0 : Rat) ≤ 1 / 8))
      (rat_pow_nonneg (by grind : 0 ≤ t_eta) 4)
    grind
  have hsum := QReal.add_le_add (QReal.add_le_add (QReal.le_refl (((3 / 8 : Rat) * s⁻¹) • X)) hY_le)
    (QReal.add_le_add hC_le (QReal.le_refl (((1 / 2 : Rat) * t_eta⁻¹) • δ)))
  have hreL : ((3 / 8 : Rat) * s⁻¹) • X + (((4 / 8 : Rat) * t_eta⁻¹) • Y + ((1 / 2 : Rat) * t_eta⁻¹) • δ) +
      QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t_eta ^ 4) =
      (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t_eta⁻¹) • Y) +
      (QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t_eta ^ 4) + ((1 / 2 : Rat) * t_eta⁻¹) • δ) := by ac_rfl
  have hreR : (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y) +
      ((QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) +
        QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4)) +
       ((1 / 2 : Rat) * t_eta⁻¹) • δ) =
      (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y + QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4)) +
      QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
      ((1 / 2 : Rat) * t_eta⁻¹) • δ := by ac_rfl
  rw [hreL]; rwa [hreR] at hsum

private theorem gEnv2_add_slack_gt {s t s_cap t_eta : Rat}
    (hs : 0 < s) (ht : 0 < t) (hs_cap : 0 < s_cap)
    (hlt : ¬t_eta ≤ t) {X Y δ : QReal} (hX0 : 0 ≤ X) (hX1 : X ≤ QReal.ofRat 1) (hY0 : 0 ≤ Y) :
    gEnv2 s_cap t_eta X (Y + δ) ≤
      gEnv2 s t X Y + QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
        ((1 / 2 : Rat) * t_eta⁻¹) • δ := by
  have hsc_inv : 0 < s_cap⁻¹ := rat_inv_pos hs_cap
  have hs_inv : 0 < s⁻¹ := rat_inv_pos hs
  have hst_nn : 0 ≤ (1 / 8 : Rat) * s ^ 3 * t ^ 4 :=
    rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_pow_nonneg (by grind) 3)) (rat_pow_nonneg (by grind) 4)
  have hY_le : ((4 / 8 : Rat) * t_eta⁻¹) • Y ≤ ((4 / 8 : Rat) * t⁻¹) • Y :=
    qreal_smul_le_of_le (by have := rat_inv_le_of_le ht (by grind : t ≤ t_eta); grind) hY0
  have hδ_eq : ((4 / 8 : Rat) * t_eta⁻¹) • δ = ((1 / 2 : Rat) * t_eta⁻¹) • δ := by congr 1; grind
  unfold gEnv2; rw [QReal.smul_add, hδ_eq]
  have hX_le : ((3 / 8 : Rat) * s_cap⁻¹) • X ≤
      ((3 / 8 : Rat) * s⁻¹) • X + QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹) := by
    have h1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (3 / 8 : Rat) * s_cap⁻¹) hX1
    rw [← qreal_ofRat_mul, Rat.mul_one] at h1
    have h2 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (3 / 8 : Rat) * s⁻¹) hX0
    rw [QReal.smul_zero] at h2
    simpa only [QReal.zero_add] using QReal.add_le_add h2 h1
  have hC_le : QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) ≤
      QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) + QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) := by
    rw [← QReal.ofRat_add, QReal.ofRat_le_ofRat]; grind
  have hsum := QReal.add_le_add (QReal.add_le_add hX_le hY_le)
    (QReal.add_le_add hC_le (QReal.le_refl (((1 / 2 : Rat) * t_eta⁻¹) • δ)))
  have hreL : ((3 / 8 : Rat) * s_cap⁻¹) • X + (((4 / 8 : Rat) * t_eta⁻¹) • Y + ((1 / 2 : Rat) * t_eta⁻¹) • δ) +
      QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) =
      (((3 / 8 : Rat) * s_cap⁻¹) • X + ((4 / 8 : Rat) * t_eta⁻¹) • Y) +
      (QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) + ((1 / 2 : Rat) * t_eta⁻¹) • δ) := by ac_rfl
  have hreR : (((3 / 8 : Rat) * s⁻¹) • X + QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹) + ((4 / 8 : Rat) * t⁻¹) • Y) +
      ((QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) + QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4)) +
       ((1 / 2 : Rat) * t_eta⁻¹) • δ) =
      (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y + QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4)) +
      (QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹) + QReal.ofRat ((1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4)) +
      ((1 / 2 : Rat) * t_eta⁻¹) • δ := by ac_rfl
  rw [hreL]; rw [hreR, ← QReal.ofRat_add] at hsum; exact hsum

theorem gEnv2_add_slack {s t s_cap t_eta : Rat}
    (hs : 0 < s) (ht : 0 < t) (hs_cap : 0 < s_cap) (ht_eta : 0 < t_eta)
    {X Y δ : QReal} (hX0 : 0 ≤ X) (hX1 : X ≤ QReal.ofRat 1) (hY0 : 0 ≤ Y) (hδ0 : 0 ≤ δ) :
    ∃ s' t' : Rat, 0 < s' ∧ 0 < t' ∧
      gEnv2 s' t' X (Y + δ) ≤
        gEnv2 s t X Y +
          QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
          ((1 / 2 : Rat) * t_eta⁻¹) • δ := by
  by_cases hge : t_eta ≤ t
  · refine ⟨s, t, hs, ht, ?_⟩
    unfold gEnv2; rw [QReal.smul_add]
    have hδ_le : ((4 / 8 : Rat) * t⁻¹) • δ ≤ ((1 / 2 : Rat) * t_eta⁻¹) • δ :=
      qreal_smul_le_of_le (by have := rat_inv_le_of_le ht_eta hge; grind) hδ0
    have hC_nn : (0 : QReal) ≤ QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) := by
      have hsc_inv : 0 < s_cap⁻¹ := rat_inv_pos hs_cap
      have hcap_nn : 0 ≤ (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4 :=
        rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_pow_nonneg (by grind) 3)) (rat_pow_nonneg (by grind) 4)
      exact QReal.ofRat_le_ofRat.mpr (by grind)
    have hsum := QReal.add_le_add (QReal.add_le_add (QReal.le_refl
      (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y + QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4))) hC_nn) hδ_le
    rw [QReal.add_zero] at hsum
    have hre : ((3 / 8 : Rat) * s⁻¹) • X + (((4 / 8 : Rat) * t⁻¹) • Y + ((4 / 8 : Rat) * t⁻¹) • δ) +
        QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4) =
        (((3 / 8 : Rat) * s⁻¹) • X + ((4 / 8 : Rat) * t⁻¹) • Y +
        QReal.ofRat ((1 / 8 : Rat) * s ^ 3 * t ^ 4)) + ((4 / 8 : Rat) * t⁻¹) • δ := by ac_rfl
    rwa [hre]
  · by_cases hsc : s ≤ s_cap
    · exact ⟨s, t_eta, hs, ht_eta, gEnv2_add_slack_le hs ht hs_cap ht_eta hge hsc hY0⟩
    · exact ⟨s_cap, t_eta, hs_cap, ht_eta, gEnv2_add_slack_gt hs ht hs_cap hge hX0 hX1 hY0⟩

end ImageCollisionEnv

end
