module

public import SubtreeBudgetDual
public import SubtreeBudgetTree

/-!
# `SubtreeBudgetEnv`: Entropy Subadditivity and Variational Potential Envelope `gEnv`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves `IRat_nonneg`, `subtreeCharge_nonneg`, and the variational upper envelope
`gEnv t x = (9/10) t⁻¹ x + (1/10) t^9` (base, monotonicity, max-additivity, and Hölder step).
-/

@[expose] public section

namespace SubtreeBudgetEnv

open DarbouxLog SubtreeBudgetLog SubtreeBudgetDual SubtreeBudgetWords SubtreeBudgetSplit SubtreeBudgetTree

theorem IRat_nonneg {p d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) : (0 : QReal) ≤ IRat p d := by
  unfold IRat
  rw [qreal_sub_nonneg_iff]
  by_cases hpz : p = 0
  · subst hpz
    have hd : d = 0 := by grind
    subst hd; unfold HRat JRat
    simp only [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat) + 0 = 0 by grind,
               show (1 : Rat) - 0 = 1 by grind, hRat_zero, hRat_one,
               QReal.add_zero, QReal.smul_zero]
    exact QReal.le_refl 0
  by_cases hpo : p = 1
  · subst hpo
    have hd : d = 0 := by grind
    subst hd; unfold HRat JRat
    simp only [show (1 : Rat) - 0 = 1 by grind, show (1 : Rat) + 0 = 1 by grind,
               show (1 : Rat) - 1 = 0 by grind, hRat_zero, hRat_one,
               QReal.add_zero, QReal.smul_zero]
    exact QReal.le_refl 0
  have hp_pos : 0 < p := by grind
  have hq_pos : 0 < 1 - p := by grind
  have h1 := hRat_tangent (x := p - d) (c := p * p) (by grind) (rat_mul_pos hp_pos hp_pos)
  have h2 := hRat_tangent (x := d) (c := p * (1 - p)) hd0 (rat_mul_pos hp_pos hq_pos)
  have h3 := hRat_tangent (x := 1 - (p + d)) (c := (1 - p) * (1 - p)) (by grind) (rat_mul_pos hq_pos hq_pos)
  rw [ln_mul hp_pos hp_pos] at h1
  rw [ln_mul hp_pos hq_pos] at h2
  rw [ln_mul hq_pos hq_pos] at h3
  have h2' := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) h2
  have hsum := QReal.add_le_add (QReal.add_le_add h1 h2') h3
  have hrhs :
      ((p - d) • (-(ln p + ln p) - QReal.ofRat 1) + QReal.ofRat (p * p)) +
      (2 : Rat) • (d • (-(ln p + ln (1 - p)) - QReal.ofRat 1) + QReal.ofRat (p * (1 - p))) +
      ((1 - (p + d)) • (-(ln (1 - p) + ln (1 - p)) - QReal.ofRat 1) + QReal.ofRat ((1 - p) * (1 - p))) =
      (2 : Rat) • HRat p := by
    unfold HRat hRat; simp only [hp_pos, hq_pos, ↓reduceIte]
    simp only [QReal.smul_add, QReal.smul_neg, QReal.smul_smul,
               QReal.neg_add, QReal.sub_eq_add_neg, ← qreal_ofRat_mul, ← QReal.ofRat_neg]
    have hl1 : -((p - d) • ln p) + -((p - d) • ln p) + -((2 * d) • ln p) = (2 * -p) • ln p := by
      simp only [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
    have hl2 : -((2 * d) • ln (1 - p)) + -((1 - (p + d)) • ln (1 - p)) + -((1 - (p + d)) • ln (1 - p)) =
        (2 * -(1 - p)) • ln (1 - p) := by
      simp only [← QReal.neg_smul, ← QReal.add_smul]; congr 1; grind
    have hc : QReal.ofRat ((p - d) * -1) + QReal.ofRat (p * p) +
        QReal.ofRat (2 * (d * -1)) + QReal.ofRat (2 * (p * (1 - p))) +
        QReal.ofRat ((1 - (p + d)) * -1) + QReal.ofRat ((1 - p) * (1 - p)) = 0 := by
      simp only [← QReal.ofRat_add]
      change QReal.ofRat _ = QReal.ofRat 0; congr 1; grind
    calc _ = (-((p - d) • ln p) + -((p - d) • ln p) + -((2 * d) • ln p)) +
             (-((2 * d) • ln (1 - p)) + -((1 - (p + d)) • ln (1 - p)) + -((1 - (p + d)) • ln (1 - p))) +
             (QReal.ofRat ((p - d) * -1) + QReal.ofRat (p * p) +
              QReal.ofRat (2 * (d * -1)) + QReal.ofRat (2 * (p * (1 - p))) +
              QReal.ofRat ((1 - (p + d)) * -1) + QReal.ofRat ((1 - p) * (1 - p))) := by ac_rfl
      _ = (2 * -p) • ln p + (2 * -(1 - p)) • ln (1 - p) + 0 := by rw [hl1, hl2, hc]
      _ = (2 * -p) • ln p + (2 * -(1 - p)) • ln (1 - p) := QReal.add_zero _
  rw [hrhs] at hsum
  have hhalf := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) hsum
  rw [QReal.smul_smul, show (1 / 2 : Rat) * 2 = 1 by grind, QReal.one_smul] at hhalf
  exact hhalf

theorem subtreeCharge_nonneg {d m : Nat} (hm : 0 < m) {T : Tree d m} (hT : ValidTree T)
    (x : Fin (width d m) → Bool) : (0 : QReal) ≤ subtreeCharge T x := by
  induction T with
  | leaf _ => unfold subtreeCharge; exact QReal.le_refl 0
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    simp only [subtreeCharge]
    let y : Fin (2 * width k m) → Bool := x ∘ π
    have hn_pos : (0 : Rat) < ((2 * width k m : Nat) : Rat) :=
      rat_natCast_pos (by have := width_pos (d := k) hm; omega)
    have hwy : weight y = weight x := weight_comp_perm hπ x
    have hb := weight_leftHalf_bounds y; rw [hwy] at hb
    have hk_le : weight x ≤ 2 * width k m := weight_le _ x
    have hp0 : (0 : Rat) ≤ (weight x : Rat) / ((2 * width k m : Nat) : Rat) :=
      rat_div_nonneg (rat_natCast_nonneg _) hn_pos
    have hp1 : (weight x : Rat) / ((2 * width k m : Nat) : Rat) ≤ 1 := by
      rw [rat_div_le_iff hn_pos]; have := Rat.natCast_le_natCast.mpr hk_le; grind
    have hd0 : (0 : Rat) ≤ ((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * width k m : Nat) : Rat) :=
      rat_div_nonneg (rat_natCast_nonneg _) hn_pos
    have hdp : ((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * width k m : Nat) : Rat) ≤
        (weight x : Rat) / ((2 * width k m : Nat) : Rat) :=
      rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr (by omega)) hn_pos
    have hd1 : (weight x : Rat) / ((2 * width k m : Nat) : Rat) +
        ((weight x - 2 * weight (leftHalf y) : Nat) : Rat) / ((2 * width k m : Nat) : Rat) ≤ 1 := by
      rw [rat_div_add_div, rat_div_le_iff hn_pos, ← Rat.natCast_add]
      have := Rat.natCast_le_natCast.mpr (by omega : weight x + (weight x - 2 * weight (leftHalf y)) ≤ 2 * width k m)
      grind
    have hI := IRat_nonneg hp0 hp1 hd0 hdp hd1
    have h0 := ih0 hm ht0 (leftHalf y)
    have h1 := ih1 hm ht1 (rightHalf y)
    have hch := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2)
      (by simpa only [QReal.add_zero] using QReal.add_le_add h0 h1)
    rw [QReal.smul_zero] at hch
    simpa only [QReal.add_zero] using QReal.add_le_add hI hch

/-- Variational upper envelope for `x ^ (9/10)`: `gEnv t x = (9/10) t⁻¹ x + (1/10) t^9`. -/
def gEnv (t : Rat) (x : QReal) : QReal :=
  ((9 / 10 : Rat) * t⁻¹) • x + QReal.ofRat ((1 / 10 : Rat) * t ^ 9)

theorem gEnv_mono {t : Rat} (ht : 0 < t) {x y : QReal} (hxy : x ≤ y) : gEnv t x ≤ gEnv t y := by
  unfold gEnv
  have hc : 0 ≤ (9 / 10 : Rat) * t⁻¹ := rat_mul_nonneg (by grind) (by have := rat_inv_pos ht; grind)
  exact QReal.add_le_add (QReal.smul_le_smul_of_nonneg hc hxy) (QReal.le_refl _)

theorem gEnv_base {p t : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    QReal.ofRat (min p (1 - p)) ≤ gEnv t (GRat p) := by
  have hmin : min p (1 - p) = if p ≤ 1 - p then p else 1 - p := rfl
  have hm0 : 0 ≤ min p (1 - p) := by rw [hmin]; split <;> grind
  have hm1 : min p (1 - p) ≤ 1 := by rw [hmin]; split <;> grind
  have hm_le_2p : min p (1 - p) ≤ 2 * p * (1 - p) := by
    rw [hmin]; split
    · have := rat_mul_nonneg hp0 (by grind : 0 ≤ 1 - 2 * p); grind
    · have := rat_mul_nonneg (by grind : 0 ≤ 1 - p) (by grind : 0 ≤ 2 * p - 1); grind
  have hH0 : (0 : QReal) ≤ HRat p := by
    unfold HRat
    simpa only [QReal.add_zero] using QReal.add_le_add (hRat_nonneg hp0 hp1) (hRat_nonneg (by grind) (by grind))
  have hm_le_G : QReal.ofRat (min p (1 - p)) ≤ GRat p := by
    unfold GRat
    have h1 := QReal.add_le_add hH0 (QReal.ofRat_le_ofRat.mpr hm_le_2p)
    rwa [QReal.zero_add] at h1
  refine QReal.le_trans ?_ (gEnv_mono ht hm_le_G)
  unfold gEnv; rw [← qreal_ofRat_mul, ← QReal.ofRat_add, QReal.ofRat_le_ofRat]
  have ht10 : 10 * t - 9 ≤ t ^ 10 := by
    have hfac : t ^ 10 - 10 * t + 9 =
        (t - 1) * (t - 1) * (t ^ 8 + 2 * t ^ 7 + 3 * t ^ 6 + 4 * t ^ 5 + 5 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + 8 * t + 9) := by
      simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hsq : 0 ≤ (t - 1) * (t - 1) := by
      by_cases h : 0 ≤ t - 1
      · exact rat_mul_nonneg h h
      · have := rat_mul_nonneg (by grind : 0 ≤ -(t - 1)) (by grind : 0 ≤ -(t - 1)); grind
    have hpoly : 0 ≤ t ^ 8 + 2 * t ^ 7 + 3 * t ^ 6 + 4 * t ^ 5 + 5 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + 8 * t + 9 := by
      have p8 := rat_pow_nonneg (by grind : 0 ≤ t) 8; have p7 := rat_pow_nonneg (by grind : 0 ≤ t) 7
      have p6 := rat_pow_nonneg (by grind : 0 ≤ t) 6; have p5 := rat_pow_nonneg (by grind : 0 ≤ t) 5
      have p4 := rat_pow_nonneg (by grind : 0 ≤ t) 4; have p3 := rat_pow_nonneg (by grind : 0 ≤ t) 3
      have p2 := rat_pow_nonneg (by grind : 0 ≤ t) 2; grind
    have := rat_mul_nonneg hsq hpoly; grind
  have hmul : (10 * t - 9) * min p (1 - p) ≤ t ^ 9 * t := by
    rw [← Rat.pow_succ]
    by_cases h : 0 ≤ 10 * t - 9
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hm1 h) (by grind)
    · have := rat_mul_nonneg (by grind : 0 ≤ -(10 * t - 9)) hm0
      have := rat_pow_nonneg (by grind : 0 ≤ t) 10; grind
  have hinv := rat_mul_le_mul_of_nonneg_right hmul (by have := rat_inv_pos ht; grind : 0 ≤ (1 / 10 : Rat) * t⁻¹)
  have hL : (10 * t - 9) * min p (1 - p) * ((1 / 10 : Rat) * t⁻¹) =
      min p (1 - p) - (9 / 10 : Rat) * t⁻¹ * min p (1 - p) := by
    have htk := Rat.mul_inv_cancel t (by grind)
    calc _ = (t * t⁻¹) * min p (1 - p) - (9 / 10 : Rat) * t⁻¹ * min p (1 - p) := by grind
      _ = 1 * min p (1 - p) - (9 / 10 : Rat) * t⁻¹ * min p (1 - p) := by rw [htk]
      _ = _ := by grind
  have hR : t ^ 9 * t * ((1 / 10 : Rat) * t⁻¹) = (1 / 10 : Rat) * t ^ 9 := by
    have htk := Rat.mul_inv_cancel t (by grind)
    calc _ = (1 / 10 : Rat) * t ^ 9 * (t * t⁻¹) := by grind
      _ = (1 / 10 : Rat) * t ^ 9 * 1 := by rw [htk]
      _ = _ := by grind
  rw [hL, hR] at hinv; grind

private theorem qreal_smul_le_of_le {a b : Rat} {x : QReal} (hab : a ≤ b) (hx : 0 ≤ x) :
    a • x ≤ b • x := by
  have h := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ b - a) hx
  rw [QReal.smul_zero] at h
  have h1 := QReal.add_le_add (QReal.le_refl (a • x)) h
  rw [QReal.add_zero, ← QReal.add_smul, show a + (b - a) = b by grind] at h1
  exact h1

theorem gEnv_max_add {t1 t2 : Rat} (ht1 : 0 < t1) (ht2 : 0 < t2)
    {x δ : QReal} (hx : 0 ≤ x) (hδ : 0 ≤ δ) :
    gEnv (max t1 t2) (x + δ) ≤ gEnv t1 x + gEnv t2 δ := by
  have hmax : max t1 t2 = if t1 ≤ t2 then t2 else t1 := rfl
  have hinv_le : ∀ u v : Rat, 0 < u → u ≤ v → v⁻¹ ≤ u⁻¹ := fun u v hu huv => by
    have hv : 0 < v := by grind
    have h1 := rat_mul_le_mul_of_nonneg_right huv (by have := rat_inv_pos hv; grind : 0 ≤ v⁻¹)
    rw [Rat.mul_inv_cancel _ (by grind)] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := rat_inv_pos hu; grind : 0 ≤ u⁻¹)
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h2
    exact h2
  have h1 : (max t1 t2)⁻¹ ≤ t1⁻¹ := hinv_le t1 (max t1 t2) ht1 (by rw [hmax]; split <;> grind)
  have h2 : (max t1 t2)⁻¹ ≤ t2⁻¹ := hinv_le t2 (max t1 t2) ht2 (by rw [hmax]; split <;> grind)
  have hpow : (max t1 t2) ^ 9 ≤ t1 ^ 9 + t2 ^ 9 := by
    have p1 := rat_pow_nonneg (by grind : 0 ≤ t1) 9
    have p2 := rat_pow_nonneg (by grind : 0 ≤ t2) 9
    rw [hmax]; split <;> grind
  unfold gEnv; rw [QReal.smul_add]
  have sx := qreal_smul_le_of_le (by grind : (9 / 10 : Rat) * (max t1 t2)⁻¹ ≤ (9 / 10 : Rat) * t1⁻¹) hx
  have sδ := qreal_smul_le_of_le (by grind : (9 / 10 : Rat) * (max t1 t2)⁻¹ ≤ (9 / 10 : Rat) * t2⁻¹) hδ
  have sc : QReal.ofRat ((1 / 10 : Rat) * (max t1 t2) ^ 9) ≤
      QReal.ofRat ((1 / 10 : Rat) * t1 ^ 9) + QReal.ofRat ((1 / 10 : Rat) * t2 ^ 9) := by
    rw [← QReal.ofRat_add, QReal.ofRat_le_ofRat]; grind
  have hsum := QReal.add_le_add (QReal.add_le_add sx sδ) sc
  have hre : ((9 / 10 : Rat) * t1⁻¹) • x + ((9 / 10 : Rat) * t2⁻¹) • δ +
      (QReal.ofRat ((1 / 10 : Rat) * t1 ^ 9) + QReal.ofRat ((1 / 10 : Rat) * t2 ^ 9)) =
      (((9 / 10 : Rat) * t1⁻¹) • x + QReal.ofRat ((1 / 10 : Rat) * t1 ^ 9)) +
      (((9 / 10 : Rat) * t2⁻¹) • δ + QReal.ofRat ((1 / 10 : Rat) * t2 ^ 9)) := by ac_rfl
  rwa [hre] at hsum

private theorem rat_div_pow_9 {u v : Rat} (hv : 0 < v) : (u / v) ^ 9 = u ^ 9 * (v ^ 9)⁻¹ := by
  have hv0 : v ≠ 0 := by grind
  have hinv_pow : ∀ n : Nat, (v⁻¹) ^ n = (v ^ n)⁻¹ := by
    intro n; induction n with
    | zero => simp only [Rat.pow_zero]; grind
    | succ k ih =>
      rw [Rat.pow_succ, Rat.pow_succ, ih]
      have hvk : 0 < v ^ k := rat_pow_pos hv k
      have h1 : (v ^ k * v) * ((v ^ k)⁻¹ * v⁻¹) = 1 := by
        calc _ = (v ^ k * (v ^ k)⁻¹) * (v * v⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ hv0]
          _ = 1 := by grind
      have hne : v ^ k * v ≠ 0 := by have := rat_mul_pos hvk hv; grind
      have h2 := congrArg (fun z => (v ^ k * v)⁻¹ * z) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2
  have hmul_pow : ∀ (a b : Rat) (n : Nat), (a * b) ^ n = a ^ n * b ^ n := by
    intro a b n; induction n with
    | zero => simp only [Rat.pow_zero]; grind
    | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind
  rw [Rat.div_def, hmul_pow, hinv_pow]

theorem gEnv_holder {a b t : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (hwt : ((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹ ≤ 2 * rho ^ 10)
    {x y Z : QReal} (hlin : (1 + a) • x + (1 + b) • y ≤ (2 : Rat) • Z) :
    (1 / 2 : Rat) • (gEnv (t / (rho * (1 + a))) x + gEnv (t / (rho * (1 + b))) y) ≤
      rho • gEnv t Z := by
  have hrho : 0 < rho := by unfold rho; grind
  have h1a : 0 < 1 + a := by grind
  have h1b : 0 < 1 + b := by grind
  have hinv_div : ∀ u v : Rat, 0 < u → 0 < v → (u / v)⁻¹ = v * u⁻¹ := fun u v hu hv => by
    have h1 : (u / v) * (v * u⁻¹) = 1 := by
      rw [Rat.div_def]
      calc _ = (u * u⁻¹) * (v⁻¹ * v) := by grind
        _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.inv_mul_cancel _ (by grind)]
        _ = 1 := by grind
    have hne : u / v ≠ 0 := by have := rat_div_pos hu hv; grind
    have h2 := congrArg (fun z => (u / v)⁻¹ * z) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
    exact h2.symm
  unfold gEnv
  rw [hinv_div t (rho * (1 + a)) ht (rat_mul_pos hrho h1a),
      hinv_div t (rho * (1 + b)) ht (rat_mul_pos hrho h1b),
      rat_div_pow_9 (rat_mul_pos hrho h1a), rat_div_pow_9 (rat_mul_pos hrho h1b)]
  have hpart1 : (1 / 2 : Rat) •
      ((((9 / 10 : Rat) * (rho * (1 + a) * t⁻¹)) • x) + (((9 / 10 : Rat) * (rho * (1 + b) * t⁻¹)) • y)) ≤
      rho • (((9 / 10 : Rat) * t⁻¹) • Z) := by
    have hcoef_nn : 0 ≤ (1 / 2 : Rat) * ((9 / 10 : Rat) * rho * t⁻¹) :=
      rat_mul_nonneg (by grind) (rat_mul_nonneg (rat_mul_nonneg (by grind) (by grind)) (by have := rat_inv_pos ht; grind))
    have hsc := QReal.smul_le_smul_of_nonneg hcoef_nn hlin
    rw [QReal.smul_add, QReal.smul_smul, QReal.smul_smul, QReal.smul_smul] at hsc
    rw [QReal.smul_add, QReal.smul_smul, QReal.smul_smul, QReal.smul_smul]
    have e1 : (1 / 2 : Rat) * ((9 / 10 : Rat) * (rho * (1 + a) * t⁻¹)) =
        (1 / 2 : Rat) * ((9 / 10 : Rat) * rho * t⁻¹) * (1 + a) := by grind
    have e2 : (1 / 2 : Rat) * ((9 / 10 : Rat) * (rho * (1 + b) * t⁻¹)) =
        (1 / 2 : Rat) * ((9 / 10 : Rat) * rho * t⁻¹) * (1 + b) := by grind
    have e3 : rho * ((9 / 10 : Rat) * t⁻¹) = (1 / 2 : Rat) * ((9 / 10 : Rat) * rho * t⁻¹) * 2 := by grind
    rwa [e1, e2, e3]
  have hpart2 : (1 / 2 : Rat) •
      (QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + a)) ^ 9)⁻¹)) +
       QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + b)) ^ 9)⁻¹))) ≤
      rho • QReal.ofRat ((1 / 10 : Rat) * t ^ 9) := by
    rw [← QReal.ofRat_add, ← qreal_ofRat_mul, ← qreal_ofRat_mul, QReal.ofRat_le_ofRat]
    have hmul_pow : ∀ u v : Rat, 0 < u → 0 < v → ((u * v) ^ 9)⁻¹ = (u ^ 9)⁻¹ * (v ^ 9)⁻¹ := by
      intro u v hu hv
      have hp : (u * v) ^ 9 = u ^ 9 * v ^ 9 := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      rw [hp]
      have h1 : (u ^ 9 * v ^ 9) * ((u ^ 9)⁻¹ * (v ^ 9)⁻¹) = 1 := by
        have hu9 := rat_pow_pos hu 9; have hv9 := rat_pow_pos hv 9
        calc _ = (u ^ 9 * (u ^ 9)⁻¹) * (v ^ 9 * (v ^ 9)⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
          _ = 1 := by grind
      have hne : u ^ 9 * v ^ 9 ≠ 0 := by have := rat_mul_pos (rat_pow_pos hu 9) (rat_pow_pos hv 9); grind
      have h2 := congrArg (fun z => (u ^ 9 * v ^ 9)⁻¹ * z) h1
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [hmul_pow rho (1 + a) hrho h1a, hmul_pow rho (1 + b) hrho h1b]
    have hrho9 := rat_pow_pos hrho 9
    have hc : 0 ≤ (1 / 20 : Rat) * t ^ 9 * (rho ^ 9)⁻¹ :=
      rat_mul_nonneg (rat_mul_nonneg (by grind) (rat_pow_nonneg (by grind) 9)) (by have := rat_inv_pos hrho9; grind)
    have hle := Rat.mul_le_mul_of_nonneg_left hwt hc
    have hkill : (rho ^ 9)⁻¹ * rho ^ 10 = rho := by
      rw [Rat.pow_succ rho 9, ← Rat.mul_assoc,
          Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
    have hL : (1 / 2 : Rat) * ((1 / 10 : Rat) * (t ^ 9 * ((rho ^ 9)⁻¹ * ((1 + a) ^ 9)⁻¹)) +
        (1 / 10 : Rat) * (t ^ 9 * ((rho ^ 9)⁻¹ * ((1 + b) ^ 9)⁻¹))) =
        (1 / 20 : Rat) * t ^ 9 * (rho ^ 9)⁻¹ * (((1 + a) ^ 9)⁻¹ + ((1 + b) ^ 9)⁻¹) := by grind
    have hR : (1 / 20 : Rat) * t ^ 9 * (rho ^ 9)⁻¹ * (2 * rho ^ 10) = rho * ((1 / 10 : Rat) * t ^ 9) := by
      calc _ = (1 / 10 : Rat) * t ^ 9 * ((rho ^ 9)⁻¹ * rho ^ 10) := by grind
        _ = (1 / 10 : Rat) * t ^ 9 * rho := by rw [hkill]
        _ = rho * ((1 / 10 : Rat) * t ^ 9) := by grind
    rw [hL, ← hR]; exact hle
  have hsum := QReal.add_le_add hpart1 hpart2
  rw [← QReal.smul_add, ← QReal.smul_add] at hsum
  have hre : (((9 / 10 : Rat) * (rho * (1 + a) * t⁻¹)) • x + QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + a)) ^ 9)⁻¹))) +
      (((9 / 10 : Rat) * (rho * (1 + b) * t⁻¹)) • y + QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + b)) ^ 9)⁻¹))) =
      (((9 / 10 : Rat) * (rho * (1 + a) * t⁻¹)) • x + ((9 / 10 : Rat) * (rho * (1 + b) * t⁻¹)) • y) +
      (QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + a)) ^ 9)⁻¹)) +
       QReal.ofRat ((1 / 10 : Rat) * (t ^ 9 * ((rho * (1 + b)) ^ 9)⁻¹))) := by ac_rfl
  rwa [hre]

end SubtreeBudgetEnv

end