module

public import ReserveLiftTruncExp

/-!
# `ReserveLiftExpPoly`: Quadratic Lane Factor `fQuad` and `PhiRat` Monotonicity

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `fQuad v u = 2 u - 1 + v (u - 1)^2` and its bounds `fQuad_ge_one`, `fQuad_le_sq`
- `ln_fQuad_growth`: zero-calculus proof of `(1 + s) • (ln u2 - ln u1) ≤ ln (fQuad v u2) - ln (fQuad v u1)`
- `PhiRat` and its monotonicity in the error threshold `x ≤ b` (`PhiRat_le_of_le`)
-/

@[expose] public section

namespace ReserveLiftExpPoly

open DarbouxLog SubtreeBudgetLog ReserveLiftAnalytic ReserveLiftTruncExp

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x ^ 2 := by
  rw [show x ^ 2 = x * x by grind]
  by_cases hx : 0 ≤ x
  · exact rat_mul_nonneg hx hx
  · have h := rat_mul_nonneg (by grind : 0 ≤ -x) (by grind : 0 ≤ -x)
    rwa [show (-x) * (-x) = x * x by grind] at h

def fQuad (v u : Rat) : Rat := 2 * u - 1 + v * (u - 1) ^ 2

theorem fQuad_ge_one {v u : Rat} (hv : 0 ≤ v) (hu : 1 ≤ u) : 1 ≤ fQuad v u := by
  unfold fQuad
  have := rat_mul_nonneg hv (rat_sq_nonneg (u - 1))
  grind

theorem fQuad_le_sq {v u : Rat} (hv1 : v ≤ 1) : fQuad v u ≤ u ^ 2 := by
  unfold fQuad
  have := rat_mul_le_mul_of_nonneg_right hv1 (rat_sq_nonneg (u - 1))
  grind

private theorem fQuad_mul_one_add_ge {v s u ε : Rat}
    (hv : 0 ≤ v) (hs1 : s ≤ 1) (hsv : s ^ 2 ≤ v) (hu : 1 ≤ u) (hε : 0 ≤ ε) :
    fQuad v u * (1 + (1 + s) * ε) ≤ fQuad v (u * (1 + ε)) := by
  let w : Rat := u - 1
  have hw : 0 ≤ w := by grind
  have hdiff : fQuad v (u * (1 + ε)) - fQuad v u * (1 + (1 + s) * ε) =
      ε * ((1 - s) * (1 - s * w) ^ 2 + (v - s ^ 2) * (2 * w + (1 - s) * w ^ 2)) +
      ε ^ 2 * v * u ^ 2 := by
    unfold fQuad; dsimp only [w]; grind
  have h1 : 0 ≤ (1 - s) * (1 - s * w) ^ 2 := rat_mul_nonneg (by grind) (rat_sq_nonneg (1 - s * w))
  have h2 : 0 ≤ (v - s ^ 2) * (2 * w + (1 - s) * w ^ 2) :=
    rat_mul_nonneg (by grind) (by have := rat_mul_nonneg (by grind : 0 ≤ 1 - s) (rat_sq_nonneg w); grind)
  have h3 : 0 ≤ ε ^ 2 * v * u ^ 2 :=
    rat_mul_nonneg (rat_mul_nonneg (rat_sq_nonneg ε) hv) (rat_sq_nonneg u)
  have h4 := rat_mul_nonneg hε (by grind : 0 ≤ (1 - s) * (1 - s * w) ^ 2 + (v - s ^ 2) * (2 * w + (1 - s) * w ^ 2))
  grind

private theorem ln_fQuad_step {v s u Δ : Rat}
    (hv : 0 ≤ v) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsv : s ^ 2 ≤ v) (hu : 1 ≤ u) (hΔ0 : 0 ≤ Δ) :
    (1 + s) • (ln (u + Δ) - ln u) ≤
      (ln (fQuad v (u + Δ)) - ln (fQuad v u)) + QReal.ofRat (2 * Δ ^ 2) := by
  let δ : Rat := Δ / u
  have hδ0 : 0 ≤ δ := rat_div_nonneg hΔ0 (by grind)
  have hδ_le : δ ≤ Δ := by
    dsimp only [δ]; rw [rat_div_le_iff (by grind)]
    have := Rat.mul_le_mul_of_nonneg_left hu hΔ0; grind
  have hnext : u + Δ = u * (1 + δ) := by
    dsimp only [δ]; rw [Rat.mul_add, Rat.mul_one, Rat.mul_comm u (Δ / u), rat_div_mul_cancel (by grind)]
  have hfq := fQuad_mul_one_add_ge hv hs1 hsv hu hδ0
  rw [← hnext] at hfq
  have hfq_pos : 0 < fQuad v u := by have := fQuad_ge_one hv hu; grind
  have h1s_pos : 0 < 1 + (1 + s) * δ := by have := rat_mul_nonneg (by grind : 0 ≤ 1 + s) hδ0; grind
  have hln_fq := ln_mono (rat_mul_pos hfq_pos h1s_pos) hfq
  rw [ln_mul hfq_pos h1s_pos] at hln_fq
  have hfq_diff : ln (1 + (1 + s) * δ) ≤ ln (fQuad v (u + Δ)) - ln (fQuad v u) := by
    have := QReal.add_le_add hln_fq (QReal.le_refl (-ln (fQuad v u)))
    rw [QReal.add_comm (ln (fQuad v u)), QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero] at this
    exact this
  have hquad := ln_one_add_ge_quad (t := (1 + s) * δ) (rat_mul_nonneg (by grind) hδ0)
  have hsub1 := ln_le_sub_one (x := 1 + δ) (by grind)
  rw [show 1 + δ - 1 = δ by grind] at hsub1
  have hlhs : (1 + s) • (ln (u + Δ) - ln u) ≤ QReal.ofRat ((1 + s) * δ) := by
    rw [hnext, ln_mul (by grind) (by grind), QReal.sub_eq_add_neg, QReal.add_comm (ln u),
        QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero]
    have := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 + s) hsub1
    rwa [← qreal_ofRat_mul] at this
  have herr : ((1 + s) * δ) ^ 2 / 2 ≤ 2 * Δ ^ 2 := by
    have h1 : (1 + s) * δ ≤ 2 * Δ := by
      have ha := rat_mul_le_mul_of_nonneg_right (by grind : 1 + s ≤ 2) hδ0
      have hb := Rat.mul_le_mul_of_nonneg_left hδ_le (by decide : (0 : Rat) ≤ 2); grind
    have h2 := rat_mul_le_mul_of_nonneg_right h1 (rat_mul_nonneg (by grind : 0 ≤ 1 + s) hδ0)
    have h3 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ 2 * Δ)
    grind
  have hcomb := QReal.add_le_add (QReal.le_trans hquad hfq_diff) (QReal.le_refl (QReal.ofRat (2 * Δ ^ 2)))
  rw [← QReal.ofRat_add] at hcomb
  exact QReal.le_trans hlhs (QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind)) hcomb)

theorem ln_fQuad_growth {v s u1 u2 : Rat}
    (hv : 0 ≤ v) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsv : s ^ 2 ≤ v)
    (hu1 : 1 ≤ u1) (h12 : u1 ≤ u2) :
    (1 + s) • (ln u2 - ln u1) ≤ ln (fQuad v u2) - ln (fQuad v u1) := by
  by_cases heq : u1 = u2
  · subst heq; rw [QReal.sub_self, QReal.sub_self, QReal.smul_zero]; exact QReal.le_refl 0
  · apply qreal_le_of_forall_pos
    intro ε hε
    let d : Rat := u2 - u1
    have hd : 0 < d := by grind
    obtain ⟨M, hMpos, hM⟩ := rat_exists_div_lt (rat_mul_nonneg (by grind : (0 : Rat) ≤ 2 * d) (by grind : 0 ≤ d)) hε
    have hMr : (0 : Rat) < (M : Rat) := rat_natCast_pos hMpos
    let Δ : Rat := d / (M : Rat)
    have hΔ0 : 0 ≤ Δ := rat_div_nonneg (by grind) hMr
    let g : Nat → Rat := fun k => u1 + (k : Rat) * Δ
    have htele : ∀ k : Nat,
        (1 + s) • (ln (g k) - ln u1) ≤
        (ln (fQuad v (g k)) - ln (fQuad v u1)) + QReal.ofRat ((k : Rat) * (2 * Δ ^ 2)) := by
      intro k; induction k with
      | zero =>
        have hg0 : g 0 = u1 := by dsimp only [g]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
        rw [hg0, QReal.sub_self, QReal.sub_self, QReal.smul_zero,
            show ((0 : Nat) : Rat) * (2 * Δ ^ 2) = 0 by grind, show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]
        exact QReal.le_refl 0
      | succ j ih =>
        have hgj : 1 ≤ g j := by dsimp only [g]; have := rat_mul_nonneg (rat_natCast_nonneg j) hΔ0; grind
        have hg_next : g (j + 1) = g j + Δ := by
          dsimp only [g]; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
        have hs' := ln_fQuad_step hv hs0 hs1 hsv hgj hΔ0
        rw [← hg_next] at hs'
        have hsum := QReal.add_le_add ih hs'
        have hl : (1 + s) • (ln (g j) - ln u1) + (1 + s) • (ln (g (j + 1)) - ln (g j)) =
            (1 + s) • (ln (g (j + 1)) - ln u1) := by
          rw [← QReal.smul_add]; congr 1; simp only [QReal.sub_eq_add_neg]
          have : ln (g j) + -ln u1 + (ln (g (j + 1)) + -ln (g j)) =
              ln (g (j + 1)) + -ln u1 + (ln (g j) + -ln (g j)) := by ac_rfl
          rw [this, QReal.add_neg_cancel, QReal.add_zero]
        have hr : (ln (fQuad v (g j)) - ln (fQuad v u1)) + QReal.ofRat ((j : Rat) * (2 * Δ ^ 2)) +
            ((ln (fQuad v (g (j + 1))) - ln (fQuad v (g j))) + QReal.ofRat (2 * Δ ^ 2)) =
            (ln (fQuad v (g (j + 1))) - ln (fQuad v u1)) + QReal.ofRat (((j + 1 : Nat) : Rat) * (2 * Δ ^ 2)) := by
          simp only [QReal.sub_eq_add_neg]
          have h1 : ln (fQuad v (g j)) + -ln (fQuad v u1) + QReal.ofRat ((j : Rat) * (2 * Δ ^ 2)) +
              (ln (fQuad v (g (j + 1))) + -ln (fQuad v (g j)) + QReal.ofRat (2 * Δ ^ 2)) =
              (ln (fQuad v (g (j + 1))) + -ln (fQuad v u1)) +
              (QReal.ofRat ((j : Rat) * (2 * Δ ^ 2)) + QReal.ofRat (2 * Δ ^ 2)) +
              (ln (fQuad v (g j)) + -ln (fQuad v (g j))) := by ac_rfl
          rw [h1, QReal.add_neg_cancel, QReal.add_zero, ← QReal.ofRat_add]
          congr 2; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
        rwa [hl, hr] at hsum
    have hM_end := htele M
    have hgM : g M = u2 := by dsimp only [g, Δ, d]; rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]; grind
    rw [hgM] at hM_end
    have herrM : (M : Rat) * (2 * Δ ^ 2) ≤ ε := by
      have heq : (M : Rat) * (2 * Δ ^ 2) = (2 * d * d) / (M : Rat) := by
        dsimp only [Δ]; rw [Rat.div_def, Rat.div_def,
          show (M : Rat) * (2 * (d * (M : Rat)⁻¹) ^ 2) =
            (2 * d * d) * (M : Rat)⁻¹ * ((M : Rat) * (M : Rat)⁻¹) by grind,
          Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      rw [heq]; grind
    exact QReal.le_trans hM_end (QReal.add_le_add (QReal.le_refl _) (QReal.ofRat_le_ofRat.mpr herrM))

def PhiRat (W b y a v e_hi : Rat) : QReal :=
  (2 * b) • (QReal.ofRat 1 + ln a) - W • ln (fQuad v e_hi) + (b - y) • ln v

theorem PhiRat_le_of_le {W x b y a v u1 u2 : Rat}
    (hW : 0 < W) (hxb : x ≤ b) (ha : 0 < a) (hv0 : 0 < v) (hv1 : v < 1)
    (hu1 : 1 ≤ u1) (hu2 : 0 < u2) (hln1 : ln u1 ≤ QReal.ofRat (a * x / W))
    (hln2 : QReal.ofRat (a * b / W) ≤ ln u2) :
    PhiRat W b y a v u2 ≤ PhiRat W x y a v u1 := by
  have hln12 : ln u1 ≤ ln u2 :=
    QReal.le_trans hln1 (QReal.le_trans (QReal.ofRat_le_ofRat.mpr
      (rat_div_le_div_of_pos_right (Rat.mul_le_mul_of_nonneg_left hxb (by grind)) hW)) hln2)
  have hu12 : u1 ≤ u2 := le_of_ln_le (by grind) hu2 hln12
  have hfg := ln_fQuad_growth (v := v) (s := v) (by grind) (by grind) (by grind)
    (by have := Rat.mul_le_mul_of_nonneg_left (by grind : v ≤ 1) (by grind : 0 ≤ v); grind) hu1 hu12
  have hdiff_ln : QReal.ofRat (a * (b - x) / W) ≤ ln u2 - ln u1 := by
    have h1 := qreal_sub_le_sub hln2 hln1
    rwa [← QReal.ofRat_sub, rat_div_sub_div, show a * b - a * x = a * (b - x) by grind] at h1
  have hW_fg : QReal.ofRat (a * (1 + v) * (b - x)) ≤ W • (ln (fQuad v u2) - ln (fQuad v u1)) := by
    have h1 := QReal.le_trans (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 + v) hdiff_ln) hfg
    have h2 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ W) h1
    rw [← qreal_ofRat_mul, ← qreal_ofRat_mul] at h2
    have heq : W * ((1 + v) * (a * (b - x) / W)) = a * (1 + v) * (b - x) := by
      rw [show W * ((1 + v) * (a * (b - x) / W)) = (1 + v) * (a * (b - x) / W * W) by grind,
          rat_div_mul_cancel (by grind)]; grind
    rwa [heq] at h2
  have hdrift : (2 : Rat) • (QReal.ofRat 1 + ln a) + ln v ≤ QReal.ofRat (a * (1 + v)) := by
    have hc : 0 < (1 + v) / 2 := by grind
    have h1 := ln_le_sub_one (rat_mul_pos ha hc); rw [ln_mul ha hc] at h1
    have h2 := QReal.smul_le_smul_of_nonneg (by decide : (0 : Rat) ≤ 2) h1
    rw [QReal.smul_add, ← qreal_ofRat_mul, show (2 : Rat) * (a * ((1 + v) / 2) - 1) = a * (1 + v) - 2 by grind,
        QReal.ofRat_sub] at h2
    have hv_le : v ≤ ((1 + v) / 2) ^ 2 := by have := rat_sq_nonneg (1 - v); grind
    have hlnv : ln v ≤ (2 : Rat) • ln ((1 + v) / 2) := by
      have hp := ln_pow hc 2
      rw [show ((2 : Nat) : Rat) = 2 from rfl] at hp
      rw [← hp]; exact ln_mono hv0 hv_le
    have h4 := QReal.le_trans (QReal.add_le_add (QReal.le_refl ((2 : Rat) • ln a)) hlnv) h2
    have h5 := QReal.add_le_add h4 (QReal.le_refl (QReal.ofRat 2))
    rw [QReal.sub_eq_add_neg] at h5
    have h5r : QReal.ofRat (a * (1 + v)) + -QReal.ofRat 2 + QReal.ofRat 2 = QReal.ofRat (a * (1 + v)) := by
      rw [QReal.add_assoc, QReal.neg_add_cancel, QReal.add_zero]
    rw [h5r] at h5
    have hl : (2 : Rat) • ln a + ln v + QReal.ofRat 2 = (2 : Rat) • (QReal.ofRat 1 + ln a) + ln v := by
      rw [QReal.smul_add, ← qreal_ofRat_mul, show (2 : Rat) * 1 = 2 by grind]; ac_rfl
    rwa [hl] at h5
  have hbx := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ b - x) hdrift
  rw [← qreal_ofRat_mul, show (b - x) * (a * (1 + v)) = a * (1 + v) * (b - x) by grind] at hbx
  have hmain := QReal.le_trans hbx hW_fg
  rw [QReal.smul_add, QReal.smul_smul, QReal.smul_sub] at hmain
  have hgoal := QReal.add_le_add hmain (QReal.le_refl (PhiRat W x y a v u1 - W • ln (fQuad v u2) + W • ln (fQuad v u1)))
  have hle_lhs : ((b - x) * 2) • (QReal.ofRat 1 + ln a) + (b - x) • ln v +
      (PhiRat W x y a v u1 - W • ln (fQuad v u2) + W • ln (fQuad v u1)) = PhiRat W b y a v u2 := by
    unfold PhiRat; simp only [QReal.sub_eq_add_neg]
    have h1 : ((b - x) * 2) • (QReal.ofRat 1 + ln a) + (2 * x) • (QReal.ofRat 1 + ln a) =
        (2 * b) • (QReal.ofRat 1 + ln a) := by rw [← QReal.add_smul]; congr 1; grind
    have h2 : (b - x) • ln v + (x - y) • ln v = (b - y) • ln v := by rw [← QReal.add_smul]; congr 1; grind
    have h3 : W • ln (fQuad v u1) + -(W • ln (fQuad v u1)) = 0 := QReal.add_neg_cancel _
    have hre : ((b - x) * 2) • (QReal.ofRat 1 + ln a) + (b - x) • ln v +
        ((2 * x) • (QReal.ofRat 1 + ln a) + -(W • ln (fQuad v u1)) + (x - y) • ln v +
          -(W • ln (fQuad v u2)) + W • ln (fQuad v u1)) =
        (((b - x) * 2) • (QReal.ofRat 1 + ln a) + (2 * x) • (QReal.ofRat 1 + ln a)) +
        -(W • ln (fQuad v u2)) + ((b - x) • ln v + (x - y) • ln v) +
        (W • ln (fQuad v u1) + -(W • ln (fQuad v u1))) := by ac_rfl
    rw [hre, h1, h2, h3, QReal.add_zero]
  have hle_rhs : W • ln (fQuad v u2) - W • ln (fQuad v u1) +
      (PhiRat W x y a v u1 - W • ln (fQuad v u2) + W • ln (fQuad v u1)) = PhiRat W x y a v u1 := by
    simp only [QReal.sub_eq_add_neg]
    have hre : W • ln (fQuad v u2) + -(W • ln (fQuad v u1)) +
        (PhiRat W x y a v u1 + -(W • ln (fQuad v u2)) + W • ln (fQuad v u1)) =
        PhiRat W x y a v u1 + (W • ln (fQuad v u2) + -(W • ln (fQuad v u2))) +
        (W • ln (fQuad v u1) + -(W • ln (fQuad v u1))) := by ac_rfl
    rw [hre, QReal.add_neg_cancel, QReal.add_neg_cancel, QReal.add_zero, QReal.add_zero]
  rwa [hle_lhs, hle_rhs] at hgoal

end ReserveLiftExpPoly

end
