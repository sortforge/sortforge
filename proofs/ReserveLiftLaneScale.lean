module

public import ReserveLiftLaneEGF

/-!
# `ReserveLiftLaneScale`: `σ`-Scaling Lemma (`-24` Loss) for Arbitrary `σ > 0`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `ceilRat` and `ceilRat_spec`: integer ceiling of any positive `Rat`
- `exists_exp_rat_approx`: arbitrarily tight rational upper approximation to `exp(t)`
- `PhiRat_sigma_scale_approx`: exact `-24 - 2ε` scaling loss for ANY `σ > 0` (no `s ≤ 4` restriction)
- `lane_pair_scaled_egf_bound_le_b`, `lane_pair_scaled_egf_bound`: scaled Single-Pair EGF bound
-/

@[expose] public section

namespace ReserveLiftLaneScale

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords ReserveSweepProb
open ReserveLiftCore ReserveLiftWindow PolarSweepConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly
open ReserveLiftLaneRestrict ReserveLiftLaneComb ReserveLiftLaneEGFBase ReserveLiftLaneEGF

/-! ### Ceiling of a Positive Rational -/

def ceilRat (q : Rat) : Nat := (q.num.toNat + q.den - 1) / q.den

theorem ceilRat_spec {q : Rat} (hq : 0 < q) :
    1 ≤ ceilRat q ∧ q ≤ (ceilRat q : Rat) ∧ (ceilRat q : Rat) < q + 1 := by
  have hden_pos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hden_rat : (0 : Rat) < (q.den : Rat) := rat_natCast_pos hden_pos
  have hnum_pos : 0 < q.num := by
    rw [Rat.lt_iff] at hq
    simp only [Rat.den_ofNat, Rat.num_ofNat, Int.zero_mul] at hq; omega
  have hq_eq : q = (q.num.toNat : Rat) / (q.den : Rat) := by
    have hcast : (q.num : Rat) = (q.num.toNat : Rat) := by
      rw [← Rat.intCast_natCast]; congr 1; omega
    rw [← hcast]; exact rat_eq_num_div_den q
  have hnt_pos : 1 ≤ q.num.toNat := by omega
  have h1 : 1 ≤ ceilRat q := by
    unfold ceilRat
    have : q.den ≤ q.num.toNat + q.den - 1 := by omega
    have hdiv := Nat.div_le_div_right (c := q.den) this
    rwa [Nat.div_self hden_pos] at hdiv
  have h2 : q ≤ (ceilRat q : Rat) := by
    conv => lhs; rw [hq_eq]
    rw [rat_div_le_iff hden_rat]
    have hmod := Nat.div_add_mod (q.num.toNat + q.den - 1) q.den
    have hlt := Nat.mod_lt (q.num.toNat + q.den - 1) hden_pos
    rw [Nat.mul_comm] at hmod
    have hnat : q.num.toNat ≤ ceilRat q * q.den := by unfold ceilRat; omega
    have hr := Rat.natCast_le_natCast.mpr hnat
    rwa [Rat.natCast_mul] at hr
  have h3 : (ceilRat q : Rat) < q + 1 := by
    conv => rhs; arg 1; rw [hq_eq]
    have hmul : ceilRat q * q.den ≤ q.num.toNat + q.den - 1 := by
      unfold ceilRat; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have hnat : ceilRat q * q.den < q.num.toNat + q.den := by omega
    have hr := Rat.natCast_lt_natCast.mpr hnat
    rw [Rat.natCast_mul, Rat.natCast_add] at hr
    have hdiv := Rat.mul_lt_mul_of_pos_right hr (rat_inv_pos hden_rat)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one,
        Rat.add_mul, Rat.mul_inv_cancel _ (by grind), ← Rat.div_def] at hdiv
    exact hdiv
  exact ⟨h1, h2, h3⟩

/-! ### Monotonicity of `fQuad` and Rational Exponential Approximation -/

theorem fQuad_mono {v u1 u2 : Rat} (hv : 0 ≤ v) (hu1 : 1 ≤ u1) (h12 : u1 ≤ u2) :
    fQuad v u1 ≤ fQuad v u2 := by
  unfold fQuad
  have hsq : (u1 - 1) ^ 2 ≤ (u2 - 1) ^ 2 := by
    have h1 := rat_mul_le_mul_of_nonneg_right (show u1 - 1 ≤ u2 - 1 by grind) (show 0 ≤ u1 - 1 by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_left (show u1 - 1 ≤ u2 - 1 by grind) (show 0 ≤ u2 - 1 by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left hsq hv
  grind

theorem exists_exp_rat_approx {t ε : Rat} (ht : 0 < t) (hε : 0 < ε) :
    ∃ r : Rat, 1 ≤ r ∧ QReal.ofRat t ≤ ln r ∧ ln r ≤ QReal.ofRat (t + ε) := by
  obtain ⟨M0, hM0p, hM0⟩ := rat_exists_div_lt (show 0 ≤ 3 * t / 2 by grind) (by decide : (0 : Rat) < 1)
  obtain ⟨M1, hM1p, hM1⟩ := rat_exists_div_lt (rat_mul_nonneg (show 0 ≤ (3 / 4 : Rat) * t by grind) (by grind : 0 ≤ t)) hε
  let M : Nat := M0 + M1 + 1
  have hMr : (0 : Rat) < (M : Rat) := rat_natCast_pos (by omega)
  have hM0_le : (M0 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hM1_le : (M1 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have h3t_lt : 3 * t / 2 < (M : Rat) := by
    have h1 := Rat.mul_lt_mul_of_pos_right hM0 (rat_natCast_pos hM0p)
    rw [rat_div_mul_cancel (by have := rat_natCast_pos hM0p; grind), Rat.one_mul] at h1; grind
  let y : Rat := t / (2 * (M : Rat))
  have hy0 : 0 < y := rat_div_pos ht (by grind)
  have hy1 : y ≤ 1 / 3 := by dsimp only [y]; rw [rat_div_le_iff (by grind)]; grind
  have h1my : (2 / 3 : Rat) ≤ 1 - y := by grind
  let q : Rat := (1 + y) / (1 - y)
  have hq1 : 1 ≤ q := by dsimp only [q]; rw [rat_le_div_iff (by grind)]; grind
  let r : Rat := q ^ M
  have hr1 : 1 ≤ r := by
    have h1p : ∀ n : Nat, (1 : Rat) ^ n = 1 := fun n => by induction n with | zero => rfl | succ k ihk => rw [Rat.pow_succ, ihk, Rat.mul_one]
    have := rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) hq1 M
    rwa [h1p] at this
  have h2My : (M : Rat) * (2 * y) = t := by
    dsimp only [y]
    rw [show (M : Rat) * (2 * (t / (2 * (M : Rat)))) = t / (2 * (M : Rat)) * (2 * (M : Rat)) by grind,
        rat_div_mul_cancel (by grind)]
  have hlo : QReal.ofRat t ≤ ln r := by
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg M) (ln_two_mul_le_of_atanh (by grind) hy1)
    rw [← qreal_ofRat_mul, h2My, ← ln_pow (by grind) M] at h1; exact h1
  have hhi : ln r ≤ QReal.ofRat (t + ε) := by
    have hq_sub : q - 1 = 2 * y / (1 - y) := by
      dsimp only [q]
      conv => lhs; arg 2; rw [show (1 : Rat) = (1 - y) / (1 - y) by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]]
      rw [rat_div_sub_div]; congr 1; grind
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg M) (ln_le_sub_one (by grind : 0 < q))
    rw [← ln_pow (by grind) M, ← qreal_ofRat_mul, hq_sub] at h1
    refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
    have heq : (M : Rat) * (2 * y / (1 - y)) = t / (1 - y) := by
      rw [Rat.div_def, Rat.div_def, ← Rat.mul_assoc, h2My]
    rw [heq]
    have hdiff : t / (1 - y) - t = t * y / (1 - y) := by
      conv => lhs; arg 2; rw [show t = t * (1 - y) / (1 - y) by rw [rat_mul_div_cancel (by grind)]]
      rw [rat_div_sub_div]; congr 1; grind
    have hbound1 : t * y / (1 - y) ≤ (3 / 2 : Rat) * (t * y) := by
      rw [rat_div_le_iff (by grind)]
      have := Rat.mul_le_mul_of_nonneg_left h1my (rat_mul_nonneg (by grind : 0 ≤ t) (by grind : 0 ≤ y)); grind
    have hbound2 : (3 / 2 : Rat) * (t * y) = ((3 / 4 : Rat) * t * t) / (M : Rat) := by
      dsimp only [y]; rw [Rat.div_def, Rat.div_def, Rat.div_def]
      have h2M : (2 * (M : Rat))⁻¹ = (2 : Rat)⁻¹ * (M : Rat)⁻¹ := by
        have hmul : (2 * (M : Rat)) * ((2 : Rat)⁻¹ * (M : Rat)⁻¹) = 1 := by
          rw [show 2 * (M : Rat) * ((2 : Rat)⁻¹ * (M : Rat)⁻¹) = (2 * (2 : Rat)⁻¹) * ((M : Rat) * (M : Rat)⁻¹) by grind,
              Rat.mul_inv_cancel _ (by decide), Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
        have h := congrArg (fun z => (2 * (M : Rat))⁻¹ * z) hmul
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h; exact h.symm
      rw [h2M]; grind
    have hbound3 := rat_div_le_div_of_nonneg_left (rat_mul_nonneg (show 0 ≤ (3 / 4 : Rat) * t by grind) (by grind : 0 ≤ t))
      (rat_natCast_pos hM1p) hM1_le
    grind
  exact ⟨r, hr1, hlo, hhi⟩

/-! ### `σ`-Scaling Lemma (`-24` Loss, No `s ≤ 4` Restriction) -/

private theorem PhiRat_scale_ident {w b y a v u σ : Rat} {W : Nat}
    (hw : 0 < w) (ha0 : 0 < a) (hσ : 0 < σ) (hW_pos : (0 : Rat) < (W : Rat)) :
    let a' := a * (W : Rat) / (σ * w)
    PhiRat (W : Rat) (σ * b) (σ * y) a' v u =
      σ • PhiRat w b y a v u + (2 * (σ * b)) • ln ((W : Rat) / (σ * w)) -
      ((W : Rat) - σ * w) • ln (fQuad v u) := by
  intro a'
  have hσw_pos : 0 < σ * w := rat_mul_pos hσ hw
  unfold PhiRat
  have hlna' : ln a' = ln a + ln ((W : Rat) / (σ * w)) := by
    have hmul_eq : a' = a * ((W : Rat) / (σ * w)) := by dsimp only [a']; rw [Rat.div_def, Rat.div_def]; grind
    rw [hmul_eq, ln_mul ha0 (rat_div_pos hW_pos hσw_pos)]
  rw [hlna']
  simp only [QReal.smul_add, QReal.smul_neg, QReal.smul_smul, QReal.sub_smul, QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
  have h1 : σ * (2 * b) = 2 * (σ * b) := by grind
  rw [h1]
  have hc : -((σ * w) • ln (fQuad v u)) + (σ * w) • ln (fQuad v u) = 0 := QReal.neg_add_cancel _
  have hre : (2 * (σ * b)) • QReal.ofRat 1 + (2 * (σ * b)) • ln a + -((σ * w) • ln (fQuad v u)) +
      ((σ * b) • ln v + -((σ * y) • ln v)) + (2 * (σ * b)) • ln ((W : Rat) / (σ * w)) +
      (-((W : Rat) • ln (fQuad v u)) + (σ * w) • ln (fQuad v u)) =
      ((2 * (σ * b)) • QReal.ofRat 1 + ((2 * (σ * b)) • ln a + (2 * (σ * b)) • ln ((W : Rat) / (σ * w))) +
        -((W : Rat) • ln (fQuad v u)) + ((σ * b) • ln v + -((σ * y) • ln v))) +
      (-((σ * w) • ln (fQuad v u)) + (σ * w) • ln (fQuad v u)) := by ac_rfl
  rw [hre, hc, QReal.add_zero]

theorem PhiRat_sigma_scale_approx {w b y a v e_hi σ ε : Rat} {W : Nat}
    (hw : 0 < w) (hb : 0 < b) (hbw : b ≤ 6 * w)
    (ha0 : 0 < a) (ha2 : a ≤ 2) (hv0 : 0 < v) (hv1 : v < 1)
    (he_hi : QReal.ofRat (a * b / w) ≤ ln e_hi)
    (hσ : 0 < σ) (hW_lo : σ * w ≤ (W : Rat)) (hW_hi : (W : Rat) ≤ σ * w + 1)
    (hε : 0 < ε) :
    let a' := a * (W : Rat) / (σ * w)
    ∃ u_mid : Rat, 1 ≤ u_mid ∧
      QReal.ofRat (a' * (σ * b) / (W : Rat)) ≤ ln u_mid ∧
      σ • PhiRat w b y a v e_hi - QReal.ofRat (24 + 2 * ε) ≤
        PhiRat (W : Rat) (σ * b) (σ * y) a' v u_mid := by
  intro a'
  have ht_pos : 0 < a * b / w := rat_div_pos (rat_mul_pos ha0 hb) hw
  have hσw_pos : 0 < σ * w := rat_mul_pos hσ hw
  have hW_pos : (0 : Rat) < (W : Rat) := by grind
  have he_ge1 : 1 ≤ e_hi := ge_one_of_pos_le_ln ht_pos he_hi
  obtain ⟨r, hr1, hr_lo, hr_hi⟩ := exists_exp_rat_approx ht_pos hε
  let u_mid : Rat := if r ≤ e_hi then r else e_hi
  have hu1 : 1 ≤ u_mid := by dsimp only [u_mid]; split <;> assumption
  have hu_le_e : u_mid ≤ e_hi := by dsimp only [u_mid]; split <;> grind
  have hu_le_r : u_mid ≤ r := by dsimp only [u_mid]; split <;> grind
  have hu_lo : QReal.ofRat (a * b / w) ≤ ln u_mid := by dsimp only [u_mid]; split <;> assumption
  have hu_hi : ln u_mid ≤ QReal.ofRat (a * b / w + ε) :=
    QReal.le_trans (ln_mono (by grind) hu_le_r) hr_hi
  have ha'_eq : a' * (σ * b) / (W : Rat) = a * b / w := by
    dsimp only [a']
    rw [Rat.div_def, Rat.div_def, Rat.div_def,
        show a * (W : Rat) * (σ * w)⁻¹ * (σ * b) * (W : Rat)⁻¹ =
          a * b * ((W : Rat) * (W : Rat)⁻¹) * (σ * (σ * w)⁻¹) by grind,
        Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    have hinv : σ * (σ * w)⁻¹ = w⁻¹ := by
      have hmul : (σ * w) * (w⁻¹) = σ := by rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      have h := congrArg (fun z => (σ * w)⁻¹ * z) hmul
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_comm] at h; exact h.symm
    rw [hinv]
  have hphi_u : PhiRat w b y a v e_hi ≤ PhiRat w b y a v u_mid := by
    unfold PhiRat
    have hfq_le : fQuad v u_mid ≤ fQuad v e_hi := fQuad_mono (by grind) hu1 hu_le_e
    have hfq_pos : 0 < fQuad v u_mid := by have := fQuad_ge_one (by grind : 0 ≤ v) hu1; grind
    have hln := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ w) (ln_mono hfq_pos hfq_le)
    exact QReal.add_le_add (qreal_sub_le_sub (QReal.le_refl _) hln) (QReal.le_refl _)
  have hfq_ln_nn : 0 ≤ ln (fQuad v u_mid) := by
    have := ln_mono (by decide : (0 : Rat) < 1) (fQuad_ge_one (by grind : 0 ≤ v) hu1); rwa [ln_one] at this
  have hfq_ln_hi : ln (fQuad v u_mid) ≤ QReal.ofRat (24 + 2 * ε) := by
    have h1 := ln_mono (by have := fQuad_ge_one (by grind : 0 ≤ v) hu1; grind) (fQuad_le_sq (u := u_mid) (by grind : v ≤ 1))
    rw [ln_pow (by grind : 0 < u_mid) 2, show ((2 : Nat) : Rat) = 2 from rfl] at h1
    have h2 := QReal.le_trans h1 (QReal.smul_le_smul_of_nonneg (by decide : (0 : Rat) ≤ 2) hu_hi)
    rw [← qreal_ofRat_mul] at h2
    refine QReal.le_trans h2 (QReal.ofRat_le_ofRat.mpr ?_)
    have h2ab : 2 * (a * b / w) ≤ 24 := by
      have h1' : a * b ≤ 12 * w := by
        have ha_b := rat_mul_le_mul_of_nonneg_right ha2 (by grind : 0 ≤ b)
        have h2b := Rat.mul_le_mul_of_nonneg_left hbw (by decide : (0 : Rat) ≤ 2); grind
      have := rat_div_le_div_of_pos_right h1' hw
      rw [rat_mul_div_cancel (by grind)] at this; grind
    grind
  have hW_diff : ((W : Rat) - σ * w) • ln (fQuad v u_mid) ≤ QReal.ofRat (24 + 2 * ε) := by
    have h1 : ((W : Rat) - σ * w) • ln (fQuad v u_mid) ≤ (1 : Rat) • ln (fQuad v u_mid) := by
      have hsub := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ 1 - ((W : Rat) - σ * w)) hfq_ln_nn
      rw [QReal.smul_zero, QReal.sub_smul] at hsub
      have := QReal.add_le_add hsub (QReal.le_refl (((W : Rat) - σ * w) • ln (fQuad v u_mid)))
      rwa [QReal.zero_add, QReal.sub_eq_add_neg, QReal.add_assoc, QReal.neg_add_cancel, QReal.add_zero] at this
    rw [QReal.one_smul] at h1; exact QReal.le_trans h1 hfq_ln_hi
  have hln_ratio_nn : 0 ≤ (2 * (σ * b)) • ln ((W : Rat) / (σ * w)) := by
    have hrat1 : 1 ≤ (W : Rat) / (σ * w) := by rw [rat_le_div_iff hσw_pos]; grind
    have hln0 : 0 ≤ ln ((W : Rat) / (σ * w)) := by have := ln_mono (by decide : (0 : Rat) < 1) hrat1; rwa [ln_one] at this
    have := QReal.smul_le_smul_of_nonneg (by have := rat_mul_pos hσ hb; grind : 0 ≤ 2 * (σ * b)) hln0
    rwa [QReal.smul_zero] at this
  refine ⟨u_mid, hu1, by rwa [ha'_eq], ?_⟩
  rw [PhiRat_scale_ident hw ha0 hσ hW_pos]
  have h1 := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ σ) hphi_u
  have h2 := QReal.add_le_add h1 hln_ratio_nn
  rw [QReal.add_zero] at h2
  exact qreal_sub_le_sub h2 hW_diff

theorem lane_pair_scaled_egf_bound_le_b {P w W : Nat} (hP : 1 ≤ P) (hw : 1 ≤ w)
    {σ b y a v e_hi : Rat} (hσ : 0 < σ)
    (hW_lo : σ * (w : Rat) ≤ (W : Rat)) (hW_hi : (W : Rat) ≤ σ * (w : Rat) + 1)
    (u : Nat → Bool) (hx_pos : 1 ≤ cutError P u) (hx_le : (cutError P u : Rat) ≤ σ * b)
    (hb : 0 < b) (hbw : b ≤ 6 * (w : Rat))
    (ha0 : 0 < a) (ha2 : a ≤ 2) (hv0 : 0 < v) (hv1 : v < 1)
    (he_hi : QReal.ofRat (a * b / (w : Rat)) ≤ ln e_hi)
    (hbad : 0 < laneBadMaps P W u (σ * y)) :
    ln ((laneBadMaps P W u (σ * y) : Rat) / (W : Rat) ^ P) ≤
      ln (8 * σ * b) - σ • PhiRat (w : Rat) b y a v e_hi + QReal.ofRat 24 := by
  have hw_rpos : (0 : Rat) < (w : Rat) := rat_natCast_pos (by omega)
  have hW_pos_r : (0 : Rat) < (W : Rat) := by have := rat_mul_pos hσ hw_rpos; grind
  have hW_ge1 : 1 ≤ W := by
    cases W with | zero => simp at hW_pos_r | succ _ => omega
  apply qreal_le_of_forall_pos
  intro ε hε
  obtain ⟨u_mid, _, hu_lo, hu_phi⟩ :=
    PhiRat_sigma_scale_approx hw_rpos hb hbw ha0 ha2 hv0 hv1 he_hi hσ hW_lo hW_hi (rat_div_pos hε (by decide : (0 : Rat) < 2))
  have ha'_pos : 0 < a * (W : Rat) / (σ * (w : Rat)) :=
    rat_div_pos (rat_mul_pos ha0 hW_pos_r) (rat_mul_pos hσ hw_rpos)
  have hbound := lane_pair_egf_bound_le_b hW_ge1 hP u hx_pos hx_le ha'_pos hv0 hv1 hu_lo hbad
  have hcomb := QReal.le_trans hbound (qreal_sub_le_sub (QReal.le_refl _) hu_phi)
  have heq : ln (8 * (σ * b)) - (σ • PhiRat (w : Rat) b y a v e_hi - QReal.ofRat (24 + 2 * (ε / 2))) =
      ln (8 * σ * b) - σ • PhiRat (w : Rat) b y a v e_hi + QReal.ofRat 24 + QReal.ofRat ε := by
    rw [show 8 * (σ * b) = 8 * σ * b by grind, show 24 + 2 * (ε / 2) = 24 + ε by grind, QReal.ofRat_add]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]; ac_rfl
  rwa [heq] at hcomb

theorem lane_pair_scaled_egf_bound {P w : Nat} (hP : 1 ≤ P) (hw : 1 ≤ w)
    {σ b y a v e_hi : Rat} (hσ : 0 < σ)
    (u : Nat → Bool) (hx_pos : 1 ≤ cutError P u) (hx_lt : (cutError P u : Rat) < σ * b)
    (hb : 0 < b) (hbw : b ≤ 6 * (w : Rat))
    (ha0 : 0 < a) (ha2 : a ≤ 2) (hv0 : 0 < v) (hv1 : v < 1)
    (he_hi : QReal.ofRat (a * b / (w : Rat)) ≤ ln e_hi)
    (hbad : 0 < laneBadMaps P (ceilRat (σ * (w : Rat))) u (σ * y)) :
    ln ((laneBadMaps P (ceilRat (σ * (w : Rat))) u (σ * y) : Rat) / (ceilRat (σ * (w : Rat)) : Rat) ^ P) ≤
      ln (8 * σ * b) - σ • PhiRat (w : Rat) b y a v e_hi + QReal.ofRat 24 := by
  have ⟨_, hlo, hhi⟩ := ceilRat_spec (rat_mul_pos hσ (rat_natCast_pos (show 0 < w by omega)))
  exact lane_pair_scaled_egf_bound_le_b hP hw hσ hlo (by grind) u hx_pos (by grind) hb hbw ha0 ha2 hv0 hv1 he_hi hbad

end ReserveLiftLaneScale

end
