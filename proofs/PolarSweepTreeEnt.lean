module

public import PolarSweepTreeQ

/-!
# `PolarSweepTreeEnt`: Entropy Potential & Low-Mass Active Step Bound (`polar_sweep.tex` Lemma 1)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines the discrete entropy potential `entPot` and proves via the exact antiderivative
`antiderivPhi` that:
`sum_low_active_le`: `∑_{t < D} Pr[active ∧ max u ≤ 31/32] ≤ (h + 3 * 2^17) / (1 - 1/(2 ln2Lo))`.
-/

@[expose] public section

namespace PolarSweepTreeEnt

open DarbouxLog SubtreeBudgetLog PolarSweepTreeVar PolarSweepTreeQ

/-! ### Section 1: Entropy Potential & Exact Antiderivative Drift -/

def entPot (K : Nat) (F : Nat → Rat) : QReal := sumRangeQ K (fun i => hRat (binMass F i))

theorem entPot_nonneg {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) : 0 ≤ entPot K F := by
  rw [← show sumRangeQ K (fun _ => (0 : QReal)) = 0 by rw [sumRangeQ_const, QReal.smul_zero]]
  exact sumRangeQ_mono K _ _ fun i hi => hRat_nonneg (binMass_nonneg hF hi) (binMass_le_one hF hi)

theorem entPot_le_ln {K : Nat} (hK : 0 < K) {F : Nat → Rat} (hF : IsCDF K F) :
    entPot K F ≤ ln (K : Rat) := by
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hc : (0 : Rat) < 1 / (K : Rat) := rat_div_pos (by grind : (0 : Rat) < 1) hKp
  have hln_inv : -ln (1 / (K : Rat)) = ln (K : Rat) := by
    rw [ln_div (by grind) hKp, ln_one, QReal.sub_eq_add_neg, QReal.zero_add, QReal.neg_neg]
  have hsum := sumRangeQ_mono K (fun i => hRat (binMass F i))
    (fun i => binMass F i • (ln (K : Rat) - QReal.ofRat 1) + QReal.ofRat (1 / (K : Rat)))
    fun i hi => by have ht := hRat_tangent (binMass_nonneg hF hi) hc; rwa [hln_inv] at ht
  rw [sumRangeQ_add, sumRangeQ_smul_const, binMass_sum hF, QReal.one_smul,
      sumRangeQ_const, ← qreal_ofRat_mul, Rat.mul_comm (K : Rat), rat_div_mul_cancel (by grind),
      QReal.sub_eq_add_neg, QReal.add_assoc, QReal.neg_add_cancel, QReal.add_zero] at hsum
  exact hsum

def antiderivPhi (x : Rat) : QReal :=
  if 0 < x then (x * x) • ln (2 * x) - QReal.ofRat (x * x / 2) else 0

private theorem ln_two_mul_sub {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    ln (2 * x) - ln (2 * y) = ln (x / y) := by
  rw [ln_div hx hy, ln_mul (by grind) hx, ln_mul (by grind) hy]; simp only [QReal.sub_eq_add_neg, QReal.neg_add]
  have hre : (ln 2 + ln x) + (-ln 2 + -ln y) = (ln x + -ln y) + (ln 2 + -ln 2) := by ac_rfl
  rw [hre, QReal.add_neg_cancel, QReal.add_zero]

private theorem antiderivPhi_gap {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    let u := b - a; let c := (a + b) / 2
    antiderivPhi b - antiderivPhi a ≤ u • ((2 * c) • ln (2 * c)) + QReal.ofRat (u * u / 2) := by
  dsimp only; by_cases heq : a = b
  · subst heq; rw [QReal.sub_self, show a - a = 0 by grind, QReal.zero_smul, QReal.zero_add,
      show (0 * 0 / 2 : Rat) = 0 by grind]; exact QReal.le_refl 0
  · have hb : 0 < b := by grind
    have hc : 0 < (a + b) / 2 := by grind
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : antiderivPhi 0 = 0 := by unfold antiderivPhi; simp
      rw [h0, QReal.sub_eq_add_neg, qreal_neg_zero, QReal.add_zero]
      unfold antiderivPhi; simp only [hb, ↓reduceIte]
      rw [show b - 0 = b by grind, show 0 + b = b by grind, show 2 * (b / 2) = b by grind,
          QReal.smul_smul, ln_mul (by grind) hb, QReal.smul_add]
      have hln2 := QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind) (by grind) : 0 ≤ b * b) ln_two_le_one
      rw [← qreal_ofRat_mul, Rat.mul_one] at hln2
      have h1 := QReal.add_le_add (QReal.le_refl ((b * b) • ln b))
        (qreal_sub_le_sub hln2 (QReal.le_refl (QReal.ofRat (b * b / 2))))
      rw [← QReal.ofRat_sub, show b * b - b * b / 2 = b * b / 2 by grind] at h1
      have hre : (b * b) • ln 2 + (b * b) • ln b - QReal.ofRat (b * b / 2) =
          (b * b) • ln b + ((b * b) • ln 2 - QReal.ofRat (b * b / 2)) := by simp only [QReal.sub_eq_add_neg]; ac_rfl
      rwa [hre]
    · have hap : 0 < a := by grind
      let c := (a + b) / 2
      unfold antiderivPhi; simp only [hb, hap, ↓reduceIte]
      have hdiff_eq : ((b * b) • ln (2 * b) - QReal.ofRat (b * b / 2)) -
          ((a * a) • ln (2 * a) - QReal.ofRat (a * a / 2)) - (b - a) • ((2 * c) • ln (2 * c)) =
          (b * b) • ln (b / c) + (a * a) • ln (c / a) - QReal.ofRat ((b * b - a * a) / 2) := by
        have h1 : (b - a) • ((2 * c) • ln (2 * c)) = (b * b) • ln (2 * c) - (a * a) • ln (2 * c) := by
          rw [QReal.smul_smul, ← QReal.sub_smul]; congr 1; dsimp only [c]; grind
        rw [h1, ← ln_two_mul_sub hb hc, ← ln_two_mul_sub hc hap, QReal.smul_sub, QReal.smul_sub,
            show QReal.ofRat ((b * b - a * a) / 2) = QReal.ofRat (b * b / 2) - QReal.ofRat (a * a / 2) by
              rw [← QReal.ofRat_sub]; congr 1; grind]
        simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]; ac_rfl
      have hbound : (b * b) • ln (b / c) + (a * a) • ln (c / a) - QReal.ofRat ((b * b - a * a) / 2) ≤
          QReal.ofRat ((b - a) * (b - a) / 2) := by
        have hsum := qreal_sub_le_sub (QReal.add_le_add
            (QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind) (by grind) : 0 ≤ b * b) (ln_le_sub_one (rat_div_pos hb hc)))
            (QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (by grind) (by grind) : 0 ≤ a * a) (ln_le_sub_one (rat_div_pos hc hap))))
          (QReal.le_refl (QReal.ofRat ((b * b - a * a) / 2)))
        rw [← qreal_ofRat_mul, ← qreal_ofRat_mul, ← QReal.ofRat_add, ← QReal.ofRat_sub] at hsum
        refine QReal.le_trans hsum (QReal.ofRat_le_ofRat.mpr ?_)
        have hident : b * b * (b / c - 1) + a * a * (c / a - 1) - (b * b - a * a) / 2 =
            b * ((b - a) * (b - a)) / (4 * c) := by
          have hmul : (b * b * (b / c - 1) + a * a * (c / a - 1) - (b * b - a * a) / 2) * (4 * c) =
              b * ((b - a) * (b - a)) := by
            have t1 : b * b * (b / c - 1) * (4 * c) = 4 * b * b * (b - c) := by
              have : (b / c - 1) * c = b - c := by calc (b / c - 1) * c = (b / c) * c - 1 * c := by grind
                _ = b - c := by rw [rat_div_mul_cancel (by grind)]; grind
              calc b * b * (b / c - 1) * (4 * c) = 4 * b * b * ((b / c - 1) * c) := by grind
                _ = 4 * b * b * (b - c) := by rw [this]
            have t2 : a * a * (c / a - 1) * (4 * c) = 4 * a * c * (c - a) := by
              have : (c / a - 1) * a = c - a := by calc (c / a - 1) * a = (c / a) * a - 1 * a := by grind
                _ = c - a := by rw [rat_div_mul_cancel (by grind)]; grind
              calc a * a * (c / a - 1) * (4 * c) = 4 * a * c * ((c / a - 1) * a) := by grind
                _ = 4 * a * c * (c - a) := by rw [this]
            have hdist : (b * b * (b / c - 1) + a * a * (c / a - 1) - (b * b - a * a) / 2) * (4 * c) =
                b * b * (b / c - 1) * (4 * c) + a * a * (c / a - 1) * (4 * c) - (b * b - a * a) / 2 * (4 * c) := by grind
            rw [hdist, t1, t2]; dsimp only [c]; grind
          have := congrArg (· / (4 * c)) hmul; rwa [rat_mul_div_cancel (by grind)] at this
        rw [hident, rat_div_le_iff (by grind : 0 < 4 * c)]
        have := rat_mul_le_mul_of_nonneg_right (show b ≤ 2 * c by dsimp only [c]; grind)
          (rat_mul_nonneg (by grind) (by grind) : 0 ≤ (b - a) * (b - a)); grind
      have hgoal := QReal.le_add_of_sub_le (hdiff_eq ▸ hbound); rwa [QReal.add_comm] at hgoal

private theorem bin_ent_drop_eq {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let u := b - a; let c := (a + b) / 2
    let u0 := (2 * b - b * b) - (2 * a - a * a); let u1 := b * b - a * a
    hRat u - (1 / 2 : Rat) • (hRat u0 + hRat u1) =
      (1 / 2 : Rat) • (u • ((2 * (1 - c)) • ln (2 * (1 - c))) + u • ((2 * c) • ln (2 * c))) := by
  dsimp only; by_cases heq : a = b
  · subst heq; rw [show a - a = 0 by grind, show (2 * a - a * a) - (2 * a - a * a) = 0 by grind,
      show a * a - a * a = 0 by grind, hRat_zero, QReal.zero_smul, QReal.zero_smul, QReal.add_zero, QReal.smul_zero, QReal.sub_self]
  · let u := b - a; let p := 2 * (1 - (a + b) / 2); let q := 2 * ((a + b) / 2)
    have hu : 0 < u := by dsimp only [u]; grind
    have hp : 0 < p := by dsimp only [p]; grind
    have hq : 0 < q := by dsimp only [q]; grind
    have hu0_eq : (2 * b - b * b) - (2 * a - a * a) = u * p := by dsimp only [u, p]; grind
    have hu1_eq : b * b - a * a = u * q := by dsimp only [u, q]; grind
    change hRat u - (1 / 2 : Rat) • (hRat ((2 * b - b * b) - (2 * a - a * a)) + hRat (b * b - a * a)) =
      (1 / 2 : Rat) • (u • (p • ln p) + u • (q • ln q))
    rw [hu0_eq, hu1_eq]; unfold hRat
    simp only [hu, rat_mul_pos hu hp, rat_mul_pos hu hq, ↓reduceIte]
    rw [ln_mul hu hp, ln_mul hu hq, QReal.neg_smul (u * p), QReal.neg_smul (u * q), ← QReal.neg_add,
        QReal.smul_neg, QReal.sub_eq_add_neg, QReal.neg_neg]
    simp only [QReal.smul_add, QReal.smul_smul]
    have hlnu : (-u) • ln u + ((1 / 2 : Rat) * (u * p)) • ln u + ((1 / 2 : Rat) * (u * q)) • ln u = 0 := by
      rw [← QReal.add_smul, ← QReal.add_smul, show -u + (1 / 2 : Rat) * (u * p) + (1 / 2 : Rat) * (u * q) = 0 by dsimp only [u, p, q]; grind, QReal.zero_smul]
    have hre : (-u) • ln u + (((1 / 2 : Rat) * (u * p)) • ln u + ((1 / 2 : Rat) * (u * p)) • ln p +
        (((1 / 2 : Rat) * (u * q)) • ln u + ((1 / 2 : Rat) * (u * q)) • ln q)) =
        ((-u) • ln u + ((1 / 2 : Rat) * (u * p)) • ln u + ((1 / 2 : Rat) * (u * q)) • ln u) +
        (((1 / 2 : Rat) * (u * p)) • ln p + ((1 / 2 : Rat) * (u * q)) • ln q) := by ac_rfl
    rw [hre, hlnu, QReal.zero_add]

theorem entPot_one_step_ge_zero {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) :
    0 ≤ entPot K F - (1 / 2 : Rat) • (entPot K (childCDF false F) + entPot K (childCDF true F)) := by
  unfold entPot; rw [← sumRangeQ_add, ← sumRangeQ_smul, ← sumRangeQ_sub,
    ← show sumRangeQ K (fun _ => (0 : QReal)) = 0 by rw [sumRangeQ_const, QReal.smul_zero]]
  refine sumRangeQ_mono K _ _ fun i hi => ?_
  have hconc := hRat_concave (binMass_nonneg (isCDF_child hF false) hi) (binMass_nonneg (isCDF_child hF true) hi)
    (t := (1 / 2 : Rat)) (by grind) (by grind)
  have hmid : (1 - (1 / 2 : Rat)) * binMass (childCDF false F) i + (1 / 2 : Rat) * binMass (childCDF true F) i =
      binMass F i := by unfold binMass childCDF; simp only [Bool.false_eq_true, ↓reduceIte]; grind
  rw [hmid, show (1 - (1 / 2 : Rat)) = 1 / 2 by grind, ← QReal.smul_add] at hconc
  exact qreal_sub_nonneg_iff.mpr hconc

theorem entPot_one_step_drift {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) :
    ln 2 - QReal.ofRat (1 / 2) ≤
      entPot K F - (1 / 2 : Rat) • (entPot K (childCDF false F) + entPot K (childCDF true F)) +
      QReal.ofRat (varPot K F / 2) := by
  have hL : sumRangeQ K (fun i => (1 / 2 : Rat) • ((antiderivPhi (F (i + 1)) - antiderivPhi (F i)) +
      (antiderivPhi (1 - F i) - antiderivPhi (1 - F (i + 1))))) = ln 2 - QReal.ofRat (1 / 2) := by
    have h0 : antiderivPhi 0 = 0 := by unfold antiderivPhi; simp
    have h1 : antiderivPhi 1 = ln 2 - QReal.ofRat (1 / 2) := by
      unfold antiderivPhi; simp only [show (0 : Rat) < 1 by grind, ↓reduceIte, Rat.mul_one, QReal.one_smul]
    rw [sumRangeQ_smul, sumRangeQ_add, sumRangeQ_telescope K (fun i => antiderivPhi (F i)),
        sumRangeQ_telescope_rev K (fun i => antiderivPhi (1 - F i)), hF.1, hF.2.1,
        show (1 - 0 : Rat) = 1 by grind, show (1 - 1 : Rat) = 0 by grind,
        h1, h0, QReal.sub_eq_add_neg, qreal_neg_zero, QReal.add_zero]
    rw [show (ln 2 - QReal.ofRat (1 / 2)) + (ln 2 - QReal.ofRat (1 / 2)) =
        (1 : Rat) • (ln 2 - QReal.ofRat (1 / 2)) + (1 : Rat) • (ln 2 - QReal.ofRat (1 / 2)) by rw [QReal.one_smul],
        ← QReal.add_smul, QReal.smul_smul, show (1 / 2 : Rat) * (1 + 1) = 1 by grind, QReal.one_smul]
  rw [← hL]; unfold entPot varPot
  rw [show QReal.ofRat (sumRange K (fun i => binMass F i * binMass F i) / 2) =
      sumRangeQ K (fun i => QReal.ofRat (binMass F i * binMass F i / 2)) by
        rw [sumRangeQ_ofRat]; congr 1; rw [Rat.div_def, Rat.mul_comm, ← sumRange_smul]
        exact sumRange_congr K _ _ fun i _ => by rw [Rat.div_def, Rat.mul_comm]]
  rw [← sumRangeQ_add, ← sumRangeQ_smul, ← sumRangeQ_sub, ← sumRangeQ_add]
  refine sumRangeQ_mono K _ _ fun i hi => ?_
  have ⟨ha0, _⟩ := isCDF_bounds hF i (by omega); have ⟨_, hb1⟩ := isCDF_bounds hF (i + 1) (by omega)
  have hab := hF.2.2 i hi; have hg1 := antiderivPhi_gap ha0 hab
  have hg2 := antiderivPhi_gap (a := 1 - F (i + 1)) (b := 1 - F i) (by grind) (by grind)
  rw [show (1 - F i) - (1 - F (i + 1)) = F (i + 1) - F i by grind,
      show (1 - F (i + 1) + (1 - F i)) / 2 = 1 - (F i + F (i + 1)) / 2 by grind] at hg2
  have hsum := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (QReal.add_le_add hg1 hg2)
  change _ ≤ hRat (F (i + 1) - F i) - (1 / 2 : Rat) •
      (hRat ((2 * F (i + 1) - F (i + 1) * F (i + 1)) - (2 * F i - F i * F i)) +
       hRat (F (i + 1) * F (i + 1) - F i * F i)) + QReal.ofRat ((F (i + 1) - F i) * (F (i + 1) - F i) / 2)
  rw [bin_ent_drop_eq ha0 hab hb1]; refine QReal.le_trans hsum ?_
  simp only [QReal.smul_add, ← qreal_ofRat_mul]
  have hhalf : QReal.ofRat ((1 / 2 : Rat) * ((F (i + 1) - F i) * (F (i + 1) - F i) / 2)) +
      QReal.ofRat ((1 / 2 : Rat) * ((F (i + 1) - F i) * (F (i + 1) - F i) / 2)) =
      QReal.ofRat ((F (i + 1) - F i) * (F (i + 1) - F i) / 2) := by rw [← QReal.ofRat_add]; congr 1; grind
  rw [← hhalf]; have hre : ∀ a b c d : QReal, (a + b) + (c + d) = (c + a) + (b + d) := fun _ _ _ _ => by ac_rfl
  rw [hre]; exact QReal.le_refl _

/-! ### Section 2: Telescoping Low-Mass Active Steps -/

theorem sum_low_active_le {h K : Nat} (hK : K = 2 ^ h) {F : Nat → Rat} (hF : IsCDF K F)
    {ln2Lo : Rat} (hln2_gt : 1 / 2 < ln2Lo) (hln2_le : QReal.ofRat ln2Lo ≤ ln 2) (D : Nat) :
    sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then (1 : Rat) else 0)) ≤
      ((h : Rat) + 3 * 131072) / (1 - 1 / (2 * ln2Lo)) := by
  let e : Nat → QReal := fun t => treeExpectStoppedQ K t false F (fun _ G => entPot K G)
  let low : Nat → Rat := fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then (1 : Rat) else 0)
  let vact : Nat → Rat := fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then varPot K G else 0)
  have hstep : ∀ t, low t • (ln 2 - QReal.ofRat (1 / 2)) ≤ (e t - e (t + 1)) + QReal.ofRat (vact t / 2) := fun t => by
    dsimp only [low, e, vact]
    rw [← treeExpectStoppedQ_smul_const, treeExpectStoppedQ_succ_right, ← treeExpectStoppedQ_sub]
    rw [show QReal.ofRat (treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then varPot K G else 0) / 2) =
        treeExpectStoppedQ K t false F (fun st G => QReal.ofRat ((if !st && !hasBigBin K G then varPot K G else 0) / 2)) by
          rw [treeExpectStoppedQ_ofRat]; congr 1; rw [Rat.div_def, Rat.mul_comm, ← treeExpectStopped_smul]
          congr 1; funext s G; rw [Rat.div_def, Rat.mul_comm], ← treeExpectStoppedQ_add]
    refine treeExpectStoppedQ_mono K t false F _ _ hF fun s G hG => ?_
    cases s <;> cases hasBigBin K G <;>
      simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, QReal.one_smul, QReal.zero_smul]
    · exact entPot_one_step_drift hG
    · rw [show (0 : Rat) / 2 = 0 by grind, show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact entPot_one_step_ge_zero hG
    · rw [show (0 : Rat) / 2 = 0 by grind, show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact entPot_one_step_ge_zero hG
    · rw [show (0 : Rat) / 2 = 0 by grind, show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact entPot_one_step_ge_zero hG
  have hsum := sumRangeQ_mono D _ _ (fun t _ => hstep t)
  rw [sumRangeQ_smul_const, sumRangeQ_add, sumRangeQ_ofRat, sumRangeQ_telescope_rev] at hsum
  have heD_nn : 0 ≤ e D := by
    dsimp only [e]; rw [← treeExpectStoppedQ_const K 0 D false F]
    exact treeExpectStoppedQ_mono K D false F _ _ hF fun _ G hG => entPot_nonneg hG
  have he0_le : e 0 ≤ (h : Rat) • ln 2 := by
    dsimp only [e, treeExpectStoppedQ]; have h1 := entPot_le_ln (hK ▸ Nat.pow_pos (by decide)) hF
    have hpow : ∀ n : Nat, ((2 ^ n : Nat) : Rat) = (2 : Rat) ^ n := fun n => by
      induction n with | zero => rfl | succ k ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]; rfl
    have hKpow : (K : Rat) = (2 : Rat) ^ h := by rw [hK, hpow h]
    rwa [hKpow, ln_pow (by grind) h] at h1
  have hvar_q : QReal.ofRat (sumRange D (fun t => vact t / 2)) ≤ (3 * 131072 : Rat) • ln 2 := by
    have hv : sumRange D (fun t => vact t / 2) = sumRange D vact / 2 := by
      rw [Rat.div_def, Rat.mul_comm, ← sumRange_smul]; exact sumRange_congr D _ _ fun _ _ => by rw [Rat.div_def, Rat.mul_comm]
    have hvar : sumRange D vact ≤ 131072 := sum_var_active_le hF D
    have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 3 * 131072) ln_two_ge_two_thirds
    rw [← qreal_ofRat_mul] at h1; rw [hv]
    exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind)) h1
  have hlow_nn : 0 ≤ sumRange D low := by
    rw [← show sumRange D (fun _ => (0 : Rat)) = 0 by rw [sumRange_const]; grind]
    refine sumRange_mono D _ _ fun t _ => ?_
    have hc : ∀ (n : Nat) (st : Bool) (G : Nat → Rat), treeExpectStopped K n st G (fun _ _ => (0 : Rat)) = 0 := fun n => by
      induction n with | zero => intros; rfl | succ k ih => intro st G; simp only [treeExpectStopped, ih]; grind
    rw [← hc t false F]; exact treeExpectStopped_mono K t false F _ _ hF fun s G _ => by cases s <;> cases hasBigBin K G <;> simp <;> grind
  have hc_pos : 0 < 1 - 1 / (2 * ln2Lo) := by
    have := Rat.mul_lt_mul_of_pos_right (show (1 : Rat) < 2 * ln2Lo by grind) (rat_inv_pos (by grind : 0 < 2 * ln2Lo))
    rw [Rat.mul_inv_cancel _ (by grind), Rat.one_mul] at this
    have hdiv : 1 / (2 * ln2Lo) = (2 * ln2Lo)⁻¹ := by rw [Rat.div_def, Rat.one_mul]
    grind
  have hdrift_lo : (1 - 1 / (2 * ln2Lo)) • ln 2 ≤ ln 2 - QReal.ofRat (1 / 2) := by
    have hmul := QReal.smul_le_smul_of_nonneg (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < 2 * ln2Lo)) hln2_le
    rw [← qreal_ofRat_mul, show 1 / (2 * ln2Lo) * ln2Lo = 1 / 2 by
      have h1 : 1 / (2 * ln2Lo) * ln2Lo = (ln2Lo * 1) / (ln2Lo * 2) := by
        calc 1 / (2 * ln2Lo) * ln2Lo = (1 * ln2Lo) / (2 * ln2Lo) := by rw [Rat.div_def, Rat.div_def]; grind
          _ = (ln2Lo * 1) / (ln2Lo * 2) := by congr 1 <;> grind
      rw [h1, rat_mul_div_mul_left (by grind) (by grind)]] at hmul
    rw [QReal.sub_smul, QReal.one_smul]; exact qreal_sub_le_sub (QReal.le_refl (ln 2)) hmul
  have h2 : e 0 - e D ≤ (h : Rat) • ln 2 := by
    have := QReal.add_le_add he0_le (qreal_neg_le_neg heD_nn); rwa [qreal_neg_zero, QReal.add_zero] at this
  have htot : (sumRange D low * (1 - 1 / (2 * ln2Lo))) • ln 2 ≤ ((h : Rat) + 3 * 131072) • ln 2 := by
    rw [← QReal.smul_smul, QReal.add_smul]
    exact QReal.le_trans (QReal.smul_le_smul_of_nonneg hlow_nn hdrift_lo) (QReal.le_trans hsum (QReal.add_le_add h2 hvar_q))
  exact (rat_le_div_iff hc_pos).mpr (le_of_smul_ln2_le htot)

end PolarSweepTreeEnt

end
