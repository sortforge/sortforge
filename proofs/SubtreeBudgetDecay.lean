module

public import SubtreeBudgetEnv
public import SubtreeBudgetAll

/-!
# `SubtreeBudgetDecay`: Iterated Variational Potential Contraction (Lemma `decay`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines `totalLeafMinority` and proves `avgLeafMinority_le` by induction on tree depth `d`
using `lemma_dual`, `SubtreeOK`, and the variational envelope `gEnv`.
-/

@[expose] public section

namespace SubtreeBudgetDecay

open DarbouxLog SubtreeBudgetLog SubtreeBudgetDual SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetSplit SubtreeBudgetTree SubtreeBudgetEnv SubtreeBudgetAll

def totalLeafMinority : {d m : Nat} → Tree d m → (Fin (width d m) → Bool) → Nat
  | 0, m, .leaf _, x => min (weight x) (m - weight x)
  | d + 1, m, .node π t0 t1, x =>
      let y : Fin (2 * width d m) → Bool := x ∘ π
      totalLeafMinority t0 (leftHalf y) + totalLeafMinority t1 (rightHalf y)

private theorem clip_child_helper {R k : Nat} {T' : Tree k (2 ^ (4 * R))}
    (hTv : ValidTree T') (hTok : SubtreeOK R T')
    (w : Fin (width k (2 ^ (4 * R))) → Bool) :
    let h := width k (2 ^ (4 * R))
    let pw := (weight w : Rat) / (h : Rat)
    let Xw := GRat pw + lam • subtreeCharge T' w
    let δ := QReal.ofRat (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹)
    ∃ xw : QReal, 0 ≤ xw ∧ xw ≤ Xw ∧ xw ≤ ARat pw ∧ Xw ≤ xw + δ := by
  have hm_pos : 0 < 2 ^ (4 * R) := Nat.pow_pos (by decide)
  have hh_pos : 0 < width k (2 ^ (4 * R)) := width_pos hm_pos
  have hh_r : (0 : Rat) < (width k (2 ^ (4 * R)) : Rat) := rat_natCast_pos hh_pos
  have hc_le := subtreeCharge_le_of_ok hTv hTok w
  have hc_nn := subtreeCharge_nonneg hm_pos hTv w
  have hw0 : 0 ≤ (weight w : Rat) / (width k (2 ^ (4 * R)) : Rat) := rat_div_nonneg (rat_natCast_nonneg _) hh_r
  have hw1 : (weight w : Rat) / (width k (2 ^ (4 * R)) : Rat) ≤ 1 := by
    rw [rat_div_le_iff hh_r]; have := Rat.natCast_le_natCast.mpr (weight_le _ w); grind
  have hH_nn : (0 : QReal) ≤ HRat ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)) := by
    unfold HRat; simpa only [QReal.add_zero] using QReal.add_le_add (hRat_nonneg hw0 hw1) (hRat_nonneg (by grind) (by grind))
  have hG_nn : (0 : QReal) ≤ GRat ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)) := by
    unfold GRat
    have h2 : (0 : QReal) ≤ QReal.ofRat (2 * ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)) *
        (1 - (weight w : Rat) / (width k (2 ^ (4 * R)) : Rat))) :=
      QReal.ofRat_le_ofRat.mpr (rat_mul_nonneg (rat_mul_nonneg (by grind : (0 : Rat) ≤ 2) hw0)
        (by grind : 0 ≤ 1 - (weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)))
    simpa only [QReal.add_zero] using QReal.add_le_add hH_nn h2
  have hlam_nn : (0 : Rat) ≤ lam := by unfold lam; grind
  have hη_nn : (0 : Rat) ≤ ((2 ^ (2 * R) : Nat) : Rat)⁻¹ := by
    have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (2 * R))); grind
  have hδ_nn : (0 : QReal) ≤ QReal.ofRat (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹) :=
    QReal.ofRat_le_ofRat.mpr (rat_mul_nonneg hlam_nn hη_nn)
  by_cases hcmp : expSubtreeCost T' w ≤ expH (width k (2 ^ (4 * R))) (weight w)
  · have hln := ln_mono (expSubtreeCost_pos T' w) hcmp
    rw [ln_expSubtreeCost hm_pos hTv w, ln_expH hh_pos (weight_le _ w)] at hln
    have hC_le_H : subtreeCharge T' w ≤ HRat ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)) :=
      QReal.le_of_smul_le_smul_of_pos hh_r hln
    refine ⟨GRat _ + lam • subtreeCharge T' w, ?_, QReal.le_refl _, ?_, ?_⟩
    · have hlc := QReal.smul_le_smul_of_nonneg hlam_nn hc_nn; rw [QReal.smul_zero] at hlc
      simpa only [QReal.add_zero] using QReal.add_le_add hG_nn hlc
    · unfold ARat; exact QReal.add_le_add (QReal.le_refl _) (QReal.smul_le_smul_of_nonneg hlam_nn hC_le_H)
    · simpa only [QReal.add_zero] using QReal.add_le_add (QReal.le_refl _) hδ_nn
  · have hln := ln_mono (expH_pos (width k (2 ^ (4 * R))) (weight w))
      (Rat.le_of_lt (by grind : expH (width k (2 ^ (4 * R))) (weight w) < expSubtreeCost T' w))
    rw [ln_expSubtreeCost hm_pos hTv w, ln_expH hh_pos (weight_le _ w)] at hln
    have hH_le_C : HRat ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)) ≤ subtreeCharge T' w :=
      QReal.le_of_smul_le_smul_of_pos hh_r hln
    refine ⟨ARat _, ?_, ?_, QReal.le_refl _, ?_⟩
    · unfold ARat; have hlh := QReal.smul_le_smul_of_nonneg hlam_nn hH_nn; rw [QReal.smul_zero] at hlh
      simpa only [QReal.add_zero] using QReal.add_le_add hG_nn hlh
    · unfold ARat; exact QReal.add_le_add (QReal.le_refl _) (QReal.smul_le_smul_of_nonneg hlam_nn hH_le_C)
    · unfold ARat
      have h1 := QReal.smul_le_smul_of_nonneg hlam_nn hc_le
      rw [QReal.smul_add, ← qreal_ofRat_mul] at h1
      have h2 := QReal.add_le_add (QReal.le_refl (GRat ((weight w : Rat) / (width k (2 ^ (4 * R)) : Rat)))) h1
      rwa [← QReal.add_assoc] at h2

/-- **Lemma `decay` (iterated over `d` levels):** Variational upper bound on mean leaf minority. -/
theorem avgLeafMinority_le {R d : Nat} {T : Tree d (2 ^ (4 * R))}
    (hT : ValidTree T) (hok : SubtreeOK R T)
    (x : Fin (width d (2 ^ (4 * R))) → Bool) {t t_eta : Rat} (ht : 0 < t) (ht_eta : 0 < t_eta) :
    QReal.ofRat ((totalLeafMinority T x : Rat) / (width d (2 ^ (4 * R)) : Rat)) ≤
      (rho ^ d) • gEnv t (GRat ((weight x : Rat) / (width d (2 ^ (4 * R)) : Rat)) + lam • subtreeCharge T x) +
      ((1 - rho ^ d) / (1 - rho)) • gEnv t_eta (QReal.ofRat (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹)) := by
  have hm_pos : 0 < 2 ^ (4 * R) := Nat.pow_pos (by decide)
  induction d generalizing t with
  | zero =>
    cases T with
    | leaf _ =>
      have hn_pos : (0 : Rat) < (width 0 (2 ^ (4 * R)) : Rat) := rat_natCast_pos hm_pos
      have hk_le : weight x ≤ width 0 (2 ^ (4 * R)) := weight_le _ x
      have hp0 : (0 : Rat) ≤ (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) :=
        rat_div_nonneg (rat_natCast_nonneg _) hn_pos
      have hp1 : (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) ≤ 1 := by
        rw [rat_div_le_iff hn_pos]; have := Rat.natCast_le_natCast.mpr hk_le; grind
      have hmin_eq : (totalLeafMinority (.leaf (2 ^ (4 * R))) x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) =
          min ((weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat)) (1 - (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat)) := by
        simp only [totalLeafMinority]
        have h1m : 1 - (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) =
            ((width 0 (2 ^ (4 * R)) - weight x : Nat) : Rat) / (width 0 (2 ^ (4 * R)) : Rat) := by
          have hc := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel hk_le)
          rw [Rat.natCast_add] at hc
          rw [show (1 : Rat) = (width 0 (2 ^ (4 * R)) : Rat) / (width 0 (2 ^ (4 * R)) : Rat) by
            rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]; congr 1; grind
        rw [h1m]
        have hmN : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
        have hmR : ∀ a b : Rat, min a b = if a ≤ b then a else b := fun _ _ => rfl
        rw [hmN, hmR]
        by_cases hle : weight x ≤ 2 ^ (4 * R) - weight x
        · have hr : (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) ≤
              ((width 0 (2 ^ (4 * R)) - weight x : Nat) : Rat) / (width 0 (2 ^ (4 * R)) : Rat) :=
            rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr hle) hn_pos
          simp only [hle, hr, ↓reduceIte]
        · have hgt : ((width 0 (2 ^ (4 * R)) - weight x : Nat) : Rat) / (width 0 (2 ^ (4 * R)) : Rat) <
              (weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) := by
            have hlt : width 0 (2 ^ (4 * R)) - weight x < weight x := by
              change 2 ^ (4 * R) - weight x < weight x; omega
            have := Rat.natCast_lt_natCast.mpr hlt
            have := rat_mul_pos (by grind : 0 < (weight x : Rat) - ((width 0 (2 ^ (4 * R)) - weight x : Nat) : Rat)) (rat_inv_pos hn_pos)
            rw [Rat.div_def, Rat.div_def]; grind
          simp only [hle, show ¬((weight x : Rat) / (width 0 (2 ^ (4 * R)) : Rat) ≤
            ((width 0 (2 ^ (4 * R)) - weight x : Nat) : Rat) / (width 0 (2 ^ (4 * R)) : Rat)) by grind, ↓reduceIte]; rfl
      rw [hmin_eq, Rat.pow_zero, QReal.one_smul, show (1 - 1 : Rat) / (1 - rho) = 0 by rw [Rat.div_def]; grind,
          QReal.zero_smul, QReal.add_zero]
      simp only [subtreeCharge, QReal.smul_zero, QReal.add_zero]
      exact gEnv_base hp0 hp1 ht
  | succ k ih =>
    cases T with
    | node π t0 t1 =>
      rcases hT with ⟨hπ, ht0, ht1⟩
      rcases hok with ⟨_, hok0, hok1⟩
      let h := width k (2 ^ (4 * R))
      let y : Fin (2 * h) → Bool := x ∘ π
      let x0 := leftHalf y; let x1 := rightHalf y
      have hh_pos : 0 < h := width_pos hm_pos
      have hh_r : (0 : Rat) < (h : Rat) := rat_natCast_pos hh_pos
      have h2h_r : (0 : Rat) < ((2 * h : Nat) : Rat) := rat_natCast_pos (by omega)
      have hwy : weight y = weight x := weight_comp_perm hπ x
      have hb : 2 * weight x0 ≤ weight x ∧ weight x ≤ h + weight x0 := by
        have := weight_leftHalf_bounds y; rwa [hwy] at this
      have hsum_w : weight x0 + weight x1 = weight x := by
        have := weight_leftHalf_add_rightHalf y; rwa [hwy] at this
      let p : Rat := (weight x : Rat) / ((2 * h : Nat) : Rat)
      let dd : Rat := ((weight x - 2 * weight x0 : Nat) : Rat) / ((2 * h : Nat) : Rat)
      have hp0 : 0 ≤ p := rat_div_nonneg (rat_natCast_nonneg _) h2h_r
      have hp1 : p ≤ 1 := by
        rw [rat_div_le_iff h2h_r, Rat.one_mul]
        exact Rat.natCast_le_natCast.mpr (weight_le (2 * h) x)
      have hd0 : 0 ≤ dd := rat_div_nonneg (rat_natCast_nonneg _) h2h_r
      have hdp : dd ≤ p := rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr (by omega)) h2h_r
      have hd1 : p + dd ≤ 1 := by
        rw [rat_div_add_div, rat_div_le_iff h2h_r, ← Rat.natCast_add, Rat.one_mul]
        exact Rat.natCast_le_natCast.mpr (by omega : weight x + (weight x - 2 * weight x0) ≤ 2 * h)
      have hl_eq : p - dd = (weight x0 : Rat) / (h : Rat) := by
        dsimp only [p, dd]; rw [rat_div_sub_div]
        have hc : (weight x : Rat) - ((weight x - 2 * weight x0 : Nat) : Rat) = 2 * (weight x0 : Rat) := by
          have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hb.1)
          simp only [Rat.natCast_add, Rat.natCast_mul] at this; grind
        rw [hc, Rat.natCast_mul]; exact rat_mul_div_mul_left (by grind) (by grind)
      have hs_eq : p + dd = (weight x1 : Rat) / (h : Rat) := by
        dsimp only [p, dd]; rw [rat_div_add_div]
        have hc : (weight x : Rat) + ((weight x - 2 * weight x0 : Nat) : Rat) = 2 * (weight x1 : Rat) := by
          have h1 : weight x + (weight x - 2 * weight x0) = 2 * weight x1 := by omega
          have := congrArg (fun n : Nat => (n : Rat)) h1
          simp only [Rat.natCast_add, Rat.natCast_mul] at this; exact this
        rw [hc, Rat.natCast_mul]; exact rat_mul_div_mul_left (by grind) (by grind)
      obtain ⟨a, b, ha, hb_nn, hwt, hdual⟩ := lemma_dual hp0 hp1 hd0 hdp hd1
      have hrho : 0 < rho := by unfold rho; grind
      let t0p : Rat := t / (rho * (1 + a))
      let t1p : Rat := t / (rho * (1 + b))
      have ht0p : 0 < t0p := rat_div_pos ht (rat_mul_pos hrho (by grind))
      have ht1p : 0 < t1p := rat_div_pos ht (rat_mul_pos hrho (by grind))
      have hmaxR : ∀ u v : Rat, max u v = if u ≤ v then v else u := fun _ _ => rfl
      have hmax0 : 0 < max t0p t_eta := by rw [hmaxR]; split <;> grind
      have hmax1 : 0 < max t1p t_eta := by rw [hmaxR]; split <;> grind
      have hch0 := ih ht0 hok0 x0 hmax0
      have hch1 := ih ht1 hok1 x1 hmax1
      let δ : QReal := QReal.ofRat (lam * ((2 ^ (2 * R) : Nat) : Rat)⁻¹)
      have hδ_nn : 0 ≤ δ := QReal.ofRat_le_ofRat.mpr
        (rat_mul_nonneg (by unfold lam; grind) (by have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (2 * R))); grind))
      obtain ⟨xc0, hxc0_nn, hxc0_X, hxc0_A, hX0_le⟩ := clip_child_helper ht0 hok0 x0
      obtain ⟨xc1, hxc1_nn, hxc1_Y, hxc1_A, hY1_le⟩ := clip_child_helper ht1 hok1 x1
      have hZ_lin : (1 + a) • xc0 + (1 + b) • xc1 ≤
          (2 : Rat) • (GRat p + lam • subtreeCharge (.node π t0 t1) x) := by
        have h1 : (1 + a) • xc0 + (1 + b) • xc1 = (xc0 + xc1) + (a • xc0 + b • xc1) := by
          rw [QReal.add_smul, QReal.add_smul, QReal.one_smul, QReal.one_smul]; ac_rfl
        rw [h1]
        have hle1 := QReal.add_le_add hxc0_X hxc1_Y
        have hle2 := QReal.le_trans
          (QReal.add_le_add (QReal.smul_le_smul_of_nonneg ha hxc0_A) (QReal.smul_le_smul_of_nonneg hb_nn hxc1_A))
          (by rwa [hl_eq, hs_eq] at hdual)
        have hcomb := QReal.add_le_add hle1 hle2
        have hident : (GRat (p - dd) + lam • subtreeCharge t0 x0 + (GRat (p + dd) + lam • subtreeCharge t1 x1)) + LRat p dd =
            (2 : Rat) • (GRat p + lam • subtreeCharge (.node π t0 t1) x) := by
          unfold LRat; simp only [subtreeCharge]
          change (GRat (p - dd) + lam • subtreeCharge t0 x0 + (GRat (p + dd) + lam • subtreeCharge t1 x1)) +
            ((2 : Rat) • GRat p - GRat (p - dd) - GRat (p + dd) + (2 * lam) • IRat p dd) =
            (2 : Rat) • (GRat p + lam • (IRat p dd + (1 / 2 : Rat) • (subtreeCharge t0 x0 + subtreeCharge t1 x1)))
          simp only [QReal.smul_add, QReal.smul_smul, QReal.sub_eq_add_neg]
          have hlam1 : 2 * (lam * (1 / 2)) = lam := by grind
          rw [hlam1]
          calc _ = (GRat (p - dd) + -GRat (p - dd)) + (GRat (p + dd) + -GRat (p + dd)) +
                   ((2 : Rat) • GRat p + (2 * lam) • IRat p dd + lam • subtreeCharge t0 x0 + lam • subtreeCharge t1 x1) := by ac_rfl
            _ = 0 + 0 + ((2 : Rat) • GRat p + (2 * lam) • IRat p dd + lam • subtreeCharge t0 x0 + lam • subtreeCharge t1 x1) := by
                  rw [QReal.add_neg_cancel, QReal.add_neg_cancel]
            _ = (2 : Rat) • GRat p + ((2 * lam) • IRat p dd + (lam • subtreeCharge t0 x0 + lam • subtreeCharge t1 x1)) := by
                  rw [QReal.zero_add, QReal.zero_add]; ac_rfl
        rw [← hl_eq, ← hs_eq] at hcomb
        rwa [hident] at hcomb
      have hg0 := QReal.le_trans (gEnv_mono hmax0 hX0_le) (gEnv_max_add ht0p ht_eta hxc0_nn hδ_nn)
      have hg1 := QReal.le_trans (gEnv_mono hmax1 hY1_le) (gEnv_max_add ht1p ht_eta hxc1_nn hδ_nn)
      have havg_eq : (totalLeafMinority (.node π t0 t1) x : Rat) / (width (k + 1) (2 ^ (4 * R)) : Rat) =
          (1 / 2 : Rat) * ((totalLeafMinority t0 x0 : Rat) / (h : Rat) + (totalLeafMinority t1 x1 : Rat) / (h : Rat)) := by
        simp only [totalLeafMinority]; change ((totalLeafMinority t0 x0 + totalLeafMinority t1 x1 : Nat) : Rat) / ((2 * h : Nat) : Rat) = _
        rw [Rat.natCast_add, Rat.natCast_mul, rat_div_add_div, Rat.div_def, Rat.div_def]
        have h2inv : ((2 : Rat) * (h : Rat))⁻¹ = (1 / 2 : Rat) * (h : Rat)⁻¹ := by
          have h1 : (2 * (h : Rat)) * ((1 / 2 : Rat) * (h : Rat)⁻¹) = 1 := by
            calc _ = (2 * (1 / 2 : Rat)) * ((h : Rat) * (h : Rat)⁻¹) := by grind
              _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind)]; grind
              _ = 1 := by grind
          have hne : 2 * (h : Rat) ≠ 0 := by grind
          have h2 := congrArg (fun z => (2 * (h : Rat))⁻¹ * z) h1
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2; exact h2.symm
        rw [show ((2 : Nat) : Rat) = 2 from rfl, h2inv]; grind
      rw [havg_eq, qreal_ofRat_mul, QReal.ofRat_add]
      have hrhok_nn : 0 ≤ rho ^ k := rat_pow_nonneg (by grind) k
      have hc0 := QReal.le_trans hch0 (QReal.add_le_add (QReal.smul_le_smul_of_nonneg hrhok_nn hg0) (QReal.le_refl _))
      have hc1 := QReal.le_trans hch1 (QReal.add_le_add (QReal.smul_le_smul_of_nonneg hrhok_nn hg1) (QReal.le_refl _))
      have hsum_c := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (QReal.add_le_add hc0 hc1)
      have hmain := QReal.smul_le_smul_of_nonneg hrhok_nn (gEnv_holder ha hb_nn ht hwt hZ_lin)
      have hstep_re :
          (1 / 2 : Rat) • ((rho ^ k • (gEnv t0p xc0 + gEnv t_eta δ) + ((1 - rho ^ k) / (1 - rho)) • gEnv t_eta δ) +
                           (rho ^ k • (gEnv t1p xc1 + gEnv t_eta δ) + ((1 - rho ^ k) / (1 - rho)) • gEnv t_eta δ)) =
          rho ^ k • ((1 / 2 : Rat) • (gEnv t0p xc0 + gEnv t1p xc1)) +
          ((1 - rho ^ (k + 1)) / (1 - rho)) • gEnv t_eta δ := by
        simp only [QReal.smul_add, QReal.smul_smul]
        have hgeom : (1 / 2 : Rat) * rho ^ k + (1 / 2 : Rat) * ((1 - rho ^ k) / (1 - rho)) +
            ((1 / 2 : Rat) * rho ^ k + (1 / 2 : Rat) * ((1 - rho ^ k) / (1 - rho))) =
            (1 - rho ^ (k + 1)) / (1 - rho) := by
          rw [Rat.pow_succ]
          have h1mr : (1 - rho) ≠ 0 := by unfold rho; grind
          have hcancel := Rat.mul_inv_cancel (1 - rho) h1mr
          rw [Rat.div_def, Rat.div_def]; grind
        have hcom1 : (1 / 2 : Rat) * rho ^ k = rho ^ k * (1 / 2 : Rat) := by grind
        calc _ = (rho ^ k * (1 / 2 : Rat)) • gEnv t0p xc0 + (rho ^ k * (1 / 2 : Rat)) • gEnv t1p xc1 +
                 (((1 / 2 : Rat) * rho ^ k) • gEnv t_eta δ + ((1 / 2 : Rat) * ((1 - rho ^ k) / (1 - rho))) • gEnv t_eta δ +
                  (((1 / 2 : Rat) * rho ^ k) • gEnv t_eta δ + ((1 / 2 : Rat) * ((1 - rho ^ k) / (1 - rho))) • gEnv t_eta δ)) := by
                  rw [hcom1]; ac_rfl
          _ = (rho ^ k * (1 / 2 : Rat)) • gEnv t0p xc0 + (rho ^ k * (1 / 2 : Rat)) • gEnv t1p xc1 +
              ((1 - rho ^ (k + 1)) / (1 - rho)) • gEnv t_eta δ := by
                  simp only [← QReal.add_smul]; rw [hgeom]
      rw [hstep_re] at hsum_c
      have hfin := QReal.le_trans hsum_c (QReal.add_le_add hmain (QReal.le_refl _))
      rwa [QReal.smul_smul, ← Rat.pow_succ] at hfin

end SubtreeBudgetDecay

end