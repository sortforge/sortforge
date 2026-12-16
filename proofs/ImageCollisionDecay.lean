module

public import ImageCollisionDual
public import ImageCollisionClip
public import ImageCollisionEnv
public import SubtreeBudgetDecay

/-!
# `ImageCollisionDecay`: Iterated Depth-1 Potential Contraction

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves `avgLeafMinority_le_ic`: by induction on comparator tree depth `d`,
`(1/4) * totalLeafMinority T x / width d (2^(6*R))` is bounded by
`rhoIC^d * gEnv2 s t (X(p)) (Y0(p) + subtreeCharge T x)` plus the geometric
sum of per-level slack terms `E_step`.
-/

@[expose] public section

namespace ImageCollisionDecay

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetSplit SubtreeBudgetTree
open SubtreeBudgetProb SubtreeBudgetEnv SubtreeBudgetAll SubtreeBudgetDecay
open ImageCollisionLog ImageCollisionSparse ImageCollisionDual ImageCollisionAll ImageCollisionClip ImageCollisionEnv

private theorem leaf_min_ratio {m : Nat} (hm : 0 < m) (x : Fin (width 0 m) → Bool) :
    (totalLeafMinority (.leaf m) x : Rat) / (m : Rat) =
      min ((weight x : Rat) / (m : Rat)) (1 - (weight x : Rat) / (m : Rat)) := by
  have hmr : (0 : Rat) < (m : Rat) := rat_natCast_pos hm
  have hk_le : weight x ≤ m := weight_le m x
  simp only [totalLeafMinority]
  have h1m : 1 - (weight x : Rat) / (m : Rat) = ((m - weight x : Nat) : Rat) / (m : Rat) := by
    have hc := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel hk_le); rw [Rat.natCast_add] at hc
    rw [show (1 : Rat) = (m : Rat) / (m : Rat) by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)], rat_div_sub_div]
    congr 1; grind
  rw [h1m]
  have hmR : ∀ a b : Rat, min a b = if a ≤ b then a else b := fun _ _ => rfl
  by_cases hle : weight x ≤ m - weight x
  · have hminN : min (weight x) (m - weight x) = weight x := by omega
    have hr : (weight x : Rat) / (m : Rat) ≤ ((m - weight x : Nat) : Rat) / (m : Rat) :=
      rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr hle) hmr
    rw [hminN, hmR]; simp [hr]
  · have hminN : min (weight x) (m - weight x) = m - weight x := by omega
    have hltR := Rat.natCast_lt_natCast.mpr (by omega : m - weight x < weight x)
    have hgt : ((m - weight x : Nat) : Rat) / (m : Rat) < (weight x : Rat) / (m : Rat) := by
      have := rat_mul_pos (by grind : 0 < (weight x : Rat) - ((m - weight x : Nat) : Rat)) (rat_inv_pos hmr)
      rw [Rat.div_def, Rat.div_def]; grind
    have hnr : ¬((weight x : Rat) / (m : Rat) ≤ ((m - weight x : Nat) : Rat) / (m : Rat)) := by grind
    rw [hminN, hmR]; simp [hnr]

private theorem dual_Y_combine {p dd v0 v1 a b u : Rat} {c0 c1 C0 C1 : QReal}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv0 : v0 ≤ 1 + a + u) (hv1 : v1 ≤ 1 + b + u)
    (hc0_nn : (0 : QReal) ≤ c0) (hc1_nn : (0 : QReal) ≤ c1)
    (hc0_C : c0 ≤ C0) (hc1_C : c1 ≤ C1) (hc0_H : c0 ≤ HRat (p - dd)) (hc1_H : c1 ≤ HRat (p + dd))
    (hsumB : c0 + c1 ≤ JRat p dd - (2 * dd) • ln 2)
    (hdual : v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) +
        u • (JRat p dd - (2 * dd) • ln 2) ≤ (2 : Rat) • (Y0Rat p + IRat p dd)) :
    v0 • (Y0Rat (p - dd) + c0) + v1 • (Y0Rat (p + dd) + c1) ≤
      (2 : Rat) • (Y0Rat p + (IRat p dd + (1 / 2 : Rat) • (C0 + C1))) := by
  have hv0c : v0 • c0 ≤ C0 + a • HRat (p - dd) + u • c0 := by
    have h1 := qreal_smul_mono_left hv0 hc0_nn; rw [QReal.add_smul, QReal.add_smul, QReal.one_smul] at h1
    exact QReal.le_trans h1 (QReal.add_le_add (QReal.add_le_add hc0_C (QReal.smul_le_smul_of_nonneg ha hc0_H)) (QReal.le_refl _))
  have hv1c : v1 • c1 ≤ C1 + b • HRat (p + dd) + u • c1 := by
    have h1 := qreal_smul_mono_left hv1 hc1_nn; rw [QReal.add_smul, QReal.add_smul, QReal.one_smul] at h1
    exact QReal.le_trans h1 (QReal.add_le_add (QReal.add_le_add hc1_C (QReal.smul_le_smul_of_nonneg hb hc1_H)) (QReal.le_refl _))
  have huB := QReal.smul_le_smul_of_nonneg hu hsumB; rw [QReal.smul_add] at huB
  have h1 : v0 • (Y0Rat (p - dd) + c0) + v1 • (Y0Rat (p + dd) + c1) ≤
      (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) +
        u • (JRat p dd - (2 * dd) • ln 2)) + (C0 + C1) := by
    simp only [QReal.smul_add]
    have h2 := QReal.add_le_add (QReal.le_refl (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd))) (QReal.add_le_add hv0c hv1c)
    have ha_re : (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd)) + (C0 + a • HRat (p - dd) + u • c0 + (C1 + b • HRat (p + dd) + u • c1)) =
        (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) + (C0 + C1)) + (u • c0 + u • c1) := by ac_rfl
    have hb_re : (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) + (C0 + C1)) + u • (JRat p dd - (2 * dd) • ln 2) =
        (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) + u • (JRat p dd - (2 * dd) • ln 2)) + (C0 + C1) := by ac_rfl
    have h3 : (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd)) + (C0 + a • HRat (p - dd) + u • c0 + (C1 + b • HRat (p + dd) + u • c1)) ≤
        (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd) + a • HRat (p - dd) + b • HRat (p + dd) + u • (JRat p dd - (2 * dd) • ln 2)) + (C0 + C1) := by
      rw [ha_re, ← hb_re]; exact QReal.add_le_add (QReal.le_refl _) huB
    have hl_re : v0 • Y0Rat (p - dd) + v0 • c0 + (v1 • Y0Rat (p + dd) + v1 • c1) =
        (v0 • Y0Rat (p - dd) + v1 • Y0Rat (p + dd)) + (v0 • c0 + v1 • c1) := by ac_rfl
    rw [hl_re]; exact QReal.le_trans h2 h3
  have hfin := QReal.le_trans h1 (QReal.add_le_add hdual (QReal.le_refl (C0 + C1)))
  have hrhs : (2 : Rat) • (Y0Rat p + IRat p dd) + (C0 + C1) = (2 : Rat) • (Y0Rat p + (IRat p dd + (1 / 2 : Rat) • (C0 + C1))) := by
    simp only [QReal.smul_add, QReal.smul_smul, show (2 : Rat) * (1 / 2) = 1 by grind, QReal.one_smul]; ac_rfl
  rwa [hrhs] at hfin

private theorem step_geom_combine {k : Nat} {g0 g1 E : QReal} :
    (1 / 2 : Rat) • ((rhoIC ^ k • (g0 + E) + ((1 - rhoIC ^ k) / (1 - rhoIC)) • E) +
                     (rhoIC ^ k • (g1 + E) + ((1 - rhoIC ^ k) / (1 - rhoIC)) • E)) =
    rhoIC ^ k • ((1 / 2 : Rat) • (g0 + g1)) + ((1 - rhoIC ^ (k + 1)) / (1 - rhoIC)) • E := by
  simp only [QReal.smul_add, QReal.smul_smul]
  have hgeom : (1 / 2 : Rat) * rhoIC ^ k + (1 / 2 : Rat) * ((1 - rhoIC ^ k) / (1 - rhoIC)) +
      ((1 / 2 : Rat) * rhoIC ^ k + (1 / 2 : Rat) * ((1 - rhoIC ^ k) / (1 - rhoIC))) =
      (1 - rhoIC ^ (k + 1)) / (1 - rhoIC) := by
    rw [Rat.pow_succ]; have h1mr : 1 - rhoIC ≠ 0 := by unfold rhoIC; grind
    have := Rat.mul_inv_cancel (1 - rhoIC) h1mr; rw [Rat.div_def, Rat.div_def]; grind
  have hcom : (1 / 2 : Rat) * rhoIC ^ k = rhoIC ^ k * (1 / 2 : Rat) := by grind
  calc _ = (rhoIC ^ k * (1 / 2 : Rat)) • g0 + (rhoIC ^ k * (1 / 2 : Rat)) • g1 +
           (((1 / 2 : Rat) * rhoIC ^ k) • E + ((1 / 2 : Rat) * ((1 - rhoIC ^ k) / (1 - rhoIC))) • E +
            (((1 / 2 : Rat) * rhoIC ^ k) • E + ((1 / 2 : Rat) * ((1 - rhoIC ^ k) / (1 - rhoIC))) • E)) := by rw [hcom]; ac_rfl
    _ = _ := by simp only [← QReal.add_smul]; rw [hgeom]

private theorem avg_minority_split {k m : Nat} (hm : 0 < m)
    (π : Fin (width (k + 1) m) → Fin (width (k + 1) m)) (t0 t1 : Tree k m)
    (x : Fin (width (k + 1) m) → Bool) :
    let h := width k m; let y : Fin (2 * h) → Bool := x ∘ π
    (1 / 4 : Rat) * ((totalLeafMinority (.node π t0 t1) x : Rat) / (width (k + 1) m : Rat)) =
      (1 / 2 : Rat) * ((1 / 4 : Rat) * ((totalLeafMinority t0 (leftHalf y) : Rat) / (h : Rat)) +
                       (1 / 4 : Rat) * ((totalLeafMinority t1 (rightHalf y) : Rat) / (h : Rat))) := by
  let h := width k m; let y : Fin (2 * h) → Bool := x ∘ π
  have hh_r : (0 : Rat) < (h : Rat) := rat_natCast_pos (width_pos hm)
  change (1 / 4 : Rat) * (((totalLeafMinority t0 (leftHalf y) + totalLeafMinority t1 (rightHalf y) : Nat) : Rat) / ((2 * h : Nat) : Rat)) = _
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def, show ((2 : Nat) : Rat) = 2 from rfl]
  have h2inv : ((2 : Rat) * (h : Rat))⁻¹ = (1 / 2 : Rat) * (h : Rat)⁻¹ := by
    have h1 : (2 * (h : Rat)) * ((1 / 2 : Rat) * (h : Rat)⁻¹) = 1 := by
      calc _ = (2 * (1 / 2 : Rat)) * ((h : Rat) * (h : Rat)⁻¹) := by grind
        _ = 1 := by rw [Rat.mul_inv_cancel _ (by grind)]; grind
    have h2 := congrArg (fun z => (2 * (h : Rat))⁻¹ * z) h1
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h2; exact h2.symm
  rw [h2inv]; grind

private theorem split_weights_info {h : Nat} (hh : 0 < h)
    {π : Fin (2 * h) → Fin (2 * h)} (hπ : π ∈ SubtreeBudgetPerm.perms (2 * h)) (x : Fin (2 * h) → Bool) :
    0 ≤ (weight x : Rat) / ((2 * h : Nat) : Rat) ∧
    (weight x : Rat) / ((2 * h : Nat) : Rat) ≤ 1 ∧
    0 ≤ ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) / ((2 * h : Nat) : Rat) ∧
    ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) / ((2 * h : Nat) : Rat) ≤ (weight x : Rat) / ((2 * h : Nat) : Rat) ∧
    (weight x : Rat) / ((2 * h : Nat) : Rat) + ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) / ((2 * h : Nat) : Rat) ≤ 1 ∧
    (weight x : Rat) / ((2 * h : Nat) : Rat) - ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) / ((2 * h : Nat) : Rat) =
      (weight (leftHalf (x ∘ π)) : Rat) / (h : Rat) ∧
    (weight x : Rat) / ((2 * h : Nat) : Rat) + ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) / ((2 * h : Nat) : Rat) =
      (weight (rightHalf (x ∘ π)) : Rat) / (h : Rat) := by
  have hh_r : (0 : Rat) < (h : Rat) := rat_natCast_pos hh
  have h2h_r : (0 : Rat) < ((2 * h : Nat) : Rat) := rat_natCast_pos (by omega)
  have hwy : weight (x ∘ π) = weight x := weight_comp_perm hπ x
  have hb : 2 * weight (leftHalf (x ∘ π)) ≤ weight x ∧ weight x ≤ h + weight (leftHalf (x ∘ π)) := by
    have := weight_leftHalf_bounds (x ∘ π); rwa [hwy] at this
  have hsum_w : weight (leftHalf (x ∘ π)) + weight (rightHalf (x ∘ π)) = weight x := by
    have := weight_leftHalf_add_rightHalf (x ∘ π); rwa [hwy] at this
  refine ⟨rat_div_nonneg (rat_natCast_nonneg _) h2h_r,
    by rw [rat_div_le_iff h2h_r, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (weight_le (2 * h) x),
    rat_div_nonneg (rat_natCast_nonneg _) h2h_r,
    rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr (by omega)) h2h_r,
    by rw [rat_div_add_div, rat_div_le_iff h2h_r, ← Rat.natCast_add, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by omega),
    ?_, ?_⟩
  · rw [rat_div_sub_div]
    have hc : (weight x : Rat) - ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) = 2 * (weight (leftHalf (x ∘ π)) : Rat) := by
      have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hb.1); simp only [Rat.natCast_add, Rat.natCast_mul] at this; grind
    rw [hc, Rat.natCast_mul]; exact rat_mul_div_mul_left (by grind) (by grind)
  · rw [rat_div_add_div]
    have hc : (weight x : Rat) + ((weight x - 2 * weight (leftHalf (x ∘ π)) : Nat) : Rat) = 2 * (weight (rightHalf (x ∘ π)) : Rat) := by
      have := congrArg (fun n : Nat => (n : Rat)) (by omega : weight x + (weight x - 2 * weight (leftHalf (x ∘ π))) = 2 * weight (rightHalf (x ∘ π)))
      simp only [Rat.natCast_add, Rat.natCast_mul] at this; exact this
    rw [hc, Rat.natCast_mul]; exact rat_mul_div_mul_left (by grind) (by grind)

private theorem avgLeafMinority_node {R k : Nat}
    {π : Fin (width (k + 1) (2 ^ (6 * R))) → Fin (width (k + 1) (2 ^ (6 * R)))}
    {t0 t1 : Tree k (2 ^ (6 * R))} (hT : ValidTree (.node π t0 t1)) (hok : SubtreeOK_IC R (.node π t0 t1))
    (x : Fin (width (k + 1) (2 ^ (6 * R))) → Bool) {s t s_cap t_eta : Rat}
    (hs : 0 < s) (ht : 0 < t) (hs_cap : 0 < s_cap) (ht_eta : 0 < t_eta)
    (ih : ∀ {T' : Tree k (2 ^ (6 * R))}, ValidTree T' → SubtreeOK_IC R T' →
      ∀ (w : Fin (width k (2 ^ (6 * R))) → Bool) {s' t' : Rat}, 0 < s' → 0 < t' →
        QReal.ofRat ((1 / 4 : Rat) * ((totalLeafMinority T' w : Rat) / (width k (2 ^ (6 * R)) : Rat))) ≤
          (rhoIC ^ k) • gEnv2 s' t' (QReal.ofRat (XRat ((weight w : Rat) / (width k (2 ^ (6 * R)) : Rat))))
            (Y0Rat ((weight w : Rat) / (width k (2 ^ (6 * R)) : Rat)) + subtreeCharge T' w) +
          ((1 - rhoIC ^ k) / (1 - rhoIC)) • (QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
            ((1 / 2 : Rat) * t_eta⁻¹) • ((3 : Rat) • QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹)))) :
    QReal.ofRat ((1 / 4 : Rat) * ((totalLeafMinority (.node π t0 t1) x : Rat) / (width (k + 1) (2 ^ (6 * R)) : Rat))) ≤
      (rhoIC ^ (k + 1)) • gEnv2 s t (QReal.ofRat (XRat ((weight x : Rat) / (width (k + 1) (2 ^ (6 * R)) : Rat))))
        (Y0Rat ((weight x : Rat) / (width (k + 1) (2 ^ (6 * R)) : Rat)) + subtreeCharge (.node π t0 t1) x) +
      ((1 - rhoIC ^ (k + 1)) / (1 - rhoIC)) • (QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
        ((1 / 2 : Rat) * t_eta⁻¹) • ((3 : Rat) • QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹))) := by
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  have hη_nn : (0 : QReal) ≤ QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) :=
    QReal.ofRat_le_ofRat.mpr (by have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (3 * R))); grind)
  have hT_copy := hT; have hok_copy := hok
  rcases hT with ⟨hπ, ht0, ht1⟩; rcases hok with ⟨_, hok0, hok1⟩
  let h := width k (2 ^ (6 * R)); let y : Fin (2 * h) → Bool := x ∘ π
  let x0 := leftHalf y; let x1 := rightHalf y
  let p : Rat := (weight x : Rat) / ((2 * h : Nat) : Rat)
  let dd : Rat := ((weight x - 2 * weight x0 : Nat) : Rat) / ((2 * h : Nat) : Rat)
  have hinfo : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ dd ∧ dd ≤ p ∧ p + dd ≤ 1 ∧
      p - dd = (weight x0 : Rat) / (h : Rat) ∧ p + dd = (weight x1 : Rat) / (h : Rat) :=
    split_weights_info (width_pos hm_pos) hπ x
  rcases hinfo with ⟨hp0, hp1, hd0, hdp, hd1, hl_eq, hs_eq⟩
  obtain ⟨w0, w1, v0, v1, a, b, u, hw0, hw1, hv0, hv1, ha, hb_nn, hu, hv0_le, hv1_le, hwt, hX_in, hY_in⟩ :=
    lemma_dual hp0 hp1 hd0 hdp hd1
  have hC0_H : subtreeCharge t0 x0 ≤ HRat (p - dd) + QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
    rw [hl_eq]; exact subtreeCharge_le_of_ok_ic ht0 hok0 x0
  have hC1_H : subtreeCharge t1 x1 ≤ HRat (p + dd) + QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
    rw [hs_eq]; exact subtreeCharge_le_of_ok_ic ht1 hok1 x1
  obtain ⟨c0, c1, hc0_nn, hc1_nn, hc0_C, hc1_C, hc0_H, hc1_H, hsumB, hC0_le, hC1_le⟩ :=
    clip_children_helper (subtreeCharge_nonneg hm_pos ht0 x0) (subtreeCharge_nonneg hm_pos ht1 x1)
      (HRat_nonneg_aux (by grind) (by grind)) (HRat_nonneg_aux (by grind) (by grind))
      (B_nonneg hd0 hdp hd1) hη_nn hC0_H hC1_H (children_sum_le_B hT_copy hok_copy x)
  have hrho : 0 < rhoIC := by unfold rhoIC; grind
  have h3η_nn : (0 : QReal) ≤ (3 : Rat) • QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
    have := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 3) hη_nn; rwa [QReal.smul_zero] at this
  have hY0l_nn : (0 : QReal) ≤ Y0Rat (p - dd) + c0 := by
    have := QReal.add_le_add (Y0Rat_nonneg (p := p - dd) (by grind) (by grind)) hc0_nn; rwa [QReal.add_zero] at this
  have hY0r_nn : (0 : QReal) ≤ Y0Rat (p + dd) + c1 := by
    have := QReal.add_le_add (Y0Rat_nonneg (p := p + dd) (by grind) (by grind)) hc1_nn; rwa [QReal.add_zero] at this
  obtain ⟨s0', t0', hs0', ht0', hslack0⟩ := gEnv2_add_slack
    (rat_div_pos hs (rat_mul_pos hrho hw0)) (rat_div_pos ht (rat_mul_pos hrho hv0)) hs_cap ht_eta
    (QReal.ofRat_le_ofRat.mpr (XRat_nonneg (p := p - dd) (by grind) (by grind)))
    (QReal.ofRat_le_ofRat.mpr (Rat.le_trans (XRat_le_quarter (p - dd)) (by decide +kernel))) hY0l_nn h3η_nn
  obtain ⟨s1', t1', hs1', ht1', hslack1⟩ := gEnv2_add_slack
    (rat_div_pos hs (rat_mul_pos hrho hw1)) (rat_div_pos ht (rat_mul_pos hrho hv1)) hs_cap ht_eta
    (QReal.ofRat_le_ofRat.mpr (XRat_nonneg (p := p + dd) (by grind) (by grind)))
    (QReal.ofRat_le_ofRat.mpr (Rat.le_trans (XRat_le_quarter (p + dd)) (by decide +kernel))) hY0r_nn h3η_nn
  rw [QReal.add_assoc, QReal.add_assoc] at hslack0 hslack1
  have hg0 := QReal.le_trans (gEnv2_mono hs0' ht0' (QReal.le_refl _) (QReal.add_le_add (QReal.le_refl _) hC0_le)) hslack0
  have hg1 := QReal.le_trans (gEnv2_mono hs1' ht1' (QReal.le_refl _) (QReal.add_le_add (QReal.le_refl _) hC1_le)) hslack1
  have hch0 := ih ht0 hok0 x0 hs0' ht0'; rw [← hl_eq] at hch0
  have hch1 := ih ht1 hok1 x1 hs1' ht1'; rw [← hs_eq] at hch1
  have hrhok_nn : 0 ≤ rhoIC ^ k := rat_pow_nonneg (by grind) k
  have hsum_c := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 / 2) (QReal.add_le_add
    (QReal.le_trans hch0 (QReal.add_le_add (QReal.smul_le_smul_of_nonneg hrhok_nn hg0) (QReal.le_refl _)))
    (QReal.le_trans hch1 (QReal.add_le_add (QReal.smul_le_smul_of_nonneg hrhok_nn hg1) (QReal.le_refl _))))
  rw [step_geom_combine] at hsum_c
  have hX_qr : w0 • QReal.ofRat (XRat (p - dd)) + w1 • QReal.ofRat (XRat (p + dd)) ≤ (2 : Rat) • QReal.ofRat (XRat p) := by
    simp only [← qreal_ofRat_mul, ← QReal.ofRat_add]; exact QReal.ofRat_le_ofRat.mpr hX_in
  have hhold := QReal.smul_le_smul_of_nonneg hrhok_nn
    (gEnv2_holder hs ht hw0 hw1 hv0 hv1 hwt hX_qr (dual_Y_combine ha hb_nn hu hv0_le hv1_le hc0_nn hc1_nn hc0_C hc1_C hc0_H hc1_H hsumB hY_in))
  have hfin := QReal.le_trans hsum_c (QReal.add_le_add hhold (QReal.le_refl _))
  rw [QReal.smul_smul, ← Rat.pow_succ] at hfin
  rw [avg_minority_split hm_pos π t0 t1 x, qreal_ofRat_mul, QReal.ofRat_add]; exact hfin

/-- **Iterated Depth-1 Variational Decay:** Bounds `(1/4)` times mean leaf minority by
    `rhoIC ^ d` times the root envelope `gEnv2` plus geometric slack `E_step`. -/
theorem avgLeafMinority_le_ic {R d : Nat} {T : Tree d (2 ^ (6 * R))}
    (hT : ValidTree T) (hok : SubtreeOK_IC R T)
    (x : Fin (width d (2 ^ (6 * R))) → Bool) {s t s_cap t_eta : Rat}
    (hs : 0 < s) (ht : 0 < t) (hs_cap : 0 < s_cap) (ht_eta : 0 < t_eta) :
    let η : QReal := QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹)
    let E_step : QReal :=
      QReal.ofRat ((3 / 8 : Rat) * s_cap⁻¹ + (1 / 8 : Rat) * s_cap ^ 3 * t_eta ^ 4) +
      ((1 / 2 : Rat) * t_eta⁻¹) • ((3 : Rat) • η)
    QReal.ofRat ((1 / 4 : Rat) * ((totalLeafMinority T x : Rat) / (width d (2 ^ (6 * R)) : Rat))) ≤
      (rhoIC ^ d) • gEnv2 s t (QReal.ofRat (XRat ((weight x : Rat) / (width d (2 ^ (6 * R)) : Rat))))
        (Y0Rat ((weight x : Rat) / (width d (2 ^ (6 * R)) : Rat)) + subtreeCharge T x) +
      ((1 - rhoIC ^ d) / (1 - rhoIC)) • E_step := by
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  induction d generalizing s t with
  | zero =>
    cases T with
    | leaf _ =>
      have hn_r : (0 : Rat) < ((2 ^ (6 * R) : Nat) : Rat) := rat_natCast_pos hm_pos
      have hp0 : 0 ≤ (weight x : Rat) / ((2 ^ (6 * R) : Nat) : Rat) := rat_div_nonneg (rat_natCast_nonneg _) hn_r
      have hp1 : (weight x : Rat) / ((2 ^ (6 * R) : Nat) : Rat) ≤ 1 := by
        rw [rat_div_le_iff hn_r, Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (weight_le (2 ^ (6 * R)) x)
      change QReal.ofRat ((1 / 4 : Rat) * ((totalLeafMinority (.leaf (2 ^ (6 * R))) x : Rat) / ((2 ^ (6 * R) : Nat) : Rat))) ≤ _
      rw [leaf_min_ratio hm_pos x, Rat.pow_zero, QReal.one_smul,
          show (1 - 1 : Rat) / (1 - rhoIC) = 0 by rw [Rat.div_def]; grind, QReal.zero_smul, QReal.add_zero]
      simp only [subtreeCharge, QReal.add_zero]; exact gEnv2_base hp0 hp1 hs ht
  | succ k ih =>
    cases T with
    | node π t0 t1 => exact avgLeafMinority_node hT hok x hs ht hs_cap ht_eta (fun {T'} hTv hokv w {s' t'} hs' ht' => ih hTv hokv w hs' ht')

end ImageCollisionDecay

end
