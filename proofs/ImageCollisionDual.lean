module

public import ImageCollisionCellAux

/-!
# `ImageCollisionDual`: Complete Proof of Depth-1 Image-Collision Dual Inequality

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves `(α, β)`-rescaling (`rescale_sound`), leaf soundness (`checkLeaf_sound`), k-d tree
induction (`checkTree_sound`), dispatches the 14 certified dyadic strips `[2⁻¹⁵, 1/2] × [0, 1]`,
and combines them with `ImageCollisionSparse` and `p ↔ 1 - p` symmetry to export `lemma_dual`.
-/

@[expose] public section

namespace ImageCollisionDual

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNegLog ImageCollisionLog ImageCollisionSparse ImageCollisionCert ImageCollisionCell ImageCollisionCellAux

private theorem rescale_sound {w0 w1 v0 v1 a b u p d axLo ayLo klo khi : Rat}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hv0 : 0 < v0) (hv1 : 0 < v1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv0l : v0 ≤ 1 + a + u) (hv1l : v1 ≤ 1 + b + u)
    (hwt : (w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8)
    (hXp : 0 < XRat p) (hu34 : u < 3 / 4)
    (hβp : 0 < 8 * XRat p + 3 * AXRat w0 w1 p d) (hup : 0 ≤ 8 * u * XRat p - 3 * AXRat w0 w1 p d)
    (hklo0 : 0 ≤ klo) (hkhi0 : 0 ≤ khi)
    (hklo : QReal.ofRat klo ≤ ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d)
    (hkhi : ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ≤ QReal.ofRat khi)
    (hax : axLo ≤ AXRat w0 w1 p d) (hay : QReal.ofRat ayLo ≤ AYRat v0 v1 a b u p d)
    (hcLo : 0 ≤ ayLo + klo * axLo) (hcHi : 0 ≤ ayLo + khi * axLo) : DualWitness p d := by
  let AX := AXRat w0 w1 p d; let Xs := w0 * XRat (p - d) + w1 * XRat (p + d)
  have hXs_eq : Xs = 2 * XRat p - AX := by unfold Xs AX AXRat; grind
  have hXs_pos : 0 < Xs := by have := rat_mul_pos (by grind : 0 < 3 / 4 - u) hXp; grind
  let α := Xs / (2 * XRat p); let δ := α - 1; let β := 1 - (3 / 4 : Rat) * δ
  have hα_pos : 0 < α := rat_div_pos hXs_pos (by grind)
  have hδ_eq : δ = -AX / (2 * XRat p) := by
    dsimp only [δ, α]; rw [hXs_eq]; have := Rat.mul_inv_cancel (2 * XRat p) (by grind); simp only [Rat.div_def]; grind
  have hβ_pos : 0 < β := by
    rw [show β = (8 * XRat p + 3 * AX) / (8 * XRat p) by dsimp only [β]; rw [hδ_eq]; have := Rat.mul_inv_cancel (XRat p) (by grind); simp only [Rat.div_def]; grind]
    exact rat_div_pos hβp (by grind)
  have hβ0 : β ≠ 0 := fun h => by rw [h] at hβ_pos; exact Rat.lt_irrefl hβ_pos
  have hup_nn : 0 ≤ u + (3 / 4 : Rat) * δ := by
    rw [show u + (3 / 4 : Rat) * δ = (8 * u * XRat p - 3 * AX) / (8 * XRat p) by rw [hδ_eq]; have := Rat.mul_inv_cancel (XRat p) (by grind); simp only [Rat.div_def]; grind]
    exact rat_div_nonneg hup (by grind)
  have hwt' : ((α⁻¹ * w0) ^ 3 * (β⁻¹ * v0) ^ 4)⁻¹ + ((α⁻¹ * w1) ^ 3 * (β⁻¹ * v1) ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8 := by
    rw [inv_scale_w3v4 hα_pos hβ_pos hw0 hv0, inv_scale_w3v4 hα_pos hβ_pos hw1 hv1, ← Rat.mul_add]
    have hnn : 0 ≤ (w0 ^ 3 * v0 ^ 4)⁻¹ + (w1 ^ 3 * v1 ^ 4)⁻¹ := by
      have := rat_inv_pos (rat_mul_pos (rat_pow_pos hw0 3) (rat_pow_pos hv0 4))
      have := rat_inv_pos (rat_mul_pos (rat_pow_pos hw1 3) (rat_pow_pos hv1 4)); grind
    have h7 : α ^ 3 * β ^ 4 ≤ 1 := amgm7_rat (Rat.le_of_lt hα_pos) (Rat.le_of_lt hβ_pos) (by dsimp only [β, δ]; grind)
    exact Rat.le_trans (by simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right h7 hnn) hwt
  have hX' : (α⁻¹ * w0) * XRat (p - d) + (α⁻¹ * w1) * XRat (p + d) ≤ 2 * XRat p := by
    rw [show (α⁻¹ * w0) * XRat (p - d) + (α⁻¹ * w1) * XRat (p + d) = α⁻¹ * Xs by dsimp only [Xs]; grind,
        show α⁻¹ = (2 * XRat p) / Xs from rat_inv_div hXs_pos (by grind), rat_div_mul_cancel (by grind)]; exact Rat.le_refl
  have hβAY_nn : (0 : QReal) ≤ β • AYRat (β⁻¹ * v0) (β⁻¹ * v1) (β⁻¹ * a) (β⁻¹ * b) (β⁻¹ * (u + (3 / 4 : Rat) * δ)) p d := by
    rw [rescale_AY_eq hβ0 rfl (AX := AX) (by rw [hδ_eq]; simp only [Rat.div_def]; rw [rat_inv_mul (by grind : (2 : Rat) ≠ 0) (by grind : XRat p ≠ 0)]; grind)]
    by_cases hAX : 0 ≤ AX
    · have h1 := QReal.smul_le_smul_of_nonneg hAX hklo; rw [← qreal_ofRat_mul] at h1
      have h2 := QReal.add_le_add hay (QReal.le_trans (QReal.ofRat_le_ofRat.mpr (rat_mul_le_mul_of_nonneg_right hax hklo0)) h1)
      rw [← QReal.ofRat_add] at h2; exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind : (0 : Rat) ≤ ayLo + axLo * klo)) h2
    · have h1 := qreal_neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ -AX) hkhi)
      rw [← qreal_ofRat_mul, ← QReal.ofRat_neg, ← QReal.neg_smul, show -(-AX) = AX by grind] at h1
      have h2 := QReal.add_le_add hay (QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by have := rat_mul_le_mul_of_nonneg_right hax hkhi0; grind : axLo * khi ≤ -(-AX * khi))) h1)
      rw [← QReal.ofRat_add] at h2; exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind : (0 : Rat) ≤ ayLo + axLo * khi)) h2
  have hβi := rat_inv_pos hβ_pos; have hAY_nn := QReal.smul_le_smul_of_nonneg (Rat.le_of_lt hβi) hβAY_nn
  rw [QReal.smul_zero, QReal.smul_smul, Rat.inv_mul_cancel β hβ0, QReal.one_smul] at hAY_nn
  have hstep : ∀ v x : Rat, v ≤ 1 + x + u → β⁻¹ * v ≤ 1 + β⁻¹ * x + β⁻¹ * (u + (3 / 4 : Rat) * δ) := fun v x h => by
    have h1 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hβi)
    have hβc := Rat.inv_mul_cancel β hβ0; have h1e : (1 : Rat) = β + (3 / 4 : Rat) * δ := by dsimp only [β]; grind
    have h2 : β⁻¹ * (1 + x + u) = 1 + β⁻¹ * x + β⁻¹ * (u + (3 / 4 : Rat) * δ) := by
      rw [show β⁻¹ * (1 + x + u) = β⁻¹ * β + β⁻¹ * x + β⁻¹ * (u + (3 / 4 : Rat) * δ) by rw [h1e]; grind, hβc]
    rwa [h2] at h1
  exact ⟨α⁻¹ * w0, α⁻¹ * w1, β⁻¹ * v0, β⁻¹ * v1, β⁻¹ * a, β⁻¹ * b, β⁻¹ * (u + (3 / 4 : Rat) * δ),
    rat_mul_pos (rat_inv_pos hα_pos) hw0, rat_mul_pos (rat_inv_pos hα_pos) hw1, rat_mul_pos hβi hv0, rat_mul_pos hβi hv1,
    rat_mul_nonneg (Rat.le_of_lt hβi) ha, rat_mul_nonneg (Rat.le_of_lt hβi) hb, rat_mul_nonneg (Rat.le_of_lt hβi) hup_nn,
    hstep v0 a hv0l, hstep v1 b hv1l, hwt', hX', qreal_le_of_sub_nonneg hAY_nn⟩

private theorem checkVertDirect_sound {p0 p1 pN zN pc dc lc rc w0 w1 v0 v1 : Nat} {θ : Rat}
    (hpN : (θ = 0 ∧ pN = p0) ∨ (θ = 1 ∧ pN = p1)) (hp1 : pN ≤ S_grid / 2) (hz1 : zN ≤ S_grid)
    (hok : checkVertDirect pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN)
      (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true) :
    0 ≤ axLoFn p0 p1 lc rc w0 w1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) ∧
    0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) := by
  unfold checkVertDirect at hok; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hrem, ha⟩, hy⟩
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide); have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  rw [axLoFn_vert hpN hp1 hz1 hrem, ayLoFn_vert hpN hp1 hz1 hrem (w0 := w0) (w1 := w1)]
  exact ⟨rat_div_nonneg (Rat.intCast_le_intCast.mpr ha) (rat_mul_pos hM (rat_mul_pos hS hS)),
         rat_div_nonneg (Rat.intCast_le_intCast.mpr hy) (rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 25) hM) (rat_mul_pos hS hS)) (rat_natCast_pos (by decide)))⟩

private theorem checkVertComb_sound {p0 p1 pN zN pc dc lc rc w0 w1 v0 v1 klo khi : Nat} {θ : Rat}
    (hpN : (θ = 0 ∧ pN = p0) ∨ (θ = 1 ∧ pN = p1)) (hp1 : pN ≤ S_grid / 2) (hz1 : zN ≤ S_grid)
    (hok : checkVertComb pN zN pc dc lc rc w0 w1 v0 v1 klo khi (entropyLo pN)
      (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true) :
    0 < 8 * xpLin p0 p1 θ + 3 * axLoFn p0 p1 lc rc w0 w1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) ∧
    0 ≤ 8 * ((derivedU v0 v1 : Rat) / (M_wt : Rat)) * xpLin p0 p1 θ - 3 * axHiFn pc w0 w1 ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) ∧
    0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) +
      ((klo : Rat) / (K_scale : Rat)) * axLoFn p0 p1 lc rc w0 w1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) ∧
    0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) +
      ((khi : Rat) / (K_scale : Rat)) * axLoFn p0 p1 lc rc w0 w1 θ ((pN : Rat) / (S_grid : Rat)) (((pN : Rat) / (S_grid : Rat)) * ((zN : Rat) / (S_grid : Rat))) := by
  unfold checkVertComb at hok; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hrem, h1⟩, h2⟩, h3⟩, h4⟩
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide); have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  have hU : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide); have hK : (0 : Rat) < (K_scale : Rat) := rat_natCast_pos (by decide)
  have hMSS := rat_mul_pos hM (rat_mul_pos hS hS)
  have h25 := rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 25) hM) (rat_mul_pos hS hS)) hU
  have hxp : xpLin p0 p1 θ = ((pN : Rat) * ((S_grid - pN : Nat) : Rat)) / ((S_grid : Rat) * (S_grid : Rat)) := by
    have hinv := rat_inv_mul (a := (S_grid : Rat)) (b := (S_grid : Rat)) (by grind) (by grind)
    unfold xpLin XRat; rcases hpN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (1 - 0 : Rat) = 1 by grind, Rat.one_mul, Rat.zero_mul, Rat.add_zero, grid_one_sub (by omega)]; simp only [Rat.div_def, hinv]; grind
    · rw [show (1 - 1 : Rat) = 0 by grind, Rat.zero_mul, Rat.one_mul, Rat.zero_add, grid_one_sub (by omega)]; simp only [Rat.div_def, hinv]; grind
  rw [axLoFn_vert hpN hp1 hz1 hrem, axHiFn_vert hp1 hz1 hrem, ayLoFn_vert hpN hp1 hz1 hrem, hxp]
  have hinvM := rat_inv_mul (a := (M_wt : Rat)) (b := (S_grid : Rat) * (S_grid : Rat)) (by grind) (by have := rat_mul_pos hS hS; grind)
  have hinv25 := rat_inv_mul (a := 25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat))) (b := (U_scale : Rat))
    (by have := rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 25) hM) (rat_mul_pos hS hS); grind) (by grind)
  have hinv25' := rat_inv_mul (a := 25 * (M_wt : Rat)) (b := (S_grid : Rat) * (S_grid : Rat)) (by grind) (by have := rat_mul_pos hS hS; grind)
  have hinv25m := rat_inv_mul (a := (25 : Rat)) (b := (M_wt : Rat)) (by grind) (by grind)
  have := Rat.mul_inv_cancel (M_wt : Rat) (by grind); have := Rat.mul_inv_cancel (U_scale : Rat) (by grind)
  have := Rat.mul_inv_cancel (K_scale : Rat) (by grind); have := Rat.mul_inv_cancel (25 : Rat) (by grind)
  have hcomb : ∀ k : Nat, 0 ≤ (K_scale : Int) * ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN)
      (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 + 25 * (U_scale : Int) * (k : Int) * axLoVert pN zN lc rc w0 w1 →
      0 ≤ (ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 : Rat) /
        (25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat)) + ((k : Rat) / (K_scale : Rat)) * ((axLoVert pN zN lc rc w0 w1 : Rat) / ((M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)))) := fun k hk => by
    have hc := Rat.intCast_le_intCast.mpr hk
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, show ((0 : Int) : Rat) = 0 from rfl, show ((25 : Int) : Rat) = 25 from rfl] at hc
    have hdiv := rat_div_nonneg hc (rat_mul_pos hK h25)
    have hinvK := rat_inv_mul (a := (K_scale : Rat)) (b := 25 * (M_wt : Rat) * ((S_grid : Rat) * (S_grid : Rat)) * (U_scale : Rat)) (by grind) (by grind)
    simp only [Rat.div_def, hinvK, hinv25, hinv25', hinv25m, hinvM] at hdiv ⊢
    rwa [show ((K_scale : Rat) * (ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 : Rat) + 25 * (U_scale : Rat) * (k : Rat) * (axLoVert pN zN lc rc w0 w1 : Rat)) * ((K_scale : Rat)⁻¹ * (25⁻¹ * (M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹ * (U_scale : Rat)⁻¹)) =
        (ayVert pN zN pc dc lc rc w0 w1 v0 v1 (entropyLo pN) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 : Rat) * (25⁻¹ * (M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹ * (U_scale : Rat)⁻¹) + (k : Rat) * (K_scale : Rat)⁻¹ * ((axLoVert pN zN lc rc w0 w1 : Rat) * ((M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹)) by grind] at hdiv
  refine ⟨?_, ?_, hcomb klo h3, hcomb khi h4⟩
  · have hc := Rat.intCast_lt_intCast.mpr h1
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, show ((0 : Int) : Rat) = 0 from rfl, show ((8 : Int) : Rat) = 8 from rfl, show ((3 : Int) : Rat) = 3 from rfl] at hc
    have hdiv := rat_div_pos hc hMSS; simp only [Rat.div_def, hinvM] at hdiv ⊢
    rwa [show (8 * (M_wt : Rat) * ((pN : Rat) * ((S_grid - pN : Nat) : Rat)) + 3 * (axLoVert pN zN lc rc w0 w1 : Rat)) * ((M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹) =
        8 * ((pN : Rat) * ((S_grid - pN : Nat) : Rat) * ((S_grid : Rat) * (S_grid : Rat))⁻¹) + 3 * ((axLoVert pN zN lc rc w0 w1 : Rat) * ((M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹)) by grind] at hdiv
  · have hc := Rat.intCast_le_intCast.mpr h2
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_natCast, show ((0 : Int) : Rat) = 0 from rfl, show ((8 : Int) : Rat) = 8 from rfl, show ((3 : Int) : Rat) = 3 from rfl] at hc
    have hdiv := rat_div_nonneg hc hMSS; simp only [Rat.div_def, hinvM] at hdiv ⊢
    rwa [show (8 * (derivedU v0 v1 : Rat) * ((pN : Rat) * ((S_grid - pN : Nat) : Rat)) - 3 * (axHiVert pN zN pc w0 w1 : Rat)) * ((M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹) =
        8 * ((derivedU v0 v1 : Rat) * (M_wt : Rat)⁻¹) * ((pN : Rat) * ((S_grid - pN : Nat) : Rat) * ((S_grid : Rat) * (S_grid : Rat))⁻¹) - 3 * ((axHiVert pN zN pc w0 w1 : Rat) * ((M_wt : Rat)⁻¹ * ((S_grid : Rat) * (S_grid : Rat))⁻¹)) by grind] at hdiv

private theorem trapezoid_params {p0 p1 z0 z1 : Nat} {p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 ≤ S_grid / 2) (hz_ord : z0 < z1) (hz1 : z1 ≤ S_grid)
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : p * ((z0 : Rat) / (S_grid : Rat)) ≤ d) (hd_hi : d ≤ p * ((z1 : Rat) / (S_grid : Rat))) :
    ∃ θ φ : Rat, 0 ≤ θ ∧ θ ≤ 1 ∧ 0 ≤ φ ∧ φ ≤ 1 ∧ 0 < p ∧ p ≤ 1 / 2 ∧ 0 ≤ d ∧ d ≤ p ∧
      p = (1 - θ) * ((p0 : Rat) / (S_grid : Rat)) + θ * ((p1 : Rat) / (S_grid : Rat)) ∧
      d = ((1 - φ) * ((z0 : Rat) / (S_grid : Rat)) + φ * ((z1 : Rat) / (S_grid : Rat))) * p := by
  have hS : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos (by decide)
  let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat); let z0r := (z0 : Rat) / (S_grid : Rat); let z1r := (z1 : Rat) / (S_grid : Rat)
  have hpp : 0 < p := by have := rat_div_pos (rat_natCast_pos hp0) hS; grind
  have hdp_pos : 0 < p1r - p0r := by have := Rat.natCast_lt_natCast.mpr hp_ord; have := rat_div_pos (by grind : 0 < (p1 : Rat) - (p0 : Rat)) hS; rwa [rat_div_sub_div]
  have hdz_pos : 0 < z1r - z0r := by have := Rat.natCast_lt_natCast.mpr hz_ord; have := rat_div_pos (by grind : 0 < (z1 : Rat) - (z0 : Rat)) hS; rwa [rat_div_sub_div]
  refine ⟨(p - p0r) / (p1r - p0r), (d / p - z0r) / (z1r - z0r), rat_div_nonneg (by grind) hdp_pos, by rw [rat_div_le_iff hdp_pos]; grind,
    rat_div_nonneg (by rw [show 0 ≤ d / p - z0r ↔ z0r ≤ d / p by grind, rat_le_div_iff hpp]; grind) hdz_pos,
    by rw [rat_div_le_iff hdz_pos, show d / p - z0r ≤ 1 * (z1r - z0r) ↔ d / p ≤ z1r by grind, rat_div_le_iff hpp]; grind, hpp,
    by have : p1r ≤ 1 / 2 := by rw [rat_div_le_iff hS]; have := Rat.natCast_le_natCast.mpr (by omega : 2 * p1 ≤ S_grid); rw [Rat.natCast_mul] at this; grind
       grind,
    by have := rat_mul_nonneg (by grind : 0 ≤ p) (rat_div_nonneg (rat_natCast_nonneg z0) hS); grind,
    by have : z1r ≤ 1 := by rw [rat_div_le_iff hS]; have := Rat.natCast_le_natCast.mpr hz1; grind
       have := Rat.mul_le_mul_of_nonneg_left this (by grind : 0 ≤ p); grind,
    by have := rat_div_mul_cancel (a := p - p0r) (b := p1r - p0r) (by grind); grind,
    by have := rat_div_mul_cancel (a := d / p - z0r) (b := z1r - z0r) (by grind); have := rat_div_mul_cancel (a := d) (b := p) (by grind); grind⟩

private theorem checkLeaf_comb {p0 p1 z0 z1 pc dc lc rc w0 w1 v0 v1 klo khi : Nat} {θ φ p d : Rat}
    (hp1 : p1 ≤ S_grid / 2) (hp_ord : p0 < p1) (hz_ord : z0 < z1) (hz1 : z1 ≤ S_grid) (hw0 : 0 < w0) (hw1 : 0 < w1) (hv0 : 0 < v0) (hv1 : 0 < v1)
    (hwt_r : (((w0 : Rat) / (M_wt : Rat)) ^ 3 * ((v0 : Rat) / (M_wt : Rat)) ^ 4)⁻¹ + (((w1 : Rat) / (M_wt : Rat)) ^ 3 * ((v1 : Rat) / (M_wt : Rat)) ^ 4)⁻¹ ≤ 2 * rhoIC ^ 8)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hpp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hp_eq : p = (1 - θ) * ((p0 : Rat) / (S_grid : Rat)) + θ * ((p1 : Rat) / (S_grid : Rat)))
    (hd_eq : d = ((1 - φ) * ((z0 : Rat) / (S_grid : Rat)) + φ * ((z1 : Rat) / (S_grid : Rat))) * p)
    (hax_le : axLoFn p0 p1 lc rc w0 w1 θ p d ≤ AXRat ((w0 : Rat) / (M_wt : Rat)) ((w1 : Rat) / (M_wt : Rat)) p d)
    (hay_le : QReal.ofRat (ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d) ≤ AYRat ((v0 : Rat) / (M_wt : Rat)) ((v1 : Rat) / (M_wt : Rat)) ((derivedA v0 v1 : Rat) / (M_wt : Rat)) ((derivedB v0 v1 : Rat) / (M_wt : Rat)) ((derivedU v0 v1 : Rat) / (M_wt : Rat)) p d)
    (haxB : axLoFn p0 p1 lc rc w0 w1 θ p d = bilin θ φ (axLoFn p0 p1 lc rc w0 w1 0 ((p0 : Rat) / (S_grid : Rat)) (((p0 : Rat) / (S_grid : Rat)) * ((z0 : Rat) / (S_grid : Rat)))) (axLoFn p0 p1 lc rc w0 w1 0 ((p0 : Rat) / (S_grid : Rat)) (((p0 : Rat) / (S_grid : Rat)) * ((z1 : Rat) / (S_grid : Rat)))) (axLoFn p0 p1 lc rc w0 w1 1 ((p1 : Rat) / (S_grid : Rat)) (((p1 : Rat) / (S_grid : Rat)) * ((z0 : Rat) / (S_grid : Rat)))) (axLoFn p0 p1 lc rc w0 w1 1 ((p1 : Rat) / (S_grid : Rat)) (((p1 : Rat) / (S_grid : Rat)) * ((z1 : Rat) / (S_grid : Rat)))))
    (hayB : bilin θ φ (ayLoFn p0 p1 pc dc lc rc v0 v1 0 ((p0 : Rat) / (S_grid : Rat)) (((p0 : Rat) / (S_grid : Rat)) * ((z0 : Rat) / (S_grid : Rat)))) (ayLoFn p0 p1 pc dc lc rc v0 v1 0 ((p0 : Rat) / (S_grid : Rat)) (((p0 : Rat) / (S_grid : Rat)) * ((z1 : Rat) / (S_grid : Rat)))) (ayLoFn p0 p1 pc dc lc rc v0 v1 1 ((p1 : Rat) / (S_grid : Rat)) (((p1 : Rat) / (S_grid : Rat)) * ((z0 : Rat) / (S_grid : Rat)))) (ayLoFn p0 p1 pc dc lc rc v0 v1 1 ((p1 : Rat) / (S_grid : Rat)) (((p1 : Rat) / (S_grid : Rat)) * ((z1 : Rat) / (S_grid : Rat)))) ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d)
    (hu34_n : 4 * derivedU v0 v1 < 3 * M_wt)
    (hklo : QReal.ofRat ((klo : Rat) / (K_scale : Rat)) ≤ ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d)
    (hkhi : ((3 / 4 : Rat) * (XRat p)⁻¹) • YMax p d ≤ QReal.ofRat ((khi : Rat) / (K_scale : Rat)))
    (v00 : checkVertComb p0 z0 pc dc lc rc w0 w1 v0 v1 klo khi (entropyLo p0) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true)
    (v01 : checkVertComb p0 z1 pc dc lc rc w0 w1 v0 v1 klo khi (entropyLo p0) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true)
    (v10 : checkVertComb p1 z0 pc dc lc rc w0 w1 v0 v1 klo khi (entropyLo p1) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true)
    (v11 : checkVertComb p1 z1 pc dc lc rc w0 w1 v0 v1 klo khi (entropyLo p1) (negLog lc).2 (negLog (S_grid - lc)).2 (negLog rc).2 (negLog (S_grid - rc)).2 (negLog dc).2 = true) :
    DualWitness p d := by
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide); have hK : (0 : Rat) < (K_scale : Rat) := rat_natCast_pos (by decide)
  let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat); let z0r := (z0 : Rat) / (S_grid : Rat); let z1r := (z1 : Rat) / (S_grid : Rat)
  have c00 := checkVertComb_sound (p0 := p0) (p1 := p1) (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) v00
  have c01 := checkVertComb_sound (p0 := p0) (p1 := p1) (Or.inl ⟨rfl, rfl⟩) (by omega) hz1 v01
  have c10 := checkVertComb_sound (p0 := p0) (p1 := p1) (Or.inr ⟨rfl, rfl⟩) hp1 (by omega) v10
  have c11 := checkVertComb_sound (p0 := p0) (p1 := p1) (Or.inr ⟨rfl, rfl⟩) hp1 hz1 v11
  have hxp_le : xpLin p0 p1 θ ≤ XRat p := by rw [hp_eq]; exact XRat_concave hθ0 hθ1
  have hxpB : xpLin p0 p1 θ = bilin θ φ (xpLin p0 p1 0) (xpLin p0 p1 0) (xpLin p0 p1 1) (xpLin p0 p1 1) := by unfold xpLin bilin; grind
  have haxHiB : axHiFn pc w0 w1 p d ≤ bilin θ φ (axHiFn pc w0 w1 p0r (p0r * z0r)) (axHiFn pc w0 w1 p0r (p0r * z1r))
      (axHiFn pc w0 w1 p1r (p1r * z0r)) (axHiFn pc w0 w1 p1r (p1r * z1r)) := by rw [hd_eq, hp_eq]; exact axHiFn_bilin hθ0 hθ1 hφ0 hφ1
  have hadd_le : ∀ a b c : Rat, a ≤ b → 0 ≤ a + c → 0 ≤ b + c := fun _ _ _ _ _ => by grind
  have hβp : 0 < 8 * XRat p + 3 * AXRat ((w0 : Rat) / (M_wt : Rat)) ((w1 : Rat) / (M_wt : Rat)) p d := by
    have hb := bilin_pos hθ0 hθ1 hφ0 hφ1 c00.1 c01.1 c10.1 c11.1; rw [bilin_lin, ← hxpB, ← haxB] at hb
    exact (show ∀ a1 a2 b1 b2 : Rat, a1 ≤ a2 → b1 ≤ b2 → 0 < 8 * a1 + 3 * b1 → 0 < 8 * a2 + 3 * b2 from fun _ _ _ _ _ _ _ => by grind) _ _ _ _ hxp_le hax_le hb
  have hup : 0 ≤ 8 * ((derivedU v0 v1 : Rat) / (M_wt : Rat)) * XRat p - 3 * AXRat ((w0 : Rat) / (M_wt : Rat)) ((w1 : Rat) / (M_wt : Rat)) p d := by
    have hb := bilin_nonneg hθ0 hθ1 hφ0 hφ1 c00.2.1 c01.2.1 c10.2.1 c11.2.1
    have hux := Rat.mul_le_mul_of_nonneg_left hxp_le (rat_mul_nonneg (by grind : (0 : Rat) ≤ 8) (rat_div_nonneg (rat_natCast_nonneg (derivedU v0 v1)) hM))
    rw [bilin_sub, ← hxpB] at hb
    exact (show ∀ a1 a2 b1 b2 b3 : Rat, a1 ≤ a2 → b1 ≤ b2 → b2 ≤ b3 → 0 ≤ a1 - 3 * b3 → 0 ≤ a2 - 3 * b1 from fun _ _ _ _ _ _ _ _ _ => by grind) _ _ _ _ _ hux (AXRat_le_axHiFn (pc := pc)) haxHiB hb
  have hcombK : ∀ k : Rat,
      0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z0r) + k * axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z0r) →
      0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z1r) + k * axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z1r) →
      0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z0r) + k * axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z0r) →
      0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z1r) + k * axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z1r) →
      0 ≤ ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d + k * axLoFn p0 p1 lc rc w0 w1 θ p d := fun k h00 h01 h10 h11 => by
    have hb := bilin_nonneg hθ0 hθ1 hφ0 hφ1 h00 h01 h10 h11
    have h1 := bilin_lin 1 k θ φ (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z1r))
      (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z1r))
      (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z0r)) (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z1r))
      (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z0r)) (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z1r))
    simp only [Rat.one_mul] at h1; rw [h1, ← haxB] at hb; exact hadd_le _ _ _ hayB hb
  have hcLo := hcombK ((klo : Rat) / (K_scale : Rat)) c00.2.2.1 c01.2.2.1 c10.2.2.1 c11.2.2.1
  have hcHi := hcombK ((khi : Rat) / (K_scale : Rat)) c00.2.2.2 c01.2.2.2 c10.2.2.2 c11.2.2.2
  have hu34 : (derivedU v0 v1 : Rat) / (M_wt : Rat) < 3 / 4 := by
    have hlt := Rat.natCast_lt_natCast.mpr hu34_n; simp only [Rat.natCast_mul] at hlt
    have := rat_mul_pos (by grind : 0 < 3 * (M_wt : Rat) - 4 * (derivedU v0 v1 : Rat)) (rat_inv_pos hM)
    have := Rat.mul_inv_cancel (M_wt : Rat) (by grind); simp only [Rat.div_def]; grind
  have ⟨hdv0, hdv1⟩ := derived_le v0 v1
  exact rescale_sound (rat_div_pos (rat_natCast_pos hw0) hM) (rat_div_pos (rat_natCast_pos hw1) hM)
    (rat_div_pos (rat_natCast_pos hv0) hM) (rat_div_pos (rat_natCast_pos hv1) hM)
    (rat_div_nonneg (rat_natCast_nonneg _) hM) (rat_div_nonneg (rat_natCast_nonneg _) hM)
    hdv0 hdv1 hwt_r (by unfold XRat; exact rat_mul_pos hpp (by grind))
    hu34 hβp hup (rat_div_nonneg (rat_natCast_nonneg _) hK) (rat_div_nonneg (rat_natCast_nonneg _) hK) hklo hkhi hax_le hay_le hcLo hcHi

theorem checkLeaf_sound {p0 p1 z0 z1 w0 w1 v0 v1 : Nat} {p d : Rat}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 ≤ S_grid / 2) (hz_ord : z0 < z1) (hz1 : z1 ≤ S_grid)
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : p * ((z0 : Rat) / (S_grid : Rat)) ≤ d) (hd_hi : d ≤ p * ((z1 : Rat) / (S_grid : Rat)))
    (hok : checkLeaf p0 p1 z0 z1 w0 w1 v0 v1 = true) : DualWitness p d := by
  unfold checkLeaf at hok; split at hok; · exact absurd hok (by decide)
  rename_i hwt; have hwt_t : weightsOk w0 w1 v0 v1 = true := by cases hw : weightsOk w0 w1 v0 v1 <;> simp_all
  obtain ⟨hw0, hw1, hv0, hv1, hwt_r⟩ := weightsOk_sound hwt_t
  simp +zetaHave only [] at hok; split at hok; · exact absurd hok (by decide)
  split at hok; · exact absurd hok (by decide)
  rename_i hbd; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbd
  let pc := (p0 + p1) / 2; let dc := (pc * ((z0 + z1) / 2)) / S_grid; let lc := pc - dc; let rc := pc + dc
  have hdc0 : 0 < dc := Nat.pos_of_ne_zero hbd.1.1; have hlc0 : 0 < lc := Nat.pos_of_ne_zero hbd.1.2; have hrc1 : rc < S_grid := Nat.lt_of_not_le hbd.2
  obtain ⟨θ, φ, hθ0, hθ1, hφ0, hφ1, hpp, hp_half, hd0, hdp, hp_eq, hd_eq⟩ :=
    trapezoid_params hp0 hp_ord hp1 hz_ord hz1 hp_lo hp_hi hd_lo hd_hi
  have hM : (0 : Rat) < (M_wt : Rat) := rat_natCast_pos (by decide)
  let p0r := (p0 : Rat) / (S_grid : Rat); let p1r := (p1 : Rat) / (S_grid : Rat); let z0r := (z0 : Rat) / (S_grid : Rat); let z1r := (z1 : Rat) / (S_grid : Rat)
  have hax_le := axLoFn_le_AXRat (lc := lc) (rc := rc) (w0 := w0) (w1 := w1) (d := d) hθ0 hθ1 hp_eq
  have hay_le := ayLoFn_le_AYRat (pc := pc) (dc := dc) (lc := lc) (rc := rc) (v0 := v0) (v1 := v1)
    hp0 hp_ord (by omega) hdc0 hlc0 (by omega) (by omega) hrc1 (by omega) hθ0 hθ1 hp_eq hd0 hdp (by grind)
  have haxB : axLoFn p0 p1 lc rc w0 w1 θ p d = bilin θ φ (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z0r)) (axLoFn p0 p1 lc rc w0 w1 0 p0r (p0r * z1r))
      (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z0r)) (axLoFn p0 p1 lc rc w0 w1 1 p1r (p1r * z1r)) := by rw [hd_eq, hp_eq]; exact axLoFn_bilin p0 p1 lc rc w0 w1 θ φ z0r z1r
  have hayB : bilin θ φ (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 0 p0r (p0r * z1r))
      (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z0r)) (ayLoFn p0 p1 pc dc lc rc v0 v1 1 p1r (p1r * z1r)) ≤
      ayLoFn p0 p1 pc dc lc rc v0 v1 θ p d := by rw [hd_eq, hp_eq]; exact ayLoFn_bilin hθ0 hθ1 hφ0 hφ1
  split at hok
  · rename_i hdir; simp only [Bool.and_eq_true] at hdir; rcases hdir with ⟨⟨⟨v00, v01⟩, v10⟩, v11⟩
    have c00 := checkVertDirect_sound (p0 := p0) (p1 := p1) (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) v00
    have c01 := checkVertDirect_sound (p0 := p0) (p1 := p1) (Or.inl ⟨rfl, rfl⟩) (by omega) hz1 v01
    have c10 := checkVertDirect_sound (p0 := p0) (p1 := p1) (Or.inr ⟨rfl, rfl⟩) hp1 (by omega) v10
    have c11 := checkVertDirect_sound (p0 := p0) (p1 := p1) (Or.inr ⟨rfl, rfl⟩) hp1 hz1 v11
    have hax0 := Rat.le_trans (by rw [haxB]; exact bilin_nonneg hθ0 hθ1 hφ0 hφ1 c00.1 c01.1 c10.1 c11.1) hax_le
    have hay0 := QReal.le_trans (QReal.ofRat_le_ofRat.mpr (Rat.le_trans (bilin_nonneg hθ0 hθ1 hφ0 hφ1 c00.2 c01.2 c10.2 c11.2) hayB)) hay_le
    have ⟨hdv0, hdv1⟩ := derived_le v0 v1
    exact ⟨_, _, _, _, _, _, _, rat_div_pos (rat_natCast_pos hw0) hM, rat_div_pos (rat_natCast_pos hw1) hM,
      rat_div_pos (rat_natCast_pos hv0) hM, rat_div_pos (rat_natCast_pos hv1) hM,
      rat_div_nonneg (rat_natCast_nonneg _) hM, rat_div_nonneg (rat_natCast_nonneg _) hM,
      rat_div_nonneg (rat_natCast_nonneg _) hM, hdv0, hdv1, hwt_r, by unfold AXRat at hax0; grind, qreal_le_of_sub_nonneg hay0⟩
  · split at hok; · exact absurd hok (by decide)
    rename_i hpre
    have hpre_t := (show ∀ b : Bool, ¬((!b) = true) → b = true from fun b => by cases b <;> decide) _ hpre
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre_t hok
    rcases hpre_t with ⟨⟨hu34_n, hnumLo⟩, hnumHi⟩; rcases hok with ⟨⟨⟨v00, v01⟩, v10⟩, v11⟩
    have ⟨hklo, hkhi⟩ := klo_khi_bounds hp0 hp_ord hp1 hp_lo hp_hi hd_lo hd_hi hnumLo hnumHi
    exact checkLeaf_comb hp1 hp_ord hz_ord hz1 hw0 hw1 hv0 hv1 hwt_r hθ0 hθ1 hφ0 hφ1 hpp hp_half hp_eq hd_eq
      hax_le hay_le haxB hayB hu34_n hklo hkhi v00 v01 v10 v11

theorem checkTree_sound {p0 p1 z0 z1 : Nat} {t : CellTree}
    (hp0 : 0 < p0) (hp_ord : p0 < p1) (hp1 : p1 ≤ S_grid / 2) (hz_ord : z0 < z1) (hz1 : z1 ≤ S_grid)
    (hok : checkTree p0 p1 z0 z1 t = true) {p d : Rat}
    (hp_lo : (p0 : Rat) / (S_grid : Rat) ≤ p) (hp_hi : p ≤ (p1 : Rat) / (S_grid : Rat))
    (hd_lo : p * ((z0 : Rat) / (S_grid : Rat)) ≤ d) (hd_hi : d ≤ p * ((z1 : Rat) / (S_grid : Rat))) :
    DualWitness p d := by
  induction t generalizing p0 p1 z0 z1 with
  | leaf w0 w1 v0 v1 => exact checkLeaf_sound hp0 hp_ord hp1 hz_ord hz1 hp_lo hp_hi hd_lo hd_hi hok
  | splitP c0 c1 ih0 ih1 =>
    unfold checkTree at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok; obtain ⟨heven, h0, h1⟩ := hok
    by_cases hle : p ≤ (((p0 + p1) / 2 : Nat) : Rat) / (S_grid : Rat)
    · exact ih0 hp0 (by omega) (by omega) hz_ord hz1 h0 hp_lo hle hd_lo hd_hi
    · exact ih1 (by omega) (by omega) hp1 hz_ord hz1 h1 (by grind) hp_hi hd_lo hd_hi
  | splitZ c0 c1 ih0 ih1 =>
    unfold checkTree at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok; obtain ⟨heven, h0, h1⟩ := hok
    by_cases hle : d ≤ p * ((((z0 + z1) / 2 : Nat) : Rat) / (S_grid : Rat))
    · exact ih0 hp0 hp_ord hp1 (by omega) (by omega) h0 hp_lo hp_hi hd_lo hle
    · exact ih1 hp0 hp_ord hp1 (by omega) hz1 h1 hp_lo hp_hi (by grind) hd_hi

private theorem strip_div (k : Nat) (hk : k ≤ 15) : S_grid / 2 ^ k = 2 ^ (30 - k) := by
  have hS : S_grid = 2 ^ (30 - k) * 2 ^ k := by unfold S_grid; rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
  rw [hS, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

private theorem strip_frac (k : Nat) (hk : k ≤ 15) :
    ((S_grid / 2 ^ k : Nat) : Rat) / (S_grid : Rat) = 1 / ((2 ^ k : Nat) : Rat) := by
  have hS : S_grid = 2 ^ (30 - k) * 2 ^ k := by unfold S_grid; rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
  rw [strip_div k hk, hS, Rat.natCast_mul]
  have h1 : (0 : Rat) < ((2 ^ (30 - k) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have h2 : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [show ((2 ^ (30 - k) : Nat) : Rat) / (((2 ^ (30 - k) : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) = (((2 ^ (30 - k) : Nat) : Rat) * 1) / (((2 ^ (30 - k) : Nat) : Rat) * ((2 ^ k : Nat) : Rat)) by grind]
  exact rat_mul_div_mul_left (by grind) (by grind)

private theorem lemma_dual_half {p d : Rat} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) (hd0 : 0 ≤ d) (hdp : d ≤ p) : DualWitness p d := by
  by_cases hsp : p ≤ 1 / 32768; · exact lemma_dual_sparse hp0 hsp hd0 hdp
  have hstrip : ∀ (k : Nat) (t : CellTree), 2 ≤ k → k ≤ 15 → checkTree (S_grid / 2 ^ k) (S_grid / 2 ^ (k - 1)) 0 S_grid t = true →
      1 / ((2 ^ k : Nat) : Rat) ≤ p → p ≤ 1 / ((2 ^ (k - 1) : Nat) : Rat) → DualWitness p d := by
    intro k t hk2 hk15 hok hlo hhi
    have hlt1 : S_grid / 2 ^ k < S_grid / 2 ^ (k - 1) := by
      rw [strip_div k hk15, strip_div (k - 1) (by omega), show 30 - (k - 1) = (30 - k) + 1 by omega, Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := 30 - k) (by decide); omega
    have hle2 : S_grid / 2 ^ (k - 1) ≤ S_grid / 2 := Nat.div_le_div_left (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ k - 1); simpa using this) (by decide)
    rw [← strip_frac k hk15] at hlo; rw [← strip_frac (k - 1) (by omega)] at hhi
    exact checkTree_sound (by rw [strip_div k hk15]; exact Nat.pow_pos (by decide)) hlt1 hle2 (by decide) (Nat.le_refl _) hok hlo hhi
      (by rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul, Rat.mul_zero]; exact hd0)
      (by rw [show (S_grid : Rat) / (S_grid : Rat) = 1 by rw [Rat.div_def, Rat.mul_inv_cancel _ (by have := rat_natCast_pos (by decide : 0 < S_grid); grind)], Rat.mul_one]; exact hdp)
  by_cases h2 : 1 / 4 ≤ p; · exact hstrip 2 stripTree2 (by decide) (by decide) strip2_ok (by grind) (by grind)
  by_cases h3 : 1 / 8 ≤ p; · exact hstrip 3 stripTree3 (by decide) (by decide) strip3_ok (by grind) (by grind)
  by_cases h4 : 1 / 16 ≤ p; · exact hstrip 4 stripTree4 (by decide) (by decide) strip4_ok (by grind) (by grind)
  by_cases h5 : 1 / 32 ≤ p; · exact hstrip 5 stripTree5 (by decide) (by decide) strip5_ok (by grind) (by grind)
  by_cases h6 : 1 / 64 ≤ p; · exact hstrip 6 stripTree6 (by decide) (by decide) strip6_ok (by grind) (by grind)
  by_cases h7 : 1 / 128 ≤ p; · exact hstrip 7 stripTree7 (by decide) (by decide) strip7_ok (by grind) (by grind)
  by_cases h8 : 1 / 256 ≤ p; · exact hstrip 8 stripTree8 (by decide) (by decide) strip8_ok (by grind) (by grind)
  by_cases h9 : 1 / 512 ≤ p; · exact hstrip 9 stripTree9 (by decide) (by decide) strip9_ok (by grind) (by grind)
  by_cases h10 : 1 / 1024 ≤ p; · exact hstrip 10 stripTree10 (by decide) (by decide) strip10_ok (by grind) (by grind)
  by_cases h11 : 1 / 2048 ≤ p; · exact hstrip 11 stripTree11 (by decide) (by decide) strip11_ok (by grind) (by grind)
  by_cases h12 : 1 / 4096 ≤ p; · exact hstrip 12 stripTree12 (by decide) (by decide) strip12_ok (by grind) (by grind)
  by_cases h13 : 1 / 8192 ≤ p; · exact hstrip 13 stripTree13 (by decide) (by decide) strip13_ok (by grind) (by grind)
  by_cases h14 : 1 / 16384 ≤ p; · exact hstrip 14 stripTree14 (by decide) (by decide) strip14_ok (by grind) (by grind)
  exact hstrip 15 stripTree15 (by decide) (by decide) strip15_ok (by grind) (by grind)

/-- **Lemma `dual`:** For every allowed rational transition `(p, d)`, there exists a valid
    Depth-1 image-collision dual witness at `ρ = 9347 / 10000`. -/
theorem lemma_dual {p d : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd0 : 0 ≤ d) (hdp : d ≤ p) (hd1 : p + d ≤ 1) : DualWitness p d := by
  by_cases hp : p ≤ 1 / 2; · exact lemma_dual_half hp0 hp hd0 hdp
  obtain ⟨w0, w1, v0, v1, a, b, u, hw0, hw1, hv0, hv1, ha, hb, hu, hv0l, hv1l, hwt, hX, hY⟩ :=
    lemma_dual_half (p := 1 - p) (d := d) (by grind) (by grind) hd0 (by grind)
  refine ⟨w1, w0, v1, v0, b, a, u, hw1, hw0, hv1, hv0, hb, ha, hu, hv1l, hv0l, by rwa [Rat.add_comm], ?_, ?_⟩
  · rw [show 1 - p - d = 1 - (p + d) by grind, show 1 - p + d = 1 - (p - d) by grind, XRat_symm (p + d), XRat_symm (p - d), XRat_symm p] at hX; grind
  · rw [show 1 - p - d = 1 - (p + d) by grind, show 1 - p + d = 1 - (p - d) by grind, Y0Rat_symm (p + d), Y0Rat_symm (p - d), Y0Rat_symm p, HRat_symm (p + d), HRat_symm (p - d), JRat_symm p d, IRat_symm p d] at hY
    rwa [show v1 • Y0Rat (p - d) + v0 • Y0Rat (p + d) + b • HRat (p - d) + a • HRat (p + d) + u • (JRat p d - (2 * d) • ln 2) =
      v0 • Y0Rat (p + d) + v1 • Y0Rat (p - d) + a • HRat (p + d) + b • HRat (p - d) + u • (JRat p d - (2 * d) • ln 2) by ac_rfl]

end ImageCollisionDual

end
