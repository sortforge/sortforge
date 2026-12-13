module

public import SplitPriceSplineBase

/-!
# `SplitPriceSplineCore`: Properties of `h` and Concavity-Minimum Lemmas

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves `h_zero`, `h_one`, `h_concave`, `h_nonneg`, `h_symm`, `h_le_64`,
`h_env` (`h p ≤ 128 p (1-p)`), `h_lipschitz` (64), and interval/rectangle/triangle
concavity-minimum lemmas.
-/

@[expose] public section

namespace SplitPriceSplineCore

open SplitPriceCert SplinePotential

theorem h_zero : h 0 = 0 := by
  have h1 := h_evalFrac_eq (num := 0) (den := 1) (by omega) (by omega)
  have hv : hTree.evalFrac 0 1 = 0 := by decide +kernel
  simp only [hv] at h1; grind

theorem h_one : h 1 = 0 := by
  have h1 := h_evalFrac_eq (num := 1) (den := 1) (by omega) (by omega)
  have hv : hTree.evalFrac 1 1 = 0 := by decide +kernel
  simp only [hv] at h1; grind

theorem h_concave {p q lam : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * h p + lam * h q ≤ h ((1 - lam) * p + lam * q) := by
  let c := (1 - lam) * p + lam * q
  have hc0 : 0 ≤ c := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) hp0; have := rat_mul_nonneg hl0 hq0; grind
  have hc1 : c ≤ 1 := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ 1 - p by grind); have := rat_mul_nonneg hl0 (show 0 ≤ 1 - q by grind); grind
  have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
  have ⟨s, hs, _, _, heq⟩ := evalTreeRat_mem_seg hTree 0 D c tree_wf
    (by have := rat_mul_nonneg hc0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - c by grind) hDnn; grind)
  have hlp := h_le_segLine hp0 hp1 hs
  have hlq := h_le_segLine hq0 hq1 hs
  have hlin : segLine s c = (1 - lam) * segLine s p + lam * segLine s q := by
    rcases s with ⟨a, b, y0, y1, m⟩; unfold segLine
    have hSh : (Sh : Rat) ≠ 0 := by unfold Sh; decide
    have hD : (D : Rat) ≠ 0 := by unfold D; decide
    have hSD : (Sh : Rat) * (D : Rat) ≠ 0 := by grind
    apply rat_mul_right_cancel hSD; rw [Rat.div_mul_cancel hSD]
    have hc_mul := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - p * (D : Rat)) + (y1 : Rat) * (p * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
    have hq_mul := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - q * (D : Rat)) + (y1 : Rat) * (q * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
    grind
  have hm1 := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ segLine s p - h p by grind)
  have hm2 := rat_mul_nonneg hl0 (show 0 ≤ segLine s q - h q by grind)
  have hc_eq : h c = segLine s c := heq
  change (1 - lam) * h p + lam * h q ≤ h c; grind

theorem h_nonneg {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ h p := by
  have := h_concave (p := 0) (q := 1) (lam := p) (by decide) (by decide) (by decide) (by decide) hp0 hp1
  rw [h_zero, h_one] at this; grind

private theorem symm_partner : ∀ l1 l2, checkSegsSymm l1 l2 = true → ∀ s ∈ l1, ∃ s' ∈ l2,
    s.1 + s'.2.1 = D ∧ s.2.1 + s'.1 = D ∧ s.2.2.1 = s'.2.2.2.1 ∧ s.2.2.2.1 = s'.2.2.1 := by
  intro l1; induction l1 with
  | nil => intro _ _ _ hs; cases hs
  | cons u us ih =>
    intro l2 hsy s hs; cases l2 with
    | nil => simp [checkSegsSymm] at hsy
    | cons v vs =>
      simp only [checkSegsSymm, Bool.and_eq_true, beq_iff_eq] at hsy
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨v, List.mem_cons_self .., hsy.1.1.1.1, hsy.1.1.1.2, hsy.1.1.2, hsy.1.2⟩
      · obtain ⟨s', hs', hprops⟩ := ih vs hsy.2 s hs'; exact ⟨s', List.mem_cons_of_mem _ hs', hprops⟩

private theorem tree_segs_props :
    checkSegsChain hTree.toSegs = true ∧ checkSegsSymm hTree.toSegs hTree.toSegs.reverse = true ∧
    ∃ b0 y1 m0 rest, hTree.toSegs = (0, b0, 0, y1, m0) :: rest ∧ y1 * m0 ≤ 64 * Sh := by
  have htp := tree_props_cert; unfold checkTreeProps at htp
  revert htp
  generalize hTree.toSegs = segs
  intro htp
  cases segs with
  | nil => simp at htp
  | cons s0 rest =>
    rcases s0 with ⟨a0, b0, y0, y1, m0⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htp
    obtain ⟨_, ⟨⟨⟨⟨rfl, rfl⟩, hsl⟩, hch⟩, hsym⟩⟩ := htp
    exact ⟨hch, hsym, b0, y1, m0, rest, rfl, hsl⟩

theorem h_symm {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : h (1 - p) = h p := by
  have ⟨_, hsym, _⟩ := tree_segs_props
  have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
  have ⟨s, hs, hlo, hhi, heq⟩ := evalTreeRat_mem_seg hTree 0 D p tree_wf
    (by have := rat_mul_nonneg hp0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hDnn; grind)
  obtain ⟨s', hs'_rev, ha, hb, hy0, hy1⟩ := symm_partner _ _ hsym s hs
  have hs' : s' ∈ hTree.toSegs := List.mem_reverse.mp hs'_rev
  have hv1 := toSegs_valid hTree 0 D tree_wf s hs
  have hv2 := toSegs_valid hTree 0 D tree_wf s' hs'
  have hm_eq : s.2.2.2.2 = s'.2.2.2.2 :=
    Nat.eq_of_mul_eq_mul_left (show 0 < s.2.1 - s.1 by have := hv1.1; omega)
      (by rw [hv1.2.1, show s.2.1 - s.1 = s'.2.1 - s'.1 by omega, hv2.2.1])
  have hlo' : (s'.1 : Rat) ≤ (1 - p) * (D : Rat) := by have : (s.2.1 : Rat) + (s'.1 : Rat) = (D : Rat) := (by exact_mod_cast hb); grind
  have hhi' : (1 - p) * (D : Rat) ≤ (s'.2.1 : Rat) := by have : (s.1 : Rat) + (s'.2.1 : Rat) = (D : Rat) := (by exact_mod_cast ha); grind
  rw [h_eq_segLine hs' hlo' hhi', show h p = segLine s p from heq]
  rcases s with ⟨a, b, y0, y1, m⟩; rcases s' with ⟨a', b', y0', y1', m'⟩
  simp only at ha hb hy0 hy1 hm_eq; subst hy0; subst hy1; subst hm_eq; unfold segLine; dsimp only
  have ha' : (a : Rat) + (b' : Rat) = (D : Rat) := by exact_mod_cast ha
  have hb' : (b : Rat) + (a' : Rat) = (D : Rat) := by exact_mod_cast hb
  grind

private theorem segSlope_le_64 {s : Seg} (hs : s ∈ hTree.toSegs) : segSlope s ≤ 64 := by
  obtain ⟨hch, _, b0, y1, m0, rest, hsegs, hsl⟩ := tree_segs_props
  have hSh : (0 : Rat) < (Sh : Rat) := by unfold Sh; decide
  have htop : segSlope (0, b0, 0, y1, m0) ≤ 64 := by
    unfold segSlope; dsimp only
    have h1 : (((y1 * m0 : Nat) : Rat)) ≤ (((64 * Sh : Nat) : Rat)) := Rat.natCast_le_natCast.mpr hsl
    rw [Rat.natCast_mul, Rat.natCast_mul] at h1
    have := rat_div_nonneg (show 0 ≤ 64 * (Sh : Rat) - (y1 : Rat) * (m0 : Rat) by grind) hSh
    rw [Rat.div_def] at this ⊢; grind
  have hs' : s ∈ (0, b0, 0, y1, m0) :: rest := by rwa [← hsegs]
  rcases List.mem_cons.mp hs' with rfl | hrest
  · exact htop
  · exact Rat.le_trans ((chain_le_all hTree.toSegs hch
      (fun u hu => let x := toSegs_valid hTree 0 D tree_wf u hu; ⟨x.1, x.2.1⟩)).2 0 b0 0 y1 m0 rest hsegs s hrest).1 htop

theorem h_le_64 {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : h p ≤ 64 * p := by
  obtain ⟨_, _, b0, y1, m0, rest, hsegs, _⟩ := tree_segs_props
  have hs0 : (0, b0, 0, y1, m0) ∈ hTree.toSegs := by rw [hsegs]; exact List.mem_cons_self ..
  have hv0 := toSegs_valid hTree 0 D tree_wf _ hs0
  have hle := h_le_segLine hp0 hp1 hs0
  rw [segLine_eq_point_slope hv0.2.1 hv0.1] at hle
  have htop := segSlope_le_64 hs0
  have := rat_mul_nonneg (show 0 ≤ 64 - segSlope (0, b0, 0, y1, m0) by grind) hp0; grind

theorem h_env {p : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : h p ≤ 128 * p * (1 - p) := by
  by_cases hhalf : p ≤ 1 / 2
  · have h1 := h_le_64 hp0 hp1; have := rat_mul_nonneg hp0 (show 0 ≤ 128 * (1 - p) - 64 by grind); grind
  · have h1 := h_le_64 (show 0 ≤ 1 - p by grind) (show 1 - p ≤ 1 by grind)
    rw [h_symm hp0 hp1] at h1; have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ 128 * p - 64 by grind); grind

theorem h_lipschitz {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (h p - h q).abs ≤ 64 * (p - q).abs := by
  have h1 : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → h u - h v ≤ 64 * (u - v).abs := fun u v hu0 hu1 hv0 hv1 => by
    have ⟨_, hsym, _⟩ := tree_segs_props
    have hDnn : (0 : Rat) ≤ (D : Rat) := by unfold D; decide
    have ⟨sv, hsv, _, _, heqv⟩ := evalTreeRat_mem_seg hTree 0 D v tree_wf
      (by have := rat_mul_nonneg hv0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - v by grind) hDnn; grind)
    have hlu := h_le_segLine hu0 hu1 hsv
    have hsl_ub := segSlope_le_64 hsv
    obtain ⟨sv', hsv'_r, ha, hb, hy0, hy1⟩ := symm_partner _ _ hsym sv hsv
    have hsv' : sv' ∈ hTree.toSegs := List.mem_reverse.mp hsv'_r
    have hv1 := toSegs_valid hTree 0 D tree_wf sv hsv
    have hv2 := toSegs_valid hTree 0 D tree_wf sv' hsv'
    have hm_eq : sv.2.2.2.2 = sv'.2.2.2.2 :=
      Nat.eq_of_mul_eq_mul_left (show 0 < sv.2.1 - sv.1 by have := hv1.1; omega)
        (by rw [hv1.2.1, show sv.2.1 - sv.1 = sv'.2.1 - sv'.1 by omega, hv2.2.1])
    have hneg : segSlope sv = -segSlope sv' := by
      rcases sv with ⟨a, b, y0a, y1a, ma⟩; rcases sv' with ⟨a', b', y0b, y1b, mb⟩
      simp only at hy0 hy1 hm_eq; subst hy0; subst hy1; subst hm_eq; unfold segSlope; dsimp only; grind
    have hsl_lb : -64 ≤ segSlope sv := by have := segSlope_le_64 hsv'; grind
    have heq1 := segLine_eq_point_slope (y0 := sv.2.2.1) (y1 := sv.2.2.2.1) hv1.2.1 hv1.1 u
    have heq2 := segLine_eq_point_slope (y0 := sv.2.2.1) (y1 := sv.2.2.2.1) hv1.2.1 hv1.1 v
    have hdiff : segLine sv u - segLine sv v = segSlope sv * (u - v) := by grind
    have hbound : segSlope sv * (u - v) ≤ 64 * (u - v).abs := by
      unfold Rat.abs; by_cases hlt : u - v < 0
      · have := rat_mul_nonneg (show 0 ≤ segSlope sv + 64 by grind) (show 0 ≤ -(u - v) by grind); grind
      · have := rat_mul_nonneg (show 0 ≤ 64 - segSlope sv by grind) (show 0 ≤ u - v by grind); grind
    have hv_eq : h v = segLine sv v := heqv; grind
  have ha := h1 p q hp0 hp1 hq0 hq1; have hb := h1 q p hq0 hq1 hp0 hp1
  unfold Rat.abs at ha hb ⊢; grind

theorem concave_interval_min {f : Rat → Rat} {a b : Rat}
    (hconc : ∀ x y lam, a ≤ x → x ≤ b → a ≤ y → y ≤ b → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * f x + lam * f y ≤ f ((1 - lam) * x + lam * y))
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) {x : Rat} (hxa : a ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  by_cases hab : a = b
  · have : x = a := by grind
    subst this; exact ha
  · have hpos : 0 < b - a := by grind
    let lam := (x - a) / (b - a)
    have hl0 : 0 ≤ lam := rat_div_nonneg (by grind) hpos
    have hl1 : lam ≤ 1 := by
      have := rat_div_nonneg (show 0 ≤ b - x by grind) hpos
      have hc : lam + (b - x) / (b - a) = 1 := by
        apply rat_mul_right_cancel (show b - a ≠ 0 by grind)
        have h1 := Rat.div_mul_cancel (a := x - a) (show b - a ≠ 0 by grind)
        have h2 := Rat.div_mul_cancel (a := b - x) (show b - a ≠ 0 by grind); grind
      grind
    have hcomb : (1 - lam) * a + lam * b = x := by
      have h1 := Rat.div_mul_cancel (a := x - a) (show b - a ≠ 0 by grind); grind
    have hle := hconc a b lam Rat.le_refl (by grind) (by grind) Rat.le_refl hl0 hl1
    rw [hcomb] at hle
    have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) ha
    have := rat_mul_nonneg hl0 hb; grind

theorem concave_rect_min {f : Rat → Rat → Rat} {a1 b1 a2 b2 : Rat}
    (hx : ∀ y, a2 ≤ y → y ≤ b2 → ∀ u v lam, a1 ≤ u → u ≤ b1 → a1 ≤ v → v ≤ b1 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * f u y + lam * f v y ≤ f ((1 - lam) * u + lam * v) y)
    (hy : ∀ x, a1 ≤ x → x ≤ b1 → ∀ u v lam, a2 ≤ u → u ≤ b2 → a2 ≤ v → v ≤ b2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * f x u + lam * f x v ≤ f x ((1 - lam) * u + lam * v))
    (h00 : 0 ≤ f a1 a2) (h01 : 0 ≤ f a1 b2) (h10 : 0 ≤ f b1 a2) (h11 : 0 ≤ f b1 b2)
    {x y : Rat} (hx1 : a1 ≤ x) (hx2 : x ≤ b1) (hy1 : a2 ≤ y) (hy2 : y ≤ b2) : 0 ≤ f x y :=
  concave_interval_min (hx y hy1 hy2)
    (concave_interval_min (hy a1 Rat.le_refl (by grind)) h00 h01 hy1 hy2)
    (concave_interval_min (hy b1 (by grind) Rat.le_refl) h10 h11 hy1 hy2) hx1 hx2

theorem concave_tri_min {f : Rat → Rat → Rat} {a b : Rat}
    (hconc : ∀ x1 y1 x2 y2 lam, a ≤ x1 → x1 ≤ y1 → y1 ≤ b → a ≤ x2 → x2 ≤ y2 → y2 ≤ b →
      0 ≤ lam → lam ≤ 1 →
      (1 - lam) * f x1 y1 + lam * f x2 y2 ≤ f ((1 - lam) * x1 + lam * x2) ((1 - lam) * y1 + lam * y2))
    (haa : 0 ≤ f a a) (hab : 0 ≤ f a b) (hbb : 0 ≤ f b b)
    {x y : Rat} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) : 0 ≤ f x y := by
  have hdiag : 0 ≤ f y y := concave_interval_min (f := fun t => f t t)
    (fun u v lam hu1 hu2 hv1 hv2 hl0 hl1 => hconc u u v v lam hu1 Rat.le_refl hu2 hv1 Rat.le_refl hv2 hl0 hl1)
    haa hbb (by grind) hyb
  have hleft : 0 ≤ f a y := concave_interval_min (f := fun t => f a t)
    (fun u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have := hconc a u a v lam Rat.le_refl hu1 hu2 Rat.le_refl hv1 hv2 hl0 hl1
      have hba : (1 - lam) * a + lam * a = a := by grind
      rwa [hba] at this) haa hab (by grind) hyb
  exact concave_interval_min (f := fun t => f t y)
    (fun u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have := hconc u y v y lam hu1 hu2 hyb hv1 hv2 hyb hl0 hl1
      have hby : (1 - lam) * y + lam * y = y := by grind
      rwa [hby] at this) hleft hdiag hax hxy

end SplitPriceSplineCore
