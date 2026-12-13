module

public import SplitPriceSplinePool

/-!
# `SplitPriceSplineCoarse`: Coarse-Cell Chord Envelope for `h` and `G`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Lifts `coarse_errs_cert` to prove that every `x ∈ [0, 1]` lies in a coarse cell
`[a / 160, b / 160]` with error `d` such that:
- `h x ≤ chord h (a/160) (b/160) x + d / Sh`,
- `G x ≤ chord G (a/160) (b/160) x + d / (2 * Sh)`,
- and every cell is contained in a single tilt interval `[k/20, (k+1)/20]`.
-/

@[expose] public section

namespace SplitPriceSpline2D

open SplitPriceCert SplitPriceSplineCore SplitPriceSpline1D
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

def chord (f : Rat → Rat) (a b x : Rat) : Rat :=
  ((b - x) * f a + (x - a) * f b) / (b - a)

theorem chord_at_left (f : Rat → Rat) {a b : Rat} (hab : a ≠ b) : chord f a b a = f a := by
  unfold chord; have : b - a ≠ 0 := by grind
  apply rat_mul_right_cancel this; rw [Rat.div_mul_cancel this]; grind

theorem chord_at_right (f : Rat → Rat) {a b : Rat} (hab : a ≠ b) : chord f a b b = f b := by
  unfold chord; have : b - a ≠ 0 := by grind
  apply rat_mul_right_cancel this; rw [Rat.div_mul_cancel this]; grind

theorem chord_affine (f : Rat → Rat) {a b : Rat} (hab : a ≠ b) (x y lam : Rat) :
    chord f a b ((1 - lam) * x + lam * y) = (1 - lam) * chord f a b x + lam * chord f a b y := by
  unfold chord; have hne : b - a ≠ 0 := by grind
  apply rat_mul_right_cancel hne; rw [Rat.div_mul_cancel hne]
  have hx := Rat.div_mul_cancel (a := (b - x) * f a + (x - a) * f b) hne
  have hy := Rat.div_mul_cancel (a := (b - y) * f a + (y - a) * f b) hne; grind

def coarseCells : List (Nat × Nat × Nat) :=
  let rec go : List Nat → List Nat → List (Nat × Nat × Nat)
    | a :: b :: ks, d :: ds => (a, b, d) :: go (b :: ks) ds
    | _, _ => []
  go coarseKnots coarseErrs

private theorem coarse_tilt_cert :
    coarseCells.all (fun (a, b, _) => (a < b) && (b ≤ ckDen) && (a / 8 == (b - 1) / 8)) = true := by decide +kernel

private def chkCover (prev : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => prev == ckDen
  | (a, b, _) :: r => (a == prev) && (a < b) && chkCover b r

private theorem coarse_cover_cert : chkCover 0 coarseCells = true := by decide +kernel

private theorem coarse_cell_err_checked :
    ∀ c ∈ coarseCells, checkCoarseErrsCell c.1 c.2.1 c.2.2 = true := by
  have hc := coarse_errs_cert
  suffices ∀ ks ds, checkCoarseCells ks ds = true → ∀ c ∈ coarseCells.go ks ds, checkCoarseErrsCell c.1 c.2.1 c.2.2 = true from
    this coarseKnots coarseErrs hc
  intro ks; induction ks with
  | nil => intro ds _ c hm; cases ds <;> simp [coarseCells.go] at hm
  | cons a rest ih =>
    intro ds hck c hm
    cases rest with
    | nil => cases ds <;> simp [coarseCells.go] at hm
    | cons b ks' =>
      cases ds with
      | nil => simp [coarseCells.go] at hm
      | cons d ds' =>
        simp only [checkCoarseCells, Bool.and_eq_true] at hck
        simp only [coarseCells.go, List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact hck.1.2
        · exact ih ds' hck.2 c hm'

theorem exists_coarse_cell {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ c ∈ coarseCells, (c.1 : Rat) / (ckDen : Rat) ≤ x ∧ x ≤ (c.2.1 : Rat) / (ckDen : Rat) := by
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hcov := coarse_cover_cert
  suffices ∀ (prev : Nat) (L : List (Nat × Nat × Nat)),
      chkCover prev L = true → ((prev = 0 ∧ 0 ≤ x * 160) ∨ (prev : Rat) < x * 160) → x * 160 ≤ 160 →
      ∃ c ∈ L, (c.1 : Rat) / (ckDen : Rat) ≤ x ∧ x ≤ (c.2.1 : Rat) / (ckDen : Rat) from
    this 0 coarseCells hcov (Or.inl ⟨rfl, by grind⟩) (by grind)
  intro prev L; induction L generalizing prev with
  | nil =>
    intro hc h1 h2; simp only [chkCover, beq_iff_eq] at hc; subst hc
    rcases h1 with ⟨h0, _⟩ | hlt
    · unfold ckDen at h0; omega
    · rw [hck_rat] at hlt; grind
  | cons c r ih =>
    intro hc h1 h2; rcases c with ⟨a, b, d⟩
    simp only [chkCover, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, hab⟩, hr⟩ := hc
    have hprev_le : (a : Rat) ≤ x * 160 := by
      rcases h1 with ⟨rfl, h0⟩ | hlt
      · exact h0
      · grind
    by_cases hle : x * 160 ≤ (b : Rat)
    · exact ⟨(a, b, d), List.mem_cons_self .., by rw [hck_rat]; grind, by rw [hck_rat]; grind⟩
    · obtain ⟨c', hc', hc1, hc2⟩ := ih b hr (Or.inr (by grind)) h2
      exact ⟨c', List.mem_cons_of_mem _ hc', hc1, hc2⟩

theorem coarse_cell_props {c : Nat × Nat × Nat} (hc : c ∈ coarseCells) :
    c.1 < c.2.1 ∧ c.2.1 ≤ ckDen ∧ c.1 / 8 = (c.2.1 - 1) / 8 := by
  have h := List.all_eq_true.mp coarse_tilt_cert c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem coarse_knot_ok {a b d p yp : Nat} (hc : (a, b, d) ∈ coarseCells) (hpm : (p, yp) ∈ knotList)
    (hp1 : (a : Rat) / (ckDen : Rat) ≤ (p : Rat) / (D : Rat))
    (hp2 : (p : Rat) / (D : Rat) ≤ (b : Rat) / (ckDen : Rat))
    (hyp : (yp : Rat) = h ((p : Rat) / (D : Rat)) * (Sh : Rat)) :
    h ((p : Rat) / (D : Rat)) ≤ chord h ((a : Rat) / (ckDen : Rat)) ((b : Rat) / (ckDen : Rat)) ((p : Rat) / (D : Rat)) + (d : Rat) / (Sh : Rat) := by
  have ⟨hab, hb_le, _⟩ := coarse_cell_props hc
  simp only at hab hb_le
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have hin1 : a * D ≤ ckDen * p := by
    have : (a : Rat) * (D : Rat) ≤ (ckDen : Rat) * (p : Rat) := by rw [hck_rat, hD_rat] at hp1 ⊢; grind
    exact Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul, Rat.natCast_mul]; exact this)
  have hin2 : ckDen * p ≤ b * D := by
    have : (ckDen : Rat) * (p : Rat) ≤ (b : Rat) * (D : Rat) := by rw [hck_rat, hD_rat] at hp2 ⊢; grind
    exact Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul, Rat.natCast_mul]; exact this)
  have hcell := coarse_cell_err_checked (a, b, d) hc
  simp only [checkCoarseErrsCell] at hcell
  have hpt := List.all_eq_true.mp hcell (p, yp) hpm
  simp only [hin1, hin2, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hpt
  have hha := h_evalFrac_mul (show 0 < ckDen by unfold ckDen; decide) (by omega : a ≤ ckDen)
  have hhb := h_evalFrac_mul (show 0 < ckDen by unfold ckDen; decide) hb_le
  have hr := Rat.natCast_le_natCast.mpr hpt
  clear hcell hpt hpm hc
  simp only [Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub (Nat.le_of_lt hab), rat_natCast_sub hin1, rat_natCast_sub hin2] at hr
  rw [hha, hhb, hyp, hSh_rat, hD_rat, hck_rat] at hr
  have hba_pos : (0 : Rat) < ((b : Rat) - (a : Rat)) := by have : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr hab; grind
  have hSpos : 0 < ((b : Rat) - (a : Rat)) * (1000000000 * 131072 * 131072 * 160) := by
    have := Rat.mul_lt_mul_of_pos_right hba_pos (show (0 : Rat) < 1000000000 * 131072 * 131072 * 160 by grind); simpa using this
  unfold chord; rw [hSh_rat, hD_rat, hck_rat]
  have hne : (b : Rat) / 160 - (a : Rat) / 160 ≠ 0 := by grind
  have hc := Rat.div_mul_cancel (a := ((b : Rat) / 160 - (p : Rat) / 131072) * h ((a : Rat) / 160) + ((p : Rat) / 131072 - (a : Rat) / 160) * h ((b : Rat) / 160)) hne
  exact unscale_pos hSpos (by grind)

theorem coarse_h_and_G_bound {c : Nat × Nat × Nat} (hc : c ∈ coarseCells) {x : Rat}
    (hx1 : (c.1 : Rat) / (ckDen : Rat) ≤ x) (hx2 : x ≤ (c.2.1 : Rat) / (ckDen : Rat)) :
    let aq := (c.1 : Rat) / (ckDen : Rat); let bq := (c.2.1 : Rat) / (ckDen : Rat)
    h x ≤ chord h aq bq x + (c.2.2 : Rat) / (Sh : Rat) ∧
    G x ≤ chord G aq bq x + (c.2.2 : Rat) / (2 * (Sh : Rat)) := by
  rcases c with ⟨a, b, d⟩
  have ⟨hab, hb_le, htilt⟩ := coarse_cell_props hc
  simp only at hx1 hx2 hab hb_le htilt ⊢
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  have ha0 : (0 : Rat) ≤ (a : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hb1 : (b : Rat) ≤ (ckDen : Rat) := Rat.natCast_le_natCast.mpr hb_le
  have hx0 : 0 ≤ x := by rw [hck_rat] at hx1; grind
  have hx1' : x ≤ 1 := by rw [hck_rat] at hx2 hb1; grind
  have hDnn : (0 : Rat) ≤ (D : Rat) := by rw [hD_rat]; decide
  have ⟨seg, hseg, hslo, hshi, _⟩ := evalTreeRat_mem_seg hTree 0 D x tree_wf
    (by have := rat_mul_nonneg hx0 hDnn; grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - x by grind) hDnn; grind)
  have ⟨hk1, hk2⟩ := seg_endpoints_in_knotList hseg
  have hval := toSegs_valid hTree 0 D tree_wf seg hseg
  let aq := (a : Rat) / (ckDen : Rat); let bq := (b : Rat) / (ckDen : Rat)
  let lo := max aq ((seg.1 : Rat) / (D : Rat)); let hi := min bq ((seg.2.1 : Rat) / (D : Rat))
  have hab_ne : aq ≠ bq := by have : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr hab; simp only [aq, bq, hck_rat]; grind
  have hseg_val_l : (seg.2.2.1 : Rat) = h ((seg.1 : Rat) / (D : Rat)) * (Sh : Rat) := by
    have hD_ne : (D : Rat) ≠ 0 := by rw [hD_rat]; decide
    have hSh_ne : (Sh : Rat) ≠ 0 := by rw [hSh_rat]; decide
    rw [h_eq_segLine hseg (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.le_refl)
          (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hval.1)),
        segLine_at_left hval.2.1 hval.1, Rat.div_mul_cancel hSh_ne]
  have hseg_val_r : (seg.2.2.2.1 : Rat) = h ((seg.2.1 : Rat) / (D : Rat)) * (Sh : Rat) := by
    have hD_ne : (D : Rat) ≠ 0 := by rw [hD_rat]; decide
    have hSh_ne : (Sh : Rat) ≠ 0 := by rw [hSh_rat]; decide
    rw [h_eq_segLine hseg (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt hval.1))
          (by rw [Rat.div_mul_cancel hD_ne]; exact Rat.le_refl),
        segLine_at_right hval.2.1 hval.1, Rat.div_mul_cancel hSh_ne]
  have hseg_lo_x : (seg.1 : Rat) / (D : Rat) ≤ x := by rw [hD_rat] at hslo ⊢; grind
  have hseg_hi_x : x ≤ (seg.2.1 : Rat) / (D : Rat) := by rw [hD_rat] at hshi ⊢; grind
  have hgap_lo : 0 ≤ chord h aq bq lo + (d : Rat) / (Sh : Rat) - h lo := by
    have hd_nn : 0 ≤ (d : Rat) / (Sh : Rat) := by have : (0 : Rat) ≤ (d : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _); rw [hSh_rat]; grind
    unfold lo; rw [Rat.max_def]; split
    · have h1 := coarse_knot_ok hc hk1 (by grind) (Rat.le_trans hseg_lo_x hx2) hseg_val_l; grind
    · rw [chord_at_left h hab_ne]; grind
  have hgap_hi : 0 ≤ chord h aq bq hi + (d : Rat) / (Sh : Rat) - h hi := by
    have hd_nn : 0 ≤ (d : Rat) / (Sh : Rat) := by have : (0 : Rat) ≤ (d : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _); rw [hSh_rat]; grind
    unfold hi; rw [Rat.min_def]; split
    · rw [chord_at_right h hab_ne]; grind
    · have h1 := coarse_knot_ok hc hk2 (Rat.le_trans hx1 hseg_hi_x) (by grind) hseg_val_r; grind
  clear hk1 hk2 hseg_val_l hseg_val_r
  have hlo_x : lo ≤ x := by unfold lo; rw [Rat.max_def]; split <;> grind
  have hx_hi : x ≤ hi := by unfold hi; rw [Rat.min_def]; split <;> grind
  have h_bound : h x ≤ chord h aq bq x + (d : Rat) / (Sh : Rat) := by
    have hconc : ∀ u v lam, lo ≤ u → u ≤ hi → lo ≤ v → v ≤ hi → 0 ≤ lam → lam ≤ 1 →
        (1 - lam) * (chord h aq bq u + (d : Rat) / (Sh : Rat) - h u) + lam * (chord h aq bq v + (d : Rat) / (Sh : Rat) - h v) ≤
        chord h aq bq ((1 - lam) * u + lam * v) + (d : Rat) / (Sh : Rat) - h ((1 - lam) * u + lam * v) := by
      clear hgap_lo hgap_hi
      intro u v lam hu1 hu2 hv1 hv2 hl0 hl1
      let w := (1 - lam) * u + lam * v
      have hin_seg : ∀ t, lo ≤ t → t ≤ hi → (seg.1 : Rat) ≤ t * (D : Rat) ∧ t * (D : Rat) ≤ (seg.2.1 : Rat) := fun t h1 h2 => by
        have h1' : (seg.1 : Rat) / (D : Rat) ≤ t := by unfold lo at h1; rw [Rat.max_def] at h1; split at h1 <;> grind
        have h2' : t ≤ (seg.2.1 : Rat) / (D : Rat) := by unfold hi at h2; rw [Rat.min_def] at h2; split at h2 <;> grind
        rw [hD_rat] at *; exact ⟨by grind, by grind⟩
      have hw1 : lo ≤ w := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ u - lo by grind); have := rat_mul_nonneg hl0 (show 0 ≤ v - lo by grind); grind
      have hw2 : w ≤ hi := by have := rat_mul_nonneg (show 0 ≤ 1 - lam by grind) (show 0 ≤ hi - u by grind); have := rat_mul_nonneg hl0 (show 0 ≤ hi - v by grind); grind
      have bu := hin_seg u hu1 hu2; have bv := hin_seg v hv1 hv2; have bw := hin_seg w hw1 hw2
      have haff : h w = (1 - lam) * h u + lam * h v := by
        rw [h_eq_segLine hseg bw.1 bw.2, h_eq_segLine hseg bu.1 bu.2, h_eq_segLine hseg bv.1 bv.2, segLine_affine]
      rw [chord_affine h hab_ne, haff]; grind
    have := concave_interval_min hconc hgap_lo hgap_hi hlo_x hx_hi; grind
  have hs_aff : s x = chord s aq bq x := by
    let k := a / 8
    have hk20 : k < 20 := by unfold ckDen at hb_le; omega
    have hka : 8 * k ≤ a := by omega
    have hkb : b ≤ 8 * (k + 1) := by omega
    have hs_in : ∀ t, aq ≤ t → t ≤ bq → s t = sShiftSeg k t - 213 / 1000 := fun t h1 h2 => by
      have h1' : (k : Rat) ≤ 20 * t := by
        have : (8 * k : Rat) ≤ (a : Rat) := by have := Rat.natCast_le_natCast.mpr hka; simpa [Rat.natCast_mul] using this
        simp only [aq, hck_rat] at h1; grind
      have h2' : 20 * t ≤ ((k + 1 : Nat) : Rat) := by
        have : (b : Rat) ≤ 8 * ((k + 1 : Nat) : Rat) := by have := Rat.natCast_le_natCast.mpr hkb; simpa [Rat.natCast_mul] using this
        simp only [bq, hck_rat] at h2; grind
      unfold s; rw [sShift_on_seg hk20 h1' h2']
    rw [hs_in x hx1 hx2]; unfold chord; rw [hs_in aq Rat.le_refl (by simp only [aq, bq, hck_rat]; have : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr hab; grind),
        hs_in bq (by simp only [aq, bq, hck_rat]; have : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr hab; grind) Rat.le_refl]
    unfold sShiftSeg
    have hne : bq - aq ≠ 0 := by grind
    apply rat_mul_right_cancel hne; rw [Rat.div_mul_cancel hne]; grind
  have hG_chord : chord G aq bq x = (V + 1 + chord h aq bq x) / 2 + chord s aq bq x := by
    unfold chord G; have hne : bq - aq ≠ 0 := by grind
    apply rat_mul_right_cancel hne; rw [Rat.div_mul_cancel hne]
    have hc1 := Rat.div_mul_cancel (a := (bq - x) * h aq + (x - aq) * h bq) hne
    have hc2 := Rat.div_mul_cancel (a := (bq - x) * s aq + (x - aq) * s bq) hne; grind
  refine ⟨h_bound, ?_⟩
  change G x ≤ chord G aq bq x + (d : Rat) / (2 * (Sh : Rat))
  rw [hG_chord]; unfold G; rw [hs_aff]; rw [hSh_rat] at h_bound ⊢; grind

end SplitPriceSpline2D
