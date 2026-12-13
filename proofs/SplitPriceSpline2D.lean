module

public import SplitPriceSplineCoarse

/-! # `SplitPriceSpline2D`: Coarse 2D Minimum Principle and `A pool` Rule Inequality -/

@[expose] public section

namespace SplitPriceSpline2D

open SplitPriceCert SplitPriceSplineCore SplitPriceSpline1D
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

private theorem coarse_cells_disjoint_or_eq_cert :
    coarseCells.all (fun c1 => coarseCells.all (fun c2 =>
      decide (c1.2.1 ≤ c2.1 ∨ c2.2.1 ≤ c1.1 ∨ (c1.1 = c2.1 ∧ c1.2.1 = c2.2.1 ∧ c1.2.2 = c2.2.2)))) = true := by
  decide +kernel

theorem coarse_cells_disjoint_or_eq {c1 c2 : Nat × Nat × Nat}
    (h1 : c1 ∈ coarseCells) (h2 : c2 ∈ coarseCells) :
    c1.2.1 ≤ c2.1 ∨ c2.2.1 ≤ c1.1 ∨ c1 = c2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp coarse_cells_disjoint_or_eq_cert c1 h1) c2 h2
  rcases of_decide_eq_true h with h' | h' | ⟨ha, hb, hd⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · right; right; rcases c1 with ⟨a1, b1, d1⟩; rcases c2 with ⟨a2, b2, d2⟩; simp_all

theorem coarse_cell_2d_min {a1 b1 a2 b2 : Rat} (M : Rat → Rat → Rat → Rat)
    (hrel : b1 ≤ a2 ∨ b2 ≤ a1 ∨ (a1 = a2 ∧ b1 = b2))
    (hcr : ∀ p z, a1 ≤ p → p ≤ b1 → a2 ≤ z → z ≤ b2 →
      ∀ u v lam, p * z ≤ u → u ≤ min p z → p * z ≤ v → v ≤ min p z → 0 ≤ lam → lam ≤ 1 →
        (1 - lam) * M p z u + lam * M p z v ≤ M p z ((1 - lam) * u + lam * v))
    (hpq_x : ∀ z, a2 ≤ z → z ≤ b2 → ∀ u v lam, a1 ≤ u → u ≤ b1 → a1 ≤ v → v ≤ b1 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M u z (u * z) + lam * M v z (v * z) ≤ M ((1 - lam) * u + lam * v) z (((1 - lam) * u + lam * v) * z))
    (hpq_y : ∀ p, a1 ≤ p → p ≤ b1 → ∀ u v lam, a2 ≤ u → u ≤ b2 → a2 ≤ v → v ≤ b2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M p u (p * u) + lam * M p v (p * v) ≤ M p ((1 - lam) * u + lam * v) (p * ((1 - lam) * u + lam * v)))
    (hjoint_l : ∀ x1 y1 x2 y2 lam, a1 ≤ x1 → x1 ≤ b1 → a2 ≤ y1 → y1 ≤ b2 → x1 ≤ y1 →
      a1 ≤ x2 → x2 ≤ b1 → a2 ≤ y2 → y2 ≤ b2 → x2 ≤ y2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M x1 y1 x1 + lam * M x2 y2 x2 ≤ M ((1 - lam) * x1 + lam * x2) ((1 - lam) * y1 + lam * y2) ((1 - lam) * x1 + lam * x2))
    (hjoint_r : ∀ x1 y1 x2 y2 lam, a1 ≤ x1 → x1 ≤ b1 → a2 ≤ y1 → y1 ≤ b2 → y1 ≤ x1 →
      a1 ≤ x2 → x2 ≤ b1 → a2 ≤ y2 → y2 ≤ b2 → y2 ≤ x2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M x1 y1 y1 + lam * M x2 y2 y2 ≤ M ((1 - lam) * x1 + lam * x2) ((1 - lam) * y1 + lam * y2) ((1 - lam) * y1 + lam * y2))
    (hc00 : 0 ≤ M a1 a2 (a1 * a2) ∧ 0 ≤ M a1 a2 (min a1 a2))
    (hc01 : 0 ≤ M a1 b2 (a1 * b2) ∧ 0 ≤ M a1 b2 (min a1 b2))
    (hc10 : 0 ≤ M b1 a2 (b1 * a2) ∧ 0 ≤ M b1 a2 (min b1 a2))
    (hc11 : 0 ≤ M b1 b2 (b1 * b2) ∧ 0 ≤ M b1 b2 (min b1 b2))
    {p z r : Rat} (hp1 : a1 ≤ p) (hp2 : p ≤ b1) (hz1 : a2 ≤ z) (hz2 : z ≤ b2)
    (hr1 : p * z ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ z) : 0 ≤ M p z r := by
  have hr_min : r ≤ min p z := by rw [Rat.min_def]; split <;> grind
  have h1 : 0 ≤ M p z (p * z) :=
    concave_rect_min hpq_x hpq_y hc00.1 hc01.1 hc10.1 hc11.1 hp1 hp2 hz1 hz2
  have h2 : 0 ≤ M p z (min p z) := by
    rcases hrel with hle | hge | ⟨rfl, rfl⟩
    · have hmin : ∀ x y, a1 ≤ x → x ≤ b1 → a2 ≤ y → y ≤ b2 → min x y = x := fun x y _ hx2 hy1 _ => by
        rw [Rat.min_def]; split <;> grind
      rw [hmin p z hp1 hp2 hz1 hz2]
      refine concave_rect_min (f := fun x y => M x y x)
        (fun y hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
          have h := hjoint_l u y v y lam hu1 hu2 hy1 hy2 (by grind) hv1 hv2 hy1 hy2 (by grind) hl0 hl1
          have hy : (1 - lam) * y + lam * y = y := by grind
          rwa [hy] at h)
        (fun x hx1 hx2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
          have h := hjoint_l x u x v lam hx1 hx2 hu1 hu2 (by grind) hx1 hx2 hv1 hv2 (by grind) hl0 hl1
          have hx : (1 - lam) * x + lam * x = x := by grind
          rwa [hx] at h)
        (by have h := hc00.2; rwa [hmin a1 a2 Rat.le_refl (by grind) Rat.le_refl (by grind)] at h)
        (by have h := hc01.2; rwa [hmin a1 b2 Rat.le_refl (by grind) (by grind) Rat.le_refl] at h)
        (by have h := hc10.2; rwa [hmin b1 a2 (by grind) Rat.le_refl Rat.le_refl (by grind)] at h)
        (by have h := hc11.2; rwa [hmin b1 b2 (by grind) Rat.le_refl (by grind) Rat.le_refl] at h)
        hp1 hp2 hz1 hz2
    · have hmin : ∀ x y, a1 ≤ x → x ≤ b1 → a2 ≤ y → y ≤ b2 → min x y = y := fun x y hx1 _ _ hy2 => by
        rw [Rat.min_def]; split <;> grind
      rw [hmin p z hp1 hp2 hz1 hz2]
      refine concave_rect_min (f := fun x y => M x y y)
        (fun y hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
          have h := hjoint_r u y v y lam hu1 hu2 hy1 hy2 (by grind) hv1 hv2 hy1 hy2 (by grind) hl0 hl1
          have hy : (1 - lam) * y + lam * y = y := by grind
          rwa [hy] at h)
        (fun x hx1 hx2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
          have h := hjoint_r x u x v lam hx1 hx2 hu1 hu2 (by grind) hx1 hx2 hv1 hv2 (by grind) hl0 hl1
          have hx : (1 - lam) * x + lam * x = x := by grind
          rwa [hx] at h)
        (by have h := hc00.2; rwa [hmin a1 a2 Rat.le_refl (by grind) Rat.le_refl (by grind)] at h)
        (by have h := hc01.2; rwa [hmin a1 b2 Rat.le_refl (by grind) (by grind) Rat.le_refl] at h)
        (by have h := hc10.2; rwa [hmin b1 a2 (by grind) Rat.le_refl Rat.le_refl (by grind)] at h)
        (by have h := hc11.2; rwa [hmin b1 b2 (by grind) Rat.le_refl (by grind) Rat.le_refl] at h)
        hp1 hp2 hz1 hz2
    · by_cases hpz : p ≤ z
      · rw [show min p z = p by rw [Rat.min_def]; simp [hpz]]
        refine concave_tri_min (f := fun x y => M x y x)
          (fun x1 y1 x2 y2 lam h1 h2 h3 h4 h5 h6 hl0 hl1 =>
            hjoint_l x1 y1 x2 y2 lam h1 (by grind) (by grind) h3 h2 h4 (by grind) (by grind) h6 h5 hl0 hl1)
          (by simpa [Rat.min_def] using hc00.2)
          (by have h := hc01.2; rwa [show min a1 b1 = a1 by rw [Rat.min_def]; split <;> grind] at h)
          (by simpa [Rat.min_def] using hc11.2) hp1 hpz hz2
      · rw [show min p z = z by rw [Rat.min_def]; split <;> grind]
        refine concave_tri_min (f := fun y x => M x y y)
          (fun y1 x1 y2 x2 lam h1 h2 h3 h4 h5 h6 hl0 hl1 =>
            hjoint_r x1 y1 x2 y2 lam (by grind) h3 h1 (by grind) h2 (by grind) h6 h4 (by grind) h5 hl0 hl1)
          (by simpa [Rat.min_def] using hc00.2)
          (by have h := hc10.2; rwa [show min b1 a1 = a1 by rw [Rat.min_def]; split <;> grind] at h)
          (by simpa [Rat.min_def] using hc11.2) hz1 (by grind) hp2
  exact concave_interval_min (hcr p z hp1 hp2 hz1 hz2) h1 h2 hr1 hr_min

private theorem coarse_apool_checked :
    ∀ c1 ∈ coarseCells, ∀ c2 ∈ coarseCells,
      checkAPoolCorner c1.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAPoolCorner c1.1 c2.2.1 c1.2.2 c2.2.2 = true ∧
      checkAPoolCorner c1.2.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAPoolCorner c1.2.1 c2.2.1 c1.2.2 c2.2.2 = true := by
  have hrow : ∀ a1 b1 d1 ks ds, checkCoarseAPoolRow a1 b1 d1 ks ds = true → ∀ c2 ∈ coarseCells.go ks ds,
      checkAPoolCorner a1 c2.1 d1 c2.2.2 = true ∧ checkAPoolCorner a1 c2.2.1 d1 c2.2.2 = true ∧
      checkAPoolCorner b1 c2.1 d1 c2.2.2 = true ∧ checkAPoolCorner b1 c2.2.1 d1 c2.2.2 = true := by
    intro a1 b1 d1 ks; induction ks with
    | nil => intro ds _ c2 hm; cases ds <;> simp [coarseCells.go] at hm
    | cons a2 r ih =>
      intro ds hck c2 hm; cases r with | nil => cases ds <;> simp [coarseCells.go] at hm | cons b2 ks' =>
        cases ds with | nil => simp [coarseCells.go] at hm | cons d2 ds' =>
          simp only [checkCoarseAPoolRow, Bool.and_eq_true] at hck; simp only [coarseCells.go, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact ⟨hck.1.1.1.1, hck.1.1.1.2, hck.1.1.2, hck.1.2⟩
          · exact ih ds' hck.2 c2 hm'
  have hall : ∀ ks ds, checkCoarseAPool ks ds = true → ∀ c1 ∈ coarseCells.go ks ds, ∀ c2 ∈ coarseCells,
      checkAPoolCorner c1.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAPoolCorner c1.1 c2.2.1 c1.2.2 c2.2.2 = true ∧
      checkAPoolCorner c1.2.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAPoolCorner c1.2.1 c2.2.1 c1.2.2 c2.2.2 = true := by
    intro ks; induction ks with
    | nil => intro ds _ c1 hm; cases ds <;> simp [coarseCells.go] at hm
    | cons a1 r ih =>
      intro ds hck c1 hm; cases r with | nil => cases ds <;> simp [coarseCells.go] at hm | cons b1 ks' =>
        cases ds with | nil => simp [coarseCells.go] at hm | cons d1 ds' =>
          simp only [checkCoarseAPool, Bool.and_eq_true] at hck; simp only [coarseCells.go, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact hrow a1 b1 d1 coarseKnots coarseErrs hck.1
          · exact ih ds' hck.2 c1 hm'
  exact hall coarseKnots coarseErrs coarse_apool_cert

private def chkSorted (prev : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (a, b, _) :: r => (prev ≤ a) && (a < b) && chkSorted b r

private theorem coarse_sorted_cert : chkSorted 0 coarseCells = true := by decide +kernel

theorem coarse_aa_checked :
    ∀ c1 ∈ coarseCells, ∀ c2 ∈ coarseCells, c1.1 ≤ c2.1 →
      checkAACorner c1.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAACorner c1.1 c2.2.1 c1.2.2 c2.2.2 = true ∧
      checkAACorner c1.2.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAACorner c1.2.1 c2.2.1 c1.2.2 c2.2.2 = true := by
  have hrow : ∀ a1 b1 d1 ks ds, checkCoarseAARow a1 b1 d1 ks ds = true → ∀ c2 ∈ coarseCells.go ks ds,
      checkAACorner a1 c2.1 d1 c2.2.2 = true ∧ checkAACorner a1 c2.2.1 d1 c2.2.2 = true ∧
      checkAACorner b1 c2.1 d1 c2.2.2 = true ∧ checkAACorner b1 c2.2.1 d1 c2.2.2 = true := by
    intro a1 b1 d1 ks; induction ks with
    | nil => intro ds _ c2 hm; cases ds <;> simp [coarseCells.go] at hm
    | cons a2 r ih =>
      intro ds hck c2 hm; cases r with | nil => cases ds <;> simp [coarseCells.go] at hm | cons b2 ks' =>
        cases ds with | nil => simp [coarseCells.go] at hm | cons d2 ds' =>
          simp only [checkCoarseAARow, Bool.and_eq_true] at hck; simp only [coarseCells.go, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact ⟨hck.1.1.1.1, hck.1.1.1.2, hck.1.1.2, hck.1.2⟩
          · exact ih ds' hck.2 c2 hm'
  have hmono : ∀ prev L, chkSorted prev L = true → ∀ c ∈ L, prev ≤ c.1 := by
    intro prev L; induction L generalizing prev with
    | nil => intro _ _ hm; cases hm
    | cons c r ih =>
      intro hc u hm; rcases c with ⟨a, b, d⟩
      simp only [chkSorted, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hc.1.1
      · exact Nat.le_trans (by omega) (ih b hc.2 u hm')
  have hall : ∀ ks ds, checkCoarseAA ks ds = true → ∀ prev, chkSorted prev (coarseCells.go ks ds) = true →
      ∀ c1 ∈ coarseCells.go ks ds, ∀ c2 ∈ coarseCells.go ks ds, c1.1 ≤ c2.1 →
        checkAACorner c1.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAACorner c1.1 c2.2.1 c1.2.2 c2.2.2 = true ∧
        checkAACorner c1.2.1 c2.1 c1.2.2 c2.2.2 = true ∧ checkAACorner c1.2.1 c2.2.1 c1.2.2 c2.2.2 = true := by
    intro ks; induction ks with
    | nil => intro ds _ _ _ c1 hm; cases ds <;> simp [coarseCells.go] at hm
    | cons a1 r ih =>
      intro ds hck prev hcov c1 hm1 c2 hm2 hle; cases r with | nil => cases ds <;> simp [coarseCells.go] at hm1 | cons b1 ks' =>
        cases ds with | nil => simp [coarseCells.go] at hm1 | cons d1 ds' =>
          simp only [checkCoarseAA, Bool.and_eq_true] at hck; simp only [coarseCells.go, List.mem_cons] at hm1 hm2
          simp only [coarseCells.go, chkSorted, Bool.and_eq_true, decide_eq_true_eq] at hcov
          rcases hm1 with rfl | hm1'
          · exact hrow a1 b1 d1 (a1 :: b1 :: ks') (d1 :: ds') hck.1 c2 (by simpa [coarseCells.go] using hm2)
          · rcases hm2 with rfl | hm2'
            · have := hmono b1 _ hcov.2 c1 hm1'; omega
            · exact ih ds' hck.2 b1 hcov.2 c1 hm1' c2 hm2' hle
  exact hall coarseKnots coarseErrs coarse_aa_cert 0 coarse_sorted_cert

theorem nat_or_le_sq {p z n : Nat} (hp : p ≤ n) (hz : z ≤ n) :
    p * n + z * n ≤ n * n + p * z := by
  have h1 : (n - p) * z ≤ (n - p) * n := Nat.mul_le_mul_left _ hz
  rw [Nat.sub_mul, Nat.sub_mul] at h1
  have := Nat.mul_le_mul_right z hp; have := Nat.mul_le_mul_right n hp; have := Nat.mul_comm n z; omega

private theorem apoolCorner_to_rat {p z di dj : Nat} (hp : p ≤ ckDen) (hz : z ≤ ckDen)
    (hck : checkAPoolCorner p z di dj = true) :
    let pq := (p : Rat) / (ckDen : Rat); let zq := (z : Rat) / (ckDen : Rat)
    let f := fun r =>
      let w := r + (470 / 1000 : Rat) * (zq - r)
      let v := pq + zq - r + (260 / 1000 : Rat) * (1 - pq - zq + r)
      2 * v + h w + h v - (G pq + h zq + zq + (di : Rat) / (2 * (Sh : Rat)) + (dj : Rat) / (Sh : Rat))
    0 ≤ f (pq * zq) ∧ 0 ≤ f (min pq zq) := by
  have hck_pos : 0 < ckDen := by unfold ckDen; decide
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hD_rat : (D : Rat) = 131072 := by unfold D; decide
  have hSh_rat : (Sh : Rat) = 1000000000 := by unfold Sh; decide
  let den2 := ckDen * ckDen; let d1000 := 1000 * den2
  have hcheck : ∀ R : Nat, p * z ≤ R → R ≤ p * ckDen → R ≤ z * ckDen →
      let nw := 1000 * R + 470 * (z * ckDen - R)
      let nv := 1000 * (p * ckDen + z * ckDen - R) + 260 * (den2 + R - p * ckDen - z * ckDen)
      1000 * ckDen * gEvalFrac p ckDen + 2 * 1000 * ckDen * hTree.evalFrac z ckDen + (di + 2 * dj) * D * d1000 + 2000 * (z * ckDen) * Sh * D ≤
      4 * nv * Sh * D + 2 * hTree.evalFrac nw d1000 + 2 * hTree.evalFrac nv d1000 →
      let pq := (p : Rat) / (ckDen : Rat); let zq := (z : Rat) / (ckDen : Rat); let rq := (R : Rat) / (den2 : Rat)
      0 ≤ 2 * (pq + zq - rq + (260 / 1000 : Rat) * (1 - pq - zq + rq)) + h (rq + (470 / 1000 : Rat) * (zq - rq)) +
          h (pq + zq - rq + (260 / 1000 : Rat) * (1 - pq - zq + rq)) -
          (G pq + h zq + zq + (di : Rat) / (2 * (Sh : Rat)) + (dj : Rat) / (Sh : Rat)) := by
    intro R hR0 hRp hRz nw nv hle
    have hor_le : p * ckDen + z * ckDen - R ≤ den2 := by have := nat_or_le_sq hp hz; simp only [den2]; omega
    have hnw_le : nw ≤ d1000 := by have : 470 * (z * ckDen - R) ≤ 1000 * (z * ckDen - R) := Nat.mul_le_mul_right _ (by decide); have : z * ckDen ≤ den2 := Nat.mul_le_mul_right _ hz; simp only [nw, d1000]; omega
    have hnv_le : nv ≤ d1000 := by have : 260 * (den2 + R - p * ckDen - z * ckDen) ≤ 1000 * (den2 + R - p * ckDen - z * ckDen) := Nat.mul_le_mul_right _ (by decide); simp only [nv, d1000]; omega
    have hgp := g_evalFrac_mul hck_pos hp; have hhz := h_evalFrac_mul hck_pos hz
    have hhw := h_evalFrac_mul (show 0 < d1000 by unfold d1000 den2 ckDen; decide) hnw_le
    have hhv := h_evalFrac_mul (show 0 < d1000 by unfold d1000 den2 ckDen; decide) hnv_le
    have hr := Rat.natCast_le_natCast.mpr hle; clear hle
    have hden2_rat : (den2 : Rat) = 160 * 160 := by simp only [den2, Rat.natCast_mul, hck_rat]
    have hd1000_rat : (d1000 : Rat) = 1000 * (160 * 160) := by simp only [d1000, Rat.natCast_mul, hden2_rat]; grind
    have hnw_eq : (nw : Rat) = 1000 * (R : Rat) + 470 * ((z : Rat) * 160 - (R : Rat)) := by
      simp only [nw, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hRz, hck_rat]; grind
    have hnv_eq : (nv : Rat) = 1000 * ((p : Rat) * 160 + (z : Rat) * 160 - (R : Rat)) + 260 * (160 * 160 + (R : Rat) - (p : Rat) * 160 - (z : Rat) * 160) := by
      have hs1 : R ≤ p * ckDen + z * ckDen := by omega
      have hs2 : p * ckDen ≤ den2 + R := by have : p * ckDen ≤ den2 := Nat.mul_le_mul_right _ hp; omega
      have hs3 : z * ckDen ≤ den2 + R - p * ckDen := by omega
      simp only [nv, Rat.natCast_add, Rat.natCast_mul, rat_natCast_sub hs1, rat_natCast_sub hs3, rat_natCast_sub hs2, den2, hck_rat]; grind
    have haw : (nw : Rat) / (d1000 : Rat) = (R : Rat) / (den2 : Rat) + (470 / 1000 : Rat) * ((z : Rat) / (ckDen : Rat) - (R : Rat) / (den2 : Rat)) := by
      rw [hnw_eq, hd1000_rat, hden2_rat, hck_rat]; grind
    have hav : (nv : Rat) / (d1000 : Rat) = (p : Rat) / (ckDen : Rat) + (z : Rat) / (ckDen : Rat) - (R : Rat) / (den2 : Rat) + (260 / 1000 : Rat) * (1 - (p : Rat) / (ckDen : Rat) - (z : Rat) / (ckDen : Rat) + (R : Rat) / (den2 : Rat)) := by
      rw [hnv_eq, hd1000_rat, hden2_rat, hck_rat]; grind
    rw [haw] at hhw; rw [hav] at hhv
    simp only [Rat.natCast_add, Rat.natCast_mul] at hr hgp hhz hhw hhv
    rw [hgp, hhz, hhw, hhv, hnv_eq, hSh_rat, hD_rat, hck_rat, hden2_rat, hd1000_rat] at hr
    rw [hSh_rat, hck_rat, hden2_rat]
    exact unscale_pos (S := 2 * 1000 * 1000000000 * 131072 * (160 * 160)) (by grind) (by grind)
  simp only [checkAPoolCorner, Bool.and_eq_true, decide_eq_true_eq] at hck
  have hpz_le : p * z ≤ z * ckDen := by have := Nat.mul_le_mul_right z hp; rw [Nat.mul_comm ckDen z] at this; exact this
  have h1 := hcheck (p * z) (Nat.le_refl _) (Nat.mul_le_mul_left p hz) hpz_le hck.1
  have hmin_ge : p * z ≤ min p z * ckDen := by
    by_cases h : p ≤ z
    · rw [Nat.min_eq_left h]; exact Nat.mul_le_mul_left p hz
    · rw [Nat.min_eq_right (by omega)]; exact hpz_le
  have h2 := hcheck (min p z * ckDen) hmin_ge
    (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) hck.2
  have e1 : ((p * z : Nat) : Rat) / (den2 : Rat) = ((p : Rat) / (ckDen : Rat)) * ((z : Rat) / (ckDen : Rat)) := by simp only [den2, Rat.natCast_mul, hck_rat]; grind
  have e2 : ((min p z * ckDen : Nat) : Rat) / (den2 : Rat) = min ((p : Rat) / (ckDen : Rat)) ((z : Rat) / (ckDen : Rat)) := by
    by_cases h : p ≤ z
    · rw [Nat.min_eq_left h, Rat.min_def]; have : (p : Rat) ≤ (z : Rat) := Rat.natCast_le_natCast.mpr h
      simp only [den2, Rat.natCast_mul, hck_rat] at *; split <;> grind
    · rw [Nat.min_eq_right (by omega), Rat.min_def]; have : (z : Rat) < (p : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
      simp only [den2, Rat.natCast_mul, hck_rat] at *; split <;> grind
  rw [e1] at h1; rw [e2] at h2; exact ⟨h1, h2⟩

theorem ineq_A_pool {p z r : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hr1 : p * z ≤ r) (hr2 : r ≤ p) (hr3 : r ≤ z) :
    let w := r + (470 / 1000 : Rat) * (z - r)
    let v := p + z - r + (260 / 1000 : Rat) * (1 - p - z + r)
    G p + h z + z ≤ 2 * v + h w + h v := by
  obtain ⟨c1, hc1, hp_lo, hp_hi⟩ := exists_coarse_cell hp0 hp1
  obtain ⟨c2, hc2, hz_lo, hz_hi⟩ := exists_coarse_cell hz0 hz1
  have hrel_n := coarse_cells_disjoint_or_eq hc1 hc2
  have ⟨hb1_lt, hb1_le, _⟩ := coarse_cell_props hc1
  have ⟨hb2_lt, hb2_le, _⟩ := coarse_cell_props hc2
  have ⟨hck00, hck01, hck10, hck11⟩ := coarse_apool_checked c1 hc1 c2 hc2
  have ⟨_, hGp⟩ := coarse_h_and_G_bound hc1 hp_lo hp_hi
  have ⟨hhz, _⟩ := coarse_h_and_G_bound hc2 hz_lo hz_hi
  rcases c1 with ⟨a1, b1, d1⟩; rcases c2 with ⟨a2, b2, d2⟩
  simp only at hp_lo hp_hi hz_lo hz_hi hrel_n hb1_lt hb1_le hb2_lt hb2_le hck00 hck01 hck10 hck11 hGp hhz
  let aq1 := (a1 : Rat) / (ckDen : Rat); let bq1 := (b1 : Rat) / (ckDen : Rat)
  let aq2 := (a2 : Rat) / (ckDen : Rat); let bq2 := (b2 : Rat) / (ckDen : Rat)
  have hck_rat : (ckDen : Rat) = 160 := by unfold ckDen; decide
  have hne1 : aq1 ≠ bq1 := by have : (a1 : Rat) < (b1 : Rat) := Rat.natCast_lt_natCast.mpr hb1_lt; simp only [aq1, bq1, hck_rat]; grind
  have hne2 : aq2 ≠ bq2 := by have : (a2 : Rat) < (b2 : Rat) := Rat.natCast_lt_natCast.mpr hb2_lt; simp only [aq2, bq2, hck_rat]; grind
  let M : Rat → Rat → Rat → Rat := fun x y t =>
    let w := t + (470 / 1000 : Rat) * (y - t)
    let v := x + y - t + (260 / 1000 : Rat) * (1 - x - y + t)
    2 * v + h w + h v - (chord G aq1 bq1 x + chord h aq2 bq2 y + y + (d1 : Rat) / (2 * (Sh : Rat)) + (d2 : Rat) / (Sh : Rat))
  have hc00 : 0 ≤ M aq1 aq2 (aq1 * aq2) ∧ 0 ≤ M aq1 aq2 (min aq1 aq2) := by
    have := apoolCorner_to_rat (by omega) (by omega) hck00; simp only [M, chord_at_left G hne1, chord_at_left h hne2]; exact this
  have hc01 : 0 ≤ M aq1 bq2 (aq1 * bq2) ∧ 0 ≤ M aq1 bq2 (min aq1 bq2) := by
    have := apoolCorner_to_rat (by omega) hb2_le hck01; simp only [M, chord_at_left G hne1, chord_at_right h hne2]; exact this
  have hc10 : 0 ≤ M bq1 aq2 (bq1 * aq2) ∧ 0 ≤ M bq1 aq2 (min bq1 aq2) := by
    have := apoolCorner_to_rat hb1_le (by omega) hck10; simp only [M, chord_at_right G hne1, chord_at_left h hne2]; exact this
  have hc11 : 0 ≤ M bq1 bq2 (bq1 * bq2) ∧ 0 ≤ M bq1 bq2 (min bq1 bq2) := by
    have := apoolCorner_to_rat hb1_le hb2_le hck11; simp only [M, chord_at_right G hne1, chord_at_right h hne2]; exact this
  clear hc1 hc2 hck00 hck01 hck10 hck11
  have hrel : bq1 ≤ aq2 ∨ bq2 ≤ aq1 ∨ (aq1 = aq2 ∧ bq1 = bq2) := by
    rcases hrel_n with h | h | h
    · left; have : (b1 : Rat) ≤ (a2 : Rat) := Rat.natCast_le_natCast.mpr h; simp only [bq1, aq2, hck_rat]; grind
    · right; left; have : (b2 : Rat) ≤ (a1 : Rat) := Rat.natCast_le_natCast.mpr h; simp only [bq2, aq1, hck_rat]; grind
    · right; right; cases h; exact ⟨rfl, rfl⟩
  have hdom1 : ∀ x, aq1 ≤ x → x ≤ bq1 → 0 ≤ x ∧ x ≤ 1 := fun x h1 h2 => by
    have : (0 : Rat) ≤ (a1 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have : (b1 : Rat) ≤ (ckDen : Rat) := Rat.natCast_le_natCast.mpr hb1_le
    simp only [aq1, bq1, hck_rat] at *; exact ⟨by grind, by grind⟩
  have hdom2 : ∀ y, aq2 ≤ y → y ≤ bq2 → 0 ≤ y ∧ y ≤ 1 := fun y h1 h2 => by
    have : (0 : Rat) ≤ (a2 : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
    have : (b2 : Rat) ≤ (ckDen : Rat) := Rat.natCast_le_natCast.mpr hb2_le
    simp only [aq2, bq2, hck_rat] at *; exact ⟨by grind, by grind⟩
  have hM_seg : ∀ x1 y1 t1 x2 y2 t2 lam, 0 ≤ x1 → x1 ≤ 1 → 0 ≤ y1 → y1 ≤ 1 → x1 * y1 ≤ t1 → t1 ≤ x1 → t1 ≤ y1 →
      0 ≤ x2 → x2 ≤ 1 → 0 ≤ y2 → y2 ≤ 1 → x2 * y2 ≤ t2 → t2 ≤ x2 → t2 ≤ y2 → 0 ≤ lam → lam ≤ 1 →
      (1 - lam) * M x1 y1 t1 + lam * M x2 y2 t2 ≤
        M ((1 - lam) * x1 + lam * x2) ((1 - lam) * y1 + lam * y2) ((1 - lam) * t1 + lam * t2) := by
    intro x1 y1 t1 x2 y2 t2 lam hx10 hx11 hy10 hy11 ht10 ht11 ht12 hx20 hx21 hy20 hy21 ht20 ht21 ht22 hl0 hl1
    have hxy1 := rat_mul_nonneg hx10 hy10; have hxy2 := rat_mul_nonneg hx20 hy20
    have hor1 := rat_mul_nonneg (show 0 ≤ 1 - x1 by grind) (show 0 ≤ 1 - y1 by grind)
    have hor2 := rat_mul_nonneg (show 0 ≤ 1 - x2 by grind) (show 0 ≤ 1 - y2 by grind)
    have hw := h_concave (by grind : 0 ≤ t1 + (470 / 1000 : Rat) * (y1 - t1)) (by grind) (by grind : 0 ≤ t2 + (470 / 1000 : Rat) * (y2 - t2)) (by grind) hl0 hl1
    have hv := h_concave (by grind : 0 ≤ x1 + y1 - t1 + (260 / 1000 : Rat) * (1 - x1 - y1 + t1)) (by grind) (by grind : 0 ≤ x2 + y2 - t2 + (260 / 1000 : Rat) * (1 - x2 - y2 + t2)) (by grind) hl0 hl1
    have ew : (1 - lam) * (t1 + (470 / 1000 : Rat) * (y1 - t1)) + lam * (t2 + (470 / 1000 : Rat) * (y2 - t2)) =
        ((1 - lam) * t1 + lam * t2) + (470 / 1000 : Rat) * (((1 - lam) * y1 + lam * y2) - ((1 - lam) * t1 + lam * t2)) := by grind
    have ev : (1 - lam) * (x1 + y1 - t1 + (260 / 1000 : Rat) * (1 - x1 - y1 + t1)) + lam * (x2 + y2 - t2 + (260 / 1000 : Rat) * (1 - x2 - y2 + t2)) =
        ((1 - lam) * x1 + lam * x2) + ((1 - lam) * y1 + lam * y2) - ((1 - lam) * t1 + lam * t2) + (260 / 1000 : Rat) * (1 - ((1 - lam) * x1 + lam * x2) - ((1 - lam) * y1 + lam * y2) + ((1 - lam) * t1 + lam * t2)) := by grind
    rw [ew] at hw; rw [ev] at hv; simp only [M, chord_affine G hne1, chord_affine h hne2]; grind
  have hM := coarse_cell_2d_min M hrel
    (fun x y hx1 hx2 hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have bx := hdom1 x hx1 hx2; have by' := hdom2 y hy1 hy2
      have h := hM_seg x y u x y v lam bx.1 bx.2 by'.1 by'.2 hu1 (by rw [Rat.min_def] at hu2; split at hu2 <;> grind) (by rw [Rat.min_def] at hu2; split at hu2 <;> grind)
        bx.1 bx.2 by'.1 by'.2 hv1 (by rw [Rat.min_def] at hv2; split at hv2 <;> grind) (by rw [Rat.min_def] at hv2; split at hv2 <;> grind) hl0 hl1
      rwa [show (1 - lam) * x + lam * x = x by grind, show (1 - lam) * y + lam * y = y by grind] at h)
    (fun y hy1 hy2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have by' := hdom2 y hy1 hy2; have bu := hdom1 u hu1 hu2; have bv := hdom1 v hv1 hv2
      have h := hM_seg u y (u * y) v y (v * y) lam bu.1 bu.2 by'.1 by'.2 Rat.le_refl (by have := rat_mul_nonneg bu.1 (show 0 ≤ 1 - y by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - u by grind) by'.1; grind)
        bv.1 bv.2 by'.1 by'.2 Rat.le_refl (by have := rat_mul_nonneg bv.1 (show 0 ≤ 1 - y by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - v by grind) by'.1; grind) hl0 hl1
      rwa [show (1 - lam) * y + lam * y = y by grind, show (1 - lam) * (u * y) + lam * (v * y) = ((1 - lam) * u + lam * v) * y by grind] at h)
    (fun x hx1 hx2 u v lam hu1 hu2 hv1 hv2 hl0 hl1 => by
      have bx := hdom1 x hx1 hx2; have bu := hdom2 u hu1 hu2; have bv := hdom2 v hv1 hv2
      have h := hM_seg x u (x * u) x v (x * v) lam bx.1 bx.2 bu.1 bu.2 Rat.le_refl (by have := rat_mul_nonneg bx.1 (show 0 ≤ 1 - u by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - x by grind) bu.1; grind)
        bx.1 bx.2 bv.1 bv.2 Rat.le_refl (by have := rat_mul_nonneg bx.1 (show 0 ≤ 1 - v by grind); grind) (by have := rat_mul_nonneg (show 0 ≤ 1 - x by grind) bv.1; grind) hl0 hl1
      rwa [show (1 - lam) * x + lam * x = x by grind, show (1 - lam) * (x * u) + lam * (x * v) = x * ((1 - lam) * u + lam * v) by grind] at h)
    (fun x1 y1 x2 y2 lam hx11 hx12 hy11 hy12 hle1 hx21 hx22 hy21 hy22 hle2 hl0 hl1 => by
      have b1x := hdom1 x1 hx11 hx12; have b1y := hdom2 y1 hy11 hy12; have b2x := hdom1 x2 hx21 hx22; have b2y := hdom2 y2 hy21 hy22
      exact hM_seg x1 y1 x1 x2 y2 x2 lam b1x.1 b1x.2 b1y.1 b1y.2 (by have := rat_mul_nonneg b1x.1 (show 0 ≤ 1 - y1 by grind); grind) Rat.le_refl hle1
        b2x.1 b2x.2 b2y.1 b2y.2 (by have := rat_mul_nonneg b2x.1 (show 0 ≤ 1 - y2 by grind); grind) Rat.le_refl hle2 hl0 hl1)
    (fun x1 y1 x2 y2 lam hx11 hx12 hy11 hy12 hle1 hx21 hx22 hy21 hy22 hle2 hl0 hl1 => by
      have b1x := hdom1 x1 hx11 hx12; have b1y := hdom2 y1 hy11 hy12; have b2x := hdom1 x2 hx21 hx22; have b2y := hdom2 y2 hy21 hy22
      exact hM_seg x1 y1 y1 x2 y2 y2 lam b1x.1 b1x.2 b1y.1 b1y.2 (by have := rat_mul_nonneg (show 0 ≤ 1 - x1 by grind) b1y.1; grind) hle1 Rat.le_refl
        b2x.1 b2x.2 b2y.1 b2y.2 (by have := rat_mul_nonneg (show 0 ≤ 1 - x2 by grind) b2y.1; grind) hle2 Rat.le_refl hl0 hl1)
    hc00 hc01 hc10 hc11 hp_lo hp_hi hz_lo hz_hi hr1 hr2 hr3
  simp only [M] at hM; grind

end SplitPriceSpline2D
