module

/-
  GridSort.lean — 2D monotone-layout Young diagrams, grid sorting composition
  (`gridSort_sorts`), `rectYoungMerger` (`k` interleaved `d × d` Young mergers +
  `k`-way monotone-profile cleanup), and `IsGridBijection` for `cell r` and row-major layouts.
-/

public import NetAlgebra
public import PeriodicMerge
public import YoungCornerSort

@[expose] public section

namespace GridSort

open NetAlgebra PeriodicMerge YoungCornerSort

/-! ### 1. Grid Bijections and 2D Young Diagrams -/

def IsGridBijection (R C : Nat) (wire : Nat → Nat → Nat) : Prop :=
  (∀ i j, i < R → j < C → wire i j < R * C) ∧
  (∀ i1 j1 i2 j2, i1 < R → j1 < C → i2 < R → j2 < C → wire i1 j1 = wire i2 j2 → i1 = i2 ∧ j1 = j2) ∧
  (∀ w, w < R * C → ∃ i j, i < R ∧ j < C ∧ wire i j = w) ∧
  (∀ i1 i2 j, i1 < i2 → i2 < R → j < C → wire i1 j < wire i2 j) ∧
  (∀ i j1 j2, i < R → j1 < j2 → j2 < C → wire i j1 < wire i j2)

def IsYoung (R C : Nat) (wire : Nat → Nat → Nat) (v : Nat → Bool) : Prop :=
  (∀ i j1 j2, i < R → j1 ≤ j2 → j2 < C → v (wire i j1) = true → v (wire i j2) = true) ∧
  (∀ i1 i2 j, i1 ≤ i2 → i2 < R → j < C → v (wire i1 j) = true → v (wire i2 j) = true)

def IsYoungMerger (R C : Nat) (wire : Nat → Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < R * C) ∧
  ∀ v : Nat → Bool, IsYoung R C wire v → IsSorted (R * C) (YoungCornerSort.applyCEs net v)

def rowZeros (C : Nat) (wire : Nat → Nat → Nat) (v : Nat → Bool) (i : Nat) : Nat := countZeros C (fun j => v (wire i j))
theorem rowZeros_le (C : Nat) (wire : Nat → Nat → Nat) (v : Nat → Bool) (i : Nat) : rowZeros C wire v i ≤ C := countZeros_le C _
theorem young_row_decide (R C : Nat) (wire : Nat → Nat → Nat) (v : Nat → Bool) (hy : IsYoung R C wire v) (i j : Nat) (hi : i < R) (hj : j < C) :
    v (wire i j) = decide (rowZeros C wire v i ≤ j) :=
  isSorted_iff_decide_countZeros C (fun c => v (wire i c)) (fun j1 j2 h12 h2 => hy.1 i j1 j2 hi h12 h2) j hj
theorem rowZeros_antitone (R C : Nat) (wire : Nat → Nat → Nat) (v : Nat → Bool)
    (hy : IsYoung R C wire v) (i1 i2 : Nat) (h12 : i1 ≤ i2) (h2 : i2 < R) :
    rowZeros C wire v i2 ≤ rowZeros C wire v i1 := by
  unfold rowZeros countZeros PeriodicMerge.countZeros1D
  refine sumRange_mono _ _ C fun j hj => ?_
  by_cases h1 : v (wire i1 j) = true
  · have h2' := hy.2 i1 i2 j h12 h2 hj h1; simp [h1, h2']
  · simp [show v (wire i1 j) = false by cases hv : v (wire i1 j) <;> simp_all]; split <;> omega

/-! ### 2. Grid Sorting Composition (`colNet` + `rowNet` + `yNet`) -/

def gridSortColsRows (R C : Nat) (wire : Nat → Nat → Nat) (colNet rowNet : List (Nat × Nat)) : List (Nat × Nat) :=
  mapCopies C (fun j i => wire i j) colNet ++ mapCopies R (fun i j => wire i j) rowNet
theorem mapCopies_length (k : Nat) (coord : Nat → Nat → Nat) (net : List (Nat × Nat)) : (mapCopies k coord net).length = k * net.length := by
  unfold mapCopies relabelNet; induction k with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]
theorem gridSortColsRows_length (R C : Nat) (wire : Nat → Nat → Nat) (colNet rowNet : List (Nat × Nat)) :
    (gridSortColsRows R C wire colNet rowNet).length = C * colNet.length + R * rowNet.length := by
  simp [gridSortColsRows, mapCopies_length]

theorem gridSortColsRows_valid (R C : Nat) (wire : Nat → Nat → Nat) (hbij : IsGridBijection R C wire)
    (colNet rowNet : List (Nat × Nat))
    (hcol : ∀ g ∈ colNet, g.1 < g.2 ∧ g.2 < R) (hrow : ∀ g ∈ rowNet, g.1 < g.2 ∧ g.2 < C) :
    ∀ g ∈ gridSortColsRows R C wire colNet rowNet, g.1 < g.2 ∧ g.2 < R * C := by
  intro g hg; unfold gridSortColsRows at hg; rcases List.mem_append.mp hg with h1 | h2
  · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨j, hj, hm⟩
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    have hj' := List.mem_range.mp hj; have he' := hcol e he
    exact ⟨hbij.2.2.2.1 e.1 e.2 j he'.1 he'.2 hj', hbij.1 e.2 j he'.2 hj'⟩
  · unfold mapCopies relabelNet at h2; rcases List.mem_flatMap.mp h2 with ⟨i, hi, hm⟩
    rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
    have hi' := List.mem_range.mp hi; have he' := hrow e he
    exact ⟨hbij.2.2.2.2 i e.1 e.2 hi' he'.1 he'.2, hbij.1 i e.2 hi' he'.2⟩

theorem gridSortColsRows_isYoung (R C : Nat) (wire : Nat → Nat → Nat) (hbij : IsGridBijection R C wire)
    (colNet rowNet : List (Nat × Nat)) (hcol : IsSortingNet R colNet) (hrow : IsSortingNet C rowNet)
    (v : Nat → Bool) :
    IsYoung R C wire (YoungCornerSort.applyCEs (gridSortColsRows R C wire colNet rowNet) v) := by
  unfold gridSortColsRows; rw [YoungCornerSort.applyCEs_append]
  let v1 := YoungCornerSort.applyCEs (mapCopies C (fun j i => wire i j) colNet) v
  have hmc := (applyCEs_mapCopies C R (fun j i => wire i j)
    (fun j1 i1 j2 i2 hj1 hi1 hj2 hi2 heq => by have := hbij.2.1 i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq; exact ⟨this.2, this.1⟩)
    colNet (fun g hg => ⟨Nat.lt_trans (hcol.1 g hg).1 (hcol.1 g hg).2, (hcol.1 g hg).2⟩) v).1
  have hcol_sorted : ∀ i1 i2 j, i1 ≤ i2 → i2 < R → j < C → v1 (wire i1 j) = true → v1 (wire i2 j) = true := by
    intro i1 i2 j h12 h2 hj h1
    dsimp only [v1] at h1 ⊢; rw [hmc j i1 hj (by omega)] at h1; rw [hmc j i2 hj h2]
    exact hcol.2 (fun r => v (wire r j)) i1 i2 h12 h2 h1
  have hmr := (applyCEs_mapCopies R C (fun i j => wire i j)
    (fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq => hbij.2.1 i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq)
    rowNet (fun g hg => ⟨Nat.lt_trans (hrow.1 g hg).1 (hrow.1 g hg).2, (hrow.1 g hg).2⟩) v1).1
  refine ⟨fun i j1 j2 hi h12 h2 h1 => ?_, fun i1 i2 j h12 h2 hj h1 => ?_⟩
  · rw [hmr i j1 hi (by omega)] at h1; rw [hmr i j2 hi h2]
    exact hrow.2 (fun c => v1 (wire i c)) j1 j2 h12 h2 h1
  · rw [hmr i1 j (by omega) hj] at h1; rw [hmr i2 j h2 hj]
    have hle : ∀ c, (if c < C then v1 (wire i1 c) else false) = true → (if c < C then v1 (wire i2 c) else false) = true := fun c hc => by
      by_cases hcc : c < C
      · simp only [hcc, ↓reduceIte] at hc ⊢; exact hcol_sorted i1 i2 c h12 h2 hcc hc
      · simp [hcc] at hc
    have hcongr1 := YoungCornerSort.applyCEs_congr C rowNet (fun c => v1 (wire i1 c)) (fun c => if c < C then v1 (wire i1 c) else false)
      (fun g hg => ⟨Nat.lt_trans (hrow.1 g hg).1 (hrow.1 g hg).2, (hrow.1 g hg).2⟩) (fun c hc => by simp [hc]) j hj
    have hcongr2 := YoungCornerSort.applyCEs_congr C rowNet (fun c => v1 (wire i2 c)) (fun c => if c < C then v1 (wire i2 c) else false)
      (fun g hg => ⟨Nat.lt_trans (hrow.1 g hg).1 (hrow.1 g hg).2, (hrow.1 g hg).2⟩) (fun c hc => by simp [hc]) j hj
    rw [hcongr1] at h1; rw [hcongr2]; exact applyCEs_monotone rowNet hle j h1

theorem gridSort_sorts (R C : Nat) (wire : Nat → Nat → Nat) (hbij : IsGridBijection R C wire)
    (colNet rowNet yNet : List (Nat × Nat))
    (hcol : IsSortingNet R colNet) (hrow : IsSortingNet C rowNet) (hy : IsYoungMerger R C wire yNet) :
    IsSortingNet (R * C) (gridSortColsRows R C wire colNet rowNet ++ yNet) ∧
    (gridSortColsRows R C wire colNet rowNet ++ yNet).length = C * colNet.length + R * rowNet.length + yNet.length := by
  refine ⟨⟨fun g hg => ?_, fun v => ?_⟩, by rw [List.length_append, gridSortColsRows_length]⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · exact gridSortColsRows_valid R C wire hbij colNet rowNet hcol.1 hrow.1 g h1
    · exact hy.1 g h2
  · rw [YoungCornerSort.applyCEs_append]
    exact hy.2 _ (gridSortColsRows_isYoung R C wire hbij colNet rowNet hcol hrow v)

/-! ### 3. Rectangular `k`-Class Interleaved Young Merger (`rectYoungMerger`) -/

def rectWire (k : Nat) (sqWire : Nat → Nat → Nat) (i j : Nat) : Nat :=
  k * sqWire (i / k) j + i % k

theorem rectWire_gridBijection (k d : Nat) (hk : 0 < k) (sqWire : Nat → Nat → Nat)
    (hsq : IsGridBijection d d sqWire) : IsGridBijection (k * d) d (rectWire k sqWire) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj; unfold rectWire
    have hdiv : i / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hi)
    have h1 := hsq.1 (i / k) j hdiv hj; have h2 := Nat.mod_lt i hk
    have : k * d * d = k * (d * d) := Nat.mul_assoc k d d
    rw [this]; have : k * sqWire (i / k) j + k ≤ k * (d * d) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k h1
    omega
  · intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq; unfold rectWire at heq
    have hd1 : i1 / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hi1)
    have hd2 : i2 / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hi2)
    have hm1 := Nat.mod_lt i1 hk; have hm2 := Nat.mod_lt i2 hk
    have hmod : i1 % k = i2 % k := by
      have e1 := congrArg (· % k) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at e1; exact e1
    have hsqeq : sqWire (i1 / k) j1 = sqWire (i2 / k) j2 := by
      have e2 := congrArg (· / k) heq
      rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hm1, Nat.div_eq_of_lt hm2] at e2; omega
    have hpair := hsq.2.1 (i1 / k) j1 (i2 / k) j2 hd1 hj1 hd2 hj2 hsqeq
    exact ⟨by have e1 := Nat.div_add_mod i1 k; have e2 := Nat.div_add_mod i2 k; rw [hpair.1, hmod] at e1; omega, hpair.2⟩
  · intro w hw
    have hdiv : w / k < d * d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hw)
    rcases hsq.2.2.1 (w / k) hdiv with ⟨r, c, hr, hc, hrc⟩
    refine ⟨k * r + w % k, c, ?_, hc, ?_⟩
    · have hm := Nat.mod_lt w hk
      have : k * r + k ≤ k * d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hr
      omega
    · unfold rectWire; have hm := Nat.mod_lt w hk
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hm, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hm, hrc]
      exact Nat.div_add_mod w k
  · intro i1 i2 j h12 h2 hj; unfold rectWire
    have hd1 : i1 / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; omega)
    have hd2 : i2 / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact h2)
    have hle : i1 / k ≤ i2 / k := Nat.div_le_div_right (Nat.le_of_lt h12)
    by_cases heq : i1 / k = i2 / k
    · have hm1 := Nat.div_add_mod i1 k; have hm2 := Nat.div_add_mod i2 k; rw [heq] at hm1 ⊢; omega
    · have hlt := hsq.2.2.2.1 (i1 / k) (i2 / k) j (by omega) hd2 hj
      have hm1 := Nat.mod_lt i1 hk
      have : k * sqWire (i1 / k) j + k ≤ k * sqWire (i2 / k) j := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hlt
      omega
  · intro i j1 j2 hi h12 h2; unfold rectWire
    have hd : i / k < d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hi)
    have hlt := hsq.2.2.2.2 (i / k) j1 j2 hd h12 h2
    have : k * sqWire (i / k) j1 < k * sqWire (i / k) j2 := Nat.mul_lt_mul_of_pos_left hlt hk
    omega

private theorem sumRange_mul_right (h : Nat → Nat) (c : Nat) : ∀ n, sumRange (fun j => h j * c) n = sumRange h n * c
  | 0 => by simp [sumRange]
  | m + 1 => by simp [sumRange, sumRange_mul_right h c m, Nat.add_mul]

private theorem sumRange_bij (N : Nat) (f : Nat → Nat)
    (himg : ∀ i, i < N → f i < N)
    (hinj : ∀ i1 i2, i1 < N → i2 < N → f i1 = f i2 → i1 = i2)
    (hsurj : ∀ j, j < N → ∃ i, i < N ∧ f i = j) (g : Nat → Nat) :
    sumRange (fun i => g (f i)) N = sumRange g N := by
  have hL : sumRange (fun i => g (f i)) N = sumRange (fun i => sumRange (fun j => if f i = j then g j else 0) N) N :=
    sumRange_congr fun i hi => by
      have h1 : sumRange (fun j => if f i = j then g j else 0) N = sumRange (fun j => (if f i = j then 1 else 0) * g (f i)) N :=
        sumRange_congr fun j _ => by by_cases h : f i = j <;> simp [h]
      rw [h1, sumRange_mul_right, sumRange_indicator N (f i) (himg i hi), Nat.one_mul]
  have hR : sumRange g N = sumRange (fun j => sumRange (fun i => if f i = j then g j else 0) N) N :=
    sumRange_congr fun j hj => by
      rcases hsurj j hj with ⟨i0, hi0, hfi0⟩
      have h1 : sumRange (fun i => if f i = j then g j else 0) N = sumRange (fun i => (if i0 = i then 1 else 0) * g j) N :=
        sumRange_congr fun i hi => by
          by_cases h : i0 = i
          · subst h; simp [hfi0]
          · simp [h, show f i ≠ j from fun hf => h (hinj i0 i hi0 hi (hfi0.trans hf.symm))]
      rw [h1, sumRange_mul_right, sumRange_indicator N i0 hi0, Nat.one_mul]
  rw [hL, hR, sumRange_swap]

theorem countZeros_grid_eq_sumRows (R C : Nat) (wire : Nat → Nat → Nat)
    (hbij : IsGridBijection R C wire) (v : Nat → Bool) :
    countZeros (R * C) v = sumRange (rowZeros C wire v) R := by
  have h1 : countZeros (R * C) (fun w => v (wire (w / C) (w % C))) = countZeros (R * C) v :=
    sumRange_bij (R * C) (fun w => wire (w / C) (w % C))
      (fun w hw => by
        have hC : 0 < C := by by_cases h0 : C = 0; { subst h0; simp at hw }; { omega }
        exact hbij.1 (w / C) (w % C) ((Nat.div_lt_iff_lt_mul hC).mpr hw) (Nat.mod_lt w hC))
      (fun w1 w2 h1 h2 heq => by
        have hC : 0 < C := by by_cases h0 : C = 0; { subst h0; simp at h1 }; { omega }
        have hp := hbij.2.1 _ _ _ _ ((Nat.div_lt_iff_lt_mul hC).mpr h1) (Nat.mod_lt w1 hC)
          ((Nat.div_lt_iff_lt_mul hC).mpr h2) (Nat.mod_lt w2 hC) heq
        have e1 := Nat.div_add_mod w1 C; have e2 := Nat.div_add_mod w2 C; rw [hp.1, hp.2] at e1; omega)
      (fun u hu => by
        rcases hbij.2.2.1 u hu with ⟨r, c, hr, hc, rfl⟩
        have hC : 0 < C := by omega
        refine ⟨C * r + c, ?_, ?_⟩
        · have : C * r + C ≤ C * R := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left C hr
          rw [Nat.mul_comm R C]; omega
        · rw [Nat.mul_add_div hC, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc])
      (fun w => if v w = false then 1 else 0)
  rw [← h1]
  have hrec : ∀ m, m ≤ R → countZeros (m * C) (fun w => v (wire (w / C) (w % C))) = sumRange (rowZeros C wire v) m := by
    intro m; induction m with
    | zero => intro _; simp [countZeros, countZeros1D, sumRange]
    | succ r ih =>
      intro hr
      rcases (show 0 < C ∨ C = 0 by omega) with hCp | rfl
      · have hstep : ∀ k, k ≤ C → countZeros (r * C + k) (fun w => v (wire (w / C) (w % C))) =
            countZeros (r * C) (fun w => v (wire (w / C) (w % C))) + countZeros k (fun j => v (wire r j)) := by
          intro k; induction k with
          | zero => intro _; simp [countZeros, countZeros1D, sumRange]
          | succ c ihc =>
            intro hc; rw [← Nat.add_assoc]; unfold countZeros countZeros1D; simp only [sumRange]
            have h' := ihc (by omega); unfold countZeros countZeros1D at h'; rw [h', Nat.mul_comm r C]
            have hc_lt : c < C := by omega
            simp only [Nat.mul_add_div hCp, Nat.div_eq_of_lt hc_lt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
            omega
        rw [Nat.succ_mul, hstep C (Nat.le_refl C), ih (by omega)]; rfl
      · have := ih (by omega); simp [countZeros, countZeros1D, sumRange, rowZeros] at this ⊢; exact this
  exact hrec R (Nat.le_refl R)

theorem rectYoungMerger_sorts (k d : Nat) (hk : 0 < k) (sqWire : Nat → Nat → Nat)
    (hsq : IsGridBijection d d sqWire) (sqNet cleanNet : List (Nat × Nat))
    (hsqNet : IsYoungMerger d d sqWire sqNet)
    (hclean_wf : ∀ g ∈ cleanNet, g.1 < g.2 ∧ g.2 < k * (d * d))
    (hclean : ∀ z, IsMonotoneProfile k d (d * d) z →
      IsSorted (k * (d * d)) (YoungCornerSort.applyCEs cleanNet (ProfileInit k z))) :
    IsYoungMerger (k * d) d (rectWire k sqWire) (mapCopies k (fun c a => k * a + c) sqNet ++ cleanNet) := by
  have hcomm : k * d * d = k * (d * d) := Nat.mul_assoc k d d
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · rcases List.mem_append.mp hg with h1 | h2
    · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨c, hc, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have hc' := List.mem_range.mp hc; have he' := hsqNet.1 e he
      have hlt_e : k * e.1 < k * e.2 := Nat.mul_lt_mul_of_pos_left he'.1 hk
      have : k * e.2 + k ≤ k * (d * d) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k he'.2
      exact ⟨by dsimp; omega, by rw [hcomm]; dsimp; omega⟩
    · rw [hcomm]; exact hclean_wf g h2
  · rw [YoungCornerSort.applyCEs_append, hcomm]
    let z : Nat → Nat := fun c => countZeros (d * d) (fun a => v (k * a + c))
    have hmc := (applyCEs_mapCopies k (d * d) (fun c a => k * a + c)
      (fun c1 a1 c2 a2 h1 _ h2 _ heq => by
        have hm := congrArg (· % k) heq
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
        have hd := congrArg (· / k) heq
        rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hd
        exact ⟨hm, by omega⟩)
      sqNet (fun g hg => ⟨Nat.lt_trans (hsqNet.1 g hg).1 (hsqNet.1 g hg).2, (hsqNet.1 g hg).2⟩) v).1
    have hclass_y : ∀ c, c < k → IsYoung d d sqWire (fun a => v (k * a + c)) := fun c hc => by
      have hrw : ∀ r j, r < d → j < d → k * sqWire r j + c = rectWire k sqWire (k * r + c) j := fun r j _ _ => by
        unfold rectWire; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hlt : ∀ r, r < d → k * r + c < k * d := fun r hr => by
        have : k * r + k ≤ k * d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hr
        omega
      exact ⟨fun r j1 j2 hr h12 h2 h => by dsimp only at h ⊢; rw [hrw r j1 hr (by omega)] at h; rw [hrw r j2 hr h2]; exact hv.1 _ j1 j2 (hlt r hr) h12 h2 h,
             fun r1 r2 j h12 h2 hj h => by
               dsimp only at h ⊢; rw [hrw r1 j (by omega) hj] at h; rw [hrw r2 j h2 hj]
               have := Nat.mul_le_mul_left k h12
               exact hv.2 _ _ j (by omega) (hlt r2 h2) hj h⟩
    have hafter : ∀ w, w < k * (d * d) →
        YoungCornerSort.applyCEs (mapCopies k (fun c a => k * a + c) sqNet) v w = ProfileInit k z w := fun w hw => by
      have hdiv : w / k < d * d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hw)
      have hmod : w % k < k := Nat.mod_lt w hk
      have heq := hmc (w % k) (w / k) hmod hdiv
      rw [Nat.div_add_mod w k] at heq; rw [heq]
      have hs := hsqNet.2 _ (hclass_y (w % k) hmod)
      exact isSorted_iff_decide_countZeros (d * d) _ hs (w / k) hdiv |>.trans (by
        rw [countZeros_applyCEs (d * d) sqNet (fun g hg => ⟨Nat.lt_trans (hsqNet.1 g hg).1 (hsqNet.1 g hg).2, (hsqNet.1 g hg).2⟩)]; rfl)
    have hzc : ∀ c, c < k → z c = sumRange (fun r => rowZeros d (rectWire k sqWire) v (k * r + c)) d := fun c hc => by
      dsimp only [z]; rw [countZeros_grid_eq_sumRows d d sqWire hsq]
      refine sumRange_congr fun r hr => ?_
      unfold rowZeros countZeros PeriodicMerge.countZeros1D
      refine sumRange_congr fun j hj => ?_
      have : k * sqWire r j + c = rectWire k sqWire (k * r + c) j := by
        unfold rectWire; rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      simp only [this]
    have hprof : IsMonotoneProfile k d (d * d) z := by
      refine ⟨fun c1 c2 h12 h2 => ?_, fun _ => countZeros_le (d * d) _, fun _ => ?_⟩
      · rw [hzc c1 (by omega), hzc c2 h2]
        refine sumRange_mono _ _ d fun r hr => rowZeros_antitone (k * d) d (rectWire k sqWire) v hv _ _ (by omega) ?_
        have : k * r + k ≤ k * d := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hr
        omega
      · rw [hzc 0 hk, hzc (k - 1) (by omega)]
        cases d with
        | zero => simp [sumRange]
        | succ d' =>
      have hcr : ∀ n, sumRange (fun r => rowZeros (d' + 1) (rectWire k sqWire) v (k * r + 0)) (n + 1) =
          rowZeros (d' + 1) (rectWire k sqWire) v 0 + sumRange (fun r => rowZeros (d' + 1) (rectWire k sqWire) v (k * (r + 1))) n := by
        intro n; induction n with | zero => simp [sumRange] | succ m ihm => simp only [sumRange, Nat.add_zero] at ihm ⊢; omega
      have htail : sumRange (fun r => rowZeros (d' + 1) (rectWire k sqWire) v (k * (r + 1))) d' ≤
          sumRange (fun r => rowZeros (d' + 1) (rectWire k sqWire) v (k * r + (k - 1))) d' :=
        sumRange_mono _ _ d' fun r hr =>
          rowZeros_antitone (k * (d' + 1)) (d' + 1) (rectWire k sqWire) v hv _ _ (by rw [Nat.mul_succ]; omega) (Nat.mul_lt_mul_of_pos_left (by omega) hk)
      have h0le := rowZeros_le (d' + 1) (rectWire k sqWire) v 0
      rw [hcr d']; simp only [sumRange]; omega
    have hcongr := YoungCornerSort.applyCEs_congr (k * (d * d)) cleanNet _ _
      (fun g hg => ⟨Nat.lt_trans (hclean_wf g hg).1 (hclean_wf g hg).2, (hclean_wf g hg).2⟩) hafter
    intro i j hij hj hi
    rw [hcongr i (by omega)] at hi; rw [hcongr j hj]; exact hclean z hprof i j hij hj hi

/-! ### 4. Standard Grid Bijections (`rowMajor` and `cell r`) -/

theorem rowMajor_gridBijection (R C : Nat) : IsGridBijection R C (fun i j => C * i + j) := by
  refine ⟨fun i j hi hj => ?_, fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq => ?_, fun w hw => ?_,
    fun i1 i2 j h12 _ hj => ?_, fun _ j1 j2 _ h12 _ => by dsimp only; omega⟩
  · have : C * i + C ≤ C * R := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left C hi
    rw [Nat.mul_comm R C]; dsimp only; omega
  · have hC : 0 < C := by omega
    dsimp only at heq
    have hm := congrArg (· % C) heq; rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hm
    have hd := congrArg (· / C) heq; rw [Nat.mul_add_div hC, Nat.mul_add_div hC, Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2] at hd
    exact ⟨by omega, hm⟩
  · have hC : 0 < C := by by_cases h0 : C = 0; { subst h0; simp at hw }; { omega }
    exact ⟨w / C, w % C, (Nat.div_lt_iff_lt_mul hC).mpr hw, Nat.mod_lt w hC, Nat.div_add_mod w C⟩
  · have : C * i1 + C ≤ C * i2 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left C h12
    dsimp only; omega

theorem cell_gridBijection (r : Nat) (hr : 3 ≤ r) : IsGridBijection (2 ^ r) (2 ^ r) (cell r) := by
  have hsq : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← Nat.mul_pow]
  unfold IsGridBijection; rw [hsq]
  exact ⟨fun i j hi hj => cell_lt r hr i j hi hj,
         fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq => cell_inj r hr i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq,
         fun w hw => cell_surj r hr w hw,
         fun i1 i2 j h12 h2 hj => cell_mono_col r hr i1 i2 j h12 h2 hj,
         fun i j1 j2 hi h12 h2 => cell_mono_row r hr i j1 j2 hi h12 h2⟩

end GridSort
