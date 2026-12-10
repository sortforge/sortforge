module

public import HalverCore

/-!
# MergeAndSeamBarriers: Full-Constant Merge / Pre-Halving Lower Bounds & 1D Unordered Seam Barriers

Pure core Lean 4.35.0 formalization (zero Mathlib, zero external dependencies beyond
`HalverCore`, zero `sorry`, zero `native_decide`, standard axioms only) closing two major
comparator-network strategy families against sub-`0.25 N (log2 N)^2` and `< 10 N log2 N` sorting:

## Part 1 — Exact `{0,1}` Merging, Asymmetric Merging, Sentinel Pinning & Divide-Sort-Merge Barriers
1. **Mask-Guided Comparator Partitioning (`merge_mask_split`):** Every (even unoriented,
   permutation-output) `Merge(a + b, c + d)` comparator network splits along the single Boolean
   mask `0^a 1^b ++ 0^c 1^d` into disjoint sub-networks `netL` (`Merge(a, c)`), `netH`
   (`Merge(b, d)`), and at least `min b c` cross-class comparators.
   - Immediate corollary `merge_floyd_dyadic_lower_bound`: `(k + 2) * 2 ^ k ≤ 2 * net.length`
     for every `Merge(2 ^ k, 2 ^ k)` network (exact Floyd dyadic recurrence).
   - Immediate sentinel-pinning reductions `boundedStrayMerge_reduces_to_merge` (preserving
     standard `lo < hi` gate ordering via filtering) and `boundedStrayMerge_reduces_to_merge_perm`
     (for arbitrary unoriented, permutation-output networks).
2. **Pure-`Nat` AM–GM, Trajectory Kraft Inequality & Full-Constant MPT-Rate Merge Lower Bound:**
   - `asymmetric_merge_kraft_lower_bound`: For all `1 ≤ A`, `B : Nat`, and every
     `IsMergeNetPerm A B net`, `(B + 1) ^ A * 2 ^ B ≤ 2 ^ (2 * net.length)`.
   - `merge_floyd_mpt_lower_bound`: Combining `merge_mask_split` at `(M - s, s)` with
     `asymmetric_merge_kraft_lower_bound` on both halves and canceling the square gives
     `(s + 1) ^ (M - s) * 2 ^ (2 * s) ≤ 2 ^ net.length` for all `1 ≤ s < M` — recovering
     Batcher's full `1.0 * M * log2 M` asymptotic leading constant (`merge_pow2_full_constant`:
     `2 ^ (k - r) * (2 ^ r - 1) * (k - r) ≤ net.length` for all `1 ≤ r < k`, plus exact sharp
     small instances `M(2, 2) ≥ 3`, `M(3, 3) ≥ 6`, `M(4, 4) ≥ 8`, `M(8, 8) ≥ 18`, `M(16, 16) ≥ 42`).
3. **Direct `HalverCore` Integration (`bipartiteHalver_forces_mid_merge`,
   `bipartiteHalver_plus_prunedMerge_barrier`, `divide_sort_merge_quadratic_barrier`,
   `halver_plus_merge_quadratic_barrier`, `singleLevel_prehalve_net_loss`):**
   - Directly from `HalverCore.bipartite_universal_lower_bound`, any `H ++ S_L ++ shiftNet M S_R ++ U`
     sorting network with pure bipartite `H` of size `≤ D * M` forces `U` to contain a valid
     `Merge(s, s)` network for `s = M / (D + 1)`.
   - Stronger still, extracting a mutually non-adjacent low-degree pair `(S, T)` inside `H`
     proves `(s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂) ≤ 2 ^ U.length` where
     `s₂ = (M / q) / (2 * (D + 1))` (`q ≥ 3`), with **no `1 / (D + 1)` decay** in the leading
     `M * log2 M` coefficient — forcing every recursive `Halver(D) + 2 * Rec + PrunedMerge`
     network (for any fixed degree `D`) to satisfy the full `0.25 * (1 - 2 ^ (1 - r)) * N * (log2 N)^2`
     quadratic lower bound for every `r ≥ 2`.
   - Exact single-level pre-halving economics: `D = 1` uniquely hits `D + 1 = 2 ^ D` break-even,
     while every `D ≥ 2` strictly satisfies `D + 1 < 2 ^ D` (and `D + 1 ≤ 2 ^ (D - 1)` for `D ≥ 3`).

## Part 2 — 1D Unordered Block-Reset Seam Barriers & Ordered-Fold Separation
1. `bipartite_universal_lower_bound_full`: Extends `HalverCore.bipartite_universal_lower_bound`
   to the full range `0 ≤ k ≤ 2 * m` using `HalverCore.dualBipNet` (`1`-excess conservation
   `k - m + (2 * m - k) / (d + 1)` for `m ≤ k ≤ 2 * m`).
2. `unordered_chain_product_bound` and `unordered_chain_concrete_bound`: Adversarial-reset
   multi-step pure-bipartite stray contraction lower bounds (`x_0 ≤ x_K * ∏ (d_i + 1) ≤ x_K * 2 ^ ∑ d_i`).
3. `unordered_blind_cut_2sweep_thm2_ge_8`, `pinsker_midpoint_entropy_fails_le_13`,
   `pinsker_midpoint_table_verified`, `unordered_blind_cut_2sweep_bp_ge_28`, and coupled 1D
   exact ternary-cut (`z = 1/3`, horizon `H = 3`) post-fixed-point impossibility certificates
   (`unordered_seam_thm2_hetero_ge_7` covering all arbitrary-length heterogeneous alternating
   degree schedules with `0.5 * ∑ d_i ≤ 6.5 < 7.0` CEs/wire, plus `unordered_seam_bp_uniform_ge_24`).
4. `ordered_fold_beats_all_unordered_bipartite`: On two internally sorted `m`-wire blocks, the
   single `d = 1` folded bitonic matching layer `(i, 2 * m - 1 - i)` (`m` gates, `0.5` CEs/wire)
   achieves exact `0` minority strays for every `k ≤ m` on both sides, strictly beating every
   unordered pure bipartite halver of degree `D < m`.
-/

@[expose] public section

namespace MergeAndSeamBarriersCore

open HalverCore

/-! ### Part 1, Section 1: Merging & Bounded-Stray Merging Specifications -/

/-- Canonical `{0,1}` merge input `0^{zA} 1^{A - zA} ++ 0^{zB} 1^{B - zB}` on `[0, A + B)`. -/
def mergeInput (A _B zA zB : Nat) : Nat → Bool :=
  fun w => if w < A then decide (zA ≤ w) else decide (A + zB ≤ w)

/-- Standard output-ordered `{0,1}` merging comparator network for sorted runs of sizes `A, B`. -/
def IsMergeNet (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
    applyCEs net (mergeInput A B zA zB) r = decide (zA + zB ≤ r)

/-- Generalized `{0,1}` merging comparator network allowing arbitrary wire directions and any
    fixed output permutation `π` on `[0, A + B)`. -/
def IsMergeNetPerm (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∃ π, IsPerm (A + B) π ∧
    ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r)

/-- Bounded-stray merger on `2 * M` wires: merges every pair of sorted `M`-halves leaving at
    most `s` ones in `[0, M)` (`M - s ≤ zA`) and at most `s` zeros in `[M, 2 * M)` (`zB ≤ s`). -/
def IsBoundedStrayMerge (M s : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (2 * M) net ∧
  ∀ zA zB, M - s ≤ zA → zA ≤ M → zB ≤ s → ∀ r, r < 2 * M →
    applyCEs net (mergeInput M M zA zB) r = decide (zA + zB ≤ r)

theorem isMergeNet_to_perm {A B : Nat} {net : List (Nat × Nat)}
    (h : IsMergeNet A B net) : IsMergeNetPerm A B net :=
  ⟨h.1, id, isPerm_id (A + B), h.2⟩

private theorem isSorted_eq_decide {N : Nat} {v : Nat → Bool}
    (hs : IsSorted N v) (r : Nat) (hr : r < N) :
    v r = decide (countZerosRange 0 N v ≤ r) := by
  let z := countZerosRange 0 N v
  cases hvr : v r
  · have hpre : ∀ i, i < r + 1 → v (0 + i) = false := by
      intro i hi
      cases hvi : v (0 + i)
      · rfl
      · exfalso
        have := hs i r (by omega) hr (by simpa using hvi)
        simp [hvr] at this
    have hsplit := countZerosRange_add 0 (r + 1) (N - (r + 1)) v
    rw [show r + 1 + (N - (r + 1)) = N by omega] at hsplit
    have hcnt : countZerosRange 0 (r + 1) v = r + 1 := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 1) fun i hi => by rw [hpre i hi]; rfl, sumFin_const, Nat.mul_one]
    have hnot : ¬ (countZerosRange 0 N v ≤ r) := by omega
    rw [decide_eq_false hnot]
  · have hsuf : ∀ i, i < N - r → v (r + i) = true := by
      intro i hi
      exact hs r (r + i) (by omega) (by omega) hvr
    have hsplit := countZerosRange_add 0 r (N - r) v
    rw [show r + (N - r) = N by omega, Nat.zero_add] at hsplit
    have hcnt : countZerosRange r (N - r) v = 0 := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 0) fun i hi => by rw [hsuf i hi]; rfl, sumFin_zero]
    have hle := countZerosRange_le 0 r v
    have hok : countZerosRange 0 N v ≤ r := by omega
    rw [decide_eq_true hok]

private theorem countZeros_mergeInput (A B zA zB : Nat) (hzA : zA ≤ A) (hzB : zB ≤ B) :
    countZerosRange 0 (A + B) (mergeInput A B zA zB) = zA + zB := by
  rw [countZerosRange_add, Nat.zero_add]
  have h1 : countZerosRange 0 A (mergeInput A B zA zB) = zA := by
    have hsp := countZerosRange_add 0 zA (A - zA) (mergeInput A B zA zB)
    rw [show zA + (A - zA) = A by omega, Nat.zero_add] at hsp
    have ha : countZerosRange 0 zA (mergeInput A B zA zB) = zA := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 1) fun i hi => by simp [mergeInput, show i < A by omega, show ¬ (zA ≤ i) by omega],
          sumFin_const, Nat.mul_one]
    have hb : countZerosRange zA (A - zA) (mergeInput A B zA zB) = 0 := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 0) fun i hi => by simp [mergeInput, show zA + i < A by omega],
          sumFin_zero]
    omega
  have h2 : countZerosRange A B (mergeInput A B zA zB) = zB := by
    have hsp := countZerosRange_add A zB (B - zB) (mergeInput A B zA zB)
    rw [show zB + (B - zB) = B by omega] at hsp
    have ha : countZerosRange A zB (mergeInput A B zA zB) = zB := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 1) fun i hi => by
            simp [mergeInput, show ¬ (A + i < A) by omega, show ¬ (zB ≤ i) by omega],
          sumFin_const, Nat.mul_one]
    have hb : countZerosRange (A + zB) (B - zB) (mergeInput A B zA zB) = 0 := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun _ => 0) fun i hi => by
            simp [mergeInput, Nat.add_assoc],
          sumFin_zero]
    omega
  omega

/-- Swap the roles of the left `A` and right `B` input blocks of a permutation-output merger. -/
private def swapBlockIdx (A B w : Nat) : Nat :=
  if w < B then A + w else if w < A + B then w - B else w

private def invSwapBlockIdx (A B w : Nat) : Nat :=
  if w < A then B + w else if w < A + B then w - A else w

private theorem applyCE_relabel {N : Nat} (f g : Nat → Nat)
    (hfg : ∀ w, w < N → f (g w) = w) (hgf : ∀ w, w < N → g (f w) = w)
    (_hfr : ∀ w, w < N → f w < N) (_hgr : ∀ w, w < N → g w < N)
    {a b : Nat} (ha : a < N) (hb : b < N) (v : Nat → Bool) {w : Nat} (hw : w < N) :
    applyCE (g a) (g b) (fun i => v (f i)) w = applyCE a b v (f w) := by
  simp only [applyCE]
  by_cases h1 : w = g a
  · subst h1; simp [hfg a ha, hfg b hb]
  · have h1' : f w ≠ a := fun h => h1 (by rw [← h, hgf w hw])
    by_cases h2 : w = g b
    · subst h2; simp [h1, hfg a ha, hfg b hb]
      by_cases hab : b = a <;> simp [hab]
    · have h2' : f w ≠ b := fun h => h2 (by rw [← h, hgf w hw])
      simp [h1, h1', h2, h2']

private theorem applyCEs_relabel {N : Nat} (f g : Nat → Nat)
    (hfg : ∀ w, w < N → f (g w) = w) (hgf : ∀ w, w < N → g (f w) = w)
    (hfr : ∀ w, w < N → f w < N) (hgr : ∀ w, w < N → g w < N) :
    ∀ (net : List (Nat × Nat)), InRange N net →
      ∀ (u v : Nat → Bool), (∀ w, w < N → u w = v (f w)) →
        ∀ w, w < N → applyCEs (net.map fun c => (g c.1, g c.2)) u w = applyCEs net v (f w)
  | [], _, _, _, huv, w, hw => huv w hw
  | (a, b) :: rest, hrng, u, v, huv, w, hw => by
    have ⟨ha, hb⟩ := hrng (a, b) (List.mem_cons_self ..)
    simp only [List.map_cons, applyCEs]
    apply applyCEs_relabel f g hfg hgf hfr hgr rest
      (fun c hc => hrng c (List.mem_cons_of_mem _ hc))
    · intro x hx
      have heq : applyCE (g a) (g b) u x = applyCE (g a) (g b) (fun i => v (f i)) x := by
        simp only [applyCE, huv (g a) (hgr a ha), huv (g b) (hgr b hb), huv x hx]
      rw [heq, applyCE_relabel f g hfg hgf hfr hgr ha hb v hx]
    · exact hw

theorem isMergeNetPerm_symm {A B : Nat} {net : List (Nat × Nat)}
    (h : IsMergeNetPerm A B net) :
    ∃ net', net'.length = net.length ∧ IsMergeNetPerm B A net' := by
  rcases h with ⟨hrng, π, hπ, hsort⟩
  let N := A + B
  let f := swapBlockIdx A B
  let g := invSwapBlockIdx A B
  have hfg : ∀ w, w < N → f (g w) = w := by intro w hw; dsimp only [f, g, swapBlockIdx, invSwapBlockIdx]; split <;> (try split) <;> (try omega) <;> simp <;> omega
  have hgf : ∀ w, w < N → g (f w) = w := by intro w hw; dsimp only [f, g, swapBlockIdx, invSwapBlockIdx]; split <;> (try split) <;> (try omega) <;> simp <;> omega
  have hfr : ∀ w, w < N → f w < N := by intro w hw; dsimp only [f, swapBlockIdx]; split <;> (try split) <;> omega
  have hgr : ∀ w, w < N → g w < N := by intro w hw; dsimp only [g, invSwapBlockIdx]; split <;> (try split) <;> omega
  refine ⟨net.map fun c => (g c.1, g c.2), List.length_map _, ?_, fun r => g (π r), ?_, ?_⟩
  · intro c hc
    simp only [List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩
    have ⟨h1, h2⟩ := hrng c0 hc0
    exact ⟨by have := hgr c0.1 h1; omega, by have := hgr c0.2 h2; omega⟩
  · rcases hπ with ⟨pr, pi, ps⟩
    refine ⟨fun r hr => by dsimp only; have := hgr (π r) (pr r (by omega)); dsimp only [N] at this; omega,
      fun r₁ r₂ h1 h2 heq => pi r₁ r₂ (by omega) (by omega) (by
        have := congrArg f heq
        rwa [hfg _ (pr r₁ (by omega)), hfg _ (pr r₂ (by omega))] at this),
      fun j hj => by
        rcases ps (f j) (hfr j (by omega)) with ⟨r, hr, hpr⟩
        exact ⟨r, by omega, by dsimp only; rw [hpr, hgf j (by omega)]⟩⟩
  · intro zB zA hzB hzA r hr
    have hrN : r < N := by omega
    have hpr : π r < N := hπ.1 r hrN
    have hrel := applyCEs_relabel f g hfg hgf hfr hgr net hrng
      (mergeInput B A zB zA) (mergeInput A B zA zB) (fun w hw => by
        simp only [mergeInput, f, swapBlockIdx]
        split <;> rename_i h1
        · simp [show ¬ (A + w < A) by omega]
        · simp only [show w - B < A by omega, ↓reduceIte, decide_eq_decide]
          omega)
      (g (π r)) (hgr (π r) hpr)
    rw [hrel, hfg (π r) hpr, hsort zA zB hzA hzB r hrN]
    simp [Nat.add_comm]

/-! ### Part 1, Section 2: Mask-Guided Comparator Partitioning & Sentinel Pinning -/

private def swapFn {α : Type} (u v : Nat) (f : Nat → α) (w : Nat) : α :=
  if w = u then f v else if w = v then f u else f w

private theorem swapFn_invol {α : Type} (u v : Nat) (f : Nat → α) (w : Nat) :
    swapFn u v (swapFn u v f) w = f w := by
  simp only [swapFn]
  by_cases h1 : w = u
  · subst h1; by_cases h2 : w = v
    · subst h2; simp
    · simp [Ne.symm h2]
  · by_cases h2 : w = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private def IsPartitionState (N nL nH : Nat) (μ : Nat → Bool) (lbl : Nat → Nat) : Prop :=
  (∀ w, w < N → if μ w = false then lbl w < nL else lbl w < nH) ∧
  (∀ w₁ w₂, w₁ < N → w₂ < N → μ w₁ = false → μ w₂ = false → lbl w₁ = lbl w₂ → w₁ = w₂) ∧
  (∀ w₁ w₂, w₁ < N → w₂ < N → μ w₁ = true → μ w₂ = true → lbl w₁ = lbl w₂ → w₁ = w₂) ∧
  (∀ i, i < nL → ∃ w, w < N ∧ μ w = false ∧ lbl w = i) ∧
  (∀ j, j < nH → ∃ w, w < N ∧ μ w = true ∧ lbl w = j)

private theorem isPartitionState_swap {N nL nH a b : Nat} (ha : a < N) (hb : b < N)
    {μ : Nat → Bool} {lbl : Nat → Nat} (hs : IsPartitionState N nL nH μ lbl) :
    IsPartitionState N nL nH (swapFn a b μ) (swapFn a b lbl) := by
  rcases hs with ⟨hr, hiL, hiH, hsL, hsH⟩
  let sw : Nat → Nat := fun w => if w = a then b else if w = b then a else w
  have hsw_r : ∀ w, w < N → sw w < N := fun w hw => by
    dsimp only [sw]
    by_cases h1 : w = a
    · subst w; simp [hb]
    · by_cases h2 : w = b
      · subst w; simp [h1, ha]
      · simp [h1, h2, hw]
  have hsw_inv : ∀ w, sw (sw w) = w := fun w => by dsimp only [sw]; by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : a = b <;> simp_all
  have hμ : ∀ w, swapFn a b μ w = μ (sw w) := fun w => by
    dsimp only [swapFn, sw]
    by_cases h1 : w = a
    · subst w; simp
    · by_cases h2 : w = b
      · subst w; simp [h1]
      · simp [h1, h2]
  have hl : ∀ w, swapFn a b lbl w = lbl (sw w) := fun w => by
    dsimp only [swapFn, sw]
    by_cases h1 : w = a
    · subst w; simp
    · by_cases h2 : w = b
      · subst w; simp [h1]
      · simp [h1, h2]
  refine ⟨fun w hw => by rw [hμ, hl]; exact hr (sw w) (hsw_r w hw),
    fun w₁ w₂ h1 h2 m1 m2 eq => by
      rw [hμ] at m1 m2; rw [hl, hl] at eq
      have := hiL (sw w₁) (sw w₂) (hsw_r w₁ h1) (hsw_r w₂ h2) m1 m2 eq
      have := congrArg sw this; rwa [hsw_inv, hsw_inv] at this,
    fun w₁ w₂ h1 h2 m1 m2 eq => by
      rw [hμ] at m1 m2; rw [hl, hl] at eq
      have := hiH (sw w₁) (sw w₂) (hsw_r w₁ h1) (hsw_r w₂ h2) m1 m2 eq
      have := congrArg sw this; rwa [hsw_inv, hsw_inv] at this,
    fun i hi => by
      rcases hsL i hi with ⟨w, hw, hm, hlw⟩
      exact ⟨sw w, hsw_r w hw, by rw [hμ, hsw_inv]; exact hm, by rw [hl, hsw_inv]; exact hlw⟩,
    fun j hj => by
      rcases hsH j hj with ⟨w, hw, hm, hlw⟩
      exact ⟨sw w, hsw_r w hw, by rw [hμ, hsw_inv]; exact hm, by rw [hl, hsw_inv]; exact hlw⟩⟩

private def splitMask : List (Nat × Nat) → (Nat → Bool) → (Nat → Nat) →
    List (Nat × Nat) × List (Nat × Nat) × Nat × (Nat → Bool) × (Nat → Nat)
  | [], μ, lbl => ([], [], 0, μ, lbl)
  | (a, b) :: rest, μ, lbl =>
    match μ a, μ b with
    | false, false =>
      let r := splitMask rest μ lbl
      ((lbl a, lbl b) :: r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
    | true, true =>
      let r := splitMask rest μ lbl
      (r.1, (lbl a, lbl b) :: r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
    | false, true =>
      let r := splitMask rest μ lbl
      (r.1, r.2.1, r.2.2.1 + 1, r.2.2.2.1, r.2.2.2.2)
    | true, false =>
      let r := splitMask rest (swapFn a b μ) (swapFn a b lbl)
      (r.1, r.2.1, r.2.2.1 + 1, r.2.2.2.1, r.2.2.2.2)

private theorem applyCE_eq_of_vals {a b : Nat} {μ : Nat → Bool}
    (ha : μ a = false) (hb : μ b = true) : applyCE a b μ = μ := by
  funext w; simp only [applyCE]
  by_cases h1 : w = a
  · subst h1; simp [ha, hb]
  · by_cases h2 : w = b
    · subst h2; simp [h1, ha, hb]
    · simp [h1, h2]

private theorem applyCE_eq_of_same {a b : Nat} {μ : Nat → Bool}
    (hab : μ a = μ b) : applyCE a b μ = μ := by
  funext w; simp only [applyCE]
  by_cases h1 : w = a
  · subst h1; rw [← hab]; cases h : μ w <;> simp
  · by_cases h2 : w = b
    · subst h2; rw [← hab]; cases h : μ a <;> simp [h1]
    · simp [h1, h2]

private theorem applyCE_eq_swap {a b : Nat} {μ : Nat → Bool}
    (ha : μ a = true) (hb : μ b = false) : applyCE a b μ = swapFn a b μ := by
  funext w; simp only [applyCE, swapFn]
  by_cases h1 : w = a
  · subst h1; simp [ha, hb]
  · by_cases h2 : w = b
    · subst h2; simp [h1, ha, hb]
    · simp [h1, h2]

private def diff10 (N : Nat) (μ ν : Nat → Bool) : Nat :=
  sumFin N (fun w => if μ w && !ν w then 1 else 0)

private theorem diff10_applyCE {N a b : Nat} (ha : a < N) (hb : b < N) (μ ν : Nat → Bool) :
    diff10 N μ ν ≤ diff10 N (applyCE a b μ) (applyCE a b ν) + (if μ a = μ b then 0 else 1) := by
  by_cases hab : a = b
  · subst hab
    have h1 : applyCE a a μ = μ := applyCE_eq_of_same rfl
    have h2 : applyCE a a ν = ν := applyCE_eq_of_same rfl
    rw [h1, h2]; omega
  · let base : Nat → Nat := fun w => if w = a ∨ w = b then 0 else if μ w && !ν w then 1 else 0
    have decomp : ∀ (μ' ν' : Nat → Bool),
        (∀ w, w ≠ a → w ≠ b → μ' w = μ w ∧ ν' w = ν w) →
        diff10 N μ' ν' = sumFin N base + (if μ' a && !ν' a then 1 else 0) + (if μ' b && !ν' b then 1 else 0) := by
      intro μ' ν' hsame
      let f1 : Nat → Nat := fun w => if w = a then 0 else if μ' w && !ν' w then 1 else 0
      have u1 := sumFin_update ha 0 (fun w => if μ' w && !ν' w then 1 else 0)
      have u2 := sumFin_update hb 0 f1
      have hf2 : (fun w => if w = b then 0 else f1 w) = base := by
        funext w
        by_cases h1 : w = a
        · simp [f1, base, h1]
        · by_cases h2 : w = b
          · simp [f1, base, h2]
          · have ⟨hm, hn⟩ := hsame w h1 h2
            simp [f1, base, h1, h2, hm, hn]
      rw [hf2] at u2
      have hfb : f1 b = if μ' b && !ν' b then 1 else 0 := by simp [f1, Ne.symm hab]
      rw [hfb] at u2
      have hf1 : sumFin N f1 = sumFin N (fun w => if w = a then 0 else if μ' w && !ν' w then 1 else 0) := rfl
      unfold diff10; omega
    have d1 := decomp μ ν fun _ _ _ => ⟨rfl, rfl⟩
    have d2 := decomp (applyCE a b μ) (applyCE a b ν) fun w h1 h2 => by simp [applyCE, h1, h2]
    rw [d1, d2]
    simp only [applyCE, ↓reduceIte, Ne.symm hab]
    cases μ a <;> cases μ b <;> cases ν a <;> cases ν b <;> simp

private theorem splitMask_spec {N nL nH : Nat} :
    ∀ (net : List (Nat × Nat)), InRange N net →
      ∀ (μ : Nat → Bool) (lbl : Nat → Nat), IsPartitionState N nL nH μ lbl →
        let r := splitMask net μ lbl
        r.1.length + r.2.1.length + r.2.2.1 = net.length ∧
        InRange nL r.1 ∧
        InRange nH r.2.1 ∧
        r.2.2.2.1 = applyCEs net μ ∧
        IsPartitionState N nL nH r.2.2.2.1 r.2.2.2.2 ∧
        (∀ v vL : Nat → Bool,
          (∀ w, w < N → v w = if μ w = false then vL (lbl w) else true) →
          ∀ w, w < N → applyCEs net v w = if r.2.2.2.1 w = false then applyCEs r.1 vL (r.2.2.2.2 w) else true) ∧
        (∀ v vH : Nat → Bool,
          (∀ w, w < N → v w = if μ w = false then false else vH (lbl w)) →
          ∀ w, w < N → applyCEs net v w = if r.2.2.2.1 w = false then false else applyCEs r.2.1 vH (r.2.2.2.2 w)) ∧
        (∀ ν : Nat → Bool, diff10 N μ ν ≤ diff10 N (applyCEs net μ) (applyCEs net ν) + r.2.2.1)
  | [], _, μ, lbl, hs =>
    ⟨rfl, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil), rfl, hs,
      fun _ _ hv w hw => hv w hw, fun _ _ hv w hw => hv w hw, fun _ => Nat.le_refl _⟩
  | (a, b) :: rest, hrng, μ, lbl, hs => by
    have ⟨ha, hb⟩ := hrng (a, b) (List.mem_cons_self ..)
    have hrest : InRange N rest := fun c hc => hrng c (List.mem_cons_of_mem _ hc)
    have hstep_diff := fun ν => diff10_applyCE ha hb μ ν
    cases hμa : μ a <;> cases hμb : μ b
    · have ih := splitMask_spec rest hrest μ lbl hs
      have hla : lbl a < nL := by have := hs.1 a ha; simpa [hμa] using this
      have hlb : lbl b < nL := by have := hs.1 b hb; simpa [hμb] using this
      have hμeq : applyCE a b μ = μ := applyCE_eq_of_same (hμa.trans hμb.symm)
      simp only [splitMask, hμa, hμb, List.length_cons, applyCEs, hμeq]
      refine ⟨by omega, ?_, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hla, hlb⟩
        · exact ih.2.1 c hc'
      · intro v vL hv
        apply ih.2.2.2.2.2.1 (applyCE a b v) (applyCE (lbl a) (lbl b) vL)
        intro w hw
        have hva : v a = vL (lbl a) := by simpa [hμa] using hv a ha
        have hvb : v b = vL (lbl b) := by simpa [hμb] using hv b hb
        simp only [applyCE]
        by_cases h1 : w = a
        · subst h1; simp [hμa, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [h1, hμb, hva, hvb]
            by_cases hle : lbl w = lbl a
            · exact absurd (hs.2.1 w a hb ha hμb hμa hle) h1
            · simp [hle]
          · simp only [h1, h2, ↓reduceIte]
            cases hμw : μ w
            · have hne1 : lbl w ≠ lbl a := fun h => h1 (hs.2.1 w a hw ha hμw hμa h)
              have hne2 : lbl w ≠ lbl b := fun h => h2 (hs.2.1 w b hw hb hμw hμb h)
              simpa [hμw, hne1, hne2] using hv w hw
            · simpa [hμw] using hv w hw
      · intro v vH hv
        have heq : ∀ w, w < N → applyCE a b v w = if μ w = false then false else vH (lbl w) := by
          intro w hw
          have hva : v a = false := by simpa [hμa] using hv a ha
          have hvb : v b = false := by simpa [hμb] using hv b hb
          by_cases h1 : w = a
          · subst h1; simp [applyCE, hμa, hva, hvb]
          · by_cases h2 : w = b
            · subst h2; simp [applyCE, h1, hμb, hva, hvb]
            · simp [applyCE, h1, h2, hv w hw]
        exact ih.2.2.2.2.2.2.1 (applyCE a b v) vH heq
      · intro ν
        have d1 := hstep_diff ν; simp only [hμa, hμb, ↓reduceIte, hμeq] at d1
        have d2 := ih.2.2.2.2.2.2.2 (applyCE a b ν); omega
    · have ih := splitMask_spec rest hrest μ lbl hs
      have hμeq : applyCE a b μ = μ := applyCE_eq_of_vals hμa hμb
      simp only [splitMask, hμa, hμb, List.length_cons, applyCEs, hμeq]
      refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro v vL hv
        apply ih.2.2.2.2.2.1 (applyCE a b v) vL
        intro w hw
        have hva : v a = vL (lbl a) := by simpa [hμa] using hv a ha
        have hvb : v b = true := by simpa [hμb] using hv b hb
        by_cases h1 : w = a
        · subst h1; simp [applyCE, hμa, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [applyCE, h1, hμb, hva, hvb]
          · simp [applyCE, h1, h2, hv w hw]
      · intro v vH hv
        apply ih.2.2.2.2.2.2.1 (applyCE a b v) vH
        intro w hw
        have hva : v a = false := by simpa [hμa] using hv a ha
        have hvb : v b = vH (lbl b) := by simpa [hμb] using hv b hb
        by_cases h1 : w = a
        · subst h1; simp [applyCE, hμa, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [applyCE, h1, hμb, hva, hvb]
          · simp [applyCE, h1, h2, hv w hw]
      · intro ν
        have d1 := hstep_diff ν; simp only [hμa, hμb, Bool.false_eq_true, ↓reduceIte, hμeq] at d1
        have d2 := ih.2.2.2.2.2.2.2 (applyCE a b ν); omega
    · have hs' := isPartitionState_swap ha hb hs
      have ih := splitMask_spec rest hrest (swapFn a b μ) (swapFn a b lbl) hs'
      have hμeq : applyCE a b μ = swapFn a b μ := applyCE_eq_swap hμa hμb
      have hab : a ≠ b := fun h => by rw [h, hμb] at hμa; exact Bool.noConfusion hμa
      simp only [splitMask, hμa, hμb, List.length_cons, applyCEs, hμeq]
      refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro v vL hv
        apply ih.2.2.2.2.2.1 (applyCE a b v) vL
        intro w hw
        have hva : v a = true := by simpa [hμa] using hv a ha
        have hvb : v b = vL (lbl b) := by simpa [hμb] using hv b hb
        by_cases h1 : w = a
        · subst h1; simp [applyCE, swapFn, hμb, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [applyCE, swapFn, h1, hμa, hva, hvb]
          · simp [applyCE, swapFn, h1, h2, hv w hw]
      · intro v vH hv
        apply ih.2.2.2.2.2.2.1 (applyCE a b v) vH
        intro w hw
        have hva : v a = vH (lbl a) := by simpa [hμa] using hv a ha
        have hvb : v b = false := by simpa [hμb] using hv b hb
        by_cases h1 : w = a
        · subst h1; simp [applyCE, swapFn, hμb, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [applyCE, swapFn, h1, hμa, hva, hvb]
          · simp [applyCE, swapFn, h1, h2, hv w hw]
      · intro ν
        have d1 := hstep_diff ν; simp only [hμa, hμb, Bool.true_eq_false, ↓reduceIte, hμeq] at d1
        have d2 := ih.2.2.2.2.2.2.2 (applyCE a b ν); omega
    · have ih := splitMask_spec rest hrest μ lbl hs
      have hla : lbl a < nH := by have := hs.1 a ha; simpa [hμa] using this
      have hlb : lbl b < nH := by have := hs.1 b hb; simpa [hμb] using this
      have hμeq : applyCE a b μ = μ := applyCE_eq_of_same (hμa.trans hμb.symm)
      simp only [splitMask, hμa, hμb, List.length_cons, applyCEs, hμeq]
      refine ⟨by omega, ih.2.1, ?_, ih.2.2.2.1, ih.2.2.2.2.1, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hla, hlb⟩
        · exact ih.2.2.1 c hc'
      · intro v vL hv
        have heq : ∀ w, w < N → applyCE a b v w = if μ w = false then vL (lbl w) else true := by
          intro w hw
          have hva : v a = true := by simpa [hμa] using hv a ha
          have hvb : v b = true := by simpa [hμb] using hv b hb
          by_cases h1 : w = a
          · subst h1; simp [applyCE, hμa, hva, hvb]
          · by_cases h2 : w = b
            · subst h2; simp [applyCE, h1, hμb, hva, hvb]
            · simp [applyCE, h1, h2, hv w hw]
        exact ih.2.2.2.2.2.1 (applyCE a b v) vL heq
      · intro v vH hv
        apply ih.2.2.2.2.2.2.1 (applyCE a b v) (applyCE (lbl a) (lbl b) vH)
        intro w hw
        have hva : v a = vH (lbl a) := by simpa [hμa] using hv a ha
        have hvb : v b = vH (lbl b) := by simpa [hμb] using hv b hb
        simp only [applyCE]
        by_cases h1 : w = a
        · subst h1; simp [hμa, hva, hvb]
        · by_cases h2 : w = b
          · subst h2; simp [h1, hμb, hva, hvb]
            by_cases hle : lbl w = lbl a
            · exact absurd (hs.2.2.1 w a hb ha hμb hμa hle) h1
            · simp [hle]
          · simp only [h1, h2, ↓reduceIte]
            cases hμw : μ w
            · simpa [hμw] using hv w hw
            · have hne1 : lbl w ≠ lbl a := fun h => h1 (hs.2.2.1 w a hw ha hμw hμa h)
              have hne2 : lbl w ≠ lbl b := fun h => h2 (hs.2.2.1 w b hw hb hμw hμb h)
              simpa [hμw, hne1, hne2] using hv w hw
      · intro ν
        have d1 := hstep_diff ν; simp only [hμa, hμb, ↓reduceIte, hμeq] at d1
        have d2 := ih.2.2.2.2.2.2.2 (applyCE a b ν); omega

private theorem initPartitionState (a b c d : Nat) :
    let A := a + b
    let B := c + d
    let lbl₀ : Nat → Nat := fun w =>
      if w < a then w else if w < A then w - a else if w < A + c then w - b else w - (a + c)
    IsPartitionState (A + B) (a + c) (b + d) (mergeInput A B a c) lbl₀ := by
  intro A B lbl₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mergeInput, lbl₀]
    by_cases h1 : w < a
    · simp [h1, show w < A by omega, show ¬ (a ≤ w) by omega]; omega
    · by_cases h2 : w < A
      · simp [h1, h2, show a ≤ w by omega]; omega
      · by_cases h3 : w < A + c
        · simp [h1, h2, h3, show ¬ (A + c ≤ w) by omega]; omega
        · simp [h1, h2, h3, show A + c ≤ w by omega]; omega
  · intro w₁ w₂ h1 h2 m1 m2 eq
    simp only [mergeInput] at m1 m2
    simp only [lbl₀] at eq
    by_cases ha1 : w₁ < a <;> by_cases ha2 : w₂ < a <;>
      by_cases hA1 : w₁ < A <;> by_cases hA2 : w₂ < A <;>
      by_cases hc1 : w₁ < A + c <;> by_cases hc2 : w₂ < A + c <;>
      simp_all <;> omega
  · intro w₁ w₂ h1 h2 m1 m2 eq
    simp only [mergeInput] at m1 m2
    simp only [lbl₀] at eq
    by_cases ha1 : w₁ < a <;> by_cases ha2 : w₂ < a <;>
      by_cases hA1 : w₁ < A <;> by_cases hA2 : w₂ < A <;>
      by_cases hc1 : w₁ < A + c <;> by_cases hc2 : w₂ < A + c <;>
      simp_all <;> omega
  · intro i hi
    by_cases hia : i < a
    · exact ⟨i, by omega, by simp [mergeInput, show i < A by omega, show ¬ (a ≤ i) by omega],
        by simp [lbl₀, hia]⟩
    · exact ⟨i + b, by omega,
        by simp [mergeInput, show ¬ (i + b < A) by omega, show ¬ (A + c ≤ i + b) by omega],
        by simp [lbl₀, show ¬ (i + b < a) by omega, show ¬ (i + b < A) by omega,
          show i + b < A + c by omega]⟩
  · intro j hj
    by_cases hjb : j < b
    · exact ⟨a + j, by omega, by simp [mergeInput, show a + j < A by omega],
        by simp [lbl₀, show ¬ (a + j < a) by omega, show a + j < A by omega]⟩
    · exact ⟨a + c + j, by omega,
        by simp [mergeInput, show ¬ (a + c + j < A) by omega, show A + c ≤ a + c + j by omega],
        by simp [lbl₀, show ¬ (a + c + j < a) by omega, show ¬ (a + c + j < A) by omega,
          show ¬ (a + c + j < A + c) by omega]⟩

/-- Generalized sub-rectangle mask split for any network that sorts the required subset of
    `(zA, zB)` merge inputs up to a fixed output permutation `π`. -/
private theorem partial_merge_mask_split (a b c d : Nat) {net : List (Nat × Nat)}
    (hrng : InRange ((a + b) + (c + d)) net)
    {π : Nat → Nat} (hπ : IsPerm ((a + b) + (c + d)) π)
    (hμ : ∀ r, r < (a + b) + (c + d) →
      applyCEs net (mergeInput (a + b) (c + d) a c) (π r) = decide (a + c ≤ r)) :
    ∃ netL netH cr πL πH,
      netL.length + netH.length + cr = net.length ∧
      InRange (a + c) netL ∧ InRange (b + d) netH ∧
      IsPerm (a + c) πL ∧ IsPerm (b + d) πH ∧
      (∀ zA zC, zA ≤ a → zC ≤ c →
        (∀ r, r < (a + b) + (c + d) →
          applyCEs net (mergeInput (a + b) (c + d) zA zC) (π r) = decide (zA + zC ≤ r)) →
        ∀ r, r < a + c → applyCEs netL (mergeInput a c zA zC) (πL r) = decide (zA + zC ≤ r)) ∧
      (∀ zB zD, zB ≤ b → zD ≤ d →
        (∀ r, r < (a + b) + (c + d) →
          applyCEs net (mergeInput (a + b) (c + d) (a + zB) (c + zD)) (π r) =
            decide ((a + zB) + (c + zD) ≤ r)) →
        ∀ r, r < b + d → applyCEs netH (mergeInput b d zB zD) (πH r) = decide (zB + zD ≤ r)) ∧
      (∀ ν : Nat → Bool,
        (∀ r, r < (a + b) + (c + d) → applyCEs net ν (π r) = decide (a + c ≤ r)) →
        diff10 ((a + b) + (c + d)) (mergeInput (a + b) (c + d) a c) ν ≤ cr) := by
  let A := a + b
  let B := c + d
  let N := A + B
  let μ₀ := mergeInput A B a c
  let lbl₀ : Nat → Nat := fun w =>
    if w < a then w else if w < A then w - a else if w < A + c then w - b else w - (a + c)
  let r := splitMask net μ₀ lbl₀
  have hsp : r.1.length + r.2.1.length + r.2.2.1 = net.length ∧
      InRange (a + c) r.1 ∧ InRange (b + d) r.2.1 ∧ r.2.2.2.1 = applyCEs net μ₀ ∧
      IsPartitionState N (a + c) (b + d) r.2.2.2.1 r.2.2.2.2 ∧
      (∀ v vL : Nat → Bool,
        (∀ w, w < N → v w = if μ₀ w = false then vL (lbl₀ w) else true) →
        ∀ w, w < N → applyCEs net v w = if r.2.2.2.1 w = false then applyCEs r.1 vL (r.2.2.2.2 w) else true) ∧
      (∀ v vH : Nat → Bool,
        (∀ w, w < N → v w = if μ₀ w = false then false else vH (lbl₀ w)) →
        ∀ w, w < N → applyCEs net v w = if r.2.2.2.1 w = false then false else applyCEs r.2.1 vH (r.2.2.2.2 w)) ∧
      (∀ ν : Nat → Bool, diff10 N μ₀ ν ≤ diff10 N (applyCEs net μ₀) (applyCEs net ν) + r.2.2.1) :=
    splitMask_spec net hrng μ₀ lbl₀ (initPartitionState a b c d)
  rcases hsp with ⟨hlen, hrL, hrH, hμeq, hps, hsimL, hsimH, hdiff⟩
  let πL : Nat → Nat := fun i => r.2.2.2.2 (π i)
  let πH : Nat → Nat := fun j => r.2.2.2.2 (π (a + c + j))
  have hμL : ∀ i, i < a + c → r.2.2.2.1 (π i) = false := fun i hi => by
    rw [hμeq, hμ i (by omega)]; simp [show ¬ (a + c ≤ i) by omega]
  have hμH : ∀ j, j < b + d → r.2.2.2.1 (π (a + c + j)) = true := fun j hj => by
    rw [hμeq, hμ (a + c + j) (by omega)]; simp
  have hπL : IsPerm (a + c) πL := by
    refine ⟨fun i hi => by have := hps.1 (π i) (hπ.1 i (by omega)); simpa [hμL i hi] using this,
      fun i₁ i₂ h1 h2 eq => hπ.2.1 i₁ i₂ (by omega) (by omega)
        (hps.2.1 _ _ (hπ.1 i₁ (by omega)) (hπ.1 i₂ (by omega)) (hμL i₁ h1) (hμL i₂ h2) eq),
      fun k hk => by
        rcases hps.2.2.2.1 k hk with ⟨w, hw, hm, hlw⟩
        rcases hπ.2.2 w hw with ⟨i, hi, hpi⟩
        have hilt : i < a + c := by
          apply Classical.byContradiction; intro hge
          have : r.2.2.2.1 (π i) = true := by rw [hμeq, hμ i hi]; simp [show a + c ≤ i by omega]
          rw [hpi, hm] at this; exact Bool.noConfusion this
        exact ⟨i, hilt, by dsimp only [πL]; rw [hpi, hlw]⟩⟩
  have hπH : IsPerm (b + d) πH := by
    refine ⟨fun j hj => by
        have := hps.1 (π (a + c + j)) (hπ.1 (a + c + j) (by omega))
        simpa [hμH j hj] using this,
      fun j₁ j₂ h1 h2 eq => by
        have := hπ.2.1 (a + c + j₁) (a + c + j₂) (by omega) (by omega)
          (hps.2.2.1 _ _ (hπ.1 _ (by omega)) (hπ.1 _ (by omega)) (hμH j₁ h1) (hμH j₂ h2) eq)
        omega,
      fun k hk => by
        rcases hps.2.2.2.2 k hk with ⟨w, hw, hm, hlw⟩
        rcases hπ.2.2 w hw with ⟨i, hi, hpi⟩
        have hige : a + c ≤ i := by
          apply Classical.byContradiction; intro hlt
          have : r.2.2.2.1 (π i) = false := by rw [hμeq, hμ i hi]; simp [show ¬ (a + c ≤ i) by omega]
          rw [hpi, hm] at this; exact Bool.noConfusion this
        exact ⟨i - (a + c), by omega, by dsimp only [πH]; rw [show a + c + (i - (a + c)) = i by omega, hpi, hlw]⟩⟩
  refine ⟨r.1, r.2.1, r.2.2.1, πL, πH, hlen, hrL, hrH, hπL, hπH, ?_, ?_, ?_⟩
  · intro zA zC hzA hzC hv i hi
    have hagree : ∀ w, w < N → mergeInput A B zA zC w =
        if μ₀ w = false then mergeInput a c zA zC (lbl₀ w) else true := by
      intro w hw; simp only [mergeInput, μ₀, lbl₀]
      by_cases h1 : w < a
      · simp [h1, show w < A by omega, show ¬ (a ≤ w) by omega]
      · by_cases h2 : w < A
        · simp [h2, show a ≤ w by omega, show zA ≤ w by omega]
        · by_cases h3 : w < A + c
          · simp [h1, h2, h3, show ¬ (A + c ≤ w) by omega, show ¬ (w - b < a) by omega]; omega
          · simp [h2, show A + c ≤ w by omega, show A + zC ≤ w by omega]
    have hsim := hsimL (mergeInput A B zA zC) (mergeInput a c zA zC) hagree (π i) (hπ.1 i (by omega))
    rw [hμL i hi, hv i (by omega)] at hsim
    exact hsim.symm
  · intro zB zD hzB hzD hv j hj
    have hagree : ∀ w, w < N → mergeInput A B (a + zB) (c + zD) w =
        if μ₀ w = false then false else mergeInput b d zB zD (lbl₀ w) := by
      intro w hw; simp only [mergeInput, μ₀, lbl₀]
      by_cases h1 : w < a
      · simp [show w < A by omega, show ¬ (a ≤ w) by omega, show ¬ (a + zB ≤ w) by omega]
      · by_cases h2 : w < A
        · simp [h1, h2, show a ≤ w by omega, show w - a < b by omega]; omega
        · by_cases h3 : w < A + c
          · simp [h2, show ¬ (A + c ≤ w) by omega, show ¬ (A + (c + zD) ≤ w) by omega]
          · simp only [h1, h2, h3, show A + c ≤ w by omega, show ¬ (w - (a + c) < b) by omega,
              decide_true, Bool.true_eq_false, ↓reduceIte, decide_eq_decide]
            omega
    have hsim := hsimH (mergeInput A B (a + zB) (c + zD)) (mergeInput b d zB zD) hagree
      (π (a + c + j)) (hπ.1 (a + c + j) (by omega))
    rw [hμH j hj, hv (a + c + j) (by omega)] at hsim
    simpa [show a + zB + (c + zD) ≤ a + c + j ↔ zB + zD ≤ j by omega] using hsim.symm
  · intro ν hν
    have hd := hdiff ν
    have hzero : diff10 N (applyCEs net μ₀) (applyCEs net ν) = 0 := by
      unfold diff10
      rw [← sumFin_perm hπ]
      rw [sumFin_congr (g := fun _ => 0) fun i hi => by rw [hμ i hi, hν i hi]; cases decide (a + c ≤ i) <;> rfl,
          sumFin_zero]
    rw [hzero] at hd
    dsimp only [N, A, B, μ₀] at hd ⊢
    omega

private theorem diff10_shift_zeros (a b c d k : Nat) (hkb : k ≤ b) (hkc : k ≤ c) :
    diff10 ((a + b) + (c + d)) (mergeInput (a + b) (c + d) a c)
      (mergeInput (a + b) (c + d) (a + k) (c - k)) = k := by
  let A := a + b
  let B := c + d
  have heq : diff10 (A + B) (mergeInput A B a c) (mergeInput A B (a + k) (c - k)) =
      sumFin (A + B) (fun w => if a ≤ w ∧ w < a + k then 1 else 0) := by
    apply sumFin_congr
    intro w hw
    simp only [mergeInput]
    by_cases h1 : w < A
    · by_cases h2 : a ≤ w <;> by_cases h3 : w < a + k <;> simp [h1, h2, h3] <;> omega
    · by_cases h2 : A + c ≤ w <;> by_cases h3 : A + (c - k) ≤ w <;> simp [h1, h2, h3] <;> omega
  rw [heq, show A + B = a + (k + (A + B - a - k)) by omega, sumFin_split, sumFin_split]
  have s1 : sumFin a (fun w => if a ≤ w ∧ w < a + k then 1 else 0) = 0 := by
    rw [sumFin_congr (g := fun _ => 0) fun w hw => by simp [show ¬ (a ≤ w) by omega], sumFin_zero]
  have s2 : sumFin k (fun i => if a ≤ a + i ∧ a + i < a + k then 1 else 0) = k := by
    rw [sumFin_congr (g := fun _ => 1) fun i hi => by simp [hi], sumFin_const, Nat.mul_one]
  have s3 : sumFin (A + B - a - k) (fun i => if a ≤ a + (k + i) ∧ a + (k + i) < a + k then 1 else 0) = 0 := by
    rw [sumFin_congr (g := fun _ => 0) fun i _ => by simp [show ¬ (a + (k + i) < a + k) by omega], sumFin_zero]
  omega

/-- **Mask-Guided Merge Splitting Theorem:** Any (possibly unoriented, permutation-output)
    `Merge(a + b, c + d)` comparator network decomposes into disjoint `Merge(a, c)` and
    `Merge(b, d)` networks plus at least `min b c` cross-class comparators. -/
theorem merge_mask_split (a b c d : Nat) {net : List (Nat × Nat)}
    (h : IsMergeNetPerm (a + b) (c + d) net) :
    ∃ netL netH,
      netL.length + netH.length + min b c ≤ net.length ∧
      IsMergeNetPerm a c netL ∧ IsMergeNetPerm b d netH := by
  rcases h with ⟨hrng, π, hπ, hsort⟩
  rcases partial_merge_mask_split a b c d hrng hπ (hsort a c (by omega) (by omega)) with
    ⟨netL, netH, cr, πL, πH, hlen, hrL, hrH, hπL, hπH, hL, hH, hcr⟩
  have hk : min b c ≤ cr := by
    have h1 := hcr (mergeInput (a + b) (c + d) (a + min b c) (c - min b c)) (fun r hr => by
      rw [hsort (a + min b c) (c - min b c) (by omega) (by omega) r hr]
      simp [show a + min b c + (c - min b c) = a + c by omega])
    rw [diff10_shift_zeros a b c d (min b c) (Nat.min_le_left b c) (Nat.min_le_right b c)] at h1
    exact h1
  exact ⟨netL, netH, by omega,
    ⟨hrL, πL, hπL, fun zA zC hzA hzC => hL zA zC hzA hzC (hsort zA zC (by omega) (by omega))⟩,
    ⟨hrH, πH, hπH, fun zB zD hzB hzD => hH zB zD hzB hzD (hsort (a + zB) (c + zD) (by omega) (by omega))⟩⟩

/-- **Floyd's Exact Dyadic Merge Lower Bound:** Every `Merge(2 ^ k, 2 ^ k)` comparator network
    satisfies `(k + 2) * 2 ^ k ≤ 2 * net.length` (e.g. `≥ 1` at `k = 0`, `≥ 3` at `k = 1`,
    `≥ 8` at `k = 2`, `≥ 20` at `k = 3`). -/
theorem merge_floyd_dyadic_lower_bound :
    ∀ (k : Nat) {net : List (Nat × Nat)},
      IsMergeNetPerm (2 ^ k) (2 ^ k) net → (k + 2) * 2 ^ k ≤ 2 * net.length
  | 0, net, h => by
    rcases merge_mask_split 0 1 1 0 h with ⟨_, _, hlen, _, _⟩
    simp at hlen; omega
  | k + 1, net, h => by
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega] at h ⊢
    rcases merge_mask_split (2 ^ k) (2 ^ k) (2 ^ k) (2 ^ k) h with ⟨netL, netH, hlen, hL, hH⟩
    have ihL := merge_floyd_dyadic_lower_bound k hL
    have ihH := merge_floyd_dyadic_lower_bound k hH
    simp only [Nat.min_self] at hlen
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at ihL ihH ⊢
    omega

/-- **Sentinel-Pinning Reduction (Permutation-Output, Arbitrary Gate Orientation):**
    Every bounded-stray merger on `2 * M` wires handling up to `s ≤ M` strays per side contains
    a permutation-output `Merge(s, s)` network of size at most `net.length`. -/
theorem boundedStrayMerge_reduces_to_merge_perm (M s : Nat) (hs : s ≤ M)
    {net : List (Nat × Nat)} (h : IsBoundedStrayMerge M s net) :
    ∃ net', net'.length ≤ net.length ∧ IsMergeNetPerm s s net' := by
  let p := M - s
  have hM : p + s = M := by omega
  rcases h with ⟨hrng, hsort⟩
  rw [show 2 * M = (p + s) + (s + p) by omega] at hrng
  have hμ1 : ∀ r, r < (p + s) + (s + p) →
      applyCEs net (mergeInput (p + s) (s + p) p 0) r = decide (p + 0 ≤ r) := by
    intro r hr; simpa [hM, show s + p = M by omega] using hsort p 0 (by omega) (by omega) (by omega) r (by omega)
  rcases partial_merge_mask_split p s 0 M (by dsimp only [p]; rw [show p + s + (0 + M) = (p + s) + (s + p) by omega]; exact hrng)
      (isPerm_id (p + s + (0 + M))) (fun r hr => by simpa [hM] using hsort p 0 (by omega) (by omega) (by omega) r (by omega)) with
    ⟨_, net1, cr1, _, π1, hlen1, _, hr1, _, hπ1, _, hH1, _⟩
  have h1sort : ∀ zA zB, zA ≤ s → zB ≤ s → ∀ r, r < s + (s + p) →
      applyCEs net1 (mergeInput s (s + p) zA zB) (π1 r) = decide (zA + zB ≤ r) := by
    intro zA zB hzA hzB r hr
    have := hH1 zA zB hzA (by omega) (fun i hi => by
      simpa [hM] using hsort (p + zA) zB (by omega) (by omega) hzB i (by omega)) r (by omega)
    simpa [show s + p = M by omega] using this
  rcases partial_merge_mask_split s 0 s p (by simpa [show s + 0 = s by omega, show s + p = M by omega] using hr1)
      (by simpa [show s + 0 = s by omega, show s + p = M by omega] using hπ1)
      (by simpa [show s + 0 = s by omega] using h1sort s s (Nat.le_refl s) (Nat.le_refl s)) with
    ⟨net2, _, cr2, π2, _, hlen2, hr2, _, hπ2, _, hL2, _, _⟩
  exact ⟨net2, by omega, hr2, π2, hπ2, fun zA zB hzA hzB => hL2 zA zB hzA hzB (h1sort zA zB hzA hzB)⟩

/-- Filter a standard (`lo < hi`) network on `2 * M` wires down to the active middle `[M - s, M + s)`. -/
def pruneMidWindow (M s : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  (net.filter fun g => decide (M - s ≤ g.1 ∧ g.2 < M + s)).map fun g => (g.1 - (M - s), g.2 - (M - s))

/-- **Sentinel-Pinning Reduction (Order-Preserving for Standard Networks):**
    For any standard (`lo < hi`) bounded-stray merger `net` on `2 * M` wires (`s ≤ M`),
    deleting every gate touching the sentinel prefix `[0, M - s)` (pinned `false`) or sentinel
    suffix `[M + s, 2 * M)` (pinned `true`) yields an exact `IsMergeNet s s` network with
    `length ≤ net.length`. -/
theorem boundedStrayMerge_reduces_to_merge (M s : Nat) (hs : s ≤ M)
    {net : List (Nat × Nat)} (hstd : ∀ g ∈ net, g.1 < g.2)
    (h : IsBoundedStrayMerge M s net) :
    (pruneMidWindow M s net).length ≤ net.length ∧ IsMergeNet s s (pruneMidWindow M s net) := by
  let p := M - s
  have hlen : (pruneMidWindow M s net).length ≤ net.length := by
    simp only [pruneMidWindow, List.length_map]
    exact List.length_filter_le _ _
  have hrange : InRange (s + s) (pruneMidWindow M s net) := by
    intro g hg
    simp only [pruneMidWindow, List.mem_map, List.mem_filter, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨a, b⟩, ⟨hmem, h1, h2⟩, rfl⟩
    have hab := hstd (a, b) hmem
    exact ⟨by omega, by omega⟩
  have hsim : ∀ (l : List (Nat × Nat)), (∀ g ∈ l, g.1 < g.2) → InRange (2 * M) l →
      ∀ (v u : Nat → Bool),
        (∀ w, w < p → v w = false) →
        (∀ w, M + s ≤ w → w < 2 * M → v w = true) →
        (∀ i, i < s + s → v (p + i) = u i) →
        ∀ i, i < s + s → applyCEs l v (p + i) = applyCEs (pruneMidWindow M s l) u i := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _ hmid i hi; exact hmid i hi
    | cons g rest ih =>
      rcases g with ⟨a, b⟩
      intro hst hr v u hpre hsuf hmid i hi
      have hab : a < b := hst (a, b) (List.mem_cons_self ..)
      have ⟨ha, hb⟩ := hr (a, b) (List.mem_cons_self ..)
      have hst' : ∀ g' ∈ rest, g'.1 < g'.2 := fun g' hg' => hst g' (List.mem_cons_of_mem _ hg')
      have hr' : InRange (2 * M) rest := fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')
      by_cases hin : p ≤ a ∧ b < M + s
      · have hflt : pruneMidWindow M s ((a, b) :: rest) = (a - p, b - p) :: pruneMidWindow M s rest := by
          dsimp only [pruneMidWindow]
          rw [List.filter_cons, decide_eq_true hin]
          rfl
        rw [applyCEs, hflt, applyCEs]
        apply ih hst' hr' (applyCE a b v) (applyCE (a - p) (b - p) u)
        · intro w hw; simp [applyCE, show w ≠ a by omega, show w ≠ b by omega, hpre w hw]
        · intro w hw1 hw2; simp [applyCE, show w ≠ a by omega, show w ≠ b by omega, hsuf w hw1 hw2]
        · intro j hj
          have hva : v a = u (a - p) := by simpa [show p + (a - p) = a by omega] using hmid (a - p) (by omega)
          have hvb : v b = u (b - p) := by simpa [show p + (b - p) = b by omega] using hmid (b - p) (by omega)
          simp only [applyCE]
          by_cases h1 : j = a - p
          · subst h1; simp [show p + (a - p) = a by omega, hva, hvb]
          · by_cases h2 : j = b - p
            · subst j; simp only [h1, ↓reduceIte, show b ≠ a by omega, show p + (b - p) = b by omega, hva, hvb]
            · simp [h1, h2, show p + j ≠ a by omega, show p + j ≠ b by omega, hmid j hj]
        · exact hi
      · have hnoop : ∀ w, w < 2 * M → applyCE a b v w = v w := by
          intro w hw
          by_cases ha_lo : a < p
          · have hva := hpre a ha_lo
            simp only [applyCE]
            by_cases h1 : w = a
            · subst h1; simp [hva]
            · by_cases h2 : w = b
              · subst h2; simp [h1, hva]
              · simp [h1, h2]
          · have hb_hi : M + s ≤ b := by omega
            have hvb := hsuf b hb_hi hb
            simp only [applyCE]
            by_cases h1 : w = a
            · subst h1; simp [hvb]
            · by_cases h2 : w = b
              · subst h2; simp [h1, hvb]
              · simp [h1, h2]
        have hflt : pruneMidWindow M s ((a, b) :: rest) = pruneMidWindow M s rest := by
          dsimp only [pruneMidWindow]
          rw [List.filter_cons, decide_eq_false hin]
          rfl
        rw [applyCEs, hflt]
        exact ih hst' hr' (applyCE a b v) u
          (fun w hw => by rw [hnoop w (by omega)]; exact hpre w hw)
          (fun w hw1 hw2 => by rw [hnoop w hw2]; exact hsuf w hw1 hw2)
          (fun j hj => by rw [hnoop (p + j) (by omega)]; exact hmid j hj) i hi
  refine ⟨hlen, hrange, fun zA zB hzA hzB r hr => ?_⟩
  have hs' := hsim net hstd h.1 (mergeInput M M (p + zA) zB) (mergeInput s s zA zB)
    (fun w hw => by simp [mergeInput, show w < M by omega, show ¬ (p + zA ≤ w) by omega])
    (fun w hw1 _ => by simp [mergeInput, show ¬ (w < M) by omega, show M + zB ≤ w by omega])
    (fun i hi => by
      simp only [mergeInput]
      by_cases h1 : i < s
      · simp only [h1, show p + i < M by omega, ↓reduceIte, decide_eq_decide]; omega
      · simp only [h1, show ¬ (p + i < M) by omega, ↓reduceIte, decide_eq_decide]; omega)
    r hr
  rw [← hs', h.2 (p + zA) zB (by omega) (by omega) hzB (p + r) (by omega)]
  simp [show p + zA + zB ≤ p + r ↔ zA + zB ≤ r by omega]

/-! ### Part 1, Section 3: Pure-`Nat` AM–GM, Trajectory Kraft & Full-Constant Merge Lower Bound -/

/-- Product `f 0 * f 1 * ⋯ * f (n - 1)` in `Nat`. -/
def prodFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodFin n f * f n

private theorem prodFin_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [prodFin, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem prodFin_const (n c : Nat) : prodFin n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodFin, ih, Nat.pow_succ]

private theorem prodFin_mul_const (n c : Nat) (f : Nat → Nat) :
    prodFin n (fun i => c * f i) = c ^ n * prodFin n f := by
  induction n with
  | zero => simp [prodFin]
  | succ k ih =>
    simp only [prodFin, ih, Nat.pow_succ]
    simp [Nat.mul_assoc, Nat.mul_left_comm]

private theorem prodFin_pow2 (n : Nat) (e : Nat → Nat) :
    prodFin n (fun i => 2 ^ e i) = 2 ^ sumFin n e := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [prodFin, sumFin, ih, Nat.pow_add]

private theorem prodFin_update_pair {n i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (vi vj : Nat) (f : Nat → Nat) :
    f i * f j ≤ vi * vj →
    prodFin n f ≤ prodFin n (fun k => if k = i then vi else if k = j then vj else f k) := by
  intro hmul
  have hdecomp : ∀ (m : Nat) (g : Nat → Nat),
      i < m → j < m →
      prodFin m g = g i * g j * prodFin m (fun k => if k = i ∨ k = j then 1 else g k) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro g him hjm
      by_cases h1 : i = m
      · subst h1
        have h2 : j < i := by omega
        have hdrop : ∀ (t : Nat), j < t → t ≤ i →
            prodFin t g = g j * prodFin t (fun k => if k = i ∨ k = j then 1 else g k) := by
          intro t
          induction t with
          | zero => omega
          | succ t iht =>
            intro hjt hti
            by_cases hjt' : t = j
            · subst t
              have hc : prodFin j g = prodFin j (fun k => if k = i ∨ k = j then 1 else g k) :=
                prodFin_congr fun k hk => by simp [show k ≠ i by omega, show k ≠ j by omega]
              simp only [prodFin, hc, or_true, ↓reduceIte, Nat.mul_one]
              exact Nat.mul_comm _ _
            · simp only [prodFin, show ¬ (t = i ∨ t = j) by omega, ↓reduceIte]
              rw [iht (by omega) (by omega), Nat.mul_assoc]
        simp only [prodFin, true_or, ↓reduceIte, Nat.mul_one]
        rw [hdrop i h2 (Nat.le_refl i)]; simp [Nat.mul_assoc, Nat.mul_comm]
      · by_cases h2 : j = m
        · subst h2
          have h1' : i < j := by omega
          have hdrop : ∀ (t : Nat), i < t → t ≤ j →
              prodFin t g = g i * prodFin t (fun k => if k = i ∨ k = j then 1 else g k) := by
            intro t
            induction t with
            | zero => omega
            | succ t iht =>
              intro hit htj
              by_cases hit' : t = i
              · subst t
                have hc : prodFin i g = prodFin i (fun k => if k = i ∨ k = j then 1 else g k) :=
                  prodFin_congr fun k hk => by simp [show k ≠ i by omega, show k ≠ j by omega]
                simp only [prodFin, hc, true_or, ↓reduceIte, Nat.mul_one]
                exact Nat.mul_comm _ _
              · simp only [prodFin, show ¬ (t = i ∨ t = j) by omega, ↓reduceIte]
                rw [iht (by omega) (by omega), Nat.mul_assoc]
          simp only [prodFin, or_true, ↓reduceIte, Nat.mul_one]
          rw [hdrop j h1' (Nat.le_refl j)]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · simp only [prodFin, show ¬ (m = i ∨ m = j) by omega, ↓reduceIte]
          rw [ih g (by omega) (by omega), Nat.mul_assoc]
  let g := fun k => if k = i then vi else if k = j then vj else f k
  rw [hdecomp n f hi hj, hdecomp n g hi hj]
  have hsame : prodFin n (fun k => if k = i ∨ k = j then 1 else f k) =
      prodFin n (fun k => if k = i ∨ k = j then 1 else g k) :=
    prodFin_congr fun k _ => by by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [g, h1, h2]
  rw [hsame]
  simp only [g, ↓reduceIte, Ne.symm hij]
  exact Nat.mul_le_mul_right _ hmul

private theorem exists_lt_of_sum_eq {n s : Nat} {y : Nat → Nat}
    (hsum : sumFin n y = n * s) {j : Nat} (hj : j < n) (hgt : s < y j) :
    ∃ i, i < n ∧ y i < s := by
  apply Classical.byContradiction; intro hall
  have hge : ∀ i, i < n → s ≤ y i := fun i hi => by
    have : ¬ (y i < s) := fun h => hall ⟨i, hi, h⟩
    omega
  have hlt := sumFin_lt_of_le_of_lt hj hge hgt
  rw [sumFin_const] at hlt
  omega

private theorem exists_gt_of_excess_pos {n s : Nat} {y : Nat → Nat}
    (hpos : 0 < sumFin n (fun k => y k - s)) :
    ∃ j, j < n ∧ s < y j := by
  induction n with
  | zero => simp [sumFin] at hpos
  | succ m ih =>
    simp only [sumFin] at hpos
    by_cases hm : s < y m
    · exact ⟨m, by omega, hm⟩
    · rcases ih (by omega) with ⟨j, hj, hgt⟩
      exact ⟨j, by omega, hgt⟩

/-- Pure-`Nat` arithmetic-mean / geometric-mean inequality: `n ^ n * ∏ x_i ≤ (∑ x_i) ^ n`. -/
theorem nat_am_gm (n : Nat) (x : Nat → Nat) :
    n ^ n * prodFin n x ≤ (sumFin n x) ^ n := by
  let s := sumFin n x
  have hbal : ∀ (exc : Nat) (y : Nat → Nat),
      sumFin n y = n * s → sumFin n (fun k => y k - s) = exc → prodFin n y ≤ s ^ n := by
    intro exc
    induction exc with
    | zero =>
      intro y hsum hexc
      have hle : ∀ k, k < n → y k ≤ s := by
        intro k hk
        have := sumFin_le_of_eq_zero_outside hk (fun i => y i - s)
        omega
      have heq : ∀ k, k < n → y k = s := by
        intro k hk
        apply Classical.byContradiction; intro hne
        have hlt_k : y k < s := by have := hle k hk; omega
        have hlt := sumFin_lt_of_le_of_lt hk hle hlt_k
        rw [sumFin_const] at hlt
        omega
      rw [prodFin_congr (g := fun _ => s) heq, prodFin_const]
      exact Nat.le_refl _
    | succ e ih =>
      intro y hsum hexc
      rcases exists_gt_of_excess_pos (by omega : 0 < sumFin n (fun k => y k - s)) with ⟨j, hj, hgt⟩
      rcases exists_lt_of_sum_eq hsum hj hgt with ⟨i, hi, hlt⟩
      have hij : i ≠ j := fun h => by subst h; omega
      let y' : Nat → Nat := fun k => if k = i then y i + 1 else if k = j then y j - 1 else y k
      have hprod : prodFin n y ≤ prodFin n y' := by
        apply prodFin_update_pair hi hj hij (y i + 1) (y j - 1) y
        obtain ⟨d, hd⟩ : ∃ d, y j = y i + 2 + d := ⟨y j - y i - 2, by omega⟩
        rw [hd, show y i + 2 + d - 1 = y i + 1 + d by omega]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hsum' : sumFin n y' = n * s := by
        let g1 : Nat → Nat := fun k => if k = j then y j - 1 else y k
        have u1 := sumFin_update hj (y j - 1) y
        have u2 := sumFin_update hi (y i + 1) g1
        have hg : (fun k => if k = i then y i + 1 else g1 k) = y' := rfl
        have hg1 : sumFin n g1 = sumFin n (fun k => if k = j then y j - 1 else y k) := rfl
        have hgi : g1 i = y i := by simp [g1, hij]
        rw [hg, hgi] at u2; omega
      have hexc' : sumFin n (fun k => y' k - s) = e := by
        let g1 : Nat → Nat := fun k => if k = j then (y j - 1) - s else y k - s
        have u1 := sumFin_update hj ((y j - 1) - s) (fun k => y k - s)
        have u2 := sumFin_update hi ((y i + 1) - s) g1
        have hg : (fun k => if k = i then (y i + 1) - s else g1 k) = fun k => y' k - s := by
          funext k
          by_cases h1 : k = i
          · subst h1; simp [y']
          · by_cases h2 : k = j
            · subst k; simp [g1, y', h1]
            · simp [g1, y', h1, h2]
        have hg1 : sumFin n g1 = sumFin n (fun k => if k = j then (y j - 1) - s else y k - s) := rfl
        have hgi : g1 i = y i - s := by simp [g1, hij]
        rw [hg, hgi] at u2; omega
      exact Nat.le_trans hprod (ih y' hsum' hexc')
  have h := hbal (sumFin n (fun k => n * x k - s)) (fun k => n * x k)
    (by rw [sumFin_mul_left]) rfl
  rwa [prodFin_mul_const] at h

private theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  apply Classical.byContradiction; intro hlt
  have hba : b < a := by omega
  have : b ^ k < a ^ k := Nat.pow_lt_pow_left hba (by omega)
  omega

/-- `Nat`-valued single compare-exchange gate. -/
def applyCENat (a b : Nat) (v : Nat → Nat) (w : Nat) : Nat :=
  if w = a then min (v a) (v b) else if w = b then max (v a) (v b) else v w

/-- Sequential `Nat`-valued evaluation of a comparator list. -/
def applyCEsNat : List (Nat × Nat) → (Nat → Nat) → (Nat → Nat)
  | [], v => v
  | (a, b) :: rest, v => applyCEsNat rest (applyCENat a b v)

private theorem decide_le_applyCENat (t a b : Nat) (v : Nat → Nat) (w : Nat) :
    decide (t ≤ applyCENat a b v w) = applyCE a b (fun i => decide (t ≤ v i)) w := by
  simp only [applyCENat, applyCE]
  by_cases h1 : w = a
  · subst h1; by_cases hta : t ≤ v w <;> by_cases htb : t ≤ v b <;> simp [hta, htb] <;> omega
  · by_cases h2 : w = b
    · subst h2; by_cases hta : t ≤ v a <;> by_cases htb : t ≤ v w <;> simp [h1, hta, htb] <;> omega
    · simp [h1, h2]

private theorem decide_le_applyCEsNat (t : Nat) :
    ∀ (net : List (Nat × Nat)) (v : Nat → Nat) (w : Nat),
      decide (t ≤ applyCEsNat net v w) = applyCEs net (fun i => decide (t ≤ v i)) w
  | [], _, _ => rfl
  | (a, b) :: rest, v, w => by
    change decide (t ≤ applyCEsNat rest (applyCENat a b v) w) = applyCEs rest (applyCE a b (fun i => decide (t ≤ v i))) w
    rw [decide_le_applyCEsNat t rest (applyCENat a b v) w]
    have hfun : (fun i => decide (t ≤ applyCENat a b v i)) =
        applyCE a b (fun i => decide (t ≤ v i)) := funext (decide_le_applyCENat t a b v)
    rw [hfun]

/-- Rigid-shift merge input placing `a_0, …, a_{A-1}` at ranks `k, …, k + A - 1` amidst `B`. -/
private def shiftMergeInput (A _B k w : Nat) : Nat :=
  if w < A then w + k else if w < A + k then w - A else w

private theorem isMergeNetPerm_sorts_shift {A B : Nat} {net : List (Nat × Nat)} {π : Nat → Nat}
    (hsort : ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r))
    {k : Nat} (hk : k ≤ B) {r : Nat} (hr : r < A + B) :
    applyCEsNat net (shiftMergeInput A B k) (π r) = r := by
  have hthr : ∀ t, t ≤ A + B → decide (t ≤ applyCEsNat net (shiftMergeInput A B k) (π r)) = decide (t ≤ r) := by
    intro t ht
    rw [decide_le_applyCEsNat t net]
    let zA := if t ≤ k then 0 else if t ≤ k + A then t - k else A
    let zB := if t ≤ k then t else if t ≤ k + A then k else t - A
    have hfun : ∀ w, decide (t ≤ shiftMergeInput A B k w) = mergeInput A B zA zB w := by
      intro w; simp only [shiftMergeInput, mergeInput, zA, zB]
      by_cases h1 : w < A
      · by_cases h2 : t ≤ k <;> by_cases h3 : t ≤ k + A <;> simp [h1, h2, h3] <;> omega
      · by_cases h4 : w < A + k <;> by_cases h2 : t ≤ k <;> by_cases h3 : t ≤ k + A <;>
          simp [h1, h4, h2, h3] <;> omega
    have hzA : zA ≤ A := by dsimp only [zA]; split <;> (try split) <;> omega
    have hzB : zB ≤ B := by dsimp only [zB]; split <;> (try split) <;> omega
    have hsum_z : zA + zB = t := by dsimp only [zA, zB]; split <;> (try split) <;> omega
    rw [funext hfun, hsort zA zB hzA hzB r hr, hsum_z]
  have h1 := hthr r (by omega); simp only [Nat.le_refl, decide_true, decide_eq_true_eq] at h1
  have h2 := hthr (r + 1) (by omega); simp only [show ¬ (r + 1 ≤ r) by omega, decide_false, decide_eq_false_iff_not] at h2
  omega

private def dropSelfLoops (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter fun g => decide (g.1 ≠ g.2)

private theorem applyCEs_dropSelfLoops :
    ∀ (net : List (Nat × Nat)) (v : Nat → Bool),
      applyCEs (dropSelfLoops net) v = applyCEs net v
  | [], _ => rfl
  | (a, b) :: rest, v => by
    by_cases hab : a = b
    · subst hab
      simp only [dropSelfLoops, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, applyCEs, applyCE_eq_of_same rfl]
      exact applyCEs_dropSelfLoops rest v
    · simp only [dropSelfLoops, List.filter_cons, ne_eq, hab, not_false_eq_true, decide_true,
        ↓reduceIte, applyCEs]
      exact applyCEs_dropSelfLoops rest (applyCE a b v)

private def stepWire (a b : Nat) (v : Nat → Nat) (w : Nat) : Nat :=
  if w = a then (if v a ≤ v b then a else b)
  else if w = b then (if v a ≤ v b then b else a)
  else w

private def traceCode : List (Nat × Nat) → (Nat → Nat) → Nat → List Bool
  | [], _, _ => []
  | (a, b) :: rest, v, w =>
    let w' := stepWire a b v w
    let v' := applyCENat a b v
    if w = a then (if v a ≤ v b then false else true) :: traceCode rest v' w'
    else if w = b then (if v a ≤ v b then true else false) :: traceCode rest v' w'
    else traceCode rest v' w'

private def finalWire : List (Nat × Nat) → (Nat → Nat) → Nat → Nat
  | [], _, w => w
  | (a, b) :: rest, v, w => finalWire rest (applyCENat a b v) (stepWire a b v w)

private def followCode : List (Nat × Nat) → Nat → List Bool → Option Nat
  | [], w, [] => some w
  | [], _, _ :: _ => none
  | (a, b) :: rest, w, bits =>
    if w = a ∨ w = b then
      match bits with
      | [] => none
      | false :: bs => followCode rest a bs
      | true :: bs => followCode rest b bs
    else
      followCode rest w bits

private theorem traceCode_spec {N : Nat} :
    ∀ (net : List (Nat × Nat)), InRange N net → (∀ g ∈ net, g.1 ≠ g.2) →
      ∀ (v : Nat → Nat) (w : Nat), w < N →
        finalWire net v w < N ∧
        applyCEsNat net v (finalWire net v w) = v w ∧
        (traceCode net v w).length ≤ net.length ∧
        followCode net w (traceCode net v w) = some (finalWire net v w)
  | [], _, _, _, w, hw => ⟨hw, rfl, Nat.le_refl 0, rfl⟩
  | (a, b) :: rest, hrng, hneq, v, w, hw => by
    have ⟨ha, hb⟩ := hrng (a, b) (List.mem_cons_self ..)
    have hab : a ≠ b := hneq (a, b) (List.mem_cons_self ..)
    have hw' : stepWire a b v w < N := by
      simp only [stepWire]
      split
      · split <;> assumption
      · split
        · split <;> assumption
        · exact hw
    have hv' : applyCENat a b v (stepWire a b v w) = v w := by
      simp only [stepWire, applyCENat]
      by_cases h1 : w = a
      · subst h1; by_cases hle : v w ≤ v b <;> simp [hle, hab.symm] <;> omega
      · by_cases h2 : w = b
        · subst h2; by_cases hle : v a ≤ v w <;> simp [h1, hle] <;> omega
        · simp [h1, h2]
    have ih := traceCode_spec rest (fun c hc => hrng c (List.mem_cons_of_mem _ hc))
      (fun c hc => hneq c (List.mem_cons_of_mem _ hc)) (applyCENat a b v) (stepWire a b v w) hw'
    refine ⟨ih.1, by simp only [applyCEsNat, finalWire]; rw [ih.2.1, hv'], ?_, ?_⟩
    · have hih_len := ih.2.2.1
      simp only [traceCode]
      by_cases h1 : w = a
      · subst w; simp only [↓reduceIte, List.length_cons]; omega
      · by_cases h2 : w = b
        · subst w; simp only [h1, ↓reduceIte, List.length_cons]; omega
        · simp only [h1, h2, ↓reduceIte, List.length_cons]; omega
    · simp only [traceCode, followCode, finalWire, stepWire]
      by_cases h1 : w = a
      · subst h1; by_cases hle : v w ≤ v b <;> simp [hle] <;> simpa [stepWire, hle] using ih.2.2.2
      · by_cases h2 : w = b
        · subst h2; by_cases hle : v a ≤ v w <;> simp [h1, hle] <;> simpa [stepWire, h1, hle] using ih.2.2.2
        · simp [h1, h2]; simpa [stepWire, h1, h2] using ih.2.2.2

private theorem traceCode_nil_forces_untouched :
    ∀ (net : List (Nat × Nat)) (v u : Nat → Nat) (w : Nat),
      traceCode net v w = [] → finalWire net u w = w
  | [], _, _, _, _ => rfl
  | (a, b) :: rest, v, u, w, h => by
    simp only [traceCode] at h
    by_cases h1 : w = a
    · simp [h1] at h
    · by_cases h2 : w = b
      · subst w; simp only [h1, ↓reduceIte] at h
        split at h <;> cases h
      · simp only [h1, h2, ↓reduceIte, stepWire] at h
        simp only [finalWire, stepWire, h1, h2, ↓reduceIte]
        exact traceCode_nil_forces_untouched rest (applyCENat a b v) (applyCENat a b u) w h

private theorem sumFin_traceCode_length {N : Nat} :
    ∀ (net : List (Nat × Nat)), InRange N net → (∀ g ∈ net, g.1 ≠ g.2) →
      ∀ (v : Nat → Nat),
        sumFin N (fun w => (traceCode net v w).length) = 2 * net.length
  | [], _, _, _ => sumFin_zero N
  | (a, b) :: rest, hrng, hneq, v => by
    have ⟨ha, hb⟩ := hrng (a, b) (List.mem_cons_self ..)
    have hab : a ≠ b := hneq (a, b) (List.mem_cons_self ..)
    have hsplit : sumFin N (fun w => (traceCode ((a, b) :: rest) v w).length) =
        sumFin N (fun w => if w = a then 1 else 0) +
        sumFin N (fun w => if w = b then 1 else 0) +
        sumFin N (fun w => (traceCode rest (applyCENat a b v) (stepWire a b v w)).length) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro w _
      simp only [traceCode]
      by_cases h1 : w = a
      · subst h1; simp [hab]; omega
      · by_cases h2 : w = b
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
    have hperm : IsPerm N (stepWire a b v) := by
      by_cases hle : v a ≤ v b
      · have heq : stepWire a b v = id := funext fun w => by
          simp only [stepWire, hle, ↓reduceIte, id]
          by_cases h1 : w = a
          · subst w; simp
          · by_cases h2 : w = b
            · subst w; simp [h1]
            · simp [h1, h2]
        rw [heq]; exact isPerm_id N
      · refine ⟨fun w hw => by
            simp only [stepWire, hle, ↓reduceIte]
            by_cases h1 : w = a
            · subst w; simp [hb]
            · by_cases h2 : w = b
              · subst w; simp [h1, ha]
              · simp [h1, h2, hw],
          fun w₁ w₂ _ _ eq => by
            simp only [stepWire, hle, ↓reduceIte] at eq
            by_cases h1 : w₁ = a <;> by_cases h2 : w₁ = b <;> by_cases h3 : w₂ = a <;> by_cases h4 : w₂ = b <;> simp_all,
          fun j hj => ?_⟩
        by_cases h1 : j = a
        · exact ⟨b, hb, by simp [stepWire, hle, hab.symm, h1]⟩
        · by_cases h2 : j = b
          · exact ⟨a, ha, by simp [stepWire, hle, h2]⟩
          · exact ⟨j, hj, by simp [stepWire, h1, h2]⟩
    rw [hsplit, sumFin_single N a 1 ha, sumFin_single N b 1 hb,
        sumFin_perm hperm (fun w => (traceCode rest (applyCENat a b v) w).length),
        sumFin_traceCode_length rest (fun c hc => hrng c (List.mem_cons_of_mem _ hc))
          (fun c hc => hneq c (List.mem_cons_of_mem _ hc))]
    simp [List.length_cons]; omega

private def kraftSum (L : Nat) : List (List Bool) → Nat
  | [] => 0
  | c :: cs => 2 ^ (L - c.length) + kraftSum L cs

private def filterBit (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: cs => filterBit b cs
  | (x :: xs) :: cs => if x = b then xs :: filterBit b cs else filterBit b cs

private theorem filterBit_kraftSum {L : Nat} (cs : List (List Bool))
    (hne : ∀ c ∈ cs, c ≠ []) (hle : ∀ c ∈ cs, c.length ≤ L + 1) :
    kraftSum (L + 1) cs = kraftSum L (filterBit false cs) + kraftSum L (filterBit true cs) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hc := hne c (List.mem_cons_self ..)
    cases c with
    | nil => exact absurd rfl hc
    | cons x xs =>
      have ih' := ih (fun y hy => hne y (List.mem_cons_of_mem _ hy))
        (fun y hy => hle y (List.mem_cons_of_mem _ hy))
      cases x <;> simp only [kraftSum, filterBit, List.length_cons, Nat.succ_sub_succ_eq_sub, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true] <;> omega

private theorem filterBit_mem {b : Bool} {xs : List Bool} {cs : List (List Bool)}
    (h : xs ∈ filterBit b cs) : (b :: xs) ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c rest ih =>
    cases c with
    | nil => exact List.mem_cons_of_mem _ (ih h)
    | cons x ys =>
      simp only [filterBit] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h'
        · rename_i hxb; subst hxb; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih h')
      · exact List.mem_cons_of_mem _ (ih h)

private theorem filterBit_nodup_map {b : Bool} {f : List Bool → Option Nat}
    {cs : List (List Bool)} (hnd : (cs.map f).Nodup) :
    ((filterBit b cs).map fun xs => f (b :: xs)).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases c with
    | nil => exact ih hnd.2
    | cons x ys =>
      simp only [filterBit]
      split
      · rename_i hxb; subst hxb
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2⟩
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨zs, hzs, heq⟩
        exact hnd.1 (List.mem_map.mpr ⟨x :: zs, filterBit_mem hzs, heq⟩)
      · exact ih hnd.2

/-- Instantaneous Kraft inequality for exit-bit trajectories through any comparator network. -/
private theorem kraft_followCode :
    ∀ (net : List (Nat × Nat)) (w L : Nat) (cs : List (List Bool)),
      (∀ c ∈ cs, c.length ≤ L) →
      (∀ c ∈ cs, (followCode net w c).isSome = true) →
      (cs.map (followCode net w)).Nodup →
      kraftSum L cs ≤ 2 ^ L
  | [], w, L, cs, _, hsome, hnd => by
    cases cs with
    | nil => exact Nat.zero_le _
    | cons c1 rest =>
      have hc1 : c1 = [] := by
        have := hsome c1 (List.mem_cons_self ..)
        cases c1 <;> simp [followCode] at this ⊢
      cases rest with
      | nil => subst hc1; simp [kraftSum]
      | cons c2 _ =>
        have hc2 : c2 = [] := by
          have := hsome c2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          cases c2 <;> simp [followCode] at this ⊢
        subst hc1 hc2
        simp [followCode] at hnd
  | (a, b) :: rest, w, L, cs, hle, hsome, hnd => by
    by_cases hhit : w = a ∨ w = b
    · cases cs with
      | nil => exact Nat.zero_le _
      | cons c0 cs' =>
        have hne : ∀ c ∈ c0 :: cs', c ≠ [] := by
          intro c hc hnil
          have := hsome c hc
          subst hnil; simp [followCode, hhit] at this
        have hc0len : 1 ≤ c0.length := by
          cases c0 with
          | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
          | cons _ _ => simp
        have hLpos : 1 ≤ L := Nat.le_trans hc0len (hle c0 (List.mem_cons_self ..))
        obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        rw [filterBit_kraftSum (c0 :: cs') hne hle]
        have h0 := kraft_followCode rest a L' (filterBit false (c0 :: cs'))
          (fun xs hxs => by have := hle _ (filterBit_mem hxs); simp at this; omega)
          (fun xs hxs => by have := hsome _ (filterBit_mem hxs); simpa [followCode, hhit] using this)
          (by simpa [followCode, hhit] using filterBit_nodup_map (b := false) hnd)
        have h1 := kraft_followCode rest b L' (filterBit true (c0 :: cs'))
          (fun xs hxs => by have := hle _ (filterBit_mem hxs); simp at this; omega)
          (fun xs hxs => by have := hsome _ (filterBit_mem hxs); simpa [followCode, hhit] using this)
          (by simpa [followCode, hhit] using filterBit_nodup_map (b := true) hnd)
        rw [Nat.pow_succ]; omega
    · exact kraft_followCode rest w L cs hle
        (fun c hc => by have := hsome c hc; simpa [followCode, hhit] using this)
        (by
          have hmap : cs.map (followCode rest w) = cs.map (followCode ((a, b) :: rest) w) :=
            List.map_congr_left fun c _ => by simp [followCode, hhit]
          rwa [hmap])

private theorem kraftSum_ofFn (L : Nat) :
    ∀ (n : Nat) (f : Nat → List Bool),
      kraftSum L ((List.range n).map f) = sumFin n (fun k => 2 ^ (L - (f k).length))
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.range_succ, List.map_append, List.map_singleton]
    have happ : ∀ xs ys, kraftSum L (xs ++ ys) = kraftSum L xs + kraftSum L ys := by
      intro xs ys; induction xs with | nil => simp [kraftSum] | cons x r ih => simp [kraftSum, ih, Nat.add_assoc]
    rw [happ, kraftSum_ofFn L n f, kraftSum, Nat.add_zero]
    rfl

private theorem kraft_sum_length_pow (net : List (Nat × Nat)) (w L n : Nat)
    (f : Nat → List Bool)
    (hle : ∀ k, k < n → (f k).length ≤ L)
    (hsome : ∀ k, k < n → (followCode net w (f k)).isSome = true)
    (hinj : ∀ k₁ k₂, k₁ < n → k₂ < n → followCode net w (f k₁) = followCode net w (f k₂) → k₁ = k₂) :
    n ^ n ≤ 2 ^ sumFin n (fun k => (f k).length) := by
  let cs := (List.range n).map f
  have hnd : (cs.map (followCode net w)).Nodup := by
    rw [List.map_map]
    have haux : ∀ m, m ≤ n → ((List.range m).map (followCode net w ∘ f)).Nodup := by
      intro m hm
      induction m with
      | zero => exact List.nodup_nil
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨ih (by omega), by simp, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
        simp only [List.mem_singleton] at hy
        rcases hx with ⟨k, hk, rfl⟩
        subst hy
        have := hinj k m (by omega) hm hxy
        omega
    exact haux n (Nat.le_refl n)
  have hk := kraft_followCode net w L cs
    (fun c hc => by rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩; exact hle k (List.mem_range.mp hk))
    (fun c hc => by rcases List.mem_map.mp hc with ⟨k, hk, rfl⟩; exact hsome k (List.mem_range.mp hk))
    hnd
  rw [kraftSum_ofFn] at hk
  have ham := nat_am_gm n (fun k => 2 ^ (L - (f k).length))
  rw [prodFin_pow2] at ham
  have hsum_add : sumFin n (fun k => L - (f k).length) + sumFin n (fun k => (f k).length) = n * L := by
    rw [← sumFin_add]
    rw [sumFin_congr fun k hk => Nat.sub_add_cancel (hle k hk), sumFin_const]
  have hpow : (sumFin n (fun k => 2 ^ (L - (f k).length))) ^ n ≤ (2 ^ L) ^ n := Nat.pow_le_pow_left hk n
  rw [← Nat.pow_mul, Nat.mul_comm L n, ← hsum_add, Nat.pow_add] at hpow
  have hcomb : 2 ^ sumFin n (fun k => L - (f k).length) * n ^ n ≤
      2 ^ sumFin n (fun k => L - (f k).length) * 2 ^ sumFin n (fun k => (f k).length) := by
    rw [Nat.mul_comm]; exact Nat.le_trans ham hpow
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.two_pow_pos _)

/-- **Asymmetric Merging Kraft Lower Bound:** For every `1 ≤ A`, `B : Nat`, and every (possibly
    unoriented, permutation-output) `Merge(A, B)` comparator network `net`,
    `(B + 1) ^ A * 2 ^ B ≤ 2 ^ (2 * net.length)`. -/
theorem asymmetric_merge_kraft_lower_bound (A B : Nat) (hA : 1 ≤ A)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm A B net) :
    (B + 1) ^ A * 2 ^ B ≤ 2 ^ (2 * net.length) := by
  let net' := dropSelfLoops net
  have hlen' : net'.length ≤ net.length := List.length_filter_le _ _
  have hrng' : InRange (A + B) net' := fun g hg => h.1 g (List.mem_filter.mp hg).1
  have hneq' : ∀ g ∈ net', g.1 ≠ g.2 := fun g hg => of_decide_eq_true (List.mem_filter.mp hg).2
  rcases h with ⟨_, π, hπ, hsort⟩
  have hsort' : ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net' (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r) := by
    intro zA zB hzA hzB r hr; rw [applyCEs_dropSelfLoops]; exact hsort zA zB hzA hzB r hr
  have hfinal_eq : ∀ k w, k ≤ B → w < A + B →
      finalWire net' (shiftMergeInput A B k) w = π (shiftMergeInput A B k w) := by
    intro k w hk hw
    have hsp := traceCode_spec net' hrng' hneq' (shiftMergeInput A B k) w hw
    rcases hπ.2.2 (finalWire net' (shiftMergeInput A B k) w) hsp.1 with ⟨r, hr, hpr⟩
    rw [← hpr, isMergeNetPerm_sorts_shift hsort' hk hr] at hsp
    rw [← hpr, hsp.2.1]
  have hA_bound : ((B + 1) ^ (B + 1)) ^ A ≤
      2 ^ sumFin A (fun i => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) i).length)) := by
    rw [← prodFin_pow2, ← prodFin_const]
    have hle_prod : ∀ m, m ≤ A →
        prodFin m (fun _ => (B + 1) ^ (B + 1)) ≤
        prodFin m (fun i => 2 ^ sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) i).length)) := by
      intro m hm
      induction m with
      | zero => exact Nat.le_refl 1
      | succ m ih =>
        simp only [prodFin]
        apply Nat.mul_le_mul (ih (by omega))
        apply kraft_sum_length_pow net' m net'.length (B + 1)
          (fun k => traceCode net' (shiftMergeInput A B k) m)
        · intro k _; exact (traceCode_spec net' hrng' hneq' (shiftMergeInput A B k) m (by omega)).2.2.1
        · intro k _
          rw [(traceCode_spec net' hrng' hneq' (shiftMergeInput A B k) m (by omega)).2.2.2]; rfl
        · intro k₁ k₂ h1 h2 heq
          rw [(traceCode_spec net' hrng' hneq' (shiftMergeInput A B k₁) m (by omega)).2.2.2,
              (traceCode_spec net' hrng' hneq' (shiftMergeInput A B k₂) m (by omega)).2.2.2,
              hfinal_eq k₁ m (by omega) (by omega), hfinal_eq k₂ m (by omega) (by omega)] at heq
          simp only [Option.some.injEq, shiftMergeInput, show m < A by omega, ↓reduceIte] at heq
          have := hπ.2.1 (m + k₁) (m + k₂) (by omega) (by omega) heq
          omega
    exact hle_prod A (Nat.le_refl A)
  have hB_bound : B * (B + 1) ≤
      sumFin B (fun j => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) (A + j)).length)) := by
    rw [← sumFin_const]
    apply sumFin_le
    intro j hj
    refine Nat.le_trans (Nat.le_of_eq ((sumFin_const (B + 1) 1).trans (Nat.mul_one _)).symm)
      (sumFin_le (n := B + 1) (f := fun _ => 1)
        (g := fun k => (traceCode net' (shiftMergeInput A B k) (A + j)).length) ?_)
    intro k hk
    apply Classical.byContradiction; intro hlt
    have hnil : traceCode net' (shiftMergeInput A B k) (A + j) = [] := by
      cases hc : traceCode net' (shiftMergeInput A B k) (A + j) with
      | nil => rfl
      | cons _ _ => simp [hc] at hlt
    have f0 := traceCode_nil_forces_untouched net' (shiftMergeInput A B k) (shiftMergeInput A B 0) (A + j) hnil
    have f1 := traceCode_nil_forces_untouched net' (shiftMergeInput A B k) (shiftMergeInput A B (j + 1)) (A + j) hnil
    rw [hfinal_eq 0 (A + j) (Nat.zero_le B) (by omega)] at f0
    rw [hfinal_eq (j + 1) (A + j) (by omega) (by omega)] at f1
    simp only [shiftMergeInput, show ¬ (A + j < A) by omega, ↓reduceIte,
      show ¬ (A + j < A + 0) by omega, show A + j < A + (j + 1) by omega, Nat.add_sub_cancel_left] at f0 f1
    have := hπ.2.1 (A + j) j (by omega) (by omega) (f0.trans f1.symm)
    omega
  have hB_pow : 2 ^ (B * (B + 1)) ≤
      2 ^ sumFin B (fun j => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) (A + j)).length)) :=
    Nat.pow_le_pow_right (by omega) hB_bound
  have htot : sumFin A (fun i => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) i).length)) +
      sumFin B (fun j => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) (A + j)).length)) =
      (2 * net'.length) * (B + 1) := by
    rw [← sumFin_split A B (fun w => sumFin (B + 1) (fun k => (traceCode net' (shiftMergeInput A B k) w).length)),
        sumFin_swap, sumFin_congr fun k _ => sumFin_traceCode_length net' hrng' hneq' (shiftMergeInput A B k),
        sumFin_const, Nat.mul_comm]
  have hcomb : ((B + 1) ^ A * 2 ^ B) ^ (B + 1) ≤ (2 ^ (2 * net'.length)) ^ (B + 1) := by
    rw [← Nat.pow_mul] at hA_bound
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm A (B + 1), ← htot, Nat.pow_add]
    exact Nat.mul_le_mul hA_bound hB_pow
  exact Nat.le_trans (nat_le_of_pow_le_pow (Nat.succ_pos B) hcomb)
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- Linear log-form corollary of `asymmetric_merge_kraft_lower_bound`. -/
theorem asymmetric_merge_log_lower_bound (A B t : Nat) (hA : 1 ≤ A) (ht : 2 ^ t ≤ B + 1)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm A B net) :
    A * t + B ≤ 2 * net.length := by
  have h1 := asymmetric_merge_kraft_lower_bound A B hA h
  have h2 : 2 ^ (A * t + B) ≤ (B + 1) ^ A * 2 ^ B := by
    rw [Nat.pow_add, Nat.mul_comm A t, Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht A)
  have h3 := Nat.le_trans h2 h1
  apply Classical.byContradiction; intro hlt
  have : 2 ^ (2 * net.length) < 2 ^ (A * t + B) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Full-Constant MPT-Rate Symmetric Merge Lower Bound:**
    For every `1 ≤ s < M` and every (possibly unoriented, permutation-output) `Merge(M, M)`
    comparator network `net`, `(s + 1) ^ (M - s) * 2 ^ (2 * s) ≤ 2 ^ net.length`. -/
theorem merge_floyd_mpt_lower_bound (M s : Nat) (hs1 : 1 ≤ s) (hsM : s < M)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm M M net) :
    (s + 1) ^ (M - s) * 2 ^ (2 * s) ≤ 2 ^ net.length := by
  have _ := hs1
  rw [show M = (M - s) + s by omega] at h
  rcases merge_mask_split (M - s) s s (M - s) (by rw [show s + (M - s) = (M - s) + s by omega]; exact h) with ⟨netL, netH, hlen, hL, hH'⟩
  rcases isMergeNetPerm_symm hH' with ⟨netH, hHeq, hH⟩
  rw [← hHeq] at hlen
  simp only [Nat.min_self] at hlen
  have h1 := asymmetric_merge_kraft_lower_bound (M - s) s (by omega) hL
  have h2 := asymmetric_merge_kraft_lower_bound (M - s) s (by omega) hH
  have hsq : ((s + 1) ^ (M - s) * 2 ^ (2 * s)) ^ 2 ≤ (2 ^ net.length) ^ 2 := by
    have hlhs : ((s + 1) ^ (M - s) * 2 ^ (2 * s)) ^ 2 =
        ((s + 1) ^ (M - s) * 2 ^ s) * ((s + 1) ^ (M - s) * 2 ^ s) * 2 ^ (2 * s) := by
      rw [Nat.mul_pow, Nat.pow_two ((s + 1) ^ (M - s)), ← Nat.pow_mul]
      have : (2 * s) * 2 = s + s + 2 * s := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, ← Nat.pow_mul, Nat.mul_comm net.length 2]
    have hmul := Nat.mul_le_mul_right (2 ^ (2 * s)) (Nat.mul_le_mul h1 h2)
    rw [← Nat.pow_add, ← Nat.pow_add] at hmul
    exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) (by omega))
  exact nat_le_of_pow_le_pow (by omega) hsq

/-- **Dyadic Full-Constant Corollary:** For every `1 ≤ r < k`, every `Merge(2 ^ k, 2 ^ k)`
    network satisfies `2 ^ (k - r) * (2 ^ r - 1) * (k - r) ≤ net.length`, achieving leading
    constant `1 - 2 ^ (-r) → 1` of Batcher's `M * log2 M + 1`. -/
theorem merge_pow2_full_constant (k r : Nat) (hr1 : 1 ≤ r) (hrk : r < k)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm (2 ^ k) (2 ^ k) net) :
    2 ^ (k - r) * (2 ^ r - 1) * (k - r) ≤ net.length := by
  let s := 2 ^ (k - r) - 1
  have hpow_ge2 : 2 ≤ 2 ^ (k - r) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow_split : 2 ^ k = 2 ^ (k - r) * 2 ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_r : 2 ≤ 2 ^ r := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hr1)
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hsM : s < 2 ^ k := by
    have : 2 ^ (k - r) * 1 < 2 ^ (k - r) * 2 ^ r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    dsimp only [s]; omega
  have hm := merge_floyd_mpt_lower_bound (2 ^ k) s hs1 hsM h
  have hsub : 2 ^ (k - r) * (2 ^ r - 1) ≤ 2 ^ k - s := by
    rw [Nat.mul_sub, Nat.mul_one, ← hpow_split]; dsimp only [s]; omega
  have hlb : 2 ^ (2 ^ (k - r) * (2 ^ r - 1) * (k - r)) ≤ (s + 1) ^ (2 ^ k - s) * 2 ^ (2 * s) := by
    rw [show s + 1 = 2 ^ (k - r) by dsimp only [s]; omega, ← Nat.pow_mul, Nat.mul_comm (k - r)]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (k - r) hsub))
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have htot := Nat.le_trans hlb hm
  apply Classical.byContradiction; intro hlt
  have : 2 ^ net.length < 2 ^ (2 ^ (k - r) * (2 ^ r - 1) * (k - r)) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Concrete exact small-`M` checks from `merge_floyd_mpt_lower_bound` (`M(2,2) = 3`, `M(3,3) = 6` sharp!). -/
theorem merge_2_2_ge_3 {net : List (Nat × Nat)} (h : IsMergeNetPerm 2 2 net) : 3 ≤ net.length := by
  have := merge_floyd_mpt_lower_bound 2 1 (by omega) (by omega) h
  apply Classical.byContradiction; intro hlt; have : 2 ^ net.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega); omega

theorem merge_3_3_ge_6 {net : List (Nat × Nat)} (h : IsMergeNetPerm 3 3 net) : 6 ≤ net.length := by
  have := merge_floyd_mpt_lower_bound 3 2 (by omega) (by omega) h
  apply Classical.byContradiction; intro hlt; have : 2 ^ net.length ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega); omega

theorem merge_4_4_ge_8 {net : List (Nat × Nat)} (h : IsMergeNetPerm 4 4 net) : 8 ≤ net.length := by
  have := merge_floyd_mpt_lower_bound 4 2 (by omega) (by omega) h
  apply Classical.byContradiction; intro hlt; have : 2 ^ net.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega); omega

theorem merge_8_8_ge_18 {net : List (Nat × Nat)} (h : IsMergeNetPerm 8 8 net) : 18 ≤ net.length := by
  have := merge_floyd_mpt_lower_bound 8 4 (by omega) (by omega) h
  apply Classical.byContradiction; intro hlt; have : 2 ^ net.length ≤ 2 ^ 17 := Nat.pow_le_pow_right (by omega) (by omega); omega

theorem merge_16_16_ge_42 {net : List (Nat × Nat)} (h : IsMergeNetPerm 16 16 net) : 42 ≤ net.length := by
  have := merge_floyd_mpt_lower_bound 16 8 (by omega) (by omega) h
  apply Classical.byContradiction; intro hlt; have : 2 ^ net.length ≤ 2 ^ 41 := Nat.pow_le_pow_right (by omega) (by omega); omega

/-! ### Part 1, Section 4: `HalverCore` Integration & Recursive `0.25 N (log2 N)^2` Barriers -/

private theorem exists_submask_card (m : Nat) (mask : Nat → Bool) :
    ∀ s, s ≤ sumFin m (fun i => if mask i then 1 else 0) →
      ∃ S : Nat → Bool,
        (∀ i, i < m → S i = true → mask i = true) ∧
        sumFin m (fun i => if S i then 1 else 0) = s := by
  induction m with
  | zero =>
    intro s hs; simp [sumFin] at hs; subst hs
    exact ⟨fun _ => false, fun _ hi => by omega, rfl⟩
  | succ k ih =>
    intro s hs
    simp only [sumFin] at hs
    let c := sumFin k (fun i => if mask i then 1 else 0)
    by_cases hle : s ≤ c
    · rcases ih s hle with ⟨S, hsub, hcnt⟩
      refine ⟨fun i => if i = k then false else S i, fun i hi hSi => ?_, ?_⟩
      · by_cases hik : i = k
        · simp [hik] at hSi
        · simp only [hik, ↓reduceIte] at hSi; exact hsub i (by omega) hSi
      · simp only [sumFin, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rw [sumFin_congr (g := fun i => if S i = true then 1 else 0) fun i hi => by simp [show i ≠ k by omega], hcnt]
    · have hmk : mask k = true := by
        cases h : mask k
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
          exact absurd hs hle
        · rfl
      have hs1 : s - 1 ≤ c := by
        simp only [hmk, ↓reduceIte] at hs
        dsimp only [c]
        omega
      rcases ih (s - 1) hs1 with ⟨S, hsub, hcnt⟩
      refine ⟨fun i => if i = k then true else S i, fun i hi hSi => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; exact hmk
        · simp only [hik, ↓reduceIte] at hSi; exact hsub i (by omega) hSi
      · simp only [sumFin, ↓reduceIte]
        rw [sumFin_congr (g := fun i => if S i = true then 1 else 0) fun i hi => by simp [show i ≠ k by omega], hcnt]; omega

/-- Masked averaging deletion: inside any `mask` on `[0, m)` of size `M₀`, every `s ≤ M₀` admits
    a submask `S ⊆ mask` of size `s` with `sum(S, deg) * M₀ ≤ s * sum(mask, deg)`. -/
private theorem exists_low_deg_submask (m : Nat) (mask : Nat → Bool) (deg : Nat → Nat) :
    ∀ s, s ≤ sumFin m (fun i => if mask i then 1 else 0) →
      ∃ S : Nat → Bool,
        (∀ i, i < m → S i = true → mask i = true) ∧
        sumFin m (fun i => if S i then 1 else 0) = s ∧
        sumFin m (fun i => if S i then deg i else 0) * sumFin m (fun i => if mask i then 1 else 0) ≤
          s * sumFin m (fun i => if mask i then deg i else 0) := by
  let M₀ := sumFin m (fun i => if mask i then 1 else 0)
  intro s hs
  obtain ⟨r, rfl, hrm⟩ : ∃ r, s = M₀ - r ∧ r ≤ M₀ := ⟨M₀ - s, by omega, by omega⟩
  clear hs
  induction r with
  | zero =>
    exact ⟨mask, fun _ _ h => h, by simp [M₀], by simp [M₀, Nat.mul_comm]⟩
  | succ r ih =>
    rcases ih (by omega) with ⟨S, hsub, hcnt, hsum⟩
    have hpos : 0 < M₀ - r := by omega
    have hmax : ∀ k, k ≤ m → 0 < sumFin k (fun i => if S i then 1 else 0) →
        ∃ idx, idx < k ∧ S idx = true ∧ ∀ i, i < k → S i = true → deg i ≤ deg idx := by
      intro k hk hkp
      induction k with
      | zero => simp [sumFin] at hkp
      | succ k ihk =>
        simp only [sumFin] at hkp
        cases hSk : S k
        · simp only [hSk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hkp
          rcases ihk (by omega) hkp with ⟨idx, hidx, hSi, hge⟩
          exact ⟨idx, by omega, hSi, fun i hi hS => by
            by_cases hik : i = k
            · subst hik; simp [hSk] at hS
            · exact hge i (by omega) hS⟩
        · by_cases hprev : 0 < sumFin k (fun i => if S i then 1 else 0)
          · rcases ihk (by omega) hprev with ⟨idx, hidx, hSi, hge⟩
            by_cases hcmp : deg idx ≤ deg k
            · exact ⟨k, by omega, hSk, fun i hi hS => by
                by_cases hik : i = k
                · subst hik; exact Nat.le_refl _
                · exact Nat.le_trans (hge i (by omega) hS) hcmp⟩
            · exact ⟨idx, by omega, hSi, fun i hi hS => by
                by_cases hik : i = k
                · subst hik; omega
                · exact hge i (by omega) hS⟩
          · exact ⟨k, by omega, hSk, fun i hi hS => by
              by_cases hik : i = k
              · subst hik; exact Nat.le_refl _
              · have := sumFin_le_of_eq_zero_outside (show i < k by omega) (fun t => if S t then 1 else 0)
                simp [hS] at this; omega⟩
    rcases hmax m (Nat.le_refl m) (by omega) with ⟨idx, hidx, hSidx, hge⟩
    let S' : Nat → Bool := fun i => if i = idx then false else S i
    have hcnt' : sumFin m (fun i => if S' i then 1 else 0) = M₀ - (r + 1) := by
      have u := sumFin_update hidx 0 (fun i => if S i then 1 else 0)
      have hf : (fun i => if i = idx then 0 else if S i then 1 else 0) = fun i => if S' i then 1 else 0 :=
        funext fun i => by by_cases h : i = idx <;> simp [S', h]
      rw [hf, hSidx, hcnt] at u; simp only [↓reduceIte] at u; omega
    have hsum_drop : sumFin m (fun i => if S' i then deg i else 0) + deg idx =
        sumFin m (fun i => if S i then deg i else 0) := by
      have u := sumFin_update hidx 0 (fun i => if S i then deg i else 0)
      have hf : (fun i => if i = idx then 0 else if S i then deg i else 0) = fun i => if S' i then deg i else 0 :=
        funext fun i => by by_cases h : i = idx <;> simp [S', h]
      rw [hf, hSidx] at u; simp only [↓reduceIte] at u; omega
    have havg_le : sumFin m (fun i => if S i then deg i else 0) ≤ (M₀ - r) * deg idx := by
      have := sumFin_le (n := m) (f := fun i => if S i then deg i else 0)
        (g := fun i => if S i then deg idx else 0) (fun i hi => by
          cases hSi : S i
          · exact Nat.zero_le _
          · exact hge i hi hSi)
      rw [show (fun i => if S i then deg idx else 0) = fun i => (if S i then 1 else 0) * deg idx from
            funext fun i => by cases S i <;> simp,
          sumFin_mul_right, hcnt] at this
      exact this
    have hstep : (M₀ - r) * sumFin m (fun i => if S' i then deg i else 0) ≤
        (M₀ - (r + 1)) * sumFin m (fun i => if S i then deg i else 0) := by
      have hm1 : M₀ - r = (M₀ - (r + 1)) + 1 := by omega
      have havg' : sumFin m (fun i => if S i then deg i else 0) ≤ (M₀ - (r + 1)) * deg idx + deg idx := by
        rwa [hm1, Nat.add_mul, Nat.one_mul] at havg_le
      rw [hm1, Nat.add_mul, Nat.one_mul, ← hsum_drop, Nat.mul_add]
      omega
    have hmul : sumFin m (fun i => if S' i then deg i else 0) * M₀ * (M₀ - r) ≤
        (M₀ - (r + 1)) * sumFin m (fun i => if mask i then deg i else 0) * (M₀ - r) := by
      calc
        sumFin m (fun i => if S' i then deg i else 0) * M₀ * (M₀ - r)
            = ((M₀ - r) * sumFin m (fun i => if S' i then deg i else 0)) * M₀ := by
                simp [Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ ((M₀ - (r + 1)) * sumFin m (fun i => if S i then deg i else 0)) * M₀ := Nat.mul_le_mul_right M₀ hstep
        _ = (M₀ - (r + 1)) * (sumFin m (fun i => if S i then deg i else 0) * M₀) := Nat.mul_assoc _ _ _
        _ ≤ (M₀ - (r + 1)) * ((M₀ - r) * sumFin m (fun i => if mask i then deg i else 0)) := Nat.mul_le_mul_left _ hsum
        _ = (M₀ - (r + 1)) * sumFin m (fun i => if mask i then deg i else 0) * (M₀ - r) := by
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    refine ⟨S', fun i hi hSi => ?_, hcnt', Nat.le_of_mul_le_mul_right hmul hpos⟩
    by_cases hik : i = idx
    · simp [S', hik] at hSi
    · simp only [S', hik, ↓reduceIte] at hSi; exact hsub i hi hSi

private theorem applyCEs_bip_fixed {m : Nat} {H : List (Nat × Nat)}
    (hbip : IsBipartiteNet m H) {v : Nat → Bool}
    (hfix : ∀ i j, i < m → j < m → hasEdge m H i j = true → v i = true → v (m + j) = true) :
    applyCEs H v = v := by
  induction H with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have ⟨ha, hb1, hb2⟩ := hbip (a, b) (List.mem_cons_self ..)
    have hrest := fun g' hg' => hbip g' (List.mem_cons_of_mem _ hg')
    have hfix' : ∀ i j, i < m → j < m → hasEdge m rest i j = true → v i = true → v (m + j) = true := by
      intro i j hi hj he
      exact hfix i j hi hj (hasEdge_iff.mpr (List.mem_cons_of_mem _ (hasEdge_iff.mp he)))
    have hnoop : applyCE a b v = v := by
      have he : hasEdge m ((a, b) :: rest) a (b - m) = true :=
        hasEdge_iff.mpr (by rw [show m + (b - m) = b by omega]; exact List.mem_cons_self ..)
      cases hva : v a <;> cases hvb : v b
      · exact applyCE_eq_of_same (hva.trans hvb.symm)
      · exact applyCE_eq_of_vals hva hvb
      · exfalso
        have := hfix a (b - m) ha (by omega) he hva
        rw [show m + (b - m) = b by omega, hvb] at this; exact Bool.noConfusion this
      · exact applyCE_eq_of_same (hva.trans hvb.symm)
    simp only [applyCEs, hnoop]
    exact ih hrest hfix'

private theorem halfSorts_output (M : Nat) {S_L S_R : List (Nat × Nat)}
    (hL : IsSortingNet M S_L) (hR : IsSortingNet M S_R) (v : Nat → Bool) :
    let zA := countZerosRange 0 M v
    let zB := countZerosRange M M v
    ∀ w, w < 2 * M → applyCEs (S_L ++ shiftNet M S_R) v w = mergeInput M M zA zB w := by
  intro zA zB w hw
  have hrL : ∀ g ∈ S_L, 0 ≤ g.1 ∧ g.1 < 0 + M ∧ 0 ≤ g.2 ∧ g.2 < 0 + M := fun g hg => by
    have ⟨h1, h2⟩ := hL.1 g hg; omega
  have hrR : ∀ g ∈ shiftNet M S_R, M ≤ g.1 ∧ g.1 < M + M ∧ M ≤ g.2 ∧ g.2 < M + M := by
    intro g hg
    simp only [shiftNet, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩
    have ⟨h1, h2⟩ := hR.1 g0 hg0; omega
  rw [applyCEs_append]
  by_cases hwM : w < M
  · rw [applyCEs_outside (fun g hg => by have := hrR g hg; omega),
        isSorted_eq_decide (hL.2 v) w hwM, countZerosRange_applyCEs_inside hrL]
    simp [mergeInput, hwM, zA]
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j < M ∧ w = j + M := ⟨w - M, by omega, by omega⟩
    rw [applyCEs_shift M S_R]
    have hagree : ∀ i, i < M → applyCEs S_L v (i + M) = v (i + M) := fun i _ =>
      applyCEs_outside (fun g hg => by have := hrL g hg; omega) v
    have hsr : applyCEs S_R (fun i => applyCEs S_L v (i + M)) j = applyCEs S_R (fun i => v (i + M)) j :=
      applyCEs_congr_on (lo := 0) (len := M) (fun g hg => by have ⟨h1, h2⟩ := hR.1 g hg; omega) (fun i _ hi => hagree i (by omega)) j (Nat.zero_le j) (by omega)
    rw [hsr, isSorted_eq_decide (hR.2 _) j hj,
        countZerosRange_applyCEs_inside (fun g hg => by have ⟨h1, h2⟩ := hR.1 g hg; omega)]
    have hz : countZerosRange 0 M (fun i => v (i + M)) = zB :=
      sumFin_congr fun i _ => by rw [Nat.zero_add, Nat.add_comm]
    rw [hz]
    simp only [mergeInput, show ¬ (j + M < M) by omega, ↓reduceIte, show M + zB ≤ j + M ↔ zB ≤ j by omega]

private theorem exists_disjoint_low_deg_pair (m D q : Nat) (hq : 2 ≤ q)
    {H : List (Nat × Nat)} (hbip : IsBipartiteNet m H) (hlen : H.length ≤ D * m) :
    let s₁ := (m / q) / (D + 1)
    let s₂ := (m / q) / (2 * (D + 1))
    ∃ S T : Nat → Bool,
      sumFin m (fun i => if S i then 1 else 0) = s₁ ∧
      sumFin m (fun j => if T j then 1 else 0) = s₂ ∧
      (∀ j, j < m → T j = true → inNbrhood m H S j = false) ∧
      nbrCount m H S ≤ m / q ∧
      revNbrCount m H T ≤ m / q := by
  intro s₁ s₂
  by_cases hm : m = 0
  · subst hm
    exact ⟨fun _ => false, fun _ => false, by simp [s₁, sumFin], by simp [s₂, sumFin],
      fun _ hj => by omega, by simp [nbrCount, sumFin], by simp [revNbrCount, sumFin]⟩
  have hq_le : 2 * (m / q) ≤ m :=
    Nat.le_trans (Nat.mul_le_mul_right (m / q) hq) (Nat.mul_div_le m q)
  have hs₁_le : s₁ ≤ m := by
    have : s₁ ≤ m / q := Nat.div_le_self _ _
    omega
  have htotL : sumFin m (leftDeg m H) ≤ D * m := Nat.le_trans (sumFin_leftDeg_le_length m H) hlen
  rcases exists_low_deg_submask m (fun _ => true) (leftDeg m H) s₁ (by simpa [sumFin_const] using hs₁_le) with
    ⟨S, _, hScnt, hSsum⟩
  simp only [↓reduceIte, sumFin_const, Nat.mul_one] at hSsum
  have hSdeg : sumFin m (fun i => if S i then leftDeg m H i else 0) ≤ m / q := by
    have h1 : s₁ * D ≤ m / q :=
      Nat.le_trans (Nat.mul_le_mul_left s₁ (Nat.le_succ D)) (by rw [Nat.mul_comm]; exact Nat.mul_div_le (m / q) (D + 1))
    have hmul : sumFin m (fun i => if S i then leftDeg m H i else 0) * m ≤ (m / q) * m :=
      calc
        _ ≤ s₁ * sumFin m (leftDeg m H) := hSsum
        _ ≤ s₁ * (D * m) := Nat.mul_le_mul_left s₁ htotL
        _ = (s₁ * D) * m := (Nat.mul_assoc s₁ D m).symm
        _ ≤ (m / q) * m := Nat.mul_le_mul_right m h1
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hSnbr : nbrCount m H S ≤ m / q := Nat.le_trans (nbrCount_le_sum_leftDeg m H S) hSdeg
  let Bkeep : Nat → Bool := fun j => !inNbrhood m H S j
  let bCnt := sumFin m (fun j => if Bkeep j then 1 else 0)
  have hbCnt_eq : bCnt + nbrCount m H S = m := by
    dsimp only [bCnt, Bkeep, nbrCount]
    rw [← sumFin_add]
    rw [sumFin_congr (g := fun _ => 1) fun j _ => by by_cases h : inNbrhood m H S j = true <;> simp [h], sumFin_const, Nat.mul_one]
  have hm_le_2b : m ≤ 2 * bCnt := by omega
  have hbpos : 0 < bCnt := by omega
  have hs₂_le_b : s₂ ≤ bCnt := by
    have : 2 * s₂ ≤ m / q := by
      have h2 : 2 * ((D + 1) * s₂) ≤ m / q := by simpa [Nat.mul_assoc] using Nat.mul_div_le (m / q) (2 * (D + 1))
      have h1 : 2 * s₂ ≤ 2 * ((D + 1) * s₂) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left s₂ (Nat.succ_pos D))
      exact Nat.le_trans h1 h2
    omega
  let Hd := dualBipNet m H
  have hHd_len : Hd.length = H.length := List.length_map _
  have htotR : sumFin m (fun j => if Bkeep j then leftDeg m Hd j else 0) ≤ D * m := by
    have h1 := sumFin_le (n := m) (f := fun j => if Bkeep j then leftDeg m Hd j else 0)
      (g := leftDeg m Hd) (fun j _ => by cases Bkeep j <;> simp)
    exact Nat.le_trans h1 (Nat.le_trans (sumFin_leftDeg_le_length m Hd) (by omega))
  rcases exists_low_deg_submask m Bkeep (leftDeg m Hd) s₂ hs₂_le_b with ⟨T, hTsub, hTcnt, hTsum⟩
  have hTdeg : sumFin m (fun j => if T j then leftDeg m Hd j else 0) ≤ m / q := by
    have hsd : s₂ * (2 * D) ≤ m / q :=
      Nat.le_trans (Nat.mul_le_mul_left s₂ (by omega : 2 * D ≤ 2 * (D + 1)))
        (by rw [Nat.mul_comm]; exact Nat.mul_div_le (m / q) (2 * (D + 1)))
    have hmul : sumFin m (fun j => if T j then leftDeg m Hd j else 0) * bCnt ≤ (m / q) * bCnt :=
      calc
        _ ≤ s₂ * sumFin m (fun j => if Bkeep j then leftDeg m Hd j else 0) := hTsum
        _ ≤ s₂ * (D * m) := Nat.mul_le_mul_left s₂ htotR
        _ ≤ s₂ * (D * (2 * bCnt)) := Nat.mul_le_mul_left s₂ (Nat.mul_le_mul_left D hm_le_2b)
        _ = (s₂ * (2 * D)) * bCnt := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (m / q) * bCnt := Nat.mul_le_mul_right bCnt hsd
    exact Nat.le_of_mul_le_mul_right hmul hbpos
  have hrev_eq : revNbrCount m H T = nbrCount m Hd T := by
    apply sumFin_congr
    intro i hi
    have hiff : inRevNbrhood m H T i = inNbrhood m Hd T i := by
      apply Bool.eq_iff_iff.mpr
      rw [inRevNbrhood_iff, inNbrhood_iff]
      constructor
      · rintro ⟨j, hj, hTj, he⟩; exact ⟨j, hj, hTj, (hasEdge_dualBipNet hi hj hbip).trans he⟩
      · rintro ⟨j, hj, hTj, he⟩; exact ⟨j, hj, hTj, (hasEdge_dualBipNet hi hj hbip).symm.trans he⟩
    rw [hiff]
  exact ⟨S, T, hScnt, hTcnt,
    fun j hj hTj => by have := hTsub j hj hTj; simp [Bkeep] at this; exact this,
    hSnbr, by rw [hrev_eq]; exact Nat.le_trans (nbrCount_le_sum_leftDeg m Hd T) hTdeg⟩

/-- **Middle-Window Halver-to-Merge Reduction (`HalverCore.bipartite_universal_lower_bound`):**
    After *any* pure bipartite `A → B` halver `H` on `2 * M` wires with `H.length ≤ D * M` and
    *any* two exact `M`-sorters `S_L, S_R`, any post-network `U` completing a `2 * M`-sorter
    must be a valid bounded-stray merger for `s = M / (D + 1)`, hence contains a `Merge(s, s)`
    network of length `≤ U.length`. -/
theorem bipartiteHalver_forces_mid_merge (M D : Nat)
    {H S_L S_R U : List (Nat × Nat)}
    (hbip : IsBipartiteNet M H) (hHlen : H.length ≤ D * M)
    (hSL : IsSortingNet M S_L) (hSR : IsSortingNet M S_R)
    (hUrng : InRange (2 * M) U)
    (hsorts : ∀ v : Nat → Bool, IsSorted (2 * M) (applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v)) :
    IsBoundedStrayMerge M (M / (D + 1)) U ∧
    ∃ U', U'.length ≤ U.length ∧ IsMergeNetPerm (M / (D + 1)) (M / (D + 1)) U' := by
  let s := M / (D + 1)
  rcases bipartite_universal_lower_bound M D M (Nat.le_refl M) H hbip hHlen with ⟨v₀, hv₀w, hv₀s⟩
  rcases (bipartite_stray_iff_neighborhood M M s (by omega) H hbip).mp ⟨v₀, hv₀w, hv₀s⟩ with
    ⟨S, hScnt, hSnbr⟩
  have hbsm : IsBoundedStrayMerge M s U := by
    refine ⟨hUrng, fun zA zB hzA1 hzA2 hzB r hr => ?_⟩
    have ha : M - zA ≤ s := by omega
    rcases exists_submask_card M S (M - zA) (by omega) with ⟨Sa, hSa_sub, hSa_cnt⟩
    let Bfree : Nat → Bool := fun j => !inNbrhood M H S j
    have hBfree_cnt : sumFin M (fun j => if Bfree j then 1 else 0) + nbrCount M H S = M := by
      dsimp only [Bfree, nbrCount]
      rw [← sumFin_add, sumFin_congr (g := fun _ => 1) fun j _ => by by_cases h : inNbrhood M H S j = true <;> simp [h],
          sumFin_const, Nat.mul_one]
    rcases exists_submask_card M Bfree zB (by omega) with ⟨Tb, hTb_sub, hTb_cnt⟩
    let v : Nat → Bool := fun w => if w < M then Sa w else !Tb (w - M)
    have hfix : applyCEs H v = v := by
      apply applyCEs_bip_fixed hbip
      intro i j hi hj he hvi
      simp only [v, hi, ↓reduceIte] at hvi
      simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have hnb : inNbrhood M H S j = true := inNbrhood_iff.mpr ⟨i, hi, hSa_sub i hi hvi, he⟩
      cases htb : Tb j
      · rfl
      · exfalso; have := hTb_sub j hj htb; simp [Bfree, hnb] at this
    have hzL : countZerosRange 0 M v = zA := by
      have ho : countOnesRange 0 M v = M - zA := by
        unfold countOnesRange; rw [sumFin_congr (g := fun i => if Sa i = true then 1 else 0) fun i hi => by simp [v, hi], hSa_cnt]
      have hsum := countOnes_add_countZeros 0 M v; omega
    have hzR : countZerosRange M M v = zB := by
      unfold countZerosRange
      rw [sumFin_congr (g := fun j => if Tb j = true then 1 else 0) fun j _ => by
            simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            cases Tb j <;> rfl,
          hTb_cnt]
    have hmid : ∀ w, w < 2 * M → applyCEs (H ++ S_L ++ shiftNet M S_R) v w = mergeInput M M zA zB w := by
      intro w hw
      rw [List.append_assoc H S_L, applyCEs_append, hfix, halfSorts_output M hSL hSR v w hw, hzL, hzR]
    have hout : applyCEs U (mergeInput M M zA zB) r = applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v r := by
      rw [applyCEs_append]
      exact applyCEs_congr_on (lo := 0) (len := 2 * M) (fun g hg => by have := hUrng g hg; omega) (fun w _ hw => (hmid w (by omega)).symm) r (Nat.zero_le r) (by omega)
    rw [hout, isSorted_eq_decide (hsorts v) r hr]
    have hrAll : InRange (2 * M) (H ++ S_L ++ shiftNet M S_R ++ U) := by
      intro g hg
      simp only [List.mem_append, shiftNet, List.mem_map] at hg
      rcases hg with ((hg | hg) | ⟨g0, hg0, rfl⟩) | hg
      · exact isBipartiteNet_inRange hbip g hg
      · have ⟨h1, h2⟩ := hSL.1 g hg; omega
      · have ⟨h1, h2⟩ := hSR.1 g0 hg0; omega
      · exact hUrng g hg
    rw [countZerosRange_applyCEs hrAll, show 2 * M = M + M by omega, countZerosRange_add, Nat.zero_add, hzL, hzR]
  exact ⟨hbsm, boundedStrayMerge_reduces_to_merge_perm M s (Nat.div_le_self M (D + 1)) hbsm⟩

/-- **Full-Constant Halver + Recursive Sort + Pruned Merge Barrier:**
    Even after *any* pure bipartite `A → B` halver `H` on `2 * M` wires with `H.length ≤ D * M`
    and *any* two exact `M`-sorters `S_L, S_R`, any finishing merger `U` completing a `2 * M`-wire
    sorting network must satisfy (for every slack parameter `q ≥ 3` with `s₂ = (M / q) / (2 * (D + 1)) ≥ 1`):
    `(s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂) ≤ 2 ^ U.length`. -/
theorem bipartiteHalver_plus_prunedMerge_barrier (M D q : Nat) (hq : 3 ≤ q)
    {H S_L S_R U : List (Nat × Nat)}
    (hbip : IsBipartiteNet M H) (hHlen : H.length ≤ D * M)
    (hSL : IsSortingNet M S_L) (hSR : IsSortingNet M S_R)
    (hUrng : InRange (2 * M) U)
    (hsorts : ∀ v : Nat → Bool, IsSorted (2 * M) (applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v))
    (hs2 : 1 ≤ (M / q) / (2 * (D + 1))) :
    let s₂ := (M / q) / (2 * (D + 1))
    (s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂) ≤ 2 ^ U.length := by
  let s₁ := (M / q) / (D + 1)
  let s₂ := (M / q) / (2 * (D + 1))
  have hs₂_le_s₁ : s₂ ≤ s₁ := Nat.div_le_div_left (by omega : D + 1 ≤ 2 * (D + 1)) (Nat.succ_pos D)
  have hs₁_le_mq : s₁ ≤ M / q := Nat.div_le_self _ _
  have h3mq : 3 * (M / q) ≤ M :=
    Nat.le_trans (Nat.mul_le_mul_right (M / q) hq) (Nat.mul_div_le M q)
  rcases exists_disjoint_low_deg_pair M D q (by omega) hbip hHlen with
    ⟨S, T, hScnt, hTcnt, hdisj, hSnbr, hTnbr⟩
  have hrun : ∀ (zA zB : Nat) (v : Nat → Bool),
      applyCEs H v = v → countZerosRange 0 M v = zA → countZerosRange M M v = zB →
      ∀ r, r < M + M → applyCEs U (mergeInput M M zA zB) r = decide (zA + zB ≤ r) := by
    intro zA zB v hfix hzL hzR r hr
    have hmid : ∀ w, w < 2 * M → applyCEs (H ++ S_L ++ shiftNet M S_R) v w = mergeInput M M zA zB w := by
      intro w hw
      rw [List.append_assoc H S_L, applyCEs_append, hfix, halfSorts_output M hSL hSR v w hw, hzL, hzR]
    have hout : applyCEs U (mergeInput M M zA zB) r = applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v r := by
      rw [applyCEs_append]
      exact applyCEs_congr_on (lo := 0) (len := 2 * M) (fun g hg => by have := hUrng g hg; omega) (fun w _ hw => (hmid w (by omega)).symm) r (Nat.zero_le r) (by omega)
    rw [hout, isSorted_eq_decide (hsorts v) r (by omega)]
    have hrAll : InRange (2 * M) (H ++ S_L ++ shiftNet M S_R ++ U) := by
      intro g hg
      simp only [List.mem_append, shiftNet, List.mem_map] at hg
      rcases hg with ((hg | hg) | ⟨g0, hg0, rfl⟩) | hg
      · exact isBipartiteNet_inRange hbip g hg
      · have ⟨h1, h2⟩ := hSL.1 g hg; omega
      · have ⟨h1, h2⟩ := hSR.1 g0 hg0; omega
      · exact hUrng g hg
    rw [countZerosRange_applyCEs hrAll, show 2 * M = M + M by omega, countZerosRange_add, Nat.zero_add, hzL, hzR]
  have hST_disj : ∀ i, i < M → S i = true → inRevNbrhood M H T i = false := by
    intro i hi hSi
    cases hr : inRevNbrhood M H T i
    · rfl
    · rcases inRevNbrhood_iff.mp hr with ⟨j, hj, hTj, he⟩
      have := hdisj j hj hTj
      rw [inNbrhood_iff.mpr ⟨i, hi, hSi, he⟩] at this
      exact Bool.noConfusion this
  let Afree : Nat → Bool := fun i => !S i && !inRevNbrhood M H T i
  let rT := revNbrCount M H T
  have hAfree_cnt : sumFin M (fun i => if Afree i then 1 else 0) + s₁ + rT = M := by
    dsimp only [s₁, Afree, rT, revNbrCount]
    rw [← hScnt, ← sumFin_add, ← sumFin_add]
    rw [sumFin_congr (g := fun _ => 1) fun i hi => by
          by_cases hSi : S i = true
          · simp [hSi, hST_disj i hi hSi]
          · by_cases hr : inRevNbrhood M H T i = true <;> simp [hSi, hr],
        sumFin_const, Nat.mul_one]
  let Bfree : Nat → Bool := fun j => !T j && !inNbrhood M H S j
  let nS := nbrCount M H S
  have hBfree_cnt : sumFin M (fun j => if Bfree j then 1 else 0) + s₂ + nS = M := by
    dsimp only [s₂, Bfree, nS, nbrCount]
    rw [← hTcnt, ← sumFin_add, ← sumFin_add]
    rw [sumFin_congr (g := fun _ => 1) fun j hj => by
          by_cases hTj : T j = true
          · simp [hTj, hdisj j hj hTj]
          · by_cases hn : inNbrhood M H S j = true <;> simp [hTj, hn],
        sumFin_const, Nat.mul_one]
  have hlow_reach : ∀ a b, a ≤ M - s₁ - rT → b ≤ s₂ →
      ∀ r, r < M + M → applyCEs U (mergeInput M M (rT + a) b) r = decide ((rT + a) + b ≤ r) := by
    intro a b ha hb
    rcases exists_submask_card M Afree a (by omega) with ⟨Aa, hAa_sub, hAa_cnt⟩
    rcases exists_submask_card M T b (by omega) with ⟨Tb, hTb_sub, hTb_cnt⟩
    let v : Nat → Bool := fun w => if w < M then !(inRevNbrhood M H T w || Aa w) else !Tb (w - M)
    apply hrun (rT + a) b v
    · apply applyCEs_bip_fixed hbip
      intro i j hi hj he hvi
      simp only [v, hi, ↓reduceIte] at hvi
      simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      cases htb : Tb j
      · rfl
      · exfalso
        have hrev : inRevNbrhood M H T i = true := inRevNbrhood_iff.mpr ⟨j, hj, hTb_sub j hj htb, he⟩
        simp [hrev] at hvi
    · unfold countZerosRange
      rw [sumFin_congr (g := fun i => (if inRevNbrhood M H T i = true then 1 else 0) + (if Aa i = true then 1 else 0)) fun i hi => by
            simp only [v, hi, Nat.zero_add, ↓reduceIte]
            cases hr : inRevNbrhood M H T i
            · cases Aa i <;> rfl
            · cases haa : Aa i
              · rfl
              · have := hAa_sub i hi haa; simp [Afree, hr] at this]
      exact (sumFin_add ..).trans (congrArg (rT + ·) hAa_cnt)
    · unfold countZerosRange
      rw [sumFin_congr (g := fun j => if Tb j = true then 1 else 0) fun j _ => by
            simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            by_cases h : Tb j = true <;> simp [h],
          hTb_cnt]
  have hhigh_reach : ∀ a b, a ≤ s₁ → b ≤ M - s₂ - nS →
      ∀ r, r < M + M → applyCEs U (mergeInput M M (M - s₁ + a) (s₂ + b)) r =
        decide ((M - s₁ + a) + (s₂ + b) ≤ r) := by
    intro a b ha hb
    rcases exists_submask_card M S (s₁ - a) (by omega) with ⟨Sa, hSa_sub, hSa_cnt⟩
    rcases exists_submask_card M Bfree (M - s₂ - nS - b) (by omega) with ⟨Bb, hBb_sub, hBb_cnt⟩
    let v : Nat → Bool := fun w => if w < M then Sa w else inNbrhood M H S (w - M) || Bb (w - M)
    apply hrun (M - s₁ + a) (s₂ + b) v
    · apply applyCEs_bip_fixed hbip
      intro i j hi hj he hvi
      simp only [v, hi, ↓reduceIte] at hvi
      simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        inNbrhood_iff.mpr ⟨i, hi, hSa_sub i hi hvi, he⟩, Bool.true_or]
    · have ho : countOnesRange 0 M v = s₁ - a := by
        unfold countOnesRange; rw [sumFin_congr (g := fun i => if Sa i = true then 1 else 0) fun i hi => by simp [v, hi], hSa_cnt]
      have := countOnes_add_countZeros 0 M v; omega
    · have ho : countOnesRange M M v = nS + (M - s₂ - nS - b) := by
        unfold countOnesRange
        rw [show (fun j => if v (M + j) = true then 1 else 0) =
              fun j => (if inNbrhood M H S j = true then 1 else 0) + (if Bb j = true then 1 else 0) from
              funext fun j => by
                simp only [v, show ¬ (M + j < M) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
                cases hn : inNbrhood M H S j
                · cases Bb j <;> rfl
                · cases hbb : Bb j
                  · rfl
                  · by_cases hj : j < M
                    · have := hBb_sub j hj hbb; simp [Bfree, hn] at this
                    · exfalso; rcases inNbrhood_iff.mp hn with ⟨i, hi, _, he⟩
                      have ⟨_, _, h2⟩ := hbip (i, M + j) (hasEdge_iff.mp he); omega]
        exact (sumFin_add ..).trans (congrArg (nS + ·) hBb_cnt)
      have := countOnes_add_countZeros M M v; omega
  have hμ_ok : ∀ r, r < (M - s₁) + s₁ + (s₂ + (M - s₂)) →
      applyCEs U (mergeInput ((M - s₁) + s₁) (s₂ + (M - s₂)) (M - s₁) s₂) r =
        decide ((M - s₁) + s₂ ≤ r) := by
    intro r hr
    have := hlow_reach (M - s₁ - rT) s₂ (Nat.le_refl _) (Nat.le_refl _) r (by omega)
    simpa [show rT + (M - s₁ - rT) = M - s₁ by omega,
           show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using this
  rcases partial_merge_mask_split (M - s₁) s₁ s₂ (M - s₂) (by simpa [show 2 * M = M - s₁ + s₁ + (s₂ + (M - s₂)) by omega] using hUrng)
      (isPerm_id _) hμ_ok with
    ⟨uL, uH, cr, πL, πH, hlen, hrL, hrH, hπL, hπH, hL, hH, hcr⟩
  -- Pin prefix of length `rT` in `uL` to get `Merge(A₁, s₂)`
  let A₁ := M - s₁ - rT
  have hA₁_eq : rT + A₁ = M - s₁ := by omega
  rcases partial_merge_mask_split rT A₁ 0 s₂ (by simpa [hA₁_eq] using hrL) (by simpa [hA₁_eq] using hπL)
      (fun r hr => by
        have := hL rT 0 (by omega) (Nat.zero_le s₂) (by simpa [show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using hlow_reach 0 0 (Nat.zero_le _) (Nat.zero_le _)) r (by omega)
        simpa [hA₁_eq] using this) with
    ⟨_, uL', _, _, πL', hlenL, _, hrL', _, hπL', _, hHL, _⟩
  have hmL : IsMergeNetPerm A₁ s₂ uL' := by
    refine ⟨hrL', πL', hπL', fun a b ha hb r hr => ?_⟩
    have := hHL a b ha hb (fun i hi => by
      have := hL (rT + a) b (by omega) hb (by simpa [show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using hlow_reach a b ha hb) i (by omega)
      simpa [hA₁_eq] using this) r hr
    simpa using this
  -- Pin suffix of length `nS` in `uH` to get `Merge(s₁, B₁)`
  let B₁ := M - s₂ - nS
  have hB₁_eq : B₁ + nS = M - s₂ := by omega
  rcases partial_merge_mask_split s₁ 0 B₁ nS (by simpa [hB₁_eq] using hrH) (by simpa [hB₁_eq] using hπH)
      (fun r hr => by
        have := hH s₁ B₁ (Nat.le_refl s₁) (by omega) (by simpa [show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using hhigh_reach s₁ B₁ (Nat.le_refl _) (Nat.le_refl _)) r (by omega)
        simpa [hB₁_eq] using this) with
    ⟨uH', _, _, πH', _, hlenH, hrH', _, hπH', _, hLH, _, _⟩
  have hmH : IsMergeNetPerm s₁ B₁ uH' := by
    refine ⟨hrH', πH', hπH', fun a b ha hb r hr => ?_⟩
    have := hLH a b ha hb (fun i hi => by
      have := hH a b ha (by omega) (by simpa [show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using hhigh_reach a b ha hb) i (by omega)
      simpa [hB₁_eq] using this) r hr
    simpa using this
  rcases isMergeNetPerm_symm hmH with ⟨uHs, huHs_len, hmHs⟩
  -- Cross bound `s₂ ≤ cr` using `ν = 0^{M - s₁ + s₂} 1^{s₁ - s₂} ++ 1^M` (all of `B` is `true`, fixed by `H`!)
  have hcr_ge : s₂ ≤ cr := by
    rcases exists_submask_card M S (s₁ - s₂) (by omega) with ⟨Sd, _, hSd_cnt⟩
    let v₂ : Nat → Bool := fun w => if w < M then Sd w else true
    have hν : ∀ r, r < (M - s₁) + s₁ + (s₂ + (M - s₂)) →
        applyCEs U (mergeInput ((M - s₁) + s₁) (s₂ + (M - s₂)) ((M - s₁) + s₂) (s₂ - s₂)) r =
          decide ((M - s₁) + s₂ ≤ r) := by
      intro r hr
      have ho : countOnesRange 0 M v₂ = s₁ - s₂ := by
        unfold countOnesRange; rw [sumFin_congr (g := fun i => if Sd i = true then 1 else 0) fun i hi => by simp [v₂, hi], hSd_cnt]
      have hzL : countZerosRange 0 M v₂ = M - s₁ + s₂ := by have := countOnes_add_countZeros 0 M v₂; omega
      have hzR : countZerosRange M M v₂ = 0 := by
        unfold countZerosRange; rw [sumFin_congr (g := fun _ => 0) fun j _ => by simp [v₂, show ¬ (M + j < M) by omega], sumFin_zero]
      have := hrun (M - s₁ + s₂) 0 v₂ (applyCEs_bip_fixed hbip fun _ j _ _ _ _ => by simp [v₂, show ¬ (M + j < M) by omega]) hzL hzR r (by omega)
      simpa [show M - s₁ + s₁ = M by omega, show s₂ + (M - s₂) = M by omega] using this
    have hd := hcr _ hν
    rwa [diff10_shift_zeros (M - s₁) s₁ s₂ (M - s₂) s₂ hs₂_le_s₁ (Nat.le_refl s₂)] at hd
  have hA₁_ge : M - 2 * (M / q) ≤ A₁ := by omega
  have hB₁_ge : M - 2 * (M / q) ≤ B₁ := by omega
  have hbL := asymmetric_merge_kraft_lower_bound A₁ s₂ (by omega) hmL
  have hbH := asymmetric_merge_kraft_lower_bound B₁ s₁ (by omega) hmHs
  have hbL' : (s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ s₂ ≤ 2 ^ (2 * uL'.length) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos s₂) hA₁_ge)) hbL
  have hbH' : (s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ s₂ ≤ 2 ^ (2 * uHs.length) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (by omega : s₂ + 1 ≤ s₁ + 1) _)
      (Nat.pow_le_pow_right (Nat.succ_pos s₁) hB₁_ge)) (Nat.pow_le_pow_right (by omega) hs₂_le_s₁)) hbH
  have hsq : ((s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂)) ^ 2 ≤ (2 ^ U.length) ^ 2 := by
    have hlhs : ((s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂)) ^ 2 =
        ((s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ s₂) * ((s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ s₂) * 2 ^ (2 * s₂) := by
      rw [Nat.mul_pow, Nat.pow_two ((s₂ + 1) ^ _), ← Nat.pow_mul,
          show (2 * s₂) * 2 = s₂ + s₂ + 2 * s₂ by omega, Nat.pow_add, Nat.pow_add]
      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hlhs, ← Nat.pow_mul, Nat.mul_comm U.length 2]
    have hmul := Nat.mul_le_mul_right (2 ^ (2 * s₂)) (Nat.mul_le_mul hbL' hbH')
    rw [← Nat.pow_add, ← Nat.pow_add] at hmul
    exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) (by omega))
  exact nat_le_of_pow_le_pow (by omega) hsq

/-- Helper summation identity for dyadic `T(k + 1) ≥ 2 * T(k) + c * 2 ^ k * (k - s)`. -/
private theorem dyadic_quad_rec (c s : Nat) (T : Nat → Nat)
    (hstep : ∀ k, s ≤ k → 2 * T k + c * 2 ^ k * (k - s) ≤ T (k + 1)) :
    ∀ m, s ≤ m → c * 2 ^ m * ((m - s) * (m - s - 1)) ≤ 4 * T m := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = s + d := ⟨m - s, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hstep (s + d) (by omega)
    rw [Nat.add_sub_cancel_left] at h1 h2 ⊢
    rw [show s + (d + 1) = (s + d) + 1 by omega, Nat.pow_succ]
    have hd : (d + 1) * d = d * (d - 1) + 2 * d := by
      cases d with
      | zero => rfl
      | succ a => exact ring_nf_aux
    calc
      c * (2 ^ (s + d) * 2) * ((d + 1) * d)
          = 2 * (c * 2 ^ (s + d) * (d * (d - 1))) + 4 * (c * 2 ^ (s + d) * d) := by
              rw [hd, Nat.mul_add, show (4 : Nat) = 2 * 2 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 2 * (4 * T (s + d)) + 4 * (c * 2 ^ (s + d) * d) := Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) _
      _ = 4 * (2 * T (s + d) + c * 2 ^ (s + d) * d) := by rw [Nat.mul_add]; simp [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ 4 * T (s + d + 1) := Nat.mul_le_mul_left 4 h2
where
  ring_nf_aux {a : Nat} : (a + 2) * (a + 1) = (a + 1) * a + 2 * (a + 1) := by
    rw [Nat.add_mul, Nat.mul_comm]

/-- **Bottom-Up Divide-Sort-Merge `0.25 N (log2 N)^2` Barrier:**
    Every recursive `Sort(2^{k+1}) = Merge(2^k, 2^k) ∘ (Sort(2^k) ⊕ Sort(2^k))` cost sequence `T`
    satisfies both:
    1. `2 ^ m * (m * (m + 3)) ≤ 8 * T m` for *all* `m : Nat` (Floyd all-scale bound), and
    2. `(2 ^ r - 1) * 2 ^ m * ((m - r) * (m - r - 1)) ≤ 4 * 2 ^ r * T m` for every `1 ≤ r ≤ m`
       (full `0.25 * (1 - 2 ^ (-r)) * N * (log2 N)^2` Batcher leading constant). -/
theorem divide_sort_merge_quadratic_barrier (T : Nat → Nat)
    (hrec : ∀ k, ∃ net : List (Nat × Nat),
      IsMergeNetPerm (2 ^ k) (2 ^ k) net ∧ 2 * T k + net.length ≤ T (k + 1)) :
    (∀ m, 2 ^ m * (m * (m + 3)) ≤ 8 * T m) ∧
    (∀ r m, 1 ≤ r → r ≤ m → (2 ^ r - 1) * 2 ^ m * ((m - r) * (m - r - 1)) ≤ 4 * 2 ^ r * T m) := by
  constructor
  · intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rcases hrec k with ⟨net, hm, hstep⟩
      have hf := merge_floyd_dyadic_lower_bound k hm
      rw [Nat.pow_succ]
      have halg : (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      calc
        2 ^ k * 2 * ((k + 1) * (k + 1 + 3))
            = 2 * (2 ^ k * (k * (k + 3))) + 4 * ((k + 2) * 2 ^ k) := by
                rw [halg, Nat.mul_add, show (4 : Nat) = 2 * 2 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 * (8 * T k) + 4 * (2 * net.length) :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 ih) (Nat.mul_le_mul_left 4 hf)
        _ = 8 * (2 * T k + net.length) := by rw [Nat.mul_add]; omega
        _ ≤ 8 * T (k + 1) := Nat.mul_le_mul_left 8 hstep
  · intro r m hr hrm
    have hq := dyadic_quad_rec (2 ^ r - 1) r (fun k => 2 ^ r * T k) (fun k hk => by
      by_cases heq : k = r
      · subst heq; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
        rcases hrec k with ⟨net, _, hstep⟩
        have := Nat.mul_le_mul_left (2 ^ k) hstep
        rw [Nat.mul_add] at this; simp [Nat.mul_left_comm] at this ⊢; omega
      · rcases hrec k with ⟨net, hm, hstep⟩
        have hlb := merge_pow2_full_constant k r hr (by omega) hm
        have hmul : (2 ^ r - 1) * 2 ^ k * (k - r) ≤ 2 ^ r * net.length := by
          have := Nat.mul_le_mul_left (2 ^ r) hlb
          have hps : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          calc
            (2 ^ r - 1) * 2 ^ k * (k - r)
                = 2 ^ r * (2 ^ (k - r) * (2 ^ r - 1) * (k - r)) := by
                    rw [← hps]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ 2 ^ r * net.length := this
        have hst := Nat.mul_le_mul_left (2 ^ r) hstep
        rw [Nat.mul_add] at hst; simp [Nat.mul_left_comm] at hst ⊢; omega) m hrm
    simpa [Nat.mul_assoc] using hq

/-- **Recursive `Halver(D) + 2 * Rec + PrunedMerge` `0.25 N (log2 N)^2` Barrier:**
    For *any* fixed bipartite halver degree `D`, if `T` obeys the recursive cost of applying a
    degree-`≤ D` pure bipartite halver `H_k`, two exact `2 ^ k`-sorters, and *any* finishing
    merger `U_k` at each level `k`, then for every precision `r ≥ 2`, shift `c` with
    `2 * (D + 1) ≤ 2 ^ c`, and every `m ≥ r + c`:
    `(2 ^ r - 2) * 2 ^ m * ((m - (r + c)) * (m - (r + c) - 1)) ≤ 4 * 2 ^ r * T m`.
    No constant-degree bipartite pre-halver can lower the `0.25` leading coefficient of `N (log2 N)^2`. -/
theorem halver_plus_merge_quadratic_barrier (D r c : Nat) (hr : 2 ≤ r) (hc : 2 * (D + 1) ≤ 2 ^ c)
    (T : Nat → Nat)
    (hrec : ∀ k, ∃ H S_L S_R U : List (Nat × Nat),
      IsBipartiteNet (2 ^ k) H ∧ H.length ≤ D * 2 ^ k ∧
      IsSortingNet (2 ^ k) S_L ∧ IsSortingNet (2 ^ k) S_R ∧
      InRange (2 * 2 ^ k) U ∧
      (∀ v : Nat → Bool, IsSorted (2 * 2 ^ k) (applyCEs (H ++ S_L ++ shiftNet (2 ^ k) S_R ++ U) v)) ∧
      2 * T k + H.length + U.length ≤ T (k + 1)) :
    ∀ m, r + c ≤ m →
      (2 ^ r - 2) * 2 ^ m * ((m - (r + c)) * (m - (r + c) - 1)) ≤ 4 * 2 ^ r * T m := by
  intro m hm
  have hq3 : 3 ≤ 2 ^ r := Nat.le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hr)
  have hq := dyadic_quad_rec (2 ^ r - 2) (r + c) (fun k => 2 ^ r * T k) (fun k hk => by
    rcases hrec k with ⟨H, S_L, S_R, U, hbip, hHlen, hSL, hSR, hUrng, hsorts, hstep⟩
    have hdiv1 : 2 ^ k / 2 ^ r = 2 ^ (k - r) := by
      rw [show 2 ^ k = 2 ^ r * 2 ^ (k - r) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    have hdiv2 : 2 ^ (k - (r + c)) ≤ (2 ^ k / 2 ^ r) / (2 * (D + 1)) := by
      rw [hdiv1]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (D + 1))).mpr
      calc
        2 ^ (k - (r + c)) * (2 * (D + 1))
            ≤ 2 ^ (k - (r + c)) * 2 ^ c := Nat.mul_le_mul_left _ hc
        _ = 2 ^ (k - r) := by rw [← Nat.pow_add, show k - (r + c) + c = k - r by omega]
    have hs2 : 1 ≤ (2 ^ k / 2 ^ r) / (2 * (D + 1)) := Nat.le_trans (Nat.two_pow_pos _) hdiv2
    have hb := bipartiteHalver_plus_prunedMerge_barrier (2 ^ k) D (2 ^ r) hq3 hbip hHlen hSL hSR hUrng hsorts hs2
    have hfree : 2 ^ k - 2 * (2 ^ k / 2 ^ r) = 2 ^ (k - r) * (2 ^ r - 2) := by
      rw [hdiv1, Nat.mul_sub, ← Nat.pow_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    rw [hfree] at hb
    have hlb_pow : 2 ^ (2 ^ (k - r) * (2 ^ r - 2) * (k - (r + c))) ≤ 2 ^ U.length := by
      refine Nat.le_trans ?_ hb
      rw [Nat.mul_comm (2 ^ (k - r) * (2 ^ r - 2)), Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_left (by omega : 2 ^ (k - (r + c)) ≤ (2 ^ k / 2 ^ r) / (2 * (D + 1)) + 1) _)
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hU : 2 ^ (k - r) * (2 ^ r - 2) * (k - (r + c)) ≤ U.length := by
      apply Classical.byContradiction; intro hlt
      have : 2 ^ U.length < 2 ^ (2 ^ (k - r) * (2 ^ r - 2) * (k - (r + c))) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hmul : (2 ^ r - 2) * 2 ^ k * (k - (r + c)) ≤ 2 ^ r * U.length := by
      have hps : 2 ^ r * 2 ^ (k - r) = 2 ^ k := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      calc
        (2 ^ r - 2) * 2 ^ k * (k - (r + c))
            = 2 ^ r * (2 ^ (k - r) * (2 ^ r - 2) * (k - (r + c))) := by
                rw [← hps]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 2 ^ r * U.length := Nat.mul_le_mul_left (2 ^ r) hU
    have hst := Nat.mul_le_mul_left (2 ^ r) hstep
    rw [Nat.mul_add, Nat.mul_add] at hst; simp [Nat.mul_left_comm] at hst ⊢; omega) m hm
  simpa [Nat.mul_assoc] using hq

/-- **Exact Single-Level Pre-Halving Economics:**
    Paying `D * M` gates upfront in a degree-`D` pure bipartite halver saves at most a factor
    `D + 1` in stray count (i.e. `log2(D + 1) * M` merge comparators):
    - `D = 1` hits exact break-even (`D + 1 = 2 ^ D`);
    - every `D ≥ 2` suffers a strict net loss (`D + 1 < 2 ^ D`, hence `save < D` whenever
      `2 ^ save ≤ D + 1`, so `k * M < D * M + (k - save) * M`);
    - every `D ≥ 3` loses at least `M` full gates even against the rounded-up ceiling savings
      (`D + 1 ≤ 2 ^ (D - 1)`). -/
theorem singleLevel_prehalve_net_loss :
    (1 + 1 = 2 ^ 1) ∧
    (∀ D, 2 ≤ D → D + 1 < 2 ^ D) ∧
    (∀ D, 3 ≤ D → D + 1 ≤ 2 ^ (D - 1)) ∧
    (∀ D M k save, 2 ≤ D → 1 ≤ M → save ≤ k → 2 ^ save ≤ D + 1 →
      k * M + M ≤ D * M + (k - save) * M) := by
  have hlt2 : ∀ D, 2 ≤ D → D + 1 < 2 ^ D := by
    intro D hD
    obtain ⟨t, rfl⟩ : ∃ t, D = t + 2 := ⟨D - 2, by omega⟩
    induction t with
    | zero => decide
    | succ t ih => rw [show t + 1 + 2 = (t + 2) + 1 by omega, Nat.pow_succ]; omega
  have hle3 : ∀ D, 3 ≤ D → D + 1 ≤ 2 ^ (D - 1) := by
    intro D hD
    have := hlt2 (D - 1) (by omega)
    omega
  refine ⟨rfl, hlt2, hle3, fun D M k save hD hM hsk hsave => ?_⟩
  have hsD : save < D := by
    have h1 := Nat.lt_of_le_of_lt hsave (hlt2 D hD)
    apply Classical.byContradiction; intro hge
    have : 2 ^ D ≤ 2 ^ save := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [show k * M + M = (k + 1) * M by rw [Nat.add_mul, Nat.one_mul], ← Nat.add_mul]
  exact Nat.mul_le_mul_right M (by omega)

/-! ### Part 2: 1D Unordered Block-Reset Seam Barriers & Ordered-Fold Separation -/

/-- Full-range universal pure-bipartite stray lower bound (`0 ≤ k ≤ 2 * m`), extending
    `k / (d + 1)` (`k ≤ m`) via `1`-excess conservation `(k - m) + (2 * m - k) / (d + 1)`. -/
def thm2LB (m d k : Nat) : Nat :=
  if k ≤ m then k / (d + 1)
  else if k ≤ 2 * m then (k - m) + (2 * m - k) / (d + 1)
  else m

/-- **Full-Range Universal Pure-Bipartite Floor:** Directly combines
    `HalverCore.bipartite_universal_lower_bound` with `HalverCore.dualBipNet` duality across all
    weights `0 ≤ k ≤ 2 * m`. -/
theorem bipartite_universal_lower_bound_full (m d k : Nat) (hk : k ≤ 2 * m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ d * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧
      thm2LB m d k ≤ countOnesRange 0 m (applyCEs net v) := by
  by_cases hkm : k ≤ m
  · simpa [thm2LB, hkm] using bipartite_universal_lower_bound m d k hkm net hbip hlen
  · let k' := 2 * m - k
    have hk' : k' ≤ m := by omega
    have hdbip := dualBipNet_bipartite hbip
    have hdlen : (dualBipNet m net).length ≤ d * m := by simpa [dualBipNet] using hlen
    rcases bipartite_universal_lower_bound m d k' hk' (dualBipNet m net) hdbip hdlen with
      ⟨u, huw, hus⟩
    let v : Nat → Bool := fun w => !u (flipHalf m w)
    have hfl : ∀ w, w < 2 * m → applyCEs net v w = !applyCEs (dualBipNet m net) u (flipHalf m w) := by
      intro w hw
      have hd := applyCEs_dualBipNet hbip v w
      have hv_eq : (fun t => !v (flipHalf m t)) = u := funext fun t => by simp [v, flipHalf_invol]
      rw [hv_eq] at hd
      rw [hd, Bool.not_not]
    have hvw : countOnesRange 0 (2 * m) v = k := by
      have hz : countZerosRange 0 (2 * m) v = k' := by
        have h2m : 2 * m = m + m := by omega
        rw [h2m, countZerosRange_add, Nat.zero_add, ← huw, h2m, countOnesRange_add, Nat.zero_add]
        have h1 : countZerosRange 0 m v = countOnesRange m m u :=
          sumFin_congr fun i hi => by simp only [v, Nat.zero_add, flipHalf, hi, ↓reduceIte]; cases u (m + i) <;> rfl
        have h2 : countZerosRange m m v = countOnesRange 0 m u :=
          sumFin_congr fun i hi => by
            simp only [v, Nat.zero_add, flipHalf, show ¬ (m + i < m) by omega, show m + i < 2 * m by omega,
              ↓reduceIte, Nat.add_sub_cancel_left]
            cases u i <;> rfl
        omega
      have := countOnes_add_countZeros 0 (2 * m) v; omega
    have hzB : k' / (d + 1) ≤ countZerosRange m m (applyCEs net v) := by
      have heq : countZerosRange m m (applyCEs net v) = countOnesRange 0 m (applyCEs (dualBipNet m net) u) :=
        sumFin_congr fun j hj => by
          rw [hfl (m + j) (by omega), Nat.zero_add]
          simp only [flipHalf, show ¬ (m + j < m) by omega, show m + j < 2 * m by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
          cases applyCEs (dualBipNet m net) u j <;> rfl
      rw [heq]; exact hus
    have hcons := countOnesRange_applyCEs (isBipartiteNet_inRange hbip) v
    rw [hvw, show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add] at hcons
    have hBsum := countOnes_add_countZeros m m (applyCEs net v)
    refine ⟨v, hvw, ?_⟩
    simp only [thm2LB, hkm, hk, ↓reduceIte]
    dsimp only [k'] at hzB
    omega

theorem thm2LB_step_bounds (m d r : Nat) :
    thm2LB m d r ≤ thm2LB m d (r + 1) ∧ thm2LB m d (r + 1) ≤ thm2LB m d r + 1 := by
  have hdiv : ∀ a, a / (d + 1) ≤ (a + 1) / (d + 1) ∧ (a + 1) / (d + 1) ≤ a / (d + 1) + 1 := by
    intro a
    refine ⟨Nat.div_le_div_right (by omega), ?_⟩
    rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos d), Nat.mul_add, Nat.mul_one]
    have hdm := Nat.div_add_mod a (d + 1)
    have hml := Nat.mod_lt a (Nat.succ_pos d)
    simp only [Nat.succ_eq_add_one] at *
    omega
  simp only [thm2LB]
  by_cases h1 : r + 1 ≤ m
  · have h0 : r ≤ m := by omega
    simp only [h0, h1, ↓reduceIte]; exact hdiv r
  · by_cases h0 : r ≤ m
    · have hrm : r = m := by omega
      subst r
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [Nat.le_refl, ↓reduceIte, show ¬ (m + 1 ≤ m) by omega, show m + 1 ≤ 2 * m by omega,
          Nat.add_sub_cancel_left, show 2 * m - (m + 1) = m - 1 by omega]
        have := hdiv (m - 1)
        rw [show m - 1 + 1 = m by omega] at this
        omega
    · by_cases h2 : r + 1 ≤ 2 * m
      · have h20 : r ≤ 2 * m := by omega
        simp only [h0, h1, h20, h2, ↓reduceIte]
        have := hdiv (2 * m - (r + 1))
        rw [show 2 * m - (r + 1) + 1 = 2 * m - r by omega] at this
        omega
      · by_cases h20 : r ≤ 2 * m
        · have hr2m : r = 2 * m := by omega
          subst r
          simp only [h0, Nat.le_refl, ↓reduceIte, show ¬ (2 * m + 1 ≤ m) by omega,
            show ¬ (2 * m + 1 ≤ 2 * m) by omega, Nat.sub_self, Nat.zero_div, Nat.add_zero]
          omega
        · simp [h0, h1, h20, h2]

theorem thm2LB_mono (m d : Nat) {r₁ r₂ : Nat} (h : r₁ ≤ r₂) : thm2LB m d r₁ ≤ thm2LB m d r₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (thm2LB_step_bounds m d _).1

/-- Product `∏ (d + 1)` over a list of halver degrees. -/
def prodSucc : List Nat → Nat
  | [] => 1
  | d :: ds => (d + 1) * prodSucc ds

/-- Sum `∑ d` over a list of halver degrees. -/
def sumDegs : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumDegs ds

private theorem succ_le_two_pow (d : Nat) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem prodSucc_le_two_pow_sumDegs : ∀ ds : List Nat, prodSucc ds ≤ 2 ^ sumDegs ds
  | [] => Nat.le_refl 1
  | d :: ds => by
    simp only [prodSucc, sumDegs, Nat.pow_add]
    exact Nat.mul_le_mul (succ_le_two_pow d) (prodSucc_le_two_pow_sumDegs ds)

/-- Sequential adversarial-reset contraction witness for degrees `ds`. -/
def UnorderedChain : List Nat → Nat → Nat → Prop
  | [], x0, xk => x0 ≤ xk
  | d :: ds, x0, xk => ∃ x1, x0 ≤ (d + 1) * x1 ∧ UnorderedChain ds x1 xk

/-- **Multi-Step Unordered Blind-Halving Contraction Barrier:**
    Any sequence of pure bipartite halvers of degrees `d_1, …, d_K` with intra-block wire order
    reset between steps obeys `x_0 ≤ x_K * ∏ (d_i + 1) ≤ x_K * 2 ^ (∑ d_i)`. -/
theorem unordered_zoom_degree_lower_bound (ds : List Nat) (x0 xk : Nat)
    (h : UnorderedChain ds x0 xk) :
    x0 ≤ xk * prodSucc ds ∧ x0 ≤ xk * 2 ^ sumDegs ds := by
  have hprod : x0 ≤ xk * prodSucc ds := by
    induction ds generalizing x0 with
    | nil => simpa [UnorderedChain, prodSucc] using h
    | cons d rest ih =>
      rcases h with ⟨x1, hx1, hrest⟩
      have h2 := ih x1 hrest
      simp only [prodSucc]
      calc
        x0 ≤ (d + 1) * x1 := hx1
        _ ≤ (d + 1) * (xk * prodSucc rest) := Nat.mul_le_mul_left _ h2
        _ = xk * ((d + 1) * prodSucc rest) := by simp [Nat.mul_left_comm]
  exact ⟨hprod, Nat.le_trans hprod (Nat.mul_le_mul_left xk (prodSucc_le_two_pow_sumDegs ds))⟩

/-- Concrete wire-level iteration of `HalverCore.bipartite_universal_lower_bound` across a chain
    of pure bipartite halvers `Hs` of degrees `ds` on `2 * m` wires, resetting order between steps. -/
theorem unordered_chain_concrete_bound (m : Nat) :
    ∀ (Hs : List (Nat × List (Nat × Nat))) (k0 : Nat), k0 ≤ m →
      (∀ p ∈ Hs, IsBipartiteNet m p.2 ∧ p.2.length ≤ p.1 * m) →
      ∃ kEnd : Nat, kEnd ≤ m ∧
        k0 < (kEnd + 1) * prodSucc (Hs.map Prod.fst)
  | [], k0, hk0, _ => ⟨k0, hk0, by simp [prodSucc]⟩
  | (d, H) :: rest, k0, hk0, hvalid => by
    have ⟨hbip, hlen⟩ := hvalid (d, H) (List.mem_cons_self ..)
    rcases bipartite_universal_lower_bound m d k0 hk0 H hbip hlen with ⟨v, _, hstray⟩
    let k1 := countOnesRange 0 m (applyCEs H v)
    have hk1m : k1 ≤ m := countOnesRange_le 0 m _
    rcases unordered_chain_concrete_bound m rest k1 hk1m
      (fun p hp => hvalid p (List.mem_cons_of_mem _ hp)) with ⟨kEnd, hkEnd_m, hrec⟩
    have hdiv : k0 < (k1 + 1) * (d + 1) := by
      have hdm := Nat.div_add_mod k0 (d + 1)
      have hml := Nat.mod_lt k0 (Nat.succ_pos d)
      have hmul : (d + 1) * (k0 / (d + 1)) ≤ (d + 1) * k1 := Nat.mul_le_mul_left _ hstray
      rw [Nat.succ_eq_add_one] at hml
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k1 (d + 1)]
      omega
    refine ⟨kEnd, hkEnd_m, ?_⟩
    simp only [List.map_cons, prodSucc]
    have hmul := Nat.mul_le_mul_left (d + 1) hrec
    rw [Nat.mul_comm (d + 1) (k1 + 1)] at hmul
    exact Nat.lt_of_lt_of_le hdiv (by simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul)

/-- **All-Zoom 2-Sweep Blind-Cut Barrier under Universal `1 / (d + 1)`:**
    For *every* zoom depth `R ≥ 1` (`Z = 2 ^ R`), achieving midpoint contraction strictly better
    than `0.5 / Z` (`1 / (d + 1) < 1 / 2 ^ (R + 1)`) forces `2 ^ (R + 1) ≤ d` and 2-sweep cost
    `2 * d / R ≥ 8` CEs/wire/level (`8 * R ≤ 2 * d`, strictly exceeding `7`). -/
theorem unordered_blind_cut_2sweep_thm2_ge_8 (R d : Nat) (hR : 1 ≤ R)
    (hcontract : 2 * 2 ^ R < d + 1) :
    2 ^ (R + 1) ≤ d ∧ 8 * R ≤ 2 * d := by
  have hd : 2 ^ (R + 1) ≤ d := by rw [Nat.pow_succ]; omega
  have hpow : 2 * R ≤ 2 ^ R := by
    induction R with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · rw [Nat.pow_succ]; have := ih (by omega); omega
  refine ⟨hd, ?_⟩
  rw [Nat.pow_succ] at hd
  omega

/-- Pure-`Nat` Bassalygo–Pinsker entropy failure predicate matching `AlgebraicHalvers.PinskerEntropyCond`
    at `m = G`, total weight `k = r`, stray count `s`, neighborhood cap `b = r - s`. -/
def bpEntropyFails (G d r s : Nat) : Bool :=
  if d ≤ 2 then decide (2 * s ≤ r)
  else
    let b := r - s
    decide (s = 0 ∨ (2 * s ≤ r ∧ r ≤ G ∧
      s ^ s * (b - s) ^ (d * (b - s)) * (G - b) ^ (G - b) * G ^ ((d - 2) * G) ≤
        b ^ ((d - 1) * b) * (G - s) ^ ((d - 1) * (G - s))))

/-- **Bassalygo–Pinsker Midpoint Barrier (`d ≤ 13` fails `α = 1/4`):**
    Via `2 ^ 57 < 3 ^ 36`, the exact Bassalygo–Pinsker entropy exponent fails at `s / m = 1 / 4`
    (`r = m, b = 3 m / 4`) for every `1 ≤ d ≤ 13`. -/
theorem pinsker_midpoint_entropy_fails_le_13 (d : Nat) (hd : d ≤ 13) :
    bpEntropyFails 4 d 4 1 = true := by
  by_cases h2 : d ≤ 2
  · simp [bpEntropyFails, h2]
  · simp only [bpEntropyFails, h2, ↓reduceIte, decide_eq_true_eq]
    right
    refine ⟨by omega, Nat.le_refl 4, ?_⟩
    have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
           d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **2-Sweep Blind-Cut Barrier under Bassalygo–Pinsker (`≥ 28 > 24` CEs/wire):**
    Any degree `d` achieving midpoint contraction strictly below `1 / 4` under the
    Bassalygo–Pinsker entropy bound satisfies `14 ≤ d`, hence 2-sweep cost `28 ≤ 2 * d`. -/
theorem unordered_blind_cut_2sweep_bp_ge_28 (d : Nat)
    (hpass : bpEntropyFails 4 d 4 1 = false) :
    14 ≤ d ∧ 28 ≤ 2 * d := by
  have hd : 14 ≤ d := by
    apply Classical.byContradiction; intro hlt
    have := pinsker_midpoint_entropy_fails_le_13 d (by omega)
    rw [hpass] at this
    exact Bool.noConfusion this
  exact ⟨hd, by omega⟩

/-! #### Coupled 1D Exact Ternary-Cut (`z = 1/3`, Horizon `H = 3`, Grid `G = 60`) Seam Operator -/

/-- Horizon-3 prefix stray profile `(L0, L1, L2, R0, R1, R2)` scaled by `G = 60` around a fixed
    ternary cut `z = 1/3` inside block `0` (`20/60` zeros, `40/60` ones; magic oracle zeroes `u ≥ 3`). -/
structure SeamState where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  deriving DecidableEq, Repr

def SeamState.zero : SeamState := ⟨0, 0, 0, 0, 0, 0⟩

def SeamState.le (a b : SeamState) : Prop :=
  a.l0 ≤ b.l0 ∧ a.l1 ≤ b.l1 ∧ a.l2 ≤ b.l2 ∧ a.r0 ≤ b.r0 ∧ a.r1 ≤ b.r1 ∧ a.r2 ≤ b.r2

def SeamState.cmin (a b : SeamState) : SeamState :=
  ⟨min a.l0 b.l0, min a.l1 b.l1, min a.l2 b.l2, min a.r0 b.r0, min a.r1 b.r1, min a.r2 b.r2⟩

def SeamState.cmax (a b : SeamState) : SeamState :=
  ⟨max a.l0 b.l0, max a.l1 b.l1, max a.l2 b.l2, max a.r0 b.r0, max a.r1 b.r1, max a.r2 b.r2⟩

private theorem SeamState.le_refl (a : SeamState) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem SeamState.le_trans {a b c : SeamState} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, Nat.le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   Nat.le_trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

private theorem SeamState.zero_le (a : SeamState) : SeamState.zero.le a :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-- Exact realizable ternary-cut dyadic zoom operator (`2/3 → 1/3`, swapping `L` and `R`). -/
def zoomH3 (st : SeamState) : SeamState :=
  ⟨min (60 + 2 * st.r0) (40 + 2 * st.l0),
   2 * st.r0,
   min (2 * st.r0) (60 + 2 * st.r1),
   2 * st.l0,
   min (2 * st.l0) (60 + 2 * st.l1),
   2 * st.l1⟩

/-- Single clamped adjacent-pair prefix update `min hi (lo + f (min 120 (hi - lo)))`. -/
def pairUpd (f : Nat → Nat) (lo hi : Nat) : Nat :=
  min hi (lo + f (min 120 (hi - lo)))

/-- Single Even (`par = false`) or Odd (`par = true`) half-layer update at degree `d` on `G = 60`. -/
def eoStepH3 (curve : Nat → Nat → Nat) (d : Nat) (par : Bool) (st : SeamState) : SeamState :=
  let f := curve d
  if !par then
    ⟨pairUpd f st.l1 (40 + st.r0),
     st.l1,
     pairUpd f 0 st.l1,
     st.r0,
     pairUpd f st.r2 st.r0,
     st.r2⟩
  else
    ⟨st.l0,
     pairUpd f st.l2 st.l0,
     st.l2,
     pairUpd f st.r1 (20 + st.l0),
     st.r1,
     pairUpd f 0 st.r1⟩

/-- Run an alternating half-layer degree schedule starting at parity `p0`. -/
def runAltH3 (curve : Nat → Nat → Nat) (p0 : Bool) : List Nat → SeamState → SeamState
  | [], st => st
  | d :: ds, st => runAltH3 curve (!p0) ds (eoStepH3 curve d p0 st)

/-- Phase-oblivious post-fixed-point condition at horizon `H = 3` (must hold for both block
    parities `p0 = false` and `p0 = true` and stay `≤ thresh` at the oracle boundary `u = 2`). -/
def IsSeamPostFP (curve : Nat → Nat → Nat) (degs : List Nat) (thresh : Nat) (st : SeamState) : Prop :=
  (runAltH3 curve false degs (zoomH3 st)).le st ∧
  (runAltH3 curve true degs (zoomH3 st)).le st ∧
  st.l2 ≤ thresh ∧ st.r2 ≤ thresh

/-- A scaled stray lower-bound curve `curve d r` is admissible if it is monotone non-decreasing
    and `1`-Lipschitz on `[0, 120]`. -/
def IsAdmissibleCurve (curve : Nat → Nat → Nat) : Prop :=
  ∀ d r, r < 120 → curve d r ≤ curve d (r + 1) ∧ curve d (r + 1) ≤ curve d r + 1

private theorem pairUpd_mono {f g : Nat → Nat}
    (hf : ∀ r, r < 120 → f r ≤ f (r + 1) ∧ f (r + 1) ≤ f r + 1)
    (hfg : ∀ r, r ≤ 120 → f r ≤ g r)
    {lo₁ lo₂ hi₁ hi₂ : Nat} (hlo : lo₁ ≤ lo₂) (hhi : hi₁ ≤ hi₂) :
    pairUpd f lo₁ hi₁ ≤ pairUpd g lo₂ hi₂ := by
  have h1 : ∀ a b, a ≤ b → b ≤ 120 → f a ≤ f b ∧ f b ≤ f a + (b - a) := by
    intro a b hab hb
    induction hab with
    | refl => exact ⟨Nat.le_refl _, by omega⟩
    | step hle ih =>
      rename_i m
      have ham : a ≤ m := hle
      have ⟨hm1, hm2⟩ := ih (by omega)
      have ⟨hs1, hs2⟩ := hf m (by omega)
      exact ⟨Nat.le_trans hm1 hs1, by rw [Nat.succ_sub ham]; exact Nat.le_trans hs2 (Nat.add_le_add_right hm2 1)⟩
  have hstep1 : pairUpd f lo₁ hi₁ ≤ pairUpd f lo₂ hi₁ := by
    unfold pairUpd
    by_cases hle : hi₁ ≤ lo₁
    · simp only [show hi₁ - lo₁ = 0 by omega, show hi₁ - lo₂ = 0 by omega]; omega
    · by_cases hle2 : hi₁ ≤ lo₂
      · omega
      · have hsub : min 120 (hi₁ - lo₂) ≤ min 120 (hi₁ - lo₁) := by omega
        have hdiff := (h1 _ _ hsub (Nat.min_le_left _ _)).2
        have : min 120 (hi₁ - lo₁) - min 120 (hi₁ - lo₂) ≤ lo₂ - lo₁ := by omega
        omega
  have hstep2 : pairUpd f lo₂ hi₁ ≤ pairUpd f lo₂ hi₂ := by
    unfold pairUpd
    have hsub : min 120 (hi₁ - lo₂) ≤ min 120 (hi₂ - lo₂) := by omega
    have hinc := (h1 _ _ hsub (Nat.min_le_left _ _)).1
    omega
  have hstep3 : pairUpd f lo₂ hi₂ ≤ pairUpd g lo₂ hi₂ := by
    unfold pairUpd
    have := hfg _ (Nat.min_le_left 120 (hi₂ - lo₂))
    omega
  exact Nat.le_trans (Nat.le_trans hstep1 hstep2) hstep3

private theorem zoomH3_mono {a b : SeamState} (h : a.le b) : (zoomH3 a).le (zoomH3 b) := by
  rcases h with ⟨_, _, _, _, _, _⟩
  exact ⟨by dsimp [zoomH3]; omega, by dsimp [zoomH3]; omega, by dsimp [zoomH3]; omega,
         by dsimp [zoomH3]; omega, by dsimp [zoomH3]; omega, by dsimp [zoomH3]; omega⟩

private theorem eoStepH3_mono {c1 c2 : Nat → Nat → Nat} (h1 : IsAdmissibleCurve c1)
    {d : Nat} (hle : ∀ r, r ≤ 120 → c1 d r ≤ c2 d r) (par : Bool) {a b : SeamState} (hab : a.le b) :
    (eoStepH3 c1 d par a).le (eoStepH3 c2 d par b) := by
  have hpu := fun {lo₁ lo₂ hi₁ hi₂} => pairUpd_mono (h1 d) hle (lo₁ := lo₁) (lo₂ := lo₂) (hi₁ := hi₁) (hi₂ := hi₂)
  rcases hab with ⟨h0, h1', h2, h3, h4, h5⟩
  cases par <;> simp only [eoStepH3, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hpu h1' (by omega), h1', hpu (Nat.le_refl 0) h1', h3, hpu h5 h3, h5⟩
  · exact ⟨h0, hpu h2 h0, h2, hpu h4 (by omega), h4, hpu (Nat.le_refl 0) h4⟩

/-- Paired phase state `(copy0, copy1)` tracking both starting parities simultaneously. -/
abbrev PairState := SeamState × SeamState

def PairState.cmin (x y : PairState) : PairState := (x.1.cmin y.1, x.2.cmin y.2)
private def PairState.le (x y : PairState) : Prop := x.1.le y.1 ∧ x.2.le y.2

private theorem PairState.cmin_le_left (x y : PairState) : (x.cmin y).le x :=
  ⟨⟨Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..⟩,
   ⟨Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..,
    Nat.min_le_left .., Nat.min_le_left .., Nat.min_le_left ..⟩⟩

private theorem PairState.cmin_le_right (x y : PairState) : (x.cmin y).le y :=
  ⟨⟨Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..⟩,
   ⟨Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..,
    Nat.min_le_right .., Nat.min_le_right .., Nat.min_le_right ..⟩⟩

def pairStep (curve : Nat → Nat → Nat) (d : Nat) (par : Bool) (p : PairState) : PairState :=
  (eoStepH3 curve d par p.1, eoStepH3 curve d (!par) p.2)

def buildDPList (curve : Nat → Nat → Nat) (z : SeamState) :
    Nat → List (PairState × PairState)
  | 0 => [((z, z), (z, z))]
  | b + 1 =>
    let prev := buildDPList curve z b
    -- `prev` is stored in reverse order: index `i` corresponds to budget `b - i`.
    let head := prev.headD ((z, z), (z, z))
    let rec sweep (d : Nat) (rem : List (PairState × PairState)) (m0 m1 : PairState) :
        PairState × PairState :=
      match rem with
      | [] => (m0, m1)
      | (p0, p1) :: rest =>
        sweep (d + 1) rest (m0.cmin (pairStep curve d false p1)) (m1.cmin (pairStep curve d true p0))
    let cur := sweep 1 prev head.1 head.2
    cur :: prev

private theorem sweep_spec (curve : Nat → Nat → Nat) :
    ∀ (d0 : Nat) (rem : List (PairState × PairState)) (m0 m1 : PairState),
      let res := buildDPList.sweep curve d0 rem m0 m1
      res.1.le m0 ∧ res.2.le m1 ∧
      (∀ i p, rem[i]? = some p →
        res.1.le (pairStep curve (d0 + i) false p.2) ∧
        res.2.le (pairStep curve (d0 + i) true p.1))
  | _, [], _, _ => ⟨⟨SeamState.le_refl _, SeamState.le_refl _⟩, ⟨SeamState.le_refl _, SeamState.le_refl _⟩,
      fun _ _ h => by simp at h⟩
  | d0, (p0, p1) :: rest, m0, m1 => by
    simp only [buildDPList.sweep]
    have ih := sweep_spec curve (d0 + 1) rest
      (m0.cmin (pairStep curve d0 false p1)) (m1.cmin (pairStep curve d0 true p0))
    refine ⟨⟨SeamState.le_trans ih.1.1 (PairState.cmin_le_left ..).1,
             SeamState.le_trans ih.1.2 (PairState.cmin_le_left ..).2⟩,
            ⟨SeamState.le_trans ih.2.1.1 (PairState.cmin_le_left ..).1,
             SeamState.le_trans ih.2.1.2 (PairState.cmin_le_left ..).2⟩,
            fun i p hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨⟨SeamState.le_trans ih.1.1 (PairState.cmin_le_right ..).1,
              SeamState.le_trans ih.1.2 (PairState.cmin_le_right ..).2⟩,
             ⟨SeamState.le_trans ih.2.1.1 (PairState.cmin_le_right ..).1,
              SeamState.le_trans ih.2.1.2 (PairState.cmin_le_right ..).2⟩⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      simpa [show d0 + (j + 1) = d0 + 1 + j by omega] using ih.2.2 j p hi

private theorem buildDPList_len (curve : Nat → Nat → Nat) (z : SeamState) (B : Nat) :
    (buildDPList curve z B).length = B + 1 := by
  induction B with
  | zero => rfl
  | succ b ih => simp [buildDPList, ih]

private theorem buildDPList_sound_aux (curve _f : Nat → Nat → Nat) (_hadm : IsAdmissibleCurve curve)
    (_hle : ∀ d r, r ≤ 120 → curve d r ≤ _f d r) {z₁ z₂ : SeamState} (hz : z₁.le z₂) (B : Nat) :
    let tbl := buildDPList curve z₁ B
    (∀ b, b ≤ B → ∀ p, tbl[B - b]? = some p → p.1.le (z₂, z₂) ∧ p.2.le (z₂, z₂)) ∧
    (∀ b, b < B → ∀ p q, tbl[B - (b + 1)]? = some p → tbl[B - b]? = some q → p.1.le q.1 ∧ p.2.le q.2) ∧
    (∀ b d, 1 ≤ d → d ≤ b → b ≤ B → ∀ p q,
      tbl[B - b]? = some p → tbl[B - (b - d)]? = some q →
      p.1.le (pairStep curve d false q.2) ∧ p.2.le (pairStep curve d true q.1)) := by
  induction B with
  | zero =>
    refine ⟨fun b hb p hp => ?_, fun b hb => by omega, fun b d hd hdb hb => by omega⟩
    have : b = 0 := by omega
    subst this; simp [buildDPList] at hp; subst hp
    exact ⟨⟨hz, hz⟩, ⟨hz, hz⟩⟩
  | succ B ih =>
    rcases ih with ⟨hinit, hmono, hstep⟩
    have hne : buildDPList curve z₁ B ≠ [] := by
      intro h; have := buildDPList_len curve z₁ B; rw [h] at this; simp at this
    cases hprev : buildDPList curve z₁ B with
    | nil => exact absurd hprev hne
    | cons hd tl =>
      rw [hprev] at hinit hmono hstep
      have hsw := sweep_spec curve 1 (hd :: tl) hd.1 hd.2
      have hhd_init := hinit B (Nat.le_refl B) hd (by simp)
      refine ⟨?_, ?_, ?_⟩
      · intro b hb p hp
        by_cases heq : b = B + 1
        · subst heq; simp only [Nat.sub_self, buildDPList, hprev, List.headD_cons,
            List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          exact ⟨⟨SeamState.le_trans hsw.1.1 hhd_init.1.1, SeamState.le_trans hsw.1.2 hhd_init.1.2⟩,
                 ⟨SeamState.le_trans hsw.2.1.1 hhd_init.2.1, SeamState.le_trans hsw.2.1.2 hhd_init.2.2⟩⟩
        · simp only [buildDPList, hprev, show B + 1 - b = (B - b) + 1 by omega,
            List.getElem?_cons_succ] at hp
          exact hinit b (by omega) p hp
      · intro b hb p q hp hq
        by_cases heq : b = B
        · subst b
          simp only [Nat.sub_self, buildDPList, hprev, List.headD_cons,
            List.getElem?_cons_zero, Option.some.injEq] at hp
          simp only [show B + 1 - B = 1 by omega, buildDPList, hprev,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hp hq; exact ⟨hsw.1, hsw.2.1⟩
        · simp only [buildDPList, hprev, show B + 1 - (b + 1) = (B - (b + 1)) + 1 by omega,
            show B + 1 - b = (B - b) + 1 by omega, List.getElem?_cons_succ] at hp hq
          exact hmono b (by omega) p q hp hq
      · intro b d hd1 hdb hb p q hp hq
        by_cases heq : b = B + 1
        · subst heq
          simp only [Nat.sub_self, buildDPList, hprev, List.headD_cons,
            List.getElem?_cons_zero, Option.some.injEq] at hp
          simp only [buildDPList, hprev, show B + 1 - (B + 1 - d) = (d - 1) + 1 by omega,
            List.getElem?_cons_succ] at hq
          subst hp
          simpa [show 1 + (d - 1) = d by omega] using hsw.2.2 (d - 1) q hq
        · simp only [buildDPList, hprev, show B + 1 - b = (B - b) + 1 by omega,
            show B + 1 - (b - d) = (B - (b - d)) + 1 by omega, List.getElem?_cons_succ] at hp hq
          exact hstep b d hd1 hdb (by omega) p q hp hq

/-- One upward Knaster–Tarski lower-bound iteration over *all* arbitrary-length alternating
    schedules of positive degrees with `degs.sum ≤ B`. -/
def budgetDPStep (curve : Nat → Nat → Nat) (B : Nat) (st : SeamState) : SeamState :=
  let z := zoomH3 st
  let top := (buildDPList curve z B).headD ((z, z), (z, z))
  let o0 := top.1.1.cmax top.1.2
  let o1 := top.2.1.cmax top.2.2
  st.cmax (o0.cmin o1)

def iterNat {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => iterNat n f (f x)

private theorem runAltH3_pair_eq (f : Nat → Nat → Nat) :
    ∀ (degs : List Nat) (p0 : Bool) (ps : PairState),
      (runAltH3 f p0 degs ps.1, runAltH3 f (!p0) degs ps.2) =
        (degs.foldl (fun (acc : PairState × Bool) d => (pairStep f d acc.2 acc.1, !acc.2)) (ps, p0)).1
  | [], _, _ => rfl
  | d :: ds, p0, ps => runAltH3_pair_eq f ds (!p0) (pairStep f d p0 ps)

private theorem cmax_le {a b c : SeamState} (h1 : a.le c) (h2 : b.le c) : (a.cmax b).le c :=
  ⟨Nat.max_le.mpr ⟨h1.1, h2.1⟩, Nat.max_le.mpr ⟨h1.2.1, h2.2.1⟩, Nat.max_le.mpr ⟨h1.2.2.1, h2.2.2.1⟩,
   Nat.max_le.mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩, Nat.max_le.mpr ⟨h1.2.2.2.2.1, h2.2.2.2.2.1⟩,
   Nat.max_le.mpr ⟨h1.2.2.2.2.2, h2.2.2.2.2.2⟩⟩

private theorem budgetDPStep_le_postFP {curve f : Nat → Nat → Nat}
    (hadm : IsAdmissibleCurve curve) (hle : ∀ d r, r ≤ 120 → curve d r ≤ f d r)
    {B thresh : Nat} {degs : List Nat} (hpos : ∀ d ∈ degs, 1 ≤ d) (hsum : sumDegs degs ≤ B)
    {st post : SeamState} (hst : st.le post) (hpost : IsSeamPostFP f degs thresh post) :
    (budgetDPStep curve B st).le post := by
  let z₁ := zoomH3 st
  let z₂ := zoomH3 post
  have hz : z₁.le z₂ := zoomH3_mono hst
  let tbl := buildDPList curve z₁ B
  have htbl_len : tbl.length = B + 1 := buildDPList_len curve z₁ B
  have haux := buildDPList_sound_aux curve f hadm hle hz B
  have hget : ∀ b, b ≤ B → ∃ p, tbl[B - b]? = some p := fun b hb => by
    have : B - b < tbl.length := by omega
    exact ⟨tbl[B - b], List.getElem?_eq_getElem this⟩
  have hmono_all : ∀ b₁ b₂, b₁ ≤ b₂ → b₂ ≤ B → ∀ p q,
      tbl[B - b₂]? = some p → tbl[B - b₁]? = some q → p.1.le q.1 ∧ p.2.le q.2 := by
    intro b₁ b₂ h12 h2B
    induction h12 with
    | refl => intro p q hp hq; rw [hp] at hq; cases hq; exact ⟨⟨SeamState.le_refl _, SeamState.le_refl _⟩, ⟨SeamState.le_refl _, SeamState.le_refl _⟩⟩
    | step hle' ih =>
      rename_i m
      intro p q hp hq
      rcases hget m (by omega) with ⟨mid, hmid⟩
      have s1 := haux.2.1 m (by omega) p mid hp hmid
      have s2 := ih (by omega) mid q hmid hq
      exact ⟨⟨SeamState.le_trans s1.1.1 s2.1.1, SeamState.le_trans s1.1.2 s2.1.2⟩,
             ⟨SeamState.le_trans s1.2.1 s2.2.1, SeamState.le_trans s1.2.2 s2.2.2⟩⟩
  have hfold : ∀ (ds : List Nat) (p0 : Bool) (ps : PairState) (b0 : Nat) (q0 : PairState × PairState),
      (∀ d ∈ ds, 1 ≤ d) → b0 + sumDegs ds ≤ B →
      tbl[B - b0]? = some q0 →
      (if p0 then q0.1 else q0.2).le ps →
      let fin := ds.foldl (fun (acc : PairState × Bool) d => (pairStep f d acc.2 acc.1, !acc.2)) (ps, p0)
      ∃ qf, tbl[B - (b0 + sumDegs ds)]? = some qf ∧ (if fin.2 then qf.1 else qf.2).le fin.1 := by
    intro ds
    induction ds with
    | nil => intro p0 ps b0 q0 _ _ hq hle0; exact ⟨q0, hq, hle0⟩
    | cons d rest ih =>
      intro p0 ps b0 q0 hp hsb hq hle0
      have hd1 : 1 ≤ d := hp d (List.mem_cons_self ..)
      have hb1 : b0 + d ≤ B := by simp [sumDegs] at hsb; omega
      rcases hget (b0 + d) hb1 with ⟨q1, hq1⟩
      have hst1 := haux.2.2 (b0 + d) d hd1 (by omega) hb1 q1 q0 hq1 (by simpa [Nat.add_sub_cancel] using hq)
      have hle1 : (if !p0 then q1.1 else q1.2).le (pairStep f d p0 ps) := by
        cases p0 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle0 ⊢
        · exact ⟨SeamState.le_trans hst1.1.1 (eoStepH3_mono hadm (hle d) false hle0.1),
                 SeamState.le_trans hst1.1.2 (eoStepH3_mono hadm (hle d) true hle0.2)⟩
        · exact ⟨SeamState.le_trans hst1.2.1 (eoStepH3_mono hadm (hle d) true hle0.1),
                 SeamState.le_trans hst1.2.2 (eoStepH3_mono hadm (hle d) false hle0.2)⟩
      dsimp only
      rw [List.foldl_cons, sumDegs, ← Nat.add_assoc]
      exact ih (!p0) (pairStep f d p0 ps) (b0 + d) q1
        (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (by simp [sumDegs] at hsb; omega) hq1 hle1
  rcases hget 0 (Nat.zero_le B) with ⟨q0, hq0⟩
  have hq0_le := haux.1 0 (Nat.zero_le B) q0 hq0
  rcases hfold degs false (z₂, z₂) 0 q0 hpos (by omega) hq0 hq0_le.2 with ⟨qf, hqf, hqfle⟩
  rcases hget B (Nat.le_refl B) with ⟨top, htop⟩
  have htop_le := hmono_all (0 + sumDegs degs) B (by omega) (Nat.le_refl B) top qf htop hqf
  have hhead : tbl.headD ((z₁, z₁), (z₁, z₁)) = top := by
    cases htl : tbl with
    | nil => simp [htl] at htbl_len
    | cons x xs => simp [htl] at htop; subst htop; rfl
  have hrun_eq := (runAltH3_pair_eq f degs false (z₂, z₂)).symm
  have hfin_post : PairState.le (runAltH3 f false degs z₂, runAltH3 f true degs z₂) (post, post) :=
    ⟨hpost.1, hpost.2.1⟩
  have htop_final : ((top.1.1.cmax top.1.2).cmin (top.2.1.cmax top.2.2)).le post := by
    cases hpar : (degs.foldl (fun (acc : PairState × Bool) d => (pairStep f d acc.2 acc.1, !acc.2)) ((z₂, z₂), false)).2
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte, hrun_eq] at hqfle
      have hc : (top.2.1.cmax top.2.2).le post := cmax_le
        (SeamState.le_trans (SeamState.le_trans htop_le.2.1 hqfle.1) hfin_post.1)
        (SeamState.le_trans (SeamState.le_trans htop_le.2.2 hqfle.2) hfin_post.2)
      exact SeamState.le_trans (PairState.cmin_le_right (top.1.1.cmax top.1.2, SeamState.zero) (top.2.1.cmax top.2.2, SeamState.zero)).1 hc
    · simp only [hpar, ↓reduceIte, hrun_eq] at hqfle
      have hc : (top.1.1.cmax top.1.2).le post := cmax_le
        (SeamState.le_trans (SeamState.le_trans htop_le.1.1 hqfle.1) hfin_post.1)
        (SeamState.le_trans (SeamState.le_trans htop_le.1.2 hqfle.2) hfin_post.2)
      exact SeamState.le_trans (PairState.cmin_le_left (top.1.1.cmax top.1.2, SeamState.zero) (top.2.1.cmax top.2.2, SeamState.zero)).1 hc
  unfold budgetDPStep
  dsimp only
  rw [show buildDPList curve (zoomH3 st) B = tbl from rfl, hhead]
  exact cmax_le hst htop_final

/-- **Universal `1 / (d + 1)` Coupled Seam-Zone Cliff (`C_seam ≥ 7.0` CEs/wire, Heterogeneous):**
    Even under the unachievable universal bipartite ceiling `thm2LB` on grid `G = 60` (`u ≥ 3`
    zeroed by a free oracle), *no* phase-oblivious alternating Even/Odd schedule `degs` of *any*
    length with positive integer degrees summing to `≤ 13` (seam cost `0.5 * ∑ d_i ≤ 6.5 < 7.0`
    CEs/wire/level) admits a post-fixed-point with boundary stray mass `≤ 3 / 60 = 0.05`. -/
theorem unordered_seam_thm2_hetero_ge_7 (curve : Nat → Nat → Nat)
    (hdom : ∀ d r, r ≤ 120 → thm2LB 60 d r ≤ curve d r)
    (degs : List Nat) (hpos : ∀ d ∈ degs, 1 ≤ d) (hcost : sumDegs degs ≤ 13)
    (post : SeamState) :
    ¬ IsSeamPostFP curve degs 3 post := by
  intro hpost
  have hadm : IsAdmissibleCurve (thm2LB 60) := fun d r _ => thm2LB_step_bounds 60 d r
  have hiter : ∀ n, (iterNat n (budgetDPStep (thm2LB 60) 13) SeamState.zero).le post := by
    intro n
    have haux : ∀ n s, s.le post → (iterNat n (budgetDPStep (thm2LB 60) 13) s).le post := by
      intro n
      induction n with
      | zero => intro s hs; exact hs
      | succ k ih => intro s hs; exact ih _ (budgetDPStep_le_postFP hadm hdom hpos hcost hs hpost)
    exact haux n SeamState.zero (SeamState.zero_le post)
  have h19 := hiter 19
  have hcert : let s := iterNat 19 (budgetDPStep (thm2LB 60) 13) SeamState.zero; 3 < s.l2 ∨ 3 < s.r2 := by
    decide +kernel
  have ⟨_, _, hl2, hr2⟩ := hpost
  have hl := h19.2.2.1
  have hr := h19.2.2.2.2.2
  rcases hcert with h | h <;> omega

/-- Six-point (`r ∈ {10, 20, 30, 40, 50, 60}` on `G = 60`) Bassalygo–Pinsker stray floor table
    for degrees `1 ≤ d ≤ 16`. Every single entry is kernel-certified below the exact entropy bound. -/
def bpRow60 : Nat → List Nat
  | 1  => [5, 10, 15, 20, 25, 30]
  | 2  => [5, 10, 15, 20, 25, 30]
  | 3  => [4, 8, 13, 17, 22, 27]
  | 4  => [3, 7, 11, 15, 20, 25]
  | 5  => [2, 6, 9, 14, 18, 23]
  | 6  => [2, 5, 8, 12, 16, 21]
  | 7  => [2, 4, 7, 11, 15, 20]
  | 8  => [1, 4, 7, 10, 14, 19]
  | 9  => [1, 3, 6, 9, 13, 18]
  | 10 => [1, 3, 5, 9, 12, 17]
  | 11 => [1, 3, 5, 8, 11, 16]
  | 12 => [1, 2, 5, 7, 11, 15]
  | 13 => [1, 2, 4, 7, 10, 15]
  | 14 => [1, 2, 4, 6, 10, 14]
  | 15 => [1, 2, 4, 6, 9, 14]
  | 16 => [0, 2, 3, 6, 9, 13]
  | _  => [0, 0, 0, 0, 0, 0]

/-- Kernel verification of all `16 × 6 = 96` entries of `bpRow60` (including the `d = 1..16`
    midpoint column at `r = 60`) against the exact pure-`Nat` Bassalygo–Pinsker entropy test. -/
theorem pinsker_midpoint_table_verified :
    (List.range 16).all (fun i =>
      let d := i + 1
      (List.range 6).all fun j => bpEntropyFails 60 d (10 * (j + 1)) ((bpRow60 d).getD j 0)) = true := by
  decide +kernel

def coneMax (r : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | rk, bk :: rest, acc =>
    let cand := if r ≥ rk then bk else bk - (rk - r)
    coneMax r (rk + 10) rest (max acc cand)

/-- Monotone, `1`-Lipschitz, `1`-excess-conserving envelope of `thm2LB 60` and `bpRow60`. -/
def bpCone60 (d r : Nat) : Nat :=
  if r ≤ 60 then coneMax r 10 (bpRow60 d) (r / (d + 1))
  else if r ≤ 120 then (r - 60) + coneMax (120 - r) 10 (bpRow60 d) ((120 - r) / (d + 1))
  else 60

private theorem coneMax_step (r rk : Nat) (row : List Nat) (acc₁ acc₂ : Nat)
    (h1 : acc₁ ≤ acc₂) (h2 : acc₂ ≤ acc₁ + 1) :
    coneMax r rk row acc₁ ≤ coneMax (r + 1) rk row acc₂ ∧
    coneMax (r + 1) rk row acc₂ ≤ coneMax r rk row acc₁ + 1 := by
  induction row generalizing rk acc₁ acc₂ with
  | nil => exact ⟨h1, h2⟩
  | cons bk rest ih =>
    simp only [coneMax]
    apply ih (rk + 10) <;> (split <;> split <;> omega)

private theorem bpCone60_admissible : IsAdmissibleCurve bpCone60 := by
  intro d r hr
  have hdiv : ∀ a, a / (d + 1) ≤ (a + 1) / (d + 1) ∧ (a + 1) / (d + 1) ≤ a / (d + 1) + 1 :=
    fun a => by simpa [thm2LB, show a ≤ a + 1 by omega] using thm2LB_step_bounds (a + 1) d a
  by_cases h1 : r + 1 ≤ 60
  · simp only [bpCone60, show r ≤ 60 by omega, h1, ↓reduceIte]
    exact coneMax_step r 10 (bpRow60 d) _ _ (hdiv r).1 (hdiv r).2
  · by_cases h0 : r = 60
    · subst h0
      simp only [bpCone60, Nat.le_refl, ↓reduceIte, show ¬ (61 ≤ 60) by omega, show 61 ≤ 120 by omega]
      have := coneMax_step 59 10 (bpRow60 d) _ _ (hdiv 59).1 (hdiv 59).2
      rw [show (59 : Nat) + 1 = 60 from rfl] at this
      rw [show (120 : Nat) - (60 + 1) = 59 from rfl]
      omega
    · simp only [bpCone60, show ¬ (r ≤ 60) by omega, show ¬ (r + 1 ≤ 60) by omega,
        show r ≤ 120 by omega, show r + 1 ≤ 120 by omega, ↓reduceIte]
      have := coneMax_step (120 - (r + 1)) 10 (bpRow60 d)
        ((120 - (r + 1)) / (d + 1)) ((120 - (r + 1) + 1) / (d + 1))
        (hdiv (120 - (r + 1))).1 (hdiv (120 - (r + 1))).2
      rw [show 120 - (r + 1) + 1 = 120 - r by omega] at this
      omega

private theorem bpCone60_le_curve (curve : Nat → Nat → Nat)
    (hadm : IsAdmissibleCurve curve)
    (hthm2 : ∀ d r, r ≤ 60 → r / (d + 1) ≤ curve d r)
    (hexcess : ∀ d r, r ≤ 60 → r + curve d (60 - r) ≤ curve d (60 + r))
    (hbp : ∀ d, 1 ≤ d → d ≤ 16 → ∀ j, j < 6 → (bpRow60 d).getD j 0 ≤ curve d (10 * (j + 1)))
    (d r : Nat) (hr : r ≤ 120) :
    bpCone60 d r ≤ curve d r := by
  have hlip : ∀ a b, a ≤ b → b ≤ 60 → curve d a ≤ curve d b ∧ curve d b ≤ curve d a + (b - a) := by
    intro a b hab hb
    induction hab with
    | refl => exact ⟨Nat.le_refl _, by omega⟩
    | step hle' ih =>
      rename_i m
      have ham : a ≤ m := hle'
      have ⟨i1, i2⟩ := ih (by omega)
      have ⟨s1, s2⟩ := hadm d m (by omega)
      exact ⟨Nat.le_trans i1 s1, by rw [Nat.succ_sub ham]; exact Nat.le_trans s2 (Nat.add_le_add_right i2 1)⟩
  have hlow : ∀ x, x ≤ 60 → coneMax x 10 (bpRow60 d) (x / (d + 1)) ≤ curve d x := by
    intro x hx
    have hfold : ∀ (j0 : Nat) (row : List Nat) (acc : Nat),
        acc ≤ curve d x →
        j0 + row.length ≤ 6 →
        (∀ j, j < row.length → row.getD j 0 ≤ curve d (10 * (j0 + j + 1))) →
        coneMax x (10 * (j0 + 1)) row acc ≤ curve d x := by
      intro j0 row
      induction row generalizing j0 with
      | nil => intro acc hacc _ _; exact hacc
      | cons bk rest ih =>
        intro acc hacc hlen hdom
        simp only [coneMax]
        rw [show 10 * (j0 + 1) + 10 = 10 * (j0 + 1 + 1) by omega]
        apply ih (j0 + 1)
        · have hbk : bk ≤ curve d (10 * (j0 + 1)) := by simpa using hdom 0 (by simp)
          have hcand : (if x ≥ 10 * (j0 + 1) then bk else bk - (10 * (j0 + 1) - x)) ≤ curve d x := by
            split <;> rename_i hge
            · exact Nat.le_trans hbk (hlip _ _ hge hx).1
            · have := (hlip x (10 * (j0 + 1)) (by omega) (by simp at hlen; omega)).2
              omega
          omega
        · simp at hlen; omega
        · intro j hj; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdom (j + 1) (by simp; omega)
    apply hfold 0 (bpRow60 d) (x / (d + 1)) (hthm2 d x hx)
    · match d with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
      | 0 => decide
      | _ + 17 => simp [bpRow60]
    · intro j hj
      by_cases hd : 1 ≤ d ∧ d ≤ 16
      · simpa using hbp d hd.1 hd.2 j (by rw [bpRow60_len d] at hj; exact hj)
      · have hzero : (bpRow60 d).getD j 0 = 0 := by
          have hz6 : ([0, 0, 0, 0, 0, 0] : List Nat).getD j 0 = 0 := by
            match j with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
          match d with
          | 0 => exact hz6
          | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => omega
          | _ + 17 => exact hz6
        rw [hzero]; exact Nat.zero_le _
  by_cases h60 : r ≤ 60
  · simp only [bpCone60, h60, ↓reduceIte]; exact hlow r h60
  · simp only [bpCone60, h60, hr, ↓reduceIte]
    have h1 := hlow (120 - r) (by omega)
    have h2 := hexcess d (r - 60) (by omega)
    rw [show 60 - (r - 60) = 120 - r by omega, show 60 + (r - 60) = r by omega] at h2
    omega
where
  bpRow60_len : ∀ d, (bpRow60 d).length = 6
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 0 | _ + 17 => rfl

private def unifSeamStep (curve : Nat → Nat → Nat) (h d : Nat) (st : SeamState) : SeamState :=
  let z := zoomH3 st
  let degs := List.replicate h d
  st.cmax ((runAltH3 curve false degs z).cmax (runAltH3 curve true degs z))

private theorem runAltH3_mono {c1 c2 : Nat → Nat → Nat} (h1 : IsAdmissibleCurve c1)
    (hle : ∀ d r, r ≤ 120 → c1 d r ≤ c2 d r) :
    ∀ (degs : List Nat) (p0 : Bool) {a b : SeamState}, a.le b →
      (runAltH3 c1 p0 degs a).le (runAltH3 c2 p0 degs b)
  | [], _, _, _, hab => hab
  | d :: ds, p0, _, _, hab => runAltH3_mono h1 hle ds (!p0) (eoStepH3_mono h1 (hle d) p0 hab)

private def iterUntilViol (p : SeamState → Bool) : Nat → (SeamState → SeamState) → SeamState → Bool
  | 0, _, s => p s
  | n + 1, f, s => if p s then true else iterUntilViol p n f (f s)

private theorem iterUntilViol_sound (p : SeamState → Bool) (f : SeamState → SeamState) (post : SeamState)
    (hstep : ∀ s, s.le post → (f s).le post) :
    ∀ n s, s.le post → iterUntilViol p n f s = true → ∃ t, t.le post ∧ p t = true
  | 0, s, hs, hp => ⟨s, hs, hp⟩
  | n + 1, s, hs, hp => by
    unfold iterUntilViol at hp
    split at hp
    · rename_i hps; exact ⟨s, hs, hps⟩
    · exact iterUntilViol_sound p f post hstep n (f s) (hstep s hs) hp

private def checkBPUnifAll : Bool :=
  (List.range 16).all fun i =>
    let d := i + 1
    let maxH := 53 / d
    (List.range (maxH + 1)).all fun h =>
      iterUntilViol (fun s => decide (3 < s.l2 ∨ 3 < s.r2)) 30 (unifSeamStep bpCone60 h d) SeamState.zero

/-- **Bassalygo–Pinsker Coupled Seam-Zone Cliff (`C_seam ≥ 27.0 > 24.0` CEs/wire, `1 ≤ d ≤ 16`):**
    For *any* admissible, `1`-excess-conserving stray curve obeying `thm2LB 60` and the 6-point
    kernel-certified Bassalygo–Pinsker floor table `bpRow60` (`d = 1..16`), *no* uniform `h`-half-layer
    phase-oblivious Even/Odd schedule `List.replicate h d` with `h * d ≤ 53` (seam cost
    `0.5 * h * d ≤ 26.5`, strictly ruling out all `< 27.0` and `< 24.0` CEs/wire/level!) admits a
    horizon-3 ternary-cut post-fixed-point with boundary stray mass `≤ 3 / 60 = 0.05`. -/
theorem unordered_seam_bp_uniform_ge_24 (curve : Nat → Nat → Nat)
    (hadm : IsAdmissibleCurve curve)
    (hthm2 : ∀ d r, r ≤ 60 → r / (d + 1) ≤ curve d r)
    (hexcess : ∀ d r, r ≤ 60 → r + curve d (60 - r) ≤ curve d (60 + r))
    (hbp : ∀ d, 1 ≤ d → d ≤ 16 → ∀ j, j < 6 → (bpRow60 d).getD j 0 ≤ curve d (10 * (j + 1)))
    (h d : Nat) (hd1 : 1 ≤ d) (hd16 : d ≤ 16) (hcost : h * d ≤ 53)
    (post : SeamState) :
    ¬ IsSeamPostFP curve (List.replicate h d) 3 post := by
  intro hpost
  have hdom : ∀ d' r, r ≤ 120 → bpCone60 d' r ≤ curve d' r :=
    bpCone60_le_curve curve hadm hthm2 hexcess hbp
  have hstep : ∀ s, s.le post → (unifSeamStep bpCone60 h d s).le post := fun s hs =>
    cmax_le hs (cmax_le
      (SeamState.le_trans (runAltH3_mono bpCone60_admissible hdom _ false (zoomH3_mono hs)) hpost.1)
      (SeamState.le_trans (runAltH3_mono bpCone60_admissible hdom _ true (zoomH3_mono hs)) hpost.2.1))
  have hchk : checkBPUnifAll = true := by decide +kernel
  simp only [checkBPUnifAll, List.all_eq_true, List.mem_range] at hchk
  have hh : h < 53 / d + 1 := by
    have : h ≤ 53 / d := (Nat.le_div_iff_mul_le (by omega)).mpr hcost
    omega
  have hviol := hchk (d - 1) (by omega) h (by rw [show d - 1 + 1 = d by omega]; exact hh)
  rw [show d - 1 + 1 = d by omega] at hviol
  rcases iterUntilViol_sound _ _ post hstep 30 SeamState.zero (SeamState.zero_le post) hviol with ⟨t, ht, htp⟩
  simp only [decide_eq_true_eq] at htp
  rcases htp with hlt | hlt
  · have := ht.2.2.1; have := hpost.2.2.1; omega
  · have := ht.2.2.2.2.2; have := hpost.2.2.2; omega

/-! #### Explicit Order-Preserving Separation: Folded Bitonic Matching vs All Unordered Bipartite Halvers -/

/-- Single `d = 1` folded bitonic matching layer `(i, 2 * m - 1 - i)` for `i < m` (`m` gates,
    costing `0.5` CEs/wire). -/
def foldedLayer (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, 2 * m - 1 - i)

theorem foldedLayer_eq_matchingLayer (m : Nat) :
    foldedLayer m = matchingLayer m (fun i => m - 1 - i) := by
  simp only [foldedLayer, matchingLayer]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  ext <;> simp <;> omega

theorem foldedLayer_length (m : Nat) : (foldedLayer m).length = m := by
  simp [foldedLayer]

theorem foldedLayer_bipartite (m : Nat) : IsBipartiteNet m (foldedLayer m) := by
  rw [foldedLayer_eq_matchingLayer]
  exact matchingLayer_bipartite fun i hi => by omega

theorem foldedLayer_sorted_zero_stray_ones (m : Nat) (v : Nat → Bool)
    (hL : IsSorted m v) (hR : IsSorted m (fun j => v (m + j)))
    (hk : countOnesRange 0 (2 * m) v ≤ m) :
    countOnesRange 0 m (applyCEs (foldedLayer m) v) = 0 := by
  rw [foldedLayer_eq_matchingLayer]
  have hrev : ∀ i, i < m → m - 1 - i < m := fun _ hi => by omega
  have hinj : ∀ i j, i < m → j < m → m - 1 - i = m - 1 - j → i = j := fun _ _ _ _ h => by omega
  have hev := (applyCEs_matchingLayer hrev hinj v).1
  unfold countOnesRange
  apply sumFin_indicator_eq_zero_iff.mpr
  intro i hi
  rw [Nat.zero_add, hev i hi]
  apply Classical.byContradiction; intro htrue
  simp only [Bool.not_eq_false, Bool.and_eq_true] at htrue
  rcases htrue with ⟨hvi, hvr⟩
  have hleft : m - i ≤ countOnesRange 0 m v := by
    rw [show m = i + (m - i) by omega, countOnesRange_add, Nat.zero_add]
    have hones : countOnesRange i (m - i) v = m - i := by
      unfold countOnesRange
      rw [sumFin_congr (g := fun _ => 1) fun t ht => by simp [hL i (i + t) (by omega) (by omega) hvi],
          sumFin_const, Nat.mul_one]
    omega
  have hright : i + 1 ≤ countOnesRange m m v := by
    have hsp := countOnesRange_add m (m - 1 - i) (i + 1) v
    rw [show (m - 1 - i) + (i + 1) = m by omega] at hsp
    have hones : countOnesRange (m + (m - 1 - i)) (i + 1) v = i + 1 := by
      unfold countOnesRange
      rw [sumFin_congr (g := fun _ => 1) fun t ht => by
            have := hR (m - 1 - i) (m - 1 - i + t) (by omega) (by omega) hvr
            simpa [Nat.add_assoc] using this,
          sumFin_const, Nat.mul_one]
    omega
  rw [show 2 * m = m + m by omega, countOnesRange_add, Nat.zero_add] at hk
  omega

theorem foldedLayer_sorted_zero_stray_zeros (m : Nat) (v : Nat → Bool)
    (hL : IsSorted m v) (hR : IsSorted m (fun j => v (m + j)))
    (hk : countZerosRange 0 (2 * m) v ≤ m) :
    countZerosRange m m (applyCEs (foldedLayer m) v) = 0 := by
  rw [foldedLayer_eq_matchingLayer]
  have hrev : ∀ i, i < m → m - 1 - i < m := fun _ hi => by omega
  have hinj : ∀ i j, i < m → j < m → m - 1 - i = m - 1 - j → i = j := fun _ _ _ _ h => by omega
  have hev := (applyCEs_matchingLayer hrev hinj v).2.1
  unfold countZerosRange
  have hzero : sumFin m (fun j => if !applyCEs (matchingLayer m (fun i => m - 1 - i)) v (m + j) then 1 else 0) = 0 := by
    apply sumFin_indicator_eq_zero_iff.mpr
    intro j hj
    have he := hev (m - 1 - j) (by omega)
    rw [show m - 1 - (m - 1 - j) = j by omega] at he
    rw [he]
    apply Classical.byContradiction; intro hneg
    simp only [Bool.not_eq_false, Bool.not_eq_true', Bool.or_eq_false_iff] at hneg
    rcases hneg with ⟨hvl, hvr⟩
    have hleft : m - j ≤ countZerosRange 0 m v := by
      rw [show m = (m - j) + j by omega, countZerosRange_add, Nat.zero_add]
      have hz : countZerosRange 0 (m - j) v = m - j := by
        unfold countZerosRange
        rw [sumFin_congr (g := fun _ => 1) fun t ht => by
              cases hvt : v (0 + t)
              · rfl
              · exfalso; have := hL t (m - 1 - j) (by omega) (by omega) (by simpa using hvt); simp [hvl] at this,
            sumFin_const, Nat.mul_one]
      omega
    have hright : j + 1 ≤ countZerosRange m m v := by
      have hsp := countZerosRange_add m (j + 1) (m - 1 - j) v
      rw [show (j + 1) + (m - 1 - j) = m by omega] at hsp
      have hz : countZerosRange m (j + 1) v = j + 1 := by
        unfold countZerosRange
        rw [sumFin_congr (g := fun _ => 1) fun t ht => by
              cases hvt : v (m + t)
              · rfl
              · exfalso; have := hR t j (by omega) hj hvt; simp [hvr] at this,
            sumFin_const, Nat.mul_one]
      omega
    rw [show 2 * m = m + m by omega, countZerosRange_add, Nat.zero_add] at hk
    omega
  have hconv : (sumFin m fun i => if applyCEs (matchingLayer m fun i => m - 1 - i) v (m + i) = true then 0 else 1) =
      (sumFin m fun j => if (!applyCEs (matchingLayer m fun i => m - 1 - i) v (m + j)) = true then 1 else 0) :=
    sumFin_congr fun j _ => by by_cases h : applyCEs (matchingLayer m fun i => m - 1 - i) v (m + j) = true <;> simp [h]
  exact hconv.trans hzero

/-- **Explicit Separation Corollary (Ordered Fold vs All Unordered Pure Bipartite Halvers):**
    For every `m : Nat` and every `D < m`:
    1. `foldedLayer m` is a pure bipartite matching of degree `1` (`m` gates = `0.5` CEs/wire)
       producing **exact `0`** minority strays (both ones and zeros) on every pair of internally
       sorted `m`-wire blocks for all weights `k ≤ m`; yet
    2. *Every* pure bipartite halver `H` on `2 * m` wires with `H.length ≤ D * m` gates
       (even `D = m - 1`, costing `(m - 1) ×` more comparators!) fails to be zero-stray already
       at weight `D + 1` and suffers at least `m / (D + 1) ≥ 1` strays at weight `m`. -/
theorem ordered_fold_beats_all_unordered_bipartite (m D : Nat) (hDm : D < m) :
    (IsBipartiteNet m (foldedLayer m) ∧ (foldedLayer m).length = m ∧
      ∀ v : Nat → Bool, IsSorted m v → IsSorted m (fun j => v (m + j)) →
        (countOnesRange 0 (2 * m) v ≤ m → countOnesRange 0 m (applyCEs (foldedLayer m) v) = 0) ∧
        (countZerosRange 0 (2 * m) v ≤ m → countZerosRange m m (applyCEs (foldedLayer m) v) = 0)) ∧
    (∀ H : List (Nat × Nat), IsBipartiteNet m H → H.length ≤ D * m →
      (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
        1 ≤ countOnesRange 0 m (applyCEs H v)) ∧
      (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = m ∧
        m / (D + 1) ≤ countOnesRange 0 m (applyCEs H v) ∧ 1 ≤ m / (D + 1))) := by
  refine ⟨⟨foldedLayer_bipartite m, foldedLayer_length m, fun v hL hR =>
    ⟨foldedLayer_sorted_zero_stray_ones m v hL hR,
     foldedLayer_sorted_zero_stray_zeros m v hL hR⟩⟩, fun H hbip hlen => ?_⟩
  rcases bipartite_universal_lower_bound m D m (Nat.le_refl m) H hbip hlen with ⟨vm, hvmw, hvms⟩
  have hpos : 1 ≤ m / (D + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr (by omega)
  exact ⟨bipartite_zero_stray_threshold_le m D hDm H hbip hlen, ⟨vm, hvmw, hvms, hpos⟩⟩

/-! ### Axiom Transparency Audit -/


end MergeAndSeamBarriersCore

end
