module

public import ReserveLiftOddEvenCore

/-!
# `ReserveLiftOddEven`: Batcher Odd-Even Mergesort and Layer-Pruned Sorters

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Builds on `ReserveLiftOddEvenCore` (`oeMerge`, `oeMergePow2`) to provide:
1. `batcherSortPow2 (k : Nat)`: `IsSortingNet (2 ^ k)` with exact count
   `4 * (batcherSortPow2 k).length + 4 = (k * (k - 1) + 4) * 2 ^ k` for `k ≥ 1`.
2. Parallel-layer packing (`DisjointLayer`, `HasLayerPack`) showing `batcherSortPow2 k`
   packs into `k * (k + 1) / 2` disjoint comparator layers.
3. `batcherSortPruned (N k : Nat)`: `IsSortingNet N` for `N ≤ 2 ^ k` with
   `4 * (batcherSortPruned N k).length ≤ k * (k + 1) * N`.
-/

@[expose] public section

namespace ReserveLiftOddEven

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveLiftCore ReserveLiftWindow ReserveLiftCover

/-! ### Section 1: Batcher Odd-Even Mergesort on `2 ^ k` Wires -/

def batcherSortPow2 : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => batcherSortPow2 k ++ shiftNet (2 ^ k) (batcherSortPow2 k) ++ oeMergePow2 k

theorem batcherSortPow2_sorts (k : Nat) : IsSortingNet (2 ^ k) (batcherSortPow2 k) := by
  induction k with
  | zero => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ i j hij hj hi => by rwa [show i = j by omega] at hi⟩
  | succ r ih =>
    have hsh : ∀ g ∈ shiftNet (2 ^ r) (batcherSortPow2 r), 2 ^ r ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < 2 ^ (r + 1) := by
      intro g hg; unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
      have := ih.1 g' hg'; rw [Nat.pow_succ]; exact ⟨by omega, by omega, by omega⟩
    refine ⟨fun g hg => ?_, fun v => ?_⟩
    · rw [batcherSortPow2, List.mem_append, List.mem_append] at hg
      rcases hg with (h1 | h2) | h3
      · have := ih.1 g h1; rw [Nat.pow_succ]; exact ⟨this.1, by omega⟩
      · have := hsh g h2; exact ⟨this.2.1, this.2.2⟩
      · exact oeMergePow2_valid r g h3
    · rw [batcherSortPow2, applyCEs_append, applyCEs_append]
      apply oeMergePow2_sorts r
      · have hfr : ∀ i, i < 2 ^ r → applyCEs (shiftNet (2 ^ r) (batcherSortPow2 r)) (applyCEs (batcherSortPow2 r) v) i =
            applyCEs (batcherSortPow2 r) v i := fun i hi =>
          applyCEs_frame _ _ i (fun g hg => by have := hsh g hg; omega)
        intro i j hij hj hi; dsimp only at hi ⊢; rw [hfr j hj]; exact ih.2 v i j hij hj (by rwa [hfr i (by omega)] at hi)
      · have heq : ∀ i, i < 2 ^ r → applyCEs (shiftNet (2 ^ r) (batcherSortPow2 r)) (applyCEs (batcherSortPow2 r) v) (2 ^ r + i) =
            applyCEs (batcherSortPow2 r) (fun j => v (2 ^ r + j)) i := fun i hi => by
          rw [applyCEs_shiftNet]
          exact applyCEs_congr_lt (fun g hg => by have := ih.1 g hg; omega)
            (fun j _ => applyCEs_frame _ _ (2 ^ r + j) (fun g hg => by have := ih.1 g hg; omega)) i hi
        intro i j hij hj hi; dsimp only at hi ⊢; rw [heq j hj]; exact ih.2 _ i j hij hj (by rwa [heq i (by omega)] at hi)

theorem batcherSortPow2_length (k : Nat) (hk : 1 ≤ k) :
    4 * (batcherSortPow2 k).length + 4 = (k * (k - 1) + 4) * 2 ^ k := by
  induction k with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp [batcherSortPow2, shiftNet, oeMergePow2, oeMerge]
    | succ m =>
      have hih := ih (by omega)
      have hlen : (batcherSortPow2 (m + 2)).length = 2 * (batcherSortPow2 (m + 1)).length + (m + 1) * 2 ^ (m + 1) + 1 := by
        change (batcherSortPow2 (m + 1) ++ shiftNet (2 ^ (m + 1)) (batcherSortPow2 (m + 1)) ++ oeMergePow2 (m + 1)).length = _
        rw [List.length_append, List.length_append, shiftNet_length, oeMergePow2_length]; omega
      have h2p : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpoly : ((m + 2) * (m + 1) + 4) * (2 * 2 ^ (m + 1)) =
          2 * (((m + 1) * m + 4) * 2 ^ (m + 1)) + 4 * ((m + 1) * 2 ^ (m + 1)) := by
        have h1 : ((m + 2) * (m + 1) + 4) * 2 = 2 * ((m + 1) * m + 4) + 4 * (m + 1) := by grind
        calc ((m + 2) * (m + 1) + 4) * (2 * 2 ^ (m + 1))
            = (((m + 2) * (m + 1) + 4) * 2) * 2 ^ (m + 1) := by rw [Nat.mul_assoc]
          _ = (2 * ((m + 1) * m + 4) + 4 * (m + 1)) * 2 ^ (m + 1) := by rw [h1]
          _ = 2 * ((m + 1) * m + 4) * 2 ^ (m + 1) + 4 * (m + 1) * 2 ^ (m + 1) := Nat.add_mul _ _ _
          _ = 2 * (((m + 1) * m + 4) * 2 ^ (m + 1)) + 4 * ((m + 1) * 2 ^ (m + 1)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      change 4 * (batcherSortPow2 (m + 2)).length + 4 = ((m + 2) * (m + 2 - 1) + 4) * 2 ^ (m + 2)
      rw [show m + 2 - 1 = m + 1 by omega, hlen, h2p, hpoly]
      rw [show m + 1 - 1 = m by omega] at hih; omega

theorem batcherSortPow2_length_le (k : Nat) (hk : 1 ≤ k) :
    4 * (batcherSortPow2 k).length + 4 ≤ (k * (k - 1) + 4) * 2 ^ k :=
  Nat.le_of_eq (batcherSortPow2_length k hk)

/-! ### Section 2: Parallel-Layer Packing & `batcherSortPruned` -/

def DisjointLayer (L : List (Nat × Nat)) : Prop :=
  (L.flatMap fun g => [g.1, g.2]).Nodup

private theorem nodup_subset_length_le : ∀ (l1 l2 : List Nat),
    l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    have hlt : (l2.filter (· != a)).length < l2.length := by
      clear hnd hsub; induction l2 with
      | nil => cases ha
      | cons b bs ih =>
        simp only [List.filter_cons]
        by_cases hba : b = a
        · subst hba; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have := List.length_filter_le (· != b) bs; simp; omega
        · simp only [bne_iff_ne.mpr hba, ↓reduceIte, List.length_cons]
          cases ha with | head => exact absurd rfl hba | tail _ h => have := ih h; omega
    have hrec := nodup_subset_length_le as (l2.filter (· != a)) hnd.2 fun x hx =>
      List.mem_filter.mpr ⟨hsub x (List.Mem.tail _ hx), bne_iff_ne.mpr fun hxa => hnd.1 (by rwa [← hxa])⟩
    simp only [List.length_cons]; omega

private theorem disjointLayer_prune_length {N : Nat} {L : List (Nat × Nat)}
    (hdisj : DisjointLayer L) (hstd : ∀ g ∈ L, g.1 < g.2) :
    2 * (pruneNet N L).length ≤ N := by
  have hsub_nd : ∀ (l : List (Nat × Nat)) (p : (Nat × Nat) → Bool),
      (l.flatMap fun g => [g.1, g.2]).Nodup → ((l.filter p).flatMap fun g => [g.1, g.2]).Nodup := by
    intro l p; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.filter_cons]
      intro ⟨h1, h2, hrest⟩
      split
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
        have hmem : ∀ x, x ∈ (gs.filter p).flatMap (fun e => [e.1, e.2]) → x ∈ gs.flatMap (fun e => [e.1, e.2]) := by
          intro x hx; rw [List.mem_flatMap] at hx ⊢; rcases hx with ⟨e, he, hxe⟩
          exact ⟨e, (List.mem_filter.mp he).1, hxe⟩
        exact ⟨fun hm => h1 (by rw [List.mem_cons] at hm ⊢; exact hm.imp id (hmem _)),
               fun hm => h2 (hmem _ hm), ih hrest⟩
      · exact ih hrest
  have hlen : ((pruneNet N L).flatMap fun g => [g.1, g.2]).length = 2 * (pruneNet N L).length := by
    generalize pruneNet N L = xs; induction xs with
    | nil => rfl
    | cons g gs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  have hle := nodup_subset_length_le ((pruneNet N L).flatMap fun g => [g.1, g.2]) (List.range N)
    (hsub_nd L _ hdisj) fun x hx => by
      rw [List.mem_flatMap] at hx; rcases hx with ⟨g, hg, hxg⟩
      have hv := pruneNet_valid hstd g hg
      rw [List.mem_range]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
      rcases hxg with h | h <;> (rw [h]; omega)
  rw [hlen, List.length_range] at hle; exact hle

private theorem disjointLayer_oeRepair (k : Nat) : DisjointLayer (oeRepair k) := by
  unfold DisjointLayer; induction k with
  | zero => exact List.nodup_nil
  | succ r ih =>
    have hstep : oeRepair (r + 1) = oeRepair r ++ [(2 * r + 1, 2 * r + 2)] := by
      simp only [oeRepair, List.range_succ, List.map_append, List.map_singleton]
    rw [hstep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨ih, by simp, fun x hx y hy heq => ?_⟩
    subst heq; rw [List.mem_flatMap] at hx; rcases hx with ⟨g, hg, hxg⟩
    have hv := oeRepair_valid r (2 * r + 1) (by omega) g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg hy
    rcases hxg with h1 | h1 <;> rcases hy with h2 | h2 <;> omega

private theorem disjointLayer_append_disj {L1 L2 : List (Nat × Nat)}
    (h1 : DisjointLayer L1) (h2 : DisjointLayer L2)
    (hdisj : ∀ g1 ∈ L1, ∀ g2 ∈ L2, g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2) :
    DisjointLayer (L1 ++ L2) := by
  unfold DisjointLayer at h1 h2 ⊢; rw [List.flatMap_append, List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy heq => ?_⟩
  subst heq; rw [List.mem_flatMap] at hx hy
  rcases hx with ⟨g1, hg1, h1x⟩; rcases hy with ⟨g2, hg2, h2x⟩
  have hd := hdisj g1 hg1 g2 hg2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1x h2x
  rcases h1x with ha | ha <;> rcases h2x with hb | hb <;> omega

def HasLayerPack (d M : Nat) (net : List (Nat × Nat)) : Prop :=
  ∃ layers : List (List (Nat × Nat)), layers.length = d ∧
    (∀ L ∈ layers, DisjointLayer L ∧ ∀ g ∈ L, g.1 < g.2 ∧ g.2 < M) ∧
    ∀ p : (Nat × Nat) → Bool, net.countP p = (layers.map fun L => L.countP p).sum

private theorem hasLayerPack_prune_le {d M N : Nat} {net : List (Nat × Nat)}
    (hp : HasLayerPack d M net) : 2 * (pruneNet N net).length ≤ d * N := by
  rcases hp with ⟨layers, hlen, hok, hcnt⟩
  rw [show (pruneNet N net).length = net.countP (fun g => decide (g.2 < N)) from (List.countP_eq_length_filter ..).symm, hcnt]
  suffices ∀ ls : List (List (Nat × Nat)), (∀ L ∈ ls, DisjointLayer L ∧ ∀ g ∈ L, g.1 < g.2) →
      2 * (ls.map fun L => L.countP (fun g => decide (g.2 < N))).sum ≤ ls.length * N by
    have := this layers (fun L hL => ⟨(hok L hL).1, fun g hg => ((hok L hL).2 g hg).1⟩); rwa [hlen] at this
  intro ls; induction ls with
  | nil => intro _; simp
  | cons L rs ih =>
    intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
    have h1 := disjointLayer_prune_length (N := N) (hall L (List.Mem.head _)).1 (hall L (List.Mem.head _)).2
    unfold pruneNet at h1; rw [← List.countP_eq_length_filter] at h1
    have h2 := ih (fun L' hL' => hall L' (List.Mem.tail _ hL')); omega

private theorem hasLayerPack_append {d1 d2 M : Nat} {n1 n2 : List (Nat × Nat)}
    (h1 : HasLayerPack d1 M n1) (h2 : HasLayerPack d2 M n2) : HasLayerPack (d1 + d2) M (n1 ++ n2) := by
  rcases h1 with ⟨ls1, hl1, ho1, hc1⟩; rcases h2 with ⟨ls2, hl2, ho2, hc2⟩
  refine ⟨ls1 ++ ls2, by simp [hl1, hl2], fun L hL => (List.mem_append.mp hL).elim (ho1 L) (ho2 L), fun p => ?_⟩
  simp [List.countP_append, List.map_append, List.sum_append, hc1 p, hc2 p]

private theorem disjointLayer_remap {K : Nat} {f : Nat → Nat} {L : List (Nat × Nat)}
    (hmf : ∀ a b, a < b → b < K → f a < f b) (hdl : DisjointLayer L)
    (hvl : ∀ g ∈ L, g.1 < g.2 ∧ g.2 < K) : DisjointLayer (remapNet f L) := by
  unfold DisjointLayer at hdl ⊢
  have hfe : ((remapNet f L).flatMap fun g => [g.1, g.2]) = (L.flatMap fun g => [g.1, g.2]).map f := by
    clear hdl hvl; induction L with | nil => rfl | cons g gs ih => simp only [remapNet, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]; exact congrArg (f g.1 :: f g.2 :: ·) ih
  rw [hfe]
  have hlt : ∀ x ∈ L.flatMap (fun g => [g.1, g.2]), x < K := fun x hx => by
    rw [List.mem_flatMap] at hx; rcases hx with ⟨g, hg, hgx⟩
    have := hvl g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hgx; rcases hgx with rfl | rfl <;> omega
  suffices ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, x < K) → (xs.map f).Nodup from this _ hdl hlt
  intro xs; induction xs with
  | nil => intro _ _; exact List.nodup_nil
  | cons a as iha =>
    intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, iha hnd.2 (fun x hx => hall x (List.Mem.tail _ hx))⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    have haK := hall a (List.Mem.head _); have hbK := hall b (List.Mem.tail _ hb)
    have heq : b = a := Classical.byContradiction fun hne => by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hmf b a h haK; omega
      · have := hmf a b h hbK; omega
    subst heq; exact hnd.1 hb

private theorem hasLayerPack_par {d M1 M2 M : Nat} {f1 f2 : Nat → Nat} {n1 n2 : List (Nat × Nat)}
    (h1 : HasLayerPack d M1 n1) (h2 : HasLayerPack d M2 n2)
    (hm1 : ∀ a b, a < b → b < M1 → f1 a < f1 b) (hb1 : ∀ a, a < M1 → f1 a < M)
    (hm2 : ∀ a b, a < b → b < M2 → f2 a < f2 b) (hb2 : ∀ a, a < M2 → f2 a < M)
    (hdisj : ∀ a b, a < M1 → b < M2 → f1 a ≠ f2 b) :
    HasLayerPack d M (remapNet f1 n1 ++ remapNet f2 n2) := by
  rcases h1 with ⟨ls1, hl1, ho1, hc1⟩; rcases h2 with ⟨ls2, hl2, ho2, hc2⟩
  let fL1 := ls1.map (remapNet f1); let fL2 := ls2.map (remapNet f2)
  have hmem_zip : ∀ (as bs : List (List (Nat × Nat))) (L : List (Nat × Nat)),
      L ∈ List.zipWith (· ++ ·) as bs → ∃ a ∈ as, ∃ b ∈ bs, L = a ++ b := by
    intro as; induction as with
    | nil => intro _ _ h; cases h
    | cons a as' iha =>
      intro bs L h; cases bs with
      | nil => cases h
      | cons b bs' =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact ⟨a, List.Mem.head _, b, List.Mem.head _, rfl⟩
        · rcases iha bs' L hrest with ⟨a', ha', b', hb', rfl⟩
          exact ⟨a', List.Mem.tail _ ha', b', List.Mem.tail _ hb', rfl⟩
  refine ⟨List.zipWith (· ++ ·) fL1 fL2, by simp [fL1, fL2, hl1, hl2], fun L hL => ?_, fun p => ?_⟩
  · rcases hmem_zip fL1 fL2 L hL with ⟨a, ha, b, hb, rfl⟩
    rcases List.mem_map.mp ha with ⟨La, hLa, rfl⟩
    rcases List.mem_map.mp hb with ⟨Lb, hLb, rfl⟩
    refine ⟨disjointLayer_append_disj (disjointLayer_remap hm1 (ho1 La hLa).1 (ho1 La hLa).2)
        (disjointLayer_remap hm2 (ho2 Lb hLb).1 (ho2 Lb hLb).2) fun g1 hg1 g2 hg2 => ?_,
      fun g hg => (List.mem_append.mp hg).elim (remapNet_valid hm1 hb1 (ho1 La hLa).2 g)
        (remapNet_valid hm2 hb2 (ho2 Lb hLb).2 g)⟩
    rw [remapNet, List.mem_map] at hg1 hg2; rcases hg1 with ⟨e1, he1, rfl⟩; rcases hg2 with ⟨e2, he2, rfl⟩
    have h1' := (ho1 La hLa).2 e1 he1; have h2' := (ho2 Lb hLb).2 e2 he2
    exact ⟨hdisj _ _ (by omega) (by omega), hdisj _ _ (by omega) h2'.2,
           hdisj _ _ h1'.2 (by omega), hdisj _ _ h1'.2 h2'.2⟩
  · have hzip_cnt : ∀ (as bs : List (List (Nat × Nat))), as.length = bs.length →
        ((List.zipWith (· ++ ·) as bs).map fun L => L.countP p).sum =
        (as.map fun L => L.countP p).sum + (bs.map fun L => L.countP p).sum := by
      intro as; induction as with
      | nil => intro bs hbs; cases bs with | nil => simp | cons _ _ => cases hbs
      | cons a as' iha =>
        intro bs hbs; cases bs with | nil => cases hbs | cons b bs' =>
          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.countP_append]
          have := iha bs' (by simpa using hbs); omega
    rw [List.countP_append, hzip_cnt fL1 fL2 (by simp [fL1, fL2, hl1, hl2])]
    have hmap1 : (fL1.map fun L => L.countP p).sum = (ls1.map fun L => L.countP (p ∘ fun g => (f1 g.1, f1 g.2))).sum := by
      dsimp only [fL1]; rw [List.map_map]; congr 2; funext L; exact List.countP_map (l := L)
    have hmap2 : (fL2.map fun L => L.countP p).sum = (ls2.map fun L => L.countP (p ∘ fun g => (f2 g.1, f2 g.2))).sum := by
      dsimp only [fL2]; rw [List.map_map]; congr 2; funext L; exact List.countP_map (l := L)
    rw [hmap1, hmap2, ← hc1, ← hc2]; unfold remapNet; rw [List.countP_map, List.countP_map]

private theorem oeMergePow2_layers (b : Nat) : HasLayerPack (b + 1) (2 ^ (b + 1)) (oeMergePow2 b) := by
  induction b with
  | zero =>
    refine ⟨[[(0, 1)]], rfl, fun L hL => ?_, fun p => by simp [oeMergePow2, oeMerge]⟩
    simp only [List.mem_singleton] at hL; subst hL
    exact ⟨by unfold DisjointLayer; decide, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; decide⟩
  | succ k ih =>
    have hstep : oeMergePow2 (k + 1) = remapNet (embEven (2 ^ (k + 1))) (oeMergePow2 k) ++
        remapNet (embOdd (2 ^ (k + 1))) (oeMergePow2 k) ++ oeRepair (2 ^ (k + 1) - 1) := by
      unfold oeMergePow2; conv => lhs; unfold oeMerge
      have h2 : ¬(2 ^ (k + 1) ≤ 1) := by have := Nat.pow_pos (a := 2) (n := k) (by omega); rw [Nat.pow_succ]; omega
      simp only [h2, ↓reduceIte, show (2 ^ (k + 1) + 1) / 2 = 2 ^ k by rw [Nat.pow_succ]; omega,
                 show 2 ^ (k + 1) / 2 = 2 ^ k by rw [Nat.pow_succ]; omega]
    rw [hstep]
    have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2k : 2 * ((2 ^ (k + 1) + 1) / 2) = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have h2k' : 2 * (2 ^ (k + 1) / 2) = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    have hpar := hasLayerPack_par (M := 2 ^ (k + 2)) ih ih
      (fun a b hab hb => (embEven_spec _).1 a b hab (by omega))
      (fun a ha => by have := (embEven_spec (2 ^ (k + 1))).2 a (by omega); omega)
      (fun a b hab hb => (embOdd_spec _).1 a b hab (by omega))
      (fun a ha => by have := (embOdd_spec (2 ^ (k + 1))).2 a (by omega); omega)
      (fun a b ha hb => embEven_disjoint_embOdd (2 ^ (k + 1)) a b (by omega) (by omega))
    have hrep : HasLayerPack 1 (2 ^ (k + 2)) (oeRepair (2 ^ (k + 1) - 1)) :=
      ⟨[oeRepair (2 ^ (k + 1) - 1)], rfl, fun L hL => by
        simp only [List.mem_singleton] at hL; subst hL
        exact ⟨disjointLayer_oeRepair _, oeRepair_valid _ _ (by have := Nat.pow_pos (a := 2) (n := k + 1) (by omega); omega)⟩,
       fun p => by simp⟩
    exact hasLayerPack_append hpar hrep

private theorem mul_succ_even (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  by_cases h : n % 2 = 0
  · have hq : n = 2 * (n / 2) := by omega
    have h1 : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by
      calc n * (n + 1) = (2 * (n / 2)) * (n + 1) := congrArg (· * (n + 1)) hq
        _ = 2 * ((n / 2) * (n + 1)) := Nat.mul_assoc _ _ _
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]
  · have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
    have h1 : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by
      calc n * (n + 1) = n * (2 * ((n + 1) / 2)) := congrArg (n * ·) hq
        _ = 2 * (n * ((n + 1) / 2)) := Nat.mul_left_comm _ _ _
    rw [h1, Nat.mul_div_cancel_left _ (by omega)]

private theorem batcherSortPow2_layers (k : Nat) : HasLayerPack (k * (k + 1) / 2) (2 ^ k) (batcherSortPow2 k) := by
  induction k with
  | zero => exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | succ r ih =>
    have hsh : shiftNet (2 ^ r) (batcherSortPow2 r) = remapNet (fun i => i + 2 ^ r) (batcherSortPow2 r) := rfl
    have hid : batcherSortPow2 r = remapNet (fun i => i) (batcherSortPow2 r) := by unfold remapNet; simp
    have hpar : HasLayerPack (r * (r + 1) / 2) (2 ^ (r + 1)) (batcherSortPow2 r ++ shiftNet (2 ^ r) (batcherSortPow2 r)) := by
      rw [hsh]; conv => arg 3; arg 1; rw [hid]
      exact hasLayerPack_par ih ih (fun _ _ h _ => h) (fun a ha => by rw [Nat.pow_succ]; omega)
        (fun _ _ h _ => by omega) (fun a ha => by rw [Nat.pow_succ]; omega) (fun a b ha _ => by omega)
    have hsum : r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 2) / 2 := by
      have h1 := mul_succ_even r; have h2 := mul_succ_even (r + 1)
      have h3 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by grind
      omega
    rw [← hsum]; exact hasLayerPack_append hpar (oeMergePow2_layers r)

def batcherSortPruned (N k : Nat) : List (Nat × Nat) := pruneNet N (batcherSortPow2 k)

theorem batcherSortPruned_sorts {N k : Nat} (hNk : N ≤ 2 ^ k) :
    IsSortingNet N (batcherSortPruned N k) := by
  have hb := batcherSortPow2_sorts k
  refine ⟨pruneNet_valid (fun g hg => (hb.1 g hg).1), fun v => ?_⟩
  have hce : cutError (2 ^ k) (applyCEs (batcherSortPow2 k) (fun w => if w < N then v w else true)) = 0 :=
    (cutError_zero_iff_sorted _ _).mpr (hb.2 _)
  exact (cutError_zero_iff_sorted N _).mp (by rw [batcherSortPruned, cutError_pruneNet_eq hNk hb.1 v, hce])

theorem batcherSortPruned_length (N k : Nat) :
    4 * (batcherSortPruned N k).length ≤ k * (k + 1) * N := by
  have h1 := hasLayerPack_prune_le (N := N) (batcherSortPow2_layers k)
  have h2 := Nat.mul_le_mul_left 2 h1
  rw [show 2 * (2 * (pruneNet N (batcherSortPow2 k)).length) = 4 * (batcherSortPruned N k).length by
    unfold batcherSortPruned; omega, ← Nat.mul_assoc, mul_succ_even k] at h2
  exact h2

end ReserveLiftOddEven

end