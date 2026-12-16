module

public import ImageCollisionBound
public import SubtreeBudget

/-!
# `ImageCollision`: Depth-1 Image-Collision Binary-Image Compression Cover

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Exports the Depth-1 image-collision compression network and `Δ`-cover at
`D = ⌈154(R + 32) / 15⌉` (`D / (2 R) ≈ 5.1333`) and leaf block size `2^(6R)`:
- `exists_image_collision_compression_net`
- `exists_image_collision_delta_cover`
-/

@[expose] public section

namespace ImageCollision

open DarbouxLog SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudget SubQuadraticSort
open ImageCollisionAll ImageCollisionBound

def depthIC (R : Nat) : Nat := (154 * (R + 32) + 14) / 15
def blockSizeIC (R : Nat) : Nat := 2 ^ (6 * R)
def wiresIC (R : Nat) : Nat := 2 ^ depthIC R * blockSizeIC R

private theorem countP_filter_ne {l : List Nat} {a : Nat} (hnd : l.Nodup) (ha : a ∈ l) (p : Nat → Bool) :
    l.countP p = (if p a then 1 else 0) + (l.filter (fun x => x != a)).countP p := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hflt : xs.filter (fun y => y != x) = xs := by
        rw [List.filter_eq_self]; intro y hy
        simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; exact hnd.1 hy
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hflt]; omega
    · have ha_xs : a ∈ xs := by cases ha with | head => exact absurd rfl hxa | tail _ h => exact h
      have hne : (x != a) = true := bne_iff_ne.mpr hxa
      simp only [hne, ↓reduceIte, List.countP_cons, ih hnd.2 ha_xs]; omega

private theorem countP_eq_of_nodup_mem {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (p : Nat → Bool) : l1.countP p = l2.countP p := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact absurd ((heq b).mpr (List.Mem.head _)) (by simp)
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp (List.Mem.head _)
    rw [List.countP_cons, countP_filter_ne h2 ha2 p]
    have hmem : ∀ x, x ∈ as ↔ x ∈ l2.filter (fun y => y != a) := by
      intro x; rw [List.mem_filter, bne_iff_ne, ne_eq]; constructor
      · intro hx; refine ⟨(heq x).mp (List.Mem.tail _ hx), fun hxa => h1.1 (by rwa [← hxa])⟩
      · intro ⟨hx2, hne⟩; cases (heq x).mpr hx2 with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    rw [ih h1.2 (h2.filter _) hmem]; omega

private theorem flatWires_nodup {m : Nat} {bs : List (Fin m → Nat)}
    (hinj : ∀ B ∈ bs, ∀ i j : Fin m, B i = B j → i = j)
    (hpw : bs.Pairwise (fun B1 B2 => ∀ i j : Fin m, B1 i ≠ B2 j)) :
    (bs.flatMap fun B => (List.finRange m).map B).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons B rest ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.Pairwise.map B (fun a b hne h => hne (hinj B (List.Mem.head _) a b h)) (List.nodup_finRange m),
      ih (fun B' hB' => hinj B' (List.Mem.tail _ hB')) hpw.2, ?_⟩
    intro x hx1 y hy2 hxy; subst hxy
    rw [List.mem_map] at hx1; rcases hx1 with ⟨i, _, rfl⟩
    rw [List.mem_flatMap] at hy2; rcases hy2 with ⟨B', hB', hmem⟩
    rw [List.mem_map] at hmem; rcases hmem with ⟨j, _, hj⟩
    exact hpw.1 B' hB' i j hj.symm

private theorem countP_partition {r m : Nat} {bs : List (Fin m → Nat)}
    (hinj : ∀ B ∈ bs, ∀ i j : Fin m, B i = B j → i = j)
    (hpw : bs.Pairwise (fun B1 B2 => ∀ i j : Fin m, B1 i ≠ B2 j))
    (hbound : ∀ B ∈ bs, ∀ i : Fin m, B i < r)
    (hcov : ∀ w < r, ∃ B ∈ bs, ∃ i : Fin m, B i = w) (p : Nat → Bool) :
    (List.range r).countP p = (bs.map fun B => (List.finRange m).countP fun i => p (B i)).sum := by
  have hmem : ∀ w, w ∈ List.range r ↔ w ∈ bs.flatMap (fun B => (List.finRange m).map B) := by
    intro w; rw [List.mem_range, List.mem_flatMap]; constructor
    · intro hw; obtain ⟨B, hB, i, hi⟩ := hcov w hw
      exact ⟨B, hB, List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩⟩
    · intro ⟨B, hB, hwi⟩; rw [List.mem_map] at hwi; rcases hwi with ⟨i, _, rfl⟩; exact hbound B hB i
  rw [countP_eq_of_nodup_mem List.nodup_range (flatWires_nodup hinj hpw) hmem p]
  have hflat : ∀ l : List (Fin m → Nat),
      (l.flatMap fun B => (List.finRange m).map B).countP p =
      (l.map fun B => (List.finRange m).countP fun i => p (B i)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons B rest ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.map_cons, List.sum_cons, ih]; rfl
  exact hflat bs

private theorem exists_majority_template {m : Nat} {bs : List (Fin m → Nat)}
    (hpw : bs.Pairwise (fun B1 B2 => ∀ i j : Fin m, B1 i ≠ B2 j)) (u : Nat → Bool) :
    ∃ w ∈ allTemplates m bs, ∀ B ∈ bs, ∀ i : Fin m, w (B i) = decide (m < 2 * blockOnes m B u) := by
  induction bs with
  | nil => exact ⟨fun _ => false, List.Mem.head _, fun _ h => by cases h⟩
  | cons B rest ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨w', hw'_mem, hw'_spec⟩ := ih hpw.2
    let bit := decide (m < 2 * blockOnes m B u)
    let w : Nat → Bool := fun x => if inBlock B x then bit else w' x
    have hw_mem : w ∈ allTemplates m (B :: rest) := by
      unfold allTemplates
      cases hbit : bit
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨w', hw'_mem, by funext x; simp [w, hbit]⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨w', hw'_mem, by funext x; simp [w, hbit]⟩)
    refine ⟨w, hw_mem, fun B' hB' i => ?_⟩
    cases hB' with
    | head =>
      have hin : inBlock B (B i) = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, beq_self_eq_true _⟩
      simp [w, hin, bit]
    | tail _ hmem =>
      have hout : inBlock B (B' i) = false := by
        cases hb : inBlock B (B' i)
        · rfl
        · rcases List.any_eq_true.mp hb with ⟨j, _, hj⟩
          exact absurd (eq_of_beq hj) (hpw.1 B' hmem j i)
      simp [w, hout, hw'_spec B' hmem i]

private theorem block_majority_disagree {m : Nat} (B : Fin m → Nat) (u : Nat → Bool) :
    (List.finRange m).countP (fun i => u (B i) != decide (m < 2 * blockOnes m B u)) =
      min (blockOnes m B u) (m - blockOnes m B u) := by
  have htot : (List.finRange m).countP (fun i => !u (B i)) + (List.finRange m).countP (fun i => u (B i)) = m := by
    have : ∀ l : List (Fin m), l.countP (fun i => !u (B i)) + l.countP (fun i => u (B i)) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => simp only [List.countP_cons, List.length_cons]; cases u (B a) <;> simp <;> omega
    simpa [List.length_finRange] using this (List.finRange m)
  have hbo : blockOnes m B u = (List.finRange m).countP (fun i => u (B i)) := rfl
  have hm : ∀ a b : Nat, min a b = if a ≤ b then a else b := fun _ _ => rfl
  rw [hm]
  by_cases hmaj : m < 2 * blockOnes m B u
  · simp only [hmaj, decide_true, Bool.bne_true, show ¬(blockOnes m B u ≤ m - blockOnes m B u) by omega, ↓reduceIte]
    omega
  · simp only [hmaj, decide_false, Bool.bne_false, show blockOnes m B u ≤ m - blockOnes m B u by omega, ↓reduceIte]; rfl

/-- **Depth-1 Image-Collision Binary-Image Compression Network:**
    For every `R ≥ 400`, a standard comparator network on `r = 2^D * 2^(6R)` wires
    (`D = ⌈154(R + 32) / 15⌉`) of size `D * (r / 2)` with `2^D` disjoint `2^(6R)`-element
    output blocks whose total minority count is at most `r / 2^(R + 18)` on every binary input. -/
theorem exists_image_collision_compression_net {R : Nat} (hR : 400 ≤ R) :
    let D := depthIC R
    let m := blockSizeIC R
    let r := wiresIC R
    ∃ (net : List (Nat × Nat)) (blocks : List (Fin m → Nat)),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < r) ∧
      net.length = D * (r / 2) ∧
      blocks.length = 2 ^ D ∧
      (∀ B ∈ blocks, ∀ i : Fin m, B i < r) ∧
      (∀ B ∈ blocks, ∀ i j : Fin m, B i = B j → i = j) ∧
      blocks.Pairwise (fun B1 B2 => ∀ i j : Fin m, B1 i ≠ B2 j) ∧
      (∀ w < r, ∃ B ∈ blocks, ∃ i : Fin m, B i = w) ∧
      ∀ v : Nat → Bool, 2 ^ (R + 18) * sumBlockMinority m blocks (applyCEs net v) ≤ r := by
  let D := depthIC R; let r := wiresIC R
  have hD_lt : D < 12 * R := by dsimp only [D, depthIC]; omega
  obtain ⟨T, hT, hok⟩ := exists_good_tree_ic (R := R) (D := D) (by omega) hD_lt
  let W : Fin (width D (2 ^ (6 * R))) → Nat := fun i => i.val
  have hW_inj : ∀ i j : Fin (width D (2 ^ (6 * R))), W i = W j → i = j := fun _ _ h => Fin.ext h
  have hwr : width D (2 ^ (6 * R)) = r := width_eq D (2 ^ (6 * R))
  have hr_even : 2 * (r / 2) = r := by
    have hD_pos : 1 ≤ D := by dsimp only [D, depthIC]; omega
    have h2D : 2 ∣ 2 ^ D := by rw [show D = (D - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    exact Nat.mul_div_cancel' (Nat.dvd_trans h2D (Nat.dvd_mul_right _ _))
  have hlen : (compileTree T W).length = D * (r / 2) := by
    have h2 := compileTree_length_mul2 T W
    rw [hwr, ← hr_even] at h2
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [h2]; simp only [Nat.mul_left_comm])
  have ⟨hb_inj, hb_pw, hb_cov⟩ := leafBlocks_partition hT hW_inj
  refine ⟨compileTree T W, leafBlocks T W, ?_, hlen, leafBlocks_length T W, ?_, hb_inj, hb_pw, ?_, ?_⟩
  · intro g hg
    obtain ⟨hlt, _, ⟨j, hj⟩⟩ := compileTree_gates_valid hT hW_inj g hg
    exact ⟨hlt, by rw [← hj]; dsimp [W]; have := j.isLt; omega⟩
  · intro B hB i
    obtain ⟨j, hj⟩ := leafBlocks_wires_in_range hT W B hB i
    rw [← hj]; dsimp [W]; have := j.isLt; omega
  · intro w hw
    obtain ⟨B, hB, j, hj⟩ := hb_cov ⟨w, by omega⟩
    exact ⟨B, hB, j, hj⟩
  · intro v
    change 2 ^ (R + 18) * sumBlockMinority (2 ^ (6 * R)) (leafBlocks T W) (applyCEs (compileTree T W) v) ≤ r
    rw [compileTree_minority hT hW_inj v, ← hwr]
    exact totalLeafMinority_bound_ic hR hT hok (v ∘ W)

/-- **Depth-1 Image-Collision `Δ`-Cover:** Explicit cover of `2^(2^D)` template words with
    `(2^D) • ln 2 ≤ r / 2^(R + 14)` and directed disagreement radius `r / 2^(R + 18)`. -/
theorem exists_image_collision_delta_cover {R : Nat} (hR : 400 ≤ R) :
    let D := depthIC R
    let r := wiresIC R
    ∃ (net : List (Nat × Nat)) (templates : List (Nat → Bool)),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < r) ∧
      net.length = D * (r / 2) ∧
      templates.length = 2 ^ (2 ^ D) ∧
      ((2 ^ D : Nat) : Rat) • ln 2 ≤ QReal.ofRat ((r : Rat) / ((2 ^ (R + 14) : Nat) : Rat)) ∧
      ∀ v : Nat → Bool, ∃ w ∈ templates, 2 ^ (R + 18) * deltaDisagree r (applyCEs net v) w ≤ r := by
  let D := depthIC R; let m := blockSizeIC R; let r := wiresIC R
  obtain ⟨net, blocks, hgates, hlen, hblen, hbound, hbinj, hbpw, hbcov, hmin⟩ :=
    exists_image_collision_compression_net hR
  refine ⟨net, allTemplates m blocks, hgates, hlen, by rw [allTemplates_length, hblen], ?_, ?_⟩
  · have hln2 : ln 2 ≤ QReal.ofRat 1 := by
      have := ln_le_sub_one (by grind : (0 : Rat) < 2)
      rwa [show (2 : Rat) - 1 = 1 by grind] at this
    have h1 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ D)) hln2
    rw [← SubtreeBudgetLog.qreal_ofRat_mul, Rat.mul_one] at h1
    refine QReal.le_trans h1 (QReal.ofRat_le_ofRat.mpr ?_)
    have hden : (0 : Rat) < ((2 ^ (R + 14) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    rw [rat_le_div_iff hden, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (by
      change 2 ^ D * 2 ^ (R + 14) ≤ 2 ^ D * 2 ^ (6 * R)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro v
    obtain ⟨w, hw_mem, hw_spec⟩ := exists_majority_template hbpw (applyCEs net v)
    refine ⟨w, hw_mem, ?_⟩
    have hham : hammingDist r (applyCEs net v) w = sumBlockMinority m blocks (applyCEs net v) := by
      unfold hammingDist sumBlockMinority
      rw [countP_partition hbinj hbpw hbound hbcov]
      congr 1; apply List.map_congr_left; intro B hB
      have hcp : (List.finRange m).countP (fun i => applyCEs net v (B i) != w (B i)) =
          (List.finRange m).countP (fun i => applyCEs net v (B i) != decide (m < 2 * blockOnes m B (applyCEs net v))) := by
        apply List.countP_congr; intro i _; rw [hw_spec B hB i]
      rw [hcp, block_majority_disagree]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (deltaDisagree_le_hammingDist r _ w) (Nat.le_of_eq hham))) (hmin v)

end ImageCollision

end
