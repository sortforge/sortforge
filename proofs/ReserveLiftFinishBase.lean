module

public import ReserveLiftStripMerge

/-!
# `ReserveLiftFinishBase`: Subsequence Error and Two-Sweep Block Merger

Pure core Lean 4.35.0: `cutError_subseq_le`, `isSorted_of_block_zeros`, and `twoMergeSweep`.
-/

@[expose] public section

namespace ReserveLiftFinish

open SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow ReserveLiftCover ReserveLiftOddEven ReserveLiftStripMerge

/-! ### Section 1: Subsequence Deletion & Block-Zero Global Sortedness -/

private theorem nodup_sub_len : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hs => by
    rw [List.nodup_cons] at hnd; have ha : a ∈ l2 := hs a (List.Mem.head _)
    have hlt : (l2.filter (· != a)).length < l2.length := by
      clear hnd hs; induction l2 with
      | nil => cases ha
      | cons b bs ih =>
        simp only [List.filter_cons]; by_cases hba : b = a
        · subst hba; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have := List.length_filter_le (· != b) bs; simp; omega
        · simp only [bne_iff_ne.mpr hba, ↓reduceIte, List.length_cons]
          cases ha with | head => exact absurd rfl hba | tail _ h => have := ih h; omega
    have hrec := nodup_sub_len as (l2.filter (· != a)) hnd.2 fun x hx =>
      List.mem_filter.mpr ⟨hs x (List.Mem.tail _ hx), bne_iff_ne.mpr fun hxa => hnd.1 (by rwa [← hxa])⟩
    simp only [List.length_cons]; omega

private theorem countP_inj_le {K M : Nat} {f : Nat → Nat}
    (hinj : ∀ i j, i < K → j < K → f i = f j → i = j) (hbd : ∀ i, i < K → f i < M) (p : Nat → Bool) :
    (List.range K).countP (fun i => p (f i)) ≤ (List.range M).countP p := by
  have hnd : (((List.range K).filter (fun i => p (f i))).map f).Nodup := by
    suffices ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < K) → (l.map f).Nodup from
      this _ (List.nodup_range.filter _) (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1)
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hnd hall; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hall x (List.Mem.tail _ hx))⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have := hinj b a (hall b (List.Mem.tail _ hb)) (hall a (List.Mem.head _)) hba; subst this; exact hnd.1 hb
  have h1 := nodup_sub_len _ _ hnd fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; rcases List.mem_filter.mp hi with ⟨hir, hpi⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hbd i (List.mem_range.mp hir)), hpi⟩
  rwa [List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at h1

theorem cutError_subseq_le {K M : Nat} {f : Nat → Nat}
    (hmono : ∀ i j, i < j → j < K → f i < f j) (hbd : ∀ i, i < K → f i < M) (u : Nat → Bool) :
    cutError K (fun i => u (f i)) ≤ cutError M u := by
  let zK := countZerosRange 0 K (fun i => u (f i))
  have hzK : zK ≤ K := countZerosRange_le 0 K _
  by_cases h0 : zK = 0
  · unfold cutError; change countOnesRange 0 zK _ ≤ _; rw [h0]; exact Nat.zero_le _
  · by_cases hK : zK = K
    · rw [cutError_eq_suffix_zeros]; change countZerosRange zK (K - zK) _ ≤ _; rw [hK, Nat.sub_self]; exact Nat.zero_le _
    · let c := f zK; have hcM : c < M := hbd zK (by omega)
      have hinj : ∀ a b, a < K → b < K → f a = f b → a = b := fun a b ha hb heq =>
        Classical.byContradiction fun hne => by
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have := hmono a b h hb; omega
          · have := hmono b a h ha; omega
      have hge : ∀ i, i < K - zK → c ≤ f (zK + i) := fun i hi => by
        by_cases hi0 : i = 0; · subst hi0; simp [c]
        · exact Nat.le_of_lt (hmono zK (zK + i) (by omega) (by omega))
      have hpre : cutError K (fun i => u (f i)) ≤ countOnesRange 0 c u := by
        unfold cutError; change countOnesRange 0 zK (fun i => u (f i)) ≤ countOnesRange 0 c u
        rw [countOnesRange_zero_eq_countP, countOnesRange_zero_eq_countP]
        exact countP_inj_le (K := zK) (M := c) (fun i j hi hj => hinj i j (by omega) (by omega))
          (fun i hi => hmono i zK hi (by omega)) u
      have hsuf : cutError K (fun i => u (f i)) ≤ countZerosRange c (M - c) u := by
        rw [cutError_eq_suffix_zeros]; change countZerosRange zK (K - zK) _ ≤ countZerosRange c (M - c) u
        rw [countZerosRange_eq_countP, countZerosRange_eq_countP]
        have h1 := countP_inj_le (K := K - zK) (M := M - c) (f := fun i => f (zK + i) - c)
          (fun i j hi hj heq => by
            have := hge i hi; have := hge j hj; have := hinj (zK + i) (zK + j) (by omega) (by omega) (by omega); omega)
          (fun i hi => by have := hbd (zK + i) (by omega); omega) (fun t => !u (c + t))
        refine Nat.le_trans (Nat.le_of_eq ?_) h1
        apply List.countP_congr; intro i hi; have := hge i (List.mem_range.mp hi)
        rw [show c + (f (zK + i) - c) = f (zK + i) by omega]
      exact Nat.le_trans (Nat.le_min.mpr ⟨hpre, hsuf⟩) (min_prefix_suffix_le_cutError (Nat.le_of_lt hcM) u)

theorem isSorted_of_block_zeros {numBlocks A z : Nat} {u : Nat → Bool}
    (hblk : ∀ j, j < numBlocks → IsSorted A (fun i => u (j * A + i)))
    (hcnt : ∀ j, j < numBlocks → countZerosRange (j * A) A u = (z - j * A) - (z - (j + 1) * A)) :
    IsSorted (numBlocks * A) u := by
  apply isSorted_of_decide (z := z); intro w hw
  have hApos : 0 < A := Nat.pos_of_ne_zero fun h => by subst h; simp at hw
  let j := w / A; let r := w % A
  have hj : j < numBlocks := (Nat.div_lt_iff_lt_mul hApos).mpr hw
  have hr : r < A := Nat.mod_lt w hApos
  have hw_eq : w = j * A + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod w A).symm
  have heq : countZerosRange 0 A (fun i => u (j * A + i)) = countZerosRange (j * A) A u :=
    sumFin_congr fun _ _ => by rw [Nat.zero_add]
  rw [hw_eq, isSorted_eq_decide (hblk j hj) r hr, heq, hcnt j hj]
  have hja : (j + 1) * A = j * A + A := by rw [Nat.add_one_mul]
  by_cases h : z ≤ j * A + r <;> simp [h, show ((z - j * A) - (z - (j + 1) * A) ≤ r) ↔ (z ≤ j * A + r) by omega]

/-! ### Section 2: General Two-Sweep Block Merger `twoMergeSweep` -/

def fwdMergeSweep (A : Nat) (M_merge : List (Nat × Nat)) : Nat → List (Nat × Nat)
  | 0 => [] | 1 => []
  | k + 2 => fwdMergeSweep A M_merge (k + 1) ++ shiftNet (k * A) M_merge
def bwdMergeSweep (A : Nat) (M_merge : List (Nat × Nat)) (numBlocks : Nat) : List (Nat × Nat) :=
  revNet (numBlocks * A) (fwdMergeSweep A M_merge numBlocks)
def twoMergeSweep (A : Nat) (M_merge : List (Nat × Nat)) (numBlocks : Nat) : List (Nat × Nat) :=
  fwdMergeSweep A M_merge numBlocks ++ bwdMergeSweep A M_merge numBlocks

theorem fwdMergeSweep_length (A : Nat) (M_merge : List (Nat × Nat)) :
    ∀ numBlocks, (fwdMergeSweep A M_merge numBlocks).length = (numBlocks - 1) * M_merge.length
  | 0 => by simp [fwdMergeSweep]
  | 1 => by simp [fwdMergeSweep]
  | k + 2 => by
    rw [fwdMergeSweep, List.length_append, shiftNet_length, fwdMergeSweep_length A M_merge (k + 1)]
    rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, Nat.add_one_mul]

theorem twoMergeSweep_length (A : Nat) (M_merge : List (Nat × Nat)) (numBlocks : Nat) :
    (twoMergeSweep A M_merge numBlocks).length = 2 * ((numBlocks - 1) * M_merge.length) := by
  rw [twoMergeSweep, bwdMergeSweep, List.length_append, revNet_length, fwdMergeSweep_length]; omega

theorem fwdMergeSweep_valid {A : Nat} {M_merge : List (Nat × Nat)}
    (hval : ∀ g ∈ M_merge, g.1 < g.2 ∧ g.2 < 2 * A) :
    ∀ numBlocks, ∀ g ∈ fwdMergeSweep A M_merge numBlocks, g.1 < g.2 ∧ g.2 < numBlocks * A
  | 0, _, hg => by cases hg
  | 1, _, hg => by cases hg
  | k + 2, g, hg => by
    rw [fwdMergeSweep, List.mem_append] at hg; rcases hg with h | h
    · have := fwdMergeSweep_valid hval (k + 1) g h
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.mul_le_mul_right A (by omega))⟩
    · rw [shiftNet, List.mem_map] at h; rcases h with ⟨g', hg', rfl⟩
      have := hval g' hg'; rw [show (k + 2) * A = k * A + 2 * A by rw [Nat.add_mul]]; exact ⟨by omega, by omega⟩

theorem twoMergeSweep_valid {A : Nat} {M_merge : List (Nat × Nat)}
    (hval : ∀ g ∈ M_merge, g.1 < g.2 ∧ g.2 < 2 * A) (numBlocks : Nat) :
    ∀ g ∈ twoMergeSweep A M_merge numBlocks, g.1 < g.2 ∧ g.2 < numBlocks * A := fun g hg => by
  rw [twoMergeSweep, List.mem_append] at hg
  exact hg.elim (fwdMergeSweep_valid hval numBlocks g) (revNet_valid (fwdMergeSweep_valid hval numBlocks) g)

private theorem countOnesRange_sorted_firstHalf {A : Nat} {w : Nat → Bool} (hs : IsSorted (2 * A) w) :
    countOnesRange 0 A w = countOnesRange 0 (2 * A) w - A := by
  let z := countZerosRange 0 (2 * A) w; have hz : z ≤ 2 * A := countZerosRange_le 0 (2 * A) w
  have haddA := countOnesRange_add_zeros 0 A w; have hadd2 := countOnesRange_add_zeros 0 (2 * A) w
  have hzA : countZerosRange 0 A w = min z A := by
    have hcon := countZerosRange_congr (start := 0) (len := A) (u := w) (v := fun i => decide (min z A ≤ i))
      fun i hi => by
        rw [Nat.zero_add, isSorted_eq_decide hs i (by omega)]; change decide (z ≤ i) = decide (min z A ≤ i)
        by_cases h : z ≤ i <;> simp [h, show (min z A ≤ i) ↔ (z ≤ i) by omega]
    rw [hcon, countZerosRange_decide A (min z A) (Nat.min_le_right _ _)]
  omega

private theorem fwdMergeSweep_step_ones {A k : Nat} {u0 u v : Nat → Bool}
    (h2s : IsSorted (2 * A) (fun i => u (k * A + i)))
    (hcons2 : countOnesRange (k * A) (2 * A) u = countOnesRange (k * A) (2 * A) u0)
    (hlk : countOnesRange 0 (k * A) u = countOnesRange 0 (k * A) u0)
    (htop : countOnesRange ((k + 1) * A) A u0 = countOnesRange ((k + 1) * A) A v)
    (hk_inv : countOnesRange 0 (k * A) u0 = countOnesRange 0 ((k + 1) * A) v - A)
    (hk1_eq : countOnesRange 0 ((k + 1) * A) u0 = countOnesRange 0 ((k + 1) * A) v) :
    countOnesRange 0 ((k + 1) * A) u = countOnesRange 0 ((k + 2) * A) v - A := by
  have hsp_u := countOnesRange_split 0 (k * A) A u; rw [Nat.zero_add, show k * A + A = (k + 1) * A by grind] at hsp_u
  have hsp_u0 := countOnesRange_split 0 (k * A) (2 * A) u0; rw [Nat.zero_add, show k * A + 2 * A = (k + 2) * A by grind] at hsp_u0
  have hsp_v := countOnesRange_split 0 ((k + 1) * A) A v; rw [Nat.zero_add, show (k + 1) * A + A = (k + 2) * A by grind] at hsp_v
  have hsp_u0b := countOnesRange_split 0 ((k + 1) * A) A u0; rw [Nat.zero_add, show (k + 1) * A + A = (k + 2) * A by grind] at hsp_u0b
  have hka := countOnesRange_split 0 (k * A) A u0; rw [Nat.zero_add, show k * A + A = (k + 1) * A by grind] at hka
  have hfh : countOnesRange (k * A) A u = countOnesRange (k * A) (2 * A) u - A := by
    have h := countOnesRange_sorted_firstHalf h2s
    have hL : countOnesRange 0 A (fun i => u (k * A + i)) = countOnesRange (k * A) A u := sumFin_congr fun _ _ => by rw [Nat.zero_add]
    have hR : countOnesRange 0 (2 * A) (fun i => u (k * A + i)) = countOnesRange (k * A) (2 * A) u := sumFin_congr fun _ _ => by rw [Nat.zero_add]
    omega
  omega

private theorem fwdMergeSweep_inv {A : Nat} {M_merge : List (Nat × Nat)}
    (hval : ∀ g ∈ M_merge, g.1 < g.2 ∧ g.2 < 2 * A)
    (hsort : ∀ u : Nat → Bool, IsSorted A u → IsSorted A (fun i => u (A + i)) → IsSorted (2 * A) (applyCEs M_merge u)) :
    ∀ numBlocks (v : Nat → Bool), (∀ j, j < numBlocks → IsSorted A (fun i => v (j * A + i))) →
      let u := applyCEs (fwdMergeSweep A M_merge numBlocks) v
      (∀ j, j < numBlocks → IsSorted A (fun i => u (j * A + i))) ∧
      (∀ j, j < numBlocks → countOnesRange 0 (j * A) u = countOnesRange 0 ((j + 1) * A) v - A) ∧
      countOnesRange 0 (numBlocks * A) u = countOnesRange 0 (numBlocks * A) v ∧
      (∀ w, numBlocks * A ≤ w → u w = v w)
  | 0, _, _ => ⟨fun _ h => by omega, fun _ h => by omega, rfl, fun _ _ => rfl⟩
  | 1, v, hblk => ⟨hblk, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; have := countOnesRange_le 0 A v
      simp only [fwdMergeSweep, applyCEs, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      change 0 = countOnesRange 0 A v - A; omega, rfl, fun _ _ => rfl⟩
  | k + 2, v, hblk => by
    have hih := fwdMergeSweep_inv hval hsort (k + 1) v (fun j hj => hblk j (by omega))
    dsimp only; rw [fwdMergeSweep, applyCEs_append]
    let u0 := applyCEs (fwdMergeSweep A M_merge (k + 1)) v
    let u := applyCEs (shiftNet (k * A) M_merge) u0
    change (∀ j, j < k + 2 → IsSorted A (fun i => u (j * A + i))) ∧
      (∀ j, j < k + 2 → countOnesRange 0 (j * A) u = countOnesRange 0 ((j + 1) * A) v - A) ∧
      countOnesRange 0 ((k + 2) * A) u = countOnesRange 0 ((k + 2) * A) v ∧
      (∀ w, (k + 2) * A ≤ w → u w = v w)
    have hfr_lo : ∀ w, w < k * A → u w = u0 w := fun w hw =>
      applyCEs_frame _ _ w fun g hg => by rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; omega
    have hfr_hi : ∀ w, (k + 2) * A ≤ w → u w = u0 w := fun w hw =>
      applyCEs_frame _ _ w fun g hg => by rw [shiftNet, List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩; have := hval g' hg'; grind
    have hblk_k1 : IsSorted A (fun i => u0 ((k + 1) * A + i)) := fun i j hij hj hi => by
      dsimp only [u0] at hi ⊢; rw [hih.2.2.2 _ (by omega)] at hi ⊢; exact hblk (k + 1) (by omega) i j hij hj hi
    have h2s : IsSorted (2 * A) (fun i => u (k * A + i)) := by
      have hsh : ∀ i, u (k * A + i) = applyCEs M_merge (fun t => u0 (k * A + t)) i := fun i => applyCEs_shiftNet _ _ _ _
      have hs1 : IsSorted A (fun t => u0 (k * A + (A + t))) := by simpa [Nat.add_one_mul, Nat.add_assoc] using hblk_k1
      intro i j hij hj hi; dsimp only at hi ⊢; rw [hsh j]; rw [hsh i] at hi
      exact hsort (fun t => u0 (k * A + t)) (hih.1 k (by omega)) hs1 i j hij hj hi
    have hcons2 : countOnesRange (k * A) (2 * A) u = countOnesRange (k * A) (2 * A) u0 := by
      have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := 2 * A)
        (fun g hg => by have := hval g hg; omega) (fun t => u0 (k * A + t))
      have hL : countOnesRange 0 (2 * A) (applyCEs M_merge (fun t => u0 (k * A + t))) = countOnesRange (k * A) (2 * A) u :=
        sumFin_congr fun _ _ => by rw [Nat.zero_add, ← applyCEs_shiftNet]
      have hR : countOnesRange 0 (2 * A) (fun t => u0 (k * A + t)) = countOnesRange (k * A) (2 * A) u0 :=
        sumFin_congr fun _ _ => by rw [Nat.zero_add]
      omega
    have hlo_c : ∀ j, j ≤ k → countOnesRange 0 (j * A) u = countOnesRange 0 (j * A) u0 := fun j hj =>
      countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hfr_lo i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right A hj))
    have htop : countOnesRange ((k + 1) * A) A u0 = countOnesRange ((k + 1) * A) A v :=
      countOnesRange_congr fun _ _ => hih.2.2.2 _ (by omega)
    have htot_eq : countOnesRange 0 ((k + 2) * A) u = countOnesRange 0 ((k + 2) * A) v := by
      have hsp1 := countOnesRange_split 0 (k * A) (2 * A) u; rw [Nat.zero_add, show k * A + 2 * A = (k + 2) * A by grind] at hsp1
      have hsp2 := countOnesRange_split 0 (k * A) (2 * A) u0; rw [Nat.zero_add, show k * A + 2 * A = (k + 2) * A by grind] at hsp2
      have hsp3 := countOnesRange_split 0 ((k + 1) * A) A u0; rw [Nat.zero_add, show (k + 1) * A + A = (k + 2) * A by grind] at hsp3
      have hsp4 := countOnesRange_split 0 ((k + 1) * A) A v; rw [Nat.zero_add, show (k + 1) * A + A = (k + 2) * A by grind] at hsp4
      have hlk := hlo_c k (Nat.le_refl k); have h3 : countOnesRange 0 ((k + 1) * A) u0 = countOnesRange 0 ((k + 1) * A) v := hih.2.2.1; omega
    refine ⟨fun j hj => ?_, fun j hj => ?_, htot_eq, fun w hw => by
      rw [hfr_hi w hw]; exact hih.2.2.2 w (by have := Nat.mul_le_mul_right A (show k + 1 ≤ k + 2 by omega); omega)⟩
    · by_cases hjk : j < k
      · intro a b hab hb ha; dsimp only at ha ⊢
        have hlt : ∀ t, t < A → j * A + t < k * A := fun t ht => by
          have := Nat.mul_le_mul_right A (show j + 1 ≤ k by omega); rw [Nat.add_one_mul] at this; omega
        rw [hfr_lo _ (hlt b hb)]; rw [hfr_lo _ (hlt a (by omega))] at ha; exact hih.1 j (by omega) a b hab hb ha
      · by_cases hje : j = k
        · subst hje; intro a b hab hb ha; exact h2s a b hab (by omega) ha
        · have hj1 : j = k + 1 := by omega
          subst hj1; intro a b hab hb ha; dsimp only at ha ⊢
          have h1 : ∀ t, (k + 1) * A + t = k * A + (A + t) := fun t => by grind
          rw [h1 b]; rw [h1 a] at ha; exact h2s (A + a) (A + b) (by omega) (by omega) ha
    · by_cases hjk : j ≤ k
      · rw [hlo_c j hjk]; exact hih.2.1 j (by omega)
      · have hj1 : j = k + 1 := by omega
        subst hj1; exact fwdMergeSweep_step_ones h2s hcons2 (hlo_c k (Nat.le_refl k)) htop (hih.2.1 k (by omega)) hih.2.2.1

private theorem revVec_blk_sorted {numBlocks A : Nat} {u : Nat → Bool}
    (hblk : ∀ j, j < numBlocks → IsSorted A (fun i => u (j * A + i))) :
    ∀ j, j < numBlocks → IsSorted A (fun i => revVec (numBlocks * A) u (j * A + i)) := fun j hj a b hab hb ha => by
  unfold revVec at ha ⊢; simp only [Bool.not_eq_true'] at ha ⊢
  have hidx : ∀ t, t < A → numBlocks * A - 1 - (j * A + t) = (numBlocks - 1 - j) * A + (A - 1 - t) := fun t ht => by
    have h1 : (numBlocks - 1 - j) * A + j * A + A = numBlocks * A := by rw [← Nat.add_mul, ← Nat.add_one_mul]; congr 1; omega
    omega
  cases hv : u (numBlocks * A - 1 - (j * A + b))
  · rfl
  · rw [hidx b hb] at hv
    have hs := hblk (numBlocks - 1 - j) (by omega) (A - 1 - b) (A - 1 - a) (by omega) (by omega) hv
    dsimp only at hs; rw [← hidx a (by omega)] at hs; rw [ha] at hs; cases hs

private theorem twoMergeSweep_suffix_zeros {A numBlocks : Nat} {v u1 u2 : Nat → Bool}
    (herr : cutError (numBlocks * A) v ≤ A)
    (hz1 : countZerosRange 0 (numBlocks * A) u1 = countZerosRange 0 (numBlocks * A) v)
    (hz2 : countZerosRange 0 (numBlocks * A) u2 = countZerosRange 0 (numBlocks * A) v)
    (hp1 : ∀ j, j < numBlocks → countOnesRange 0 (j * A) u1 = countOnesRange 0 ((j + 1) * A) v - A)
    (hs2 : ∀ j, 1 ≤ j → j ≤ numBlocks → countZerosRange (j * A) (numBlocks * A - j * A) u2 =
      countZerosRange ((j - 1) * A) (numBlocks * A - (j - 1) * A) u1 - A) :
    ∀ j, j ≤ numBlocks → countZerosRange (j * A) (numBlocks * A - j * A) u2 =
      countZerosRange 0 (numBlocks * A) v - j * A := by
  let M := numBlocks * A; let z := countZerosRange 0 M v; intro j hj
  by_cases hj0 : j = 0
  · subst hj0; simpa [M, z] using hz2
  · rw [hs2 j (by omega) hj]
    have hja_le : j * A ≤ M := Nat.mul_le_mul_right A hj
    have hbal_u1 : countZerosRange ((j - 1) * A) (M - (j - 1) * A) u1 + (j - 1) * A = z + countOnesRange 0 ((j - 1) * A) u1 := by
      have h1 := countZerosRange_split 0 ((j - 1) * A) (M - (j - 1) * A) u1
      have h2 := countOnesRange_add_zeros 0 ((j - 1) * A) u1
      rw [Nat.zero_add, Nat.add_sub_of_le (Nat.mul_le_mul_right A (by omega))] at h1; dsimp only [M, z] at h1 h2 ⊢; omega
    have hpf := hp1 (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at hpf
    have hsubA : (j - 1) * A + A = j * A := by rw [← Nat.add_one_mul, show j - 1 + 1 = j by omega]
    by_cases hjz : j * A ≤ z
    · have hPj : countOnesRange 0 (j * A) v ≤ A := by
        have hsp := countOnesRange_split 0 (j * A) (z - j * A) v
        rw [Nat.add_sub_of_le hjz] at hsp; unfold cutError at herr; dsimp only [M, z] at hsp herr ⊢; omega
      dsimp only [M, z] at hbal_u1 ⊢; omega
    · have hSj : countZerosRange (j * A) (M - j * A) v ≤ A := by
        have hsp := countZerosRange_split z (j * A - z) (M - j * A) v
        rw [show j * A - z + (M - j * A) = M - z by omega, show z + (j * A - z) = j * A by omega] at hsp
        rw [cutError_eq_suffix_zeros] at herr; dsimp only [M, z] at hsp herr ⊢; omega
      have hbal_v : countZerosRange (j * A) (M - j * A) v + j * A = z + countOnesRange 0 (j * A) v := by
        have h1 := countZerosRange_split 0 (j * A) (M - j * A) v; have h2 := countOnesRange_add_zeros 0 (j * A) v
        rw [Nat.zero_add, Nat.add_sub_of_le hja_le] at h1; dsimp only [M, z] at h1 h2 ⊢; omega
      dsimp only [M, z] at hbal_u1 hbal_v hSj ⊢; omega

theorem twoMergeSweep_sorts {A : Nat} {M_merge : List (Nat × Nat)}
    (hval : ∀ g ∈ M_merge, g.1 < g.2 ∧ g.2 < 2 * A)
    (hsort : ∀ u : Nat → Bool, IsSorted A u → IsSorted A (fun i => u (A + i)) → IsSorted (2 * A) (applyCEs M_merge u))
    (numBlocks : Nat) (v : Nat → Bool)
    (hblk : ∀ j, j < numBlocks → IsSorted A (fun i => v (j * A + i)))
    (herr : cutError (numBlocks * A) v ≤ A) :
    IsSorted (numBlocks * A) (applyCEs (twoMergeSweep A M_merge numBlocks) v) := by
  rw [twoMergeSweep, applyCEs_append]
  let M := numBlocks * A; let u1 := applyCEs (fwdMergeSweep A M_merge numBlocks) v
  let u2 := applyCEs (bwdMergeSweep A M_merge numBlocks) u1
  have hf1 := fwdMergeSweep_inv hval hsort numBlocks v hblk
  have hf2 := fwdMergeSweep_inv hval hsort numBlocks (revVec M u1) (revVec_blk_sorted hf1.1)
  have hz1 : countZerosRange 0 M u1 = countZerosRange 0 M v :=
    countZerosRange_applyCEs_conserved (N := M) (fun g hg => by have := fwdMergeSweep_valid hval numBlocks g hg; omega) v
  have hz2 : countZerosRange 0 M u2 = countZerosRange 0 M v := by
    rw [← hz1]; exact countZerosRange_applyCEs_conserved (N := M) (fun g hg => by have := revNet_valid (fwdMergeSweep_valid hval numBlocks) g hg; omega) u1
  have hblk_u2 : ∀ j, j < numBlocks → IsSorted A (fun i => u2 (j * A + i)) := fun j hj a b hab hb ha => by
    have hlt : ∀ t, t < A → j * A + t < M := fun t ht => by
      have := Nat.mul_le_mul_right A (show j + 1 ≤ numBlocks by omega); rw [Nat.add_one_mul] at this; omega
    have hrew : ∀ t, t < A → u2 (j * A + t) =
        revVec M (applyCEs (fwdMergeSweep A M_merge numBlocks) (revVec M u1)) (j * A + t) := fun t ht =>
      applyCEs_revNet (fwdMergeSweep_valid hval numBlocks) u1 _ (hlt t ht)
    dsimp only at ha ⊢; rw [hrew b hb]; rw [hrew a (by omega)] at ha; exact revVec_blk_sorted hf2.1 j hj a b hab hb ha
  have hs2 : ∀ j, 1 ≤ j → j ≤ numBlocks → countZerosRange (j * A) (M - j * A) u2 =
      countZerosRange ((j - 1) * A) (M - (j - 1) * A) u1 - A := fun j hj1 hj => by
    have hlen_le : (numBlocks - j) * A ≤ M := Nat.mul_le_mul_right A (by omega)
    have hja_le : j * A ≤ M := Nat.mul_le_mul_right A hj
    have hsub : M - j * A = (numBlocks - j) * A := by dsimp only [M]; rw [Nat.sub_mul]
    have hrev2 : countZerosRange (j * A) (M - j * A) u2 =
        countOnesRange 0 ((numBlocks - j) * A) (applyCEs (fwdMergeSweep A M_merge numBlocks) (revVec M u1)) := by
      rw [hsub, show j * A = M - (numBlocks - j) * A by omega, countZerosRange_eq_revVec hlen_le u2]
      apply countOnesRange_congr; intro i hi; rw [Nat.zero_add]; change (!u2 (M - 1 - i)) = _
      rw [show u2 (M - 1 - i) = !(applyCEs (fwdMergeSweep A M_merge numBlocks) (revVec M u1) (M - 1 - (M - 1 - i))) from
        applyCEs_revNet (fwdMergeSweep_valid hval numBlocks) u1 _ (by omega), Bool.not_not,
        show M - 1 - (M - 1 - i) = i by omega]
    have hrev1 : countOnesRange 0 ((numBlocks - j + 1) * A) (revVec M u1) =
        countZerosRange ((j - 1) * A) (M - (j - 1) * A) u1 := by
      have h1 : (numBlocks - j + 1) * A ≤ M := Nat.mul_le_mul_right A (by omega)
      have h2 : M - (numBlocks - j + 1) * A = (j - 1) * A := by dsimp only [M]; rw [← Nat.sub_mul]; congr 1; omega
      rw [show M - (j - 1) * A = (numBlocks - j + 1) * A by omega, ← h2, countZerosRange_eq_revVec h1 u1]
    rw [hrev2, hf2.2.1 (numBlocks - j) (by omega), hrev1]
  have hsuf := twoMergeSweep_suffix_zeros herr hz1 hz2 hf1.2.1 hs2
  exact isSorted_of_block_zeros (z := countZerosRange 0 M v) hblk_u2 fun j hj => by
    have hsp := countZerosRange_split (j * A) A (M - (j + 1) * A) u2
    have hja : j * A + A = (j + 1) * A := by rw [Nat.add_one_mul]
    have hle : (j + 1) * A ≤ M := Nat.mul_le_mul_right A (by omega)
    rw [hja, show A + (M - (j + 1) * A) = M - j * A by omega, hsuf j (by omega), hsuf (j + 1) (by omega)] at hsp
    dsimp only [M, u1, u2] at hsp ⊢; omega

end ReserveLiftFinish

end
