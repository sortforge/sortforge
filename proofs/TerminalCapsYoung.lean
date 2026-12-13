module

/-
  TerminalCapsYoung.lean — Complete unconditional `TerminalCaps` recursive
  `2^r × 2^r` Young-diagram merger `tcYoung r` (`r ≥ 3`) with exact Theorem 5
  gate-count recurrence `f_3 = 221`,
  `f_r = 4 f_{r-1} + (4r-2) 4^{r-1} - (66 * 2^{r-4} - 5)` (`r ≥ 4`),
  giving `f_4 = 1719, f_5 = 11357, f_6 = 67697, f_7 = 376761, f_8 = 1997513`.
-/

public import B2Pair
public import CornerLiftBand
public import CornerLiftJoin
public import CornerLiftYoung
public import GridSort
public import LeafYoung
public import PeriodicMerge
public import TerminalCapsFold

@[expose] public section

namespace TerminalCapsYoung

open B2Pair CornerLift CornerLiftCert CornerLiftYoung GridSort LeafYoung NetAlgebra PeriodicMerge PGateDisjoint TerminalCapsFold TerminalCapsLeavesCert YoungCornerSort

/-! ### 1. Full `tcJoin` & Recursive `tcYoung r` -/

def tcJoin (r : Nat) : List (Nat × Nat) :=
  if r ≤ 4 then splice 64
  else
    let s := 2 ^ (r - 4)
    sliceNet s (splice (64 * s)) ++ foldChain (r - 4) (64 * s)

def tcYoung : Nat → List (Nat × Nat)
  | 0 => [] | 1 => [] | 2 => []
  | 3 => y8Gates
  | r + 4 => mapCopies 4 (fun q a => 4 * a + q) (tcYoung (r + 3)) ++ tcJoin (r + 4)

theorem tcJoin_valid (r : Nat) (hr : 4 ≤ r) : ∀ g ∈ tcJoin r, g.1 < g.2 ∧ g.2 < 4 ^ r := by
  unfold tcJoin; split
  · next h4 =>
    have hr4 : r = 4 := by omega
    rw [hr4]
    exact splice_valid 64 (Or.inl rfl)
  · next h4 =>
    let s := 2 ^ (r - 4)
    have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ r - 4)
    have h4r : 4 * (s * (64 * s)) = 4 ^ r := by
      have h1 : 4 ^ r = 256 * 4 ^ (r - 4) := by rw [show (256 : Nat) = 4 ^ 4 by decide, ← Nat.pow_add, show 4 + (r - 4) = r by omega]
      have h2 : s * s = 4 ^ (r - 4) := by dsimp [s]; rw [← Nat.mul_pow]
      rw [Nat.mul_left_comm s 64 s, h2, ← Nat.mul_assoc, show 4 * 64 = 256 by decide, h1]
    intro g hg; rcases List.mem_append.mp hg with h1 | h2
    · unfold sliceNet at h1; rcases List.mem_flatMap.mp h1 with ⟨i, hi, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have hi' := List.mem_range.mp hi; have he' := splice_valid (64 * s) (Or.inr (by omega)) e he
      unfold sliceMap; dsimp only
      have hdiv : e.1 / 4 < e.2 / 4 ∨ (e.1 / 4 = e.2 / 4 ∧ e.1 % 4 < e.2 % 4) := by omega
      have ha_lt : i + e.2 / 4 * s < s * (64 * s) := by
        have := Nat.mul_le_mul_left s (show e.2 / 4 + 1 ≤ 64 * s by omega)
        rw [Nat.mul_succ, Nat.mul_comm s (e.2 / 4)] at this; omega
      refine ⟨?_, ?_⟩
      · rcases hdiv with hd | ⟨hd, hmod⟩
        · have := Nat.mul_le_mul_left s hd; rw [Nat.mul_succ, Nat.mul_comm s (e.1 / 4), Nat.mul_comm s (e.2 / 4)] at this
          dsimp only [s] at this ⊢; omega
        · rw [hd]; omega
      · rw [← h4r]; have := Nat.mul_le_mul_left 4 ha_lt; rw [Nat.mul_succ] at this
        dsimp only [s] at this ⊢; omega
    · rw [← h4r]; exact foldChain_valid (r - 4) (64 * s) (by omega) g h2

private theorem first_fold_pair_case (n L i A B C D : Nat) (hL : 128 ≤ L) (hi : i < 2 ^ n)
    (hQ : InQ (8 * (2 * 2 ^ n)) (2 * 2 ^ n * L) A B C D) (v1 : Nat → Bool)
    (hsp : ∀ j, j < 2 * 2 ^ n → ∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) j a) =
      YoungCornerSort.applyCEs (splice L) (quadVec (proj (2 * 2 ^ n) j A) (proj (2 * 2 ^ n) j B) (proj (2 * 2 ^ n) j C) (proj (2 * 2 ^ n) j D)) a) :
    (∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) i a) = decide (projSum (2 * 2 ^ n) i A B C D ≤ a)) ∧
    (∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a) = decide (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D ≤ a)) ∨
    ((projSum (2 * 2 ^ n) i A B C D = 6 ∧ projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 ∨
      projSum (2 * 2 ^ n) i A B C D = 4 * L - 6 ∧ projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 * L - 8) ∧
     IsNearSorted (4 * L) (projSum (2 * 2 ^ n) i A B C D) (fun a => v1 (sliceMap (2 * 2 ^ n) i a)) ∧
     ∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a) = decide (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D ≤ a)) ∨
    ((projSum (2 * 2 ^ n) i A B C D = 8 ∧ projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 6 ∨
      projSum (2 * 2 ^ n) i A B C D = 4 * L - 4 ∧ projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 * L - 6) ∧
     (∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) i a) = decide (projSum (2 * 2 ^ n) i A B C D ≤ a)) ∧
     IsNearSorted (4 * L) (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D) (fun a => v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a))) := by
  have ht1 : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
  have hsi : ∀ j, j < 2 * 2 ^ n →
      (∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) j a) = decide (projSum (2 * 2 ^ n) j A B C D ≤ a)) ∨
      ((proj (2 * 2 ^ n) j A = 2 ∧ proj (2 * 2 ^ n) j B = 2 ∧ proj (2 * 2 ^ n) j C = 2 ∧ proj (2 * 2 ^ n) j D = 0) ∧
       IsNearSorted (4 * L) 6 (fun a => v1 (sliceMap (2 * 2 ^ n) j a))) ∨
      ((proj (2 * 2 ^ n) j A = L ∧ proj (2 * 2 ^ n) j B = L - 2 ∧ proj (2 * 2 ^ n) j C = L - 2 ∧ proj (2 * 2 ^ n) j D = L - 2) ∧
       IsNearSorted (4 * L) (4 * L - 6) (fun a => v1 (sliceMap (2 * 2 ^ n) j a))) := fun j hj => by
    have hP := lemma1_round (2 * 2 ^ n) j 8 L A B C D (by omega) hj hQ
    have hspj := splice_spec_all L (Or.inr hL) _ _ _ _ hP
    by_cases h1 : proj (2 * 2 ^ n) j A = 2 ∧ proj (2 * 2 ^ n) j B = 2 ∧ proj (2 * 2 ^ n) j C = 2 ∧ proj (2 * 2 ^ n) j D = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hspj
      right; left; refine ⟨h1, Or.inr ⟨by omega, by omega, fun a ha => ?_⟩⟩
      dsimp only; rw [hsp j hj a ha, hspj a ha]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hspj
      by_cases h2 : proj (2 * 2 ^ n) j A = L ∧ proj (2 * 2 ^ n) j B = L - 2 ∧ proj (2 * 2 ^ n) j C = L - 2 ∧ proj (2 * 2 ^ n) j D = L - 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hspj
        right; right; refine ⟨h2, Or.inr ⟨by omega, by omega, fun a ha => ?_⟩⟩
        dsimp only; rw [hsp j hj a ha, hspj a ha, show 4 * L - 6 - 1 = 4 * L - 7 by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hspj
        left; intro a ha; rw [hsp j hj a ha, hspj a ha]; rfl
  rcases hsi i (by omega) with hi_ok | ⟨hi_lo, hi_ns⟩ | ⟨hi_hi, hi_ns⟩
  · rcases hsi (i + 2 ^ n) (by omega) with hj_ok | ⟨hj_lo, hj_ns⟩ | ⟨hj_hi, hj_ns⟩
    · exact Or.inl ⟨hi_ok, hj_ok⟩
    · have hp := (lemma2_partner_low (2 ^ n) (i + 2 ^ n) 8 L A B C D ht1 (by omega) hQ hj_lo.2.2.2 (by omega)).2 (by omega)
      rw [show i + 2 ^ n - 2 ^ n = i by omega] at hp
      have hs1 : projSum (2 * 2 ^ n) i A B C D = 8 := by unfold projSum; omega
      have hs2 : projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 6 := by unfold projSum; omega
      exact Or.inr (Or.inr ⟨Or.inl ⟨hs1, hs2⟩, hi_ok, by rw [hs2]; exact hj_ns⟩)
    · have hp := (lemma2_partner_high (2 ^ n) (i + 2 ^ n) 8 L A B C D ht1 (by omega) hQ hj_hi.1 (by omega)).2 (by omega)
      rw [show i + 2 ^ n - 2 ^ n = i by omega] at hp
      have hs1 : projSum (2 * 2 ^ n) i A B C D = 4 * L - 4 := by unfold projSum; omega
      have hs2 : projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 * L - 6 := by unfold projSum; omega
      exact Or.inr (Or.inr ⟨Or.inr ⟨hs1, hs2⟩, hi_ok, by rw [hs2]; exact hj_ns⟩)
  · have hp := (lemma2_partner_low (2 ^ n) i 8 L A B C D ht1 (by omega) hQ hi_lo.2.2.2 (by omega)).1 hi
    have hs1 : projSum (2 * 2 ^ n) i A B C D = 6 := by unfold projSum; omega
    have hs2 : projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 := by unfold projSum; omega
    have hj_ok : ∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a) = decide (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D ≤ a) := by
      rcases hsi (i + 2 ^ n) (by omega) with ok | ⟨hlo2, _⟩ | ⟨hhi2, _⟩
      · exact ok
      · omega
      · omega
    exact Or.inr (Or.inl ⟨Or.inl ⟨hs1, hs2⟩, by rw [hs1]; exact hi_ns, hj_ok⟩)
  · have hp := (lemma2_partner_high (2 ^ n) i 8 L A B C D ht1 (by omega) hQ hi_hi.1 (by omega)).1 hi
    have hs1 : projSum (2 * 2 ^ n) i A B C D = 4 * L - 6 := by unfold projSum; omega
    have hs2 : projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D = 4 * L - 8 := by unfold projSum; omega
    have hj_ok : ∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a) = decide (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D ≤ a) := by
      rcases hsi (i + 2 ^ n) (by omega) with ok | ⟨hlo2, _⟩ | ⟨hhi2, _⟩
      · exact ok
      · omega
      · omega
    exact Or.inr (Or.inl ⟨Or.inr ⟨hs1, hs2⟩, by rw [hs1]; exact hi_ns, hj_ok⟩)

theorem tcJoin_first_fold_sorts (n L A B C D : Nat) (hL : 128 ≤ L)
    (hQ : InQ (8 * (2 * 2 ^ n)) (2 * 2 ^ n * L) A B C D) :
    ∀ w, w < 4 * (2 * 2 ^ n * L) →
      YoungCornerSort.applyCEs (sliceNet (2 * 2 ^ n) (splice L) ++ foldChain (n + 1) L) (quadVec A B C D) w =
        decide (A + B + C + D ≤ w) := by
  have h2p : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : 2 ^ (n + 1) * L = 2 ^ n * (2 * L) := by rw [Nat.pow_succ, Nat.mul_assoc]
  unfold foldChain; rw [YoungCornerSort.applyCEs_append, YoungCornerSort.applyCEs_append]
  let v1 := YoungCornerSort.applyCEs (sliceNet (2 * 2 ^ n) (splice L)) (quadVec A B C D)
  let v2 := YoungCornerSort.applyCEs (sliceNet (2 ^ n) (fold1 (2 * L))) v1
  have hQ' : InQ (8 * (2 * 2 ^ n)) (2 ^ n * (2 * L)) A B C D := by rw [← hpow, h2p]; exact hQ
  intro w hw
  refine foldChain_sorts n (2 * L) (8 * (2 * 2 ^ n)) A B C D (by omega) hQ' v2 (fun i u hi hu => ?_) w (by rw [← hpow, h2p]; exact hw)
  have hwf : ∀ g ∈ fold1 (2 * L), g.1 < 8 * L ∧ g.2 < 8 * L := fun g hg => by
    have := fold1_valid (2 * L) (by omega) g hg; exact ⟨by omega, by omega⟩
  have hmc := (applyCEs_mapCopies (2 ^ n) (8 * L) (sliceMap (2 ^ n)) (sliceMap_inj_pow2 n (8 * L)) (fold1 (2 * L)) hwf v1).1 i u hi (by omega)
  dsimp only [v2]; unfold sliceNet; rw [hmc]
  have hsm : ∀ x, x < 8 * L → v1 (sliceMap (2 ^ n) i x) =
      interleave2 (fun a => v1 (sliceMap (2 * 2 ^ n) i a)) (fun a => v1 (sliceMap (2 * 2 ^ n) (i + 2 ^ n) a)) x := fun x _ => by
    rw [sliceMap_interleave n i x, h2p]; unfold interleave2; split <;> rfl
  rw [YoungCornerSort.applyCEs_congr (8 * L) (fold1 (2 * L)) _ _ hwf hsm u (by omega)]
  have hst := projSum_step_bounds (2 ^ n) i A B C D hi
  have hlo := lemma4_excluded_low (2 ^ n) i (8 * (2 * 2 ^ n)) (2 * 2 ^ n * L) A B C D hi hQ
  have hhi := lemma4_excluded_high (2 ^ n) i (8 * (2 * 2 ^ n)) L A B C D hi (by omega) hQ
  have ha_le := projSum_le_4L (2 * 2 ^ n) i L (8 * (2 * 2 ^ n)) A B C D (by have := Nat.pow_pos (a := 2) (n := n) (by omega); omega) (by omega) hQ
  have hsp : ∀ j, j < 2 * 2 ^ n →
      ∀ a, a < 4 * L → v1 (sliceMap (2 * 2 ^ n) j a) =
        YoungCornerSort.applyCEs (splice L) (quadVec (proj (2 * 2 ^ n) j A) (proj (2 * 2 ^ n) j B) (proj (2 * 2 ^ n) j C) (proj (2 * 2 ^ n) j D)) a := by
    intro j hj a ha
    have hsp_wf : ∀ g ∈ splice L, g.1 < 4 * L ∧ g.2 < 4 * L := fun g hg =>
      ⟨Nat.lt_trans (splice_valid L (Or.inr hL) g hg).1 (splice_valid L (Or.inr hL) g hg).2, (splice_valid L (Or.inr hL) g hg).2⟩
    have hm1 := (applyCEs_mapCopies (2 * 2 ^ n) (4 * L) (sliceMap (2 * 2 ^ n))
      (by rw [← h2p]; exact sliceMap_inj_pow2 (n + 1) (4 * L)) (splice L) hsp_wf (quadVec A B C D)).1 j a hj ha
    dsimp only [v1]; unfold sliceNet; rw [hm1]
    exact YoungCornerSort.applyCEs_congr (4 * L) (splice L) _ _ hsp_wf (fun x _ => quadVec_sliceMap (2 * 2 ^ n) j A B C D x (by omega) hj) a ha
  have hcase := first_fold_pair_case n L i A B C D hL hi hQ v1 hsp
  have hf := fold1_sorts_pair L (projSum (2 * 2 ^ n) i A B C D) (projSum (2 * 2 ^ n) (i + 2 ^ n) A B C D)
    (by omega) ha_le hst.1 hst.2 hlo hhi _ _ hcase u (by omega)
  rwa [projSum_fold_add (2 ^ n) i A B C D hi] at hf

/-- **Theorem 5 (`tcYoung_sorts`):** For every `r ≥ 3`, `tcYoung r` sorts every `2^r × 2^r` Young diagram. -/
theorem tcYoung_sorts : ∀ r, 3 ≤ r → IsYoungMerger (2 ^ r) (2 ^ r) (cell r) (tcYoung r) := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk; match k with
    | 0 | 1 => omega
    | 2 => exact y8_sorts_young.1
    | m + 3 =>
      have hih := ih (by omega)
      have hsq : 2 ^ (m + 4) * 2 ^ (m + 4) = 4 ^ (m + 4) := by rw [← Nat.mul_pow]
      have hsq1 : 2 ^ (m + 3) * 2 ^ (m + 3) = 4 ^ (m + 3) := by rw [← Nat.mul_pow]
      have h4r : 4 * 4 ^ (m + 3) = 4 ^ (m + 4) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      simp only [tcYoung]
      refine ⟨fun g hg => ?_, fun v hv => ?_⟩
      · rw [hsq]; rcases List.mem_append.mp hg with h1 | h2
        · unfold mapCopies relabelNet at h1; rcases List.mem_flatMap.mp h1 with ⟨q, hq, hm⟩
          rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
          have hq' := List.mem_range.mp hq; have he' := hih.1 e he; rw [hsq1] at he'; dsimp only; omega
        · exact tcJoin_valid (m + 4) (by omega) g h2
      · rw [hsq, YoungCornerSort.applyCEs_append]
        have hq := young_cell_quarter_inQ (m + 3) (by omega) v hv
        let A := countZeros (4 ^ (m + 3)) (fun a => v (4 * a))
        let B := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 1))
        let C := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 2))
        let D := countZeros (4 ^ (m + 3)) (fun a => v (4 * a + 3))
        have hmc := (applyCEs_mapCopies 4 (4 ^ (m + 3)) (fun q a => 4 * a + q)
          (fun q1 a1 q2 a2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
          (tcYoung (m + 3)) (fun g hg => by have := hih.1 g hg; rw [hsq1] at this; exact ⟨by omega, this.2⟩) v).1
        have hafter : ∀ w, w < 4 ^ (m + 4) →
            YoungCornerSort.applyCEs (mapCopies 4 (fun q a => 4 * a + q) (tcYoung (m + 3))) v w = quadVec A B C D w := fun w hw => by
          have heq := hmc (w % 4) (w / 4) (by omega) (by omega)
          rw [show 4 * (w / 4) + w % 4 = w by omega] at heq; rw [heq]
          have hs := hih.2 _ (hq.1 (w % 4) (by omega)); rw [hsq1] at hs
          rw [isSorted_iff_decide_countZeros (4 ^ (m + 3)) _ hs (w / 4) (by omega),
              countZeros_applyCEs (4 ^ (m + 3)) (tcYoung (m + 3))
                (fun g hg => by have := hih.1 g hg; rw [hsq1] at this; exact ⟨by omega, this.2⟩)]
          unfold quadVec ProfileInit
          have hmod : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
          rcases hmod with h0 | h0 | h0 | h0 <;> simp [h0, A, B, C, D]
        have hcongr := YoungCornerSort.applyCEs_congr (4 ^ (m + 4)) (tcJoin (m + 4)) _ _
          (fun g hg => ⟨Nat.lt_trans (tcJoin_valid (m + 4) (by omega) g hg).1 (tcJoin_valid (m + 4) (by omega) g hg).2,
                        (tcJoin_valid (m + 4) (by omega) g hg).2⟩) hafter
        have hsort_quad : IsSorted (4 ^ (m + 4)) (YoungCornerSort.applyCEs (tcJoin (m + 4)) (quadVec A B C D)) := by
          cases m with
          | zero =>
            unfold tcJoin; simp only [Nat.zero_add, Nat.le_refl, ↓reduceIte]
            have hs := splice_sorts_inQ 64 (Or.inl rfl) A B C D hq.2
            intro i j hij hj hi; rw [hs i (by omega)] at hi; rw [hs j (by omega)]; simp only [decide_eq_true_eq] at hi ⊢; omega
          | succ n =>
            unfold tcJoin; simp only [show ¬ (n + 1 + 4 ≤ 4) by omega, ↓reduceIte, show n + 1 + 4 - 4 = n + 1 by omega]
            let s := 2 ^ (n + 1)
            have hs_eq : s = 2 * 2 ^ n := by dsimp [s]; rw [Nat.pow_succ, Nat.mul_comm]
            have hL_eq : 2 * 2 ^ n * (64 * s) = 4 ^ (n + 4) := by
              have h1 : 4 ^ (n + 4) = 64 * 4 ^ (n + 1) := by rw [show (64 : Nat) = 4 ^ 3 by decide, ← Nat.pow_add, show 3 + (n + 1) = n + 4 by omega]
              have h2 : s * s = 4 ^ (n + 1) := by dsimp [s]; rw [← Nat.mul_pow]
              rw [← hs_eq, Nat.mul_left_comm, h2, h1]
            have hb_eq : 8 * (2 * 2 ^ n) = 2 ^ (n + 4) := by
              rw [← hs_eq]; dsimp [s]; rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (n + 1) = n + 4 by omega]
            have hQ' : InQ (8 * (2 * 2 ^ n)) (2 * 2 ^ n * (64 * s)) A B C D := by rw [hb_eq, hL_eq]; exact hq.2
            have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1)
            have hjoin := tcJoin_first_fold_sorts n (64 * s) A B C D (by omega) hQ'
            have hlen_eq : 4 * (2 * 2 ^ n * (64 * s)) = 4 ^ (n + 1 + 4) := by rw [hL_eq, Nat.mul_comm, ← Nat.pow_succ]
            rw [← hs_eq] at hjoin hlen_eq
            intro i j hij hj hi
            rw [hjoin i (by omega)] at hi; rw [hjoin j (by omega)]; simp only [decide_eq_true_eq] at hi ⊢; omega
        intro i j hij hj hi; rw [hcongr i (by omega)] at hi; rw [hcongr j hj]; exact hsort_quad i j hij hj hi

/-! ### 2. Exact Theorem 5 Gate-Count Recurrence -/

def tcLen : Nat → Nat
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 221
  | r + 4 => 4 * tcLen (r + 3) + (4 * (r + 4) - 2) * 4 ^ (r + 3) - (66 * 2 ^ r - 5)

theorem tcYoung_length_eq : ∀ r, 3 ≤ r → (tcYoung r).length = tcLen r := by
  intro r; induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk; match k with
    | 0 | 1 => omega
    | 2 => exact y8_sorts_young.2
    | 3 =>
      change (mapCopies 4 (fun q a => 4 * a + q) y8Gates ++ splice 64).length = tcLen 4
      rw [List.length_append, GridSort.mapCopies_length, y8_sorts_young.2, splice_length 64 (Or.inl rfl)]; rfl
    | m + 4 =>
      have hih := ih (by omega)
      have hstep : tcYoung (m + 5) = mapCopies 4 (fun q a => 4 * a + q) (tcYoung (m + 4)) ++ tcJoin (m + 5) := rfl
      have hdef : tcLen (m + 5) = 4 * tcLen (m + 4) + (4 * (m + 5) - 2) * 4 ^ (m + 4) - (66 * 2 ^ (m + 1) - 5) := rfl
      rw [hstep, List.length_append, GridSort.mapCopies_length, hih, hdef]
      unfold tcJoin; simp only [show ¬ (m + 5 ≤ 4) by omega, ↓reduceIte, show m + 5 - 4 = m + 1 by omega, List.length_append]
      let s := 2 ^ (m + 1)
      have hs2 : 2 ≤ s := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ m + 1)
      have h64ss : s * (64 * s) = 4 ^ (m + 4) := by
        have h1 : 4 ^ (m + 4) = 64 * 4 ^ (m + 1) := by rw [show (64 : Nat) = 4 ^ 3 by decide, ← Nat.pow_add, show 3 + (m + 1) = m + 4 by omega]
        have h2 : s * s = 4 ^ (m + 1) := by dsimp [s]; rw [← Nat.mul_pow]
        rw [h1, ← h2, Nat.mul_left_comm]
      have hsl : (sliceNet s (splice (64 * s))).length = s * (14 * (64 * s) - 61) := by
        unfold sliceNet; rw [GridSort.mapCopies_length, splice_length (64 * s) (Or.inr (by omega))]
      have hmul_sub : s * (14 * (64 * s) - 61) + 61 * s = 14 * 4 ^ (m + 4) := by
        rw [Nat.mul_sub_left_distrib, show s * (14 * (64 * s)) = 14 * (s * (64 * s)) by rw [Nat.mul_left_comm], h64ss]
        have : 61 * s ≤ 14 * 4 ^ (m + 4) := by
          have := Nat.mul_le_mul_left s (show 61 ≤ 14 * (64 * s) by omega)
          rw [Nat.mul_comm s 61, show s * (14 * (64 * s)) = 14 * (s * (64 * s)) by rw [Nat.mul_left_comm], h64ss] at this; exact this
        rw [Nat.mul_comm s 61]; omega
      have hfc := foldChain_length (m + 1) (64 * s) (by omega)
      rw [show 2 ^ (m + 1) * (64 * s) = 4 ^ (m + 4) from h64ss] at hfc
      have hcomb : (4 * (m + 5) - 2) * 4 ^ (m + 4) = 14 * 4 ^ (m + 4) + 4 * (m + 1) * 4 ^ (m + 4) := by
        rw [← Nat.add_mul]; congr 1; omega
      dsimp only [s] at hsl hmul_sub hfc hs2
      rw [hsl, hcomb]; omega

theorem tcYoung_len_4 : (tcYoung 4).length = 1719 := by rw [tcYoung_length_eq 4 (by omega)]; decide
theorem tcYoung_len_5 : (tcYoung 5).length = 11357 := by rw [tcYoung_length_eq 5 (by omega)]; decide
theorem tcYoung_len_6 : (tcYoung 6).length = 67697 := by rw [tcYoung_length_eq 6 (by omega)]; decide
theorem tcYoung_len_7 : (tcYoung 7).length = 376761 := by rw [tcYoung_length_eq 7 (by omega)]; decide
theorem tcYoung_len_8 : (tcYoung 8).length = 1997513 := by rw [tcYoung_length_eq 8 (by omega)]; decide

end TerminalCapsYoung
