module

public import PeriodicMerge
public import YoungCornerSort
public import BitSim
public import NetAlgebra
public import B2Pair
public import CornerLiftCore
public import CornerLiftTransfer
public import CornerLiftCert
public import CornerLiftSpliceBits
public import CornerLiftSplice

/-!
# General `L ≥ 128 → 128` Active-Band Reduction & `ValidPeriodic 8 8 f8_8_59`

Pure-core Lean 4.35 proofs:
- `splice_spec_all`: general active-band reduction from ANY `L ≥ 128` to `L = 128`
- `splice_sorts_inQ` & `splice_nearSorted_exc`: satisfies all hypotheses of Theorem 3!
- `f8_8_59_valid`: `ValidPeriodic 8 8 f8_8_59` certified via `CornerLiftCert.f8_8_59_cert`.
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge
open YoungCornerSort
open BitSim
open NetAlgebra
open B2Pair
open CornerLiftCert

private theorem list_flatMap_congr {α β} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem bandFilter_flatMap {α} (lo hi : Nat) (xs : List α) (f : α → List (Nat × Nat)) :
    bandFilter lo hi (xs.flatMap f) = xs.flatMap (fun x => bandFilter lo hi (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, bandFilter_append, ih]

private theorem bandFilter_empty {lo hi : Nat} (xs : List (Nat × Nat))
    (h : ∀ g ∈ xs, ¬ (lo ≤ g.1 ∧ g.2 < hi)) : bandFilter lo hi xs = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [bandFilter, List.filter_cons, decide_eq_false (h x (List.mem_cons_self ..))]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem relabel_bandFilter_spliceLayer (L k d a : Nat) (hL : 128 ≤ L) (hk : k + 128 ≤ L)
    (hdk : k ≤ d) (hda : d ≤ a) (ha : a ≤ k + 128)
    (hpref : k = 0 ∨ 16 ≤ d - k) (hsuff : k + 128 = L ∨ a - k ≤ 108)
    (lay : List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat))
    (hlay : lay ∈ seedLayers) :
    bandFilter (4 * d) (4 * a) (spliceLayer L lay) =
      relabelNet (fun w => w + 4 * k) (bandFilter (4 * (d - k)) (4 * (a - k)) (spliceLayer 128 lay)) := by
  have hb := List.all_eq_true.mp seedLayers_bounds lay hlay
  simp only [Bool.and_eq_true] at hb
  rcases lay with ⟨pref, per, suff⟩
  simp only [spliceLayer, bandFilter_append, relabelNet, List.map_append]
  have h1 : bandFilter (4 * d) (4 * a) pref =
      (bandFilter (4 * (d - k)) (4 * (a - k)) pref).map (fun g => (g.1 + 4 * k, g.2 + 4 * k)) := by
    rcases hpref with rfl | hd16
    · simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]; exact (List.map_id _).symm
    · rw [bandFilter_empty pref (fun g hg => by have := List.all_eq_true.mp hb.1.1 g hg; simp only [decide_eq_true_eq] at this; omega),
          bandFilter_empty pref (fun g hg => by have := List.all_eq_true.mp hb.1.1 g hg; simp only [decide_eq_true_eq] at this; omega)]
      rfl
  have h3 : bandFilter (4 * d) (4 * a) (suff.map fun g => (g.1 + 4 * (L - 64), g.2 + 4 * (L - 64))) =
      (bandFilter (4 * (d - k)) (4 * (a - k)) (suff.map fun g => (g.1 + 4 * (128 - 64), g.2 + 4 * (128 - 64)))).map
        (fun g => (g.1 + 4 * k, g.2 + 4 * k)) := by
    rcases hsuff with hL' | ha108
    · have hsh : ∀ g : Nat × Nat, (g.1 + 4 * (L - 64), g.2 + 4 * (L - 64)) =
          ((g.1 + 4 * (128 - 64)) + 4 * k, (g.2 + 4 * (128 - 64)) + 4 * k) := fun g => by ext <;> dsimp <;> omega
      unfold bandFilter; rw [List.filter_map, List.filter_map, List.map_map]
      have hfeq : (suff.filter (fun g => decide (4 * d ≤ g.1 + 4 * (L - 64) ∧ g.2 + 4 * (L - 64) < 4 * a))) =
          (suff.filter (fun g => decide (4 * (d - k) ≤ g.1 + 4 * (128 - 64) ∧ g.2 + 4 * (128 - 64) < 4 * (a - k)))) := by
        refine List.filter_congr fun g _ => by rw [decide_eq_decide]; omega
      simp only [Function.comp_def]; rw [hfeq]; exact List.map_congr_left fun g _ => hsh g
    · rw [bandFilter_empty _ (fun g hg => by
            rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
            have := List.all_eq_true.mp hb.2 p hp; simp only [decide_eq_true_eq] at this; omega),
          bandFilter_empty _ (fun g hg => by
            rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
            have := List.all_eq_true.mp hb.2 p hp; simp only [decide_eq_true_eq] at this; omega)]
      rfl
  have h2 : bandFilter (4 * d) (4 * a) ((List.range (L - 36)).flatMap fun j => per.map fun g => (g.1 + 4 * j, g.2 + 4 * j)) =
      (bandFilter (4 * (d - k)) (4 * (a - k)) ((List.range (128 - 36)).flatMap fun j => per.map fun g => (g.1 + 4 * j, g.2 + 4 * j))).map
        (fun g => (g.1 + 4 * k, g.2 + 4 * k)) := by
    rw [bandFilter_flatMap, bandFilter_flatMap, List.map_flatMap]
    have hsplit_rng : ∀ n1 n2, List.range (n1 + n2) = List.range n1 ++ (List.range n2).map (fun j => n1 + j) := by
      intro n1 n2; induction n2 with
      | zero => simp
      | succ m ih => rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_cons, List.map_nil, ih, List.append_assoc]
    have hLsplit : List.range (L - 36) =
        (List.range k ++ ((List.range 92).map fun j => k + j)) ++ ((List.range (L - 128 - k)).map fun j => k + 92 + j) := by
      have h1' := hsplit_rng k 92
      have h2' := hsplit_rng (k + 92) (L - 128 - k)
      rw [show k + 92 + (L - 128 - k) = L - 36 by omega] at h2'
      rw [h2', h1']
    have hlo_empty : ∀ j, j < k →
        bandFilter (4 * d) (4 * a) (per.map fun g => (g.1 + 4 * j, g.2 + 4 * j)) = [] := fun j hj =>
      bandFilter_empty _ fun g hg => by
        rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        have := List.all_eq_true.mp hb.1.2 p hp; simp only [decide_eq_true_eq] at this
        rcases hpref with rfl | hd16 <;> omega
    have hhi_empty : ∀ j, k + 92 ≤ j → j < L - 36 →
        bandFilter (4 * d) (4 * a) (per.map fun g => (g.1 + 4 * j, g.2 + 4 * j)) = [] := fun j hj hjl =>
      bandFilter_empty _ fun g hg => by
        rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        have := List.all_eq_true.mp hb.1.2 p hp; simp only [decide_eq_true_eq] at this
        rcases hsuff with hL' | ha108 <;> omega
    have hflat_nil : ∀ (xs : List Nat) (f : Nat → List (Nat × Nat)), (∀ x ∈ xs, f x = []) → xs.flatMap f = [] := by
      intro xs f hf; induction xs with | nil => rfl | cons x xs' ih => simp [hf x (List.mem_cons_self ..), ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
    have hhi_nil : (((List.range (L - 128 - k)).map fun j => k + 92 + j).flatMap
        fun j => bandFilter (4 * d) (4 * a) (per.map fun g => (g.1 + 4 * j, g.2 + 4 * j))) = [] :=
      hflat_nil _ _ fun j hj => by
        rcases List.mem_map.mp hj with ⟨j', hj', rfl⟩
        have := List.mem_range.mp hj'
        exact hhi_empty _ (by omega) (by omega)
    have hlo_nil : ((List.range k).flatMap
        fun j => bandFilter (4 * d) (4 * a) (per.map fun g => (g.1 + 4 * j, g.2 + 4 * j))) = [] :=
      hflat_nil _ _ fun j hj => hlo_empty j (List.mem_range.mp hj)
    rw [hLsplit, List.flatMap_append, List.flatMap_append, hlo_nil, hhi_nil,
        List.nil_append, List.append_nil, List.flatMap_map]
    refine list_flatMap_congr fun j _ => ?_
    unfold bandFilter; simp only [List.filter_map, List.map_map, Function.comp_def]
    have hf : per.filter (fun p => decide (4 * d ≤ p.1 + 4 * (k + j) ∧ p.2 + 4 * (k + j) < 4 * a)) =
        per.filter (fun p => decide (4 * (d - k) ≤ p.1 + 4 * j ∧ p.2 + 4 * j < 4 * (a - k))) :=
      List.filter_congr fun p _ => by rw [decide_eq_decide]; omega
    rw [hf]; exact List.map_congr_left fun p _ => by ext <;> dsimp <;> omega
  rw [h1, h2, h3]

/-- **General `L ≥ 128 → 128` Active-Band Reduction & Complete `splice L` Specification:** -/
theorem splice_spec_all (L : Nat) (hL : L = 64 ∨ 128 ≤ L) :
    ∀ A B C D, InQPlus 8 L A B C D →
      if A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0 then
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
          if w = 5 then true else if w = 6 then false else decide (6 ≤ w)
      else if A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2 then
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
          if w = 4 * L - 7 then true else if w = 4 * L - 6 then false else decide (4 * L - 6 ≤ w)
      else
        ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w = decide (A + B + C + D ≤ w) := by
  rcases hL with rfl | h128
  · exact splice64_spec
  · intro A B C D hP
    rcases hP with ⟨hDB, hBA, hDC, hCA, hAL, hAB8, hAC8, hBD8, hCD8, hloP, hhiP⟩
    have htri28 : tri (quadAbs A B C D) ≤ 28 := by
      have hq8 : quadAbs A B C D ≤ 8 := by unfold quadAbs; split <;> omega
      exact tri_mono hq8
    let k := if D ≤ 44 then 0 else if L ≤ D + 84 then L - 128 else D - 44
    have hk_props : k + 128 ≤ L ∧ k ≤ D ∧ A ≤ k + 128 ∧ (k = 0 ∨ 16 ≤ D - k) ∧ (k + 128 = L ∨ A - k ≤ 108) := by
      dsimp only [k]; split; { omega }; { split <;> omega }
    have hP128 : InQPlus 8 128 (A - k) (B - k) (C - k) (D - k) := by
      have hqa : quadAbs (A - k) (B - k) (C - k) (D - k) = quadAbs A B C D := by unfold quadAbs; split <;> split <;> omega
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · by_cases hd44 : D ≤ 44
        · have hk0 : k = 0 := by simp [k, hd44]
          rw [hqa, hk0]; simpa using hloP
        · right; rw [hqa]; have : 44 ≤ D - k := by dsimp only [k]; split; { omega }; { split <;> omega }
          omega
      · by_cases hd44 : D ≤ 44
        · right; rw [hqa]; have : k = 0 := by simp [k, hd44]
          omega
        · by_cases hLhi : L ≤ D + 84
          · have hke : k = L - 128 := by simp [k, hd44, hLhi]
            rw [hqa]; rcases hhiP with ⟨hAL', himb⟩ | htr; { left; exact ⟨by omega, by omega⟩ }; { right; omega }
          · right; rw [hqa]; have : k = D - 44 := by simp [k, hd44, hLhi]
            omega
    have hbf : bandFilter (4 * D) (4 * A) (splice L) =
        relabelNet (fun w => w + 4 * k) (bandFilter (4 * (D - k)) (4 * (A - k)) (splice 128)) := by
      have hneL : (L == 64) = false := beq_false_of_ne (by omega)
      have hne128 : (128 == 64) = false := by decide
      unfold splice; simp only [hneL, hne128, Bool.false_eq_true, ↓reduceIte]
      rw [bandFilter_flatMap, bandFilter_flatMap]; unfold relabelNet; rw [List.map_flatMap]
      exact list_flatMap_congr fun lay hlay =>
        relabel_bandFilter_spliceLayer L k D A h128 hk_props.1 hk_props.2.1 (by omega) hk_props.2.2.1
          hk_props.2.2.2.1 hk_props.2.2.2.2 lay hlay
    have hq_lo : ∀ a' b' c' d', d' ≤ b' → d' ≤ c' → d' ≤ a' → ∀ w, w < 4 * d' → quadVec a' b' c' d' w = false := by
      intro a' b' c' d' _ _ _ w hw; unfold quadVec ProfileInit
      by_cases h0 : w % 4 = 0 <;> by_cases h1 : w % 4 = 1 <;> by_cases h2 : w % 4 = 2 <;> simp [h0, h1, h2] <;> omega
    have hq_hi : ∀ a' b' c' d', b' ≤ a' → c' ≤ a' → d' ≤ a' → ∀ w, 4 * a' ≤ w → quadVec a' b' c' d' w = true := by
      intro a' b' c' d' _ _ _ w hw; unfold quadVec ProfileInit
      by_cases h0 : w % 4 = 0 <;> by_cases h1 : w % 4 = 1 <;> by_cases h2 : w % 4 = 2 <;> simp [h0, h1, h2] <;> omega
    have hq_shift : ∀ x, quadVec A B C D (x + 4 * k) = quadVec (A - k) (B - k) (C - k) (D - k) x := fun x => by
      unfold quadVec ProfileInit
      rw [show (x + 4 * k) / 4 = x / 4 + k by rw [Nat.mul_comm 4 k, Nat.add_mul_div_right _ _ (by omega)],
          show (x + 4 * k) % 4 = x % 4 by rw [Nat.mul_comm 4 k, Nat.add_mul_mod_self_right]]
      by_cases h0 : x % 4 = 0 <;> by_cases h1 : x % 4 = 1 <;> by_cases h2 : x % 4 = 2 <;> simp [h0, h1, h2] <;> omega
    have heval : ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w =
        if w < 4 * k then false
        else if w < 4 * (k + 128) then YoungCornerSort.applyCEs (splice 128) (quadVec (A - k) (B - k) (C - k) (D - k)) (w - 4 * k)
        else true := by
      intro w hw
      rw [applyCEs_bandFilter (4 * D) (4 * A) (splice L) (fun g hg => (splice_valid L (Or.inr h128) g hg).1)
            (quadVec A B C D) (hq_lo A B C D hDB hDC (by omega)) (hq_hi A B C D hBA hCA (by omega)), hbf]
      have hrel := applyCEs_relabel 512 (fun x => x + 4 * k) (fun _ _ _ _ heq => by omega)
        (bandFilter (4 * (D - k)) (4 * (A - k)) (splice 128))
        (fun g hg => by have hv := splice_valid 128 (Or.inr (Nat.le_refl 128)) g (List.mem_filter.mp hg).1; exact ⟨by omega, hv.2⟩) (quadVec A B C D)
      by_cases hw1 : w < 4 * k
      · simp only [hw1, ↓reduceIte]; rw [hrel.2 w (fun x _ heq => by omega), hq_lo A B C D hDB hDC (by omega) w (by omega)]
      · by_cases hw2 : w < 4 * (k + 128)
        · simp only [hw1, hw2, ↓reduceIte]
          conv => lhs; rw [show w = (w - 4 * k) + 4 * k by omega]
          rw [hrel.1 (w - 4 * k) (by omega), show (fun x => quadVec A B C D (x + 4 * k)) = quadVec (A - k) (B - k) (C - k) (D - k) from funext hq_shift,
              ← applyCEs_bandFilter (4 * (D - k)) (4 * (A - k)) (splice 128)
                (fun g hg => (splice_valid 128 (Or.inr (Nat.le_refl 128)) g hg).1)
                (quadVec (A - k) (B - k) (C - k) (D - k))
                (hq_lo (A - k) (B - k) (C - k) (D - k) (by omega) (by omega) (by omega))
                (hq_hi (A - k) (B - k) (C - k) (D - k) (by omega) (by omega) (by omega))]
        · simp only [hw1, hw2, ↓reduceIte]; rw [hrel.2 w (fun x _ heq => by omega), hq_hi A B C D hBA hCA (by omega) w (by omega)]
    have hsp := splice128_spec (A - k) (B - k) (C - k) (D - k) hP128
    have h1_iff : (A - k = 2 ∧ B - k = 2 ∧ C - k = 2 ∧ D - k = 0) ↔ (A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0) := by
      dsimp only [k]; split; { omega }; { split <;> omega }
    have h2_iff : (A - k = 128 ∧ B - k = 126 ∧ C - k = 126 ∧ D - k = 126) ↔ (A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2) := by
      dsimp only [k]; split; { omega }; { split <;> omega }
    by_cases h1 : A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; rw [ite_eq_left_of_eq_true _ _ (eq_true (h1_iff.mpr h1))] at hsp
      have hk0 : k = 0 := by simp [k, h1.2.2.2]
      rw [hk0] at hsp; simp only [Nat.sub_zero] at hsp
      intro w hw; rw [heval w hw, hk0]; by_cases h512 : w < 512
      · simp only [Nat.mul_zero, Nat.not_lt_zero, Nat.zero_add, show 4 * 128 = 512 by decide, h512, ↓reduceIte, Nat.sub_zero]
        exact hsp w h512
      · simp only [Nat.mul_zero, Nat.not_lt_zero, Nat.zero_add, show 4 * 128 = 512 by decide, h512, ↓reduceIte]
        simp [show w ≠ 5 by omega, show w ≠ 6 by omega, show 6 ≤ w by omega]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 (h1_iff.mp h)))] at hsp
      by_cases h2 : A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; rw [ite_eq_left_of_eq_true _ _ (eq_true (h2_iff.mpr h2))] at hsp
        have hke : k = L - 128 := by simp [k, show ¬ (D ≤ 44) by omega, show L ≤ D + 84 by omega]
        intro w hw; rw [heval w hw]
        by_cases hlo : w < 4 * k
        · simp only [hlo, ↓reduceIte]; simp [show w ≠ 4 * L - 7 by omega, show w ≠ 4 * L - 6 by omega, show ¬ (4 * L - 6 ≤ w) by omega]
        · have hhi : w < 4 * (k + 128) := by omega
          simp only [hlo, hhi, ↓reduceIte, hsp (w - 4 * k) (by omega)]
          by_cases ha : w = 4 * L - 7
          · simp [ha, show 4 * L - 7 - 4 * k = 505 by omega]
          · by_cases hb : w = 4 * L - 6
            · simp [hb, show 4 * L - 6 - 4 * k = 506 by omega, show 4 * L - 6 ≠ 4 * L - 7 by omega]
            · simp only [ha, hb, show w - 4 * k ≠ 505 by omega, show w - 4 * k ≠ 506 by omega, ↓reduceIte, decide_eq_decide]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 (h2_iff.mp h)))] at hsp
        intro w hw; rw [heval w hw]
        by_cases hlo : w < 4 * k
        · simp only [hlo, ↓reduceIte]; simp [show ¬ (A + B + C + D ≤ w) by omega]
        · by_cases hhi : w < 4 * (k + 128)
          · simp only [hlo, hhi, ↓reduceIte, hsp (w - 4 * k) (by omega), decide_eq_decide]; omega
          · simp only [hlo, hhi, ↓reduceIte]; simp [show A + B + C + D ≤ w by omega]

theorem splice_sorts_inQ (L : Nat) (hL : L = 64 ∨ 128 ≤ L) :
    ∀ A B C D, InQ 8 L A B C D →
      ∀ w, w < 4 * L → YoungCornerSort.applyCEs (splice L) (quadVec A B C D) w = decide (A + B + C + D ≤ w) := by
  intro A B C D hQ
  have hP : InQPlus 8 L A B C D := by
    rcases hQ with ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩
    exact ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9, Or.inr p10, Or.inr p11⟩
  have hsp := splice_spec_all L hL A B C D hP
  have hne1 : ¬ (A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩; have := hQ.2.2.2.2.2.2.2.2.2.1; simp [quadAbs, tri] at this
  have hne2 : ¬ (A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2) := by
    rintro ⟨hA, hB, hC, hD⟩; have := hQ.2.2.2.2.2.2.2.2.2.2
    rw [hA, hB, hC, hD] at this; have hqa : quadAbs L (L - 2) (L - 2) (L - 2) = 2 := by unfold quadAbs; split <;> omega
    rw [hqa] at this; simp [tri] at this
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne1), ite_eq_right_of_eq_false _ _ (eq_false hne2)] at hsp; exact hsp

theorem splice_nearSorted_exc (L : Nat) (hL : L = 64 ∨ 128 ≤ L) :
    ∀ A B C D, IsExceptional 8 L A B C D →
      IsNearSorted (4 * L) (A + B + C + D) (YoungCornerSort.applyCEs (splice L) (quadVec A B C D)) := by
  intro A B C D hE
  have hsp := splice_spec_all L hL A B C D hE.1
  by_cases h1 : A = 2 ∧ B = 2 ∧ C = 2 ∧ D = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hsp; rcases h1 with ⟨rfl, rfl, rfl, rfl⟩; right; exact ⟨by omega, by omega, hsp⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hsp
    by_cases h2 : A = L ∧ B = L - 2 ∧ C = L - 2 ∧ D = L - 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hsp; rcases h2 with ⟨hA, hB, hC, hD⟩
      right; refine ⟨by omega, by omega, fun w hw => ?_⟩
      rw [hsp w hw, show A + B + C + D = 4 * L - 6 by omega]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hsp; left; exact hsp

end CornerLift
