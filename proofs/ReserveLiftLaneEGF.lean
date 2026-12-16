module

public import ReserveLiftLaneEGFBase

/-!
# `ReserveLiftLaneEGF`: Single-Pair EGF Lane Contraction Lemma

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
- `laneBadMaps`: count of lane maps in `allFinMaps P W` leaving `cutError ≥ y`
- `lane_pair_egf_bound_le_b`: Single-Pair EGF Lane Contraction Lemma for `x ≤ b`
- `lane_pair_egf_bound`: Single-Pair EGF Lane Contraction Lemma for `x < b`
-/

@[expose] public section

namespace ReserveLiftLaneEGF

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepProdConc PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftTruncExp ReserveLiftExpPoly
open ReserveLiftLaneRestrict ReserveLiftLaneComb ReserveLiftLaneEGFBase

def laneBadMaps (P W : Nat) (u : Nat → Bool) (y : Rat) : Nat :=
  (allFinMaps P W).countP (fun c => decide (y ≤ (cutError P (applyCEs (laneRoundNet P W c) u) : Rat)))

private theorem prefix_suffix_err_sets (P : Nat) (u : Nat → Bool) :
    ∃ A B : List (Fin P), A.Nodup ∧ B.Nodup ∧ (∀ i ∈ A, i ∉ B) ∧
      A.length = cutError P u ∧ B.length = cutError P u ∧
      ∀ W (c : Fin P → Fin W), cutError P (applyCEs (laneRoundNet P W c) u) + doubleHits A B c ≤ cutError P u := by
  let z := countZerosRange 0 P u
  have hz_le : z ≤ P := countZerosRange_le 0 P u
  let A := (List.finRange P).filter fun i => decide (i.val < z) && u i.val
  let B := (List.finRange P).filter fun j => decide (z ≤ j.val) && !u j.val
  have hfinMap : (List.finRange P).map Fin.val = List.range P := by apply List.ext_getElem <;> simp
  have hA_len : A.length = cutError P u := by
    dsimp only [A]; rw [← List.countP_eq_length_filter]
    rw [show (List.finRange P).countP (fun i => decide (i.val < z) && u i.val) =
        ((List.finRange P).map Fin.val).countP (fun i => decide (i < z) && u i) by rw [List.countP_map]; rfl,
        hfinMap, range_split_eq hz_le, List.countP_append, List.countP_map]
    have h1 : (List.range z).countP (fun i => decide (i < z) && u i) = (List.range z).countP u :=
      List.countP_congr fun i hi => by simp [List.mem_range.mp hi]
    have h2 : (List.range (P - z)).countP ((fun i => decide (i < z) && u i) ∘ fun i => z + i) = 0 :=
      List.countP_eq_zero.mpr fun i _ => by simp only [Function.comp, show ¬(z + i < z) by omega, decide_false, Bool.false_and]; decide
    rw [h1, h2, Nat.add_zero, ← countOnesRange_zero_eq_countP]; rfl
  have hB_len : B.length = cutError P u := by
    dsimp only [B]; rw [← List.countP_eq_length_filter]
    rw [show (List.finRange P).countP (fun j => decide (z ≤ j.val) && !u j.val) =
        ((List.finRange P).map Fin.val).countP (fun j => decide (z ≤ j) && !u j) by rw [List.countP_map]; rfl,
        hfinMap, range_split_eq hz_le, List.countP_append, List.countP_map, cutError_eq_suffix_zeros, countZerosRange_eq_countP]
    have h1 : (List.range z).countP (fun j => decide (z ≤ j) && !u j) = 0 :=
      List.countP_eq_zero.mpr fun j hj => by have := List.mem_range.mp hj; simp; omega
    have h2 : (List.range (P - z)).countP ((fun j => decide (z ≤ j) && !u j) ∘ fun i => z + i) =
        (List.range (P - z)).countP (fun i => !u (z + i)) := List.countP_congr fun _ _ => by simp [Function.comp]
    rw [h1, h2, Nat.zero_add]
  have hA_prop : ∀ i ∈ A, i.val < z ∧ u i.val = true := fun i hi => by
    have := (List.mem_filter.mp hi).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  have hB_prop : ∀ j ∈ B, z ≤ j.val ∧ u j.val = false := fun j hj => by
    have := (List.mem_filter.mp hj).2; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this; exact this
  refine ⟨A, B, (List.nodup_finRange P).filter _, (List.nodup_finRange P).filter _,
    fun i hiA hiB => by have := (hA_prop i hiA).1; have := (hB_prop i hiB).1; omega,
    hA_len, hB_len, fun W c => cutError_laneRoundNet_le c u hA_prop hB_prop⟩

private theorem exists_max_nat_on_list {α : Type} (l : List α) (f : α → Nat) (hl : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.Mem.head _, fun y hy => by rcases List.mem_singleton.mp hy with rfl; exact Nat.le_refl _⟩
    | cons b bs =>
      obtain ⟨x, hx, hmax⟩ := ih (List.cons_ne_nil b bs)
      by_cases hax : f a ≤ f x
      · exact ⟨x, List.Mem.tail _ hx, fun y hy => by cases hy with | head => exact hax | tail _ h => exact hmax y h⟩
      · exact ⟨a, List.Mem.head _, fun y hy => by cases hy with | head => exact Nat.le_refl _ | tail _ h => have := hmax y h; omega⟩

private theorem rat_pow_dec {v : Rat} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {d1 d2 : Nat} (h : d1 ≤ d2) :
    v ^ d2 ≤ v ^ d1 := by
  rw [show d2 = d1 + (d2 - d1) by omega, PolarSweepConc.rat_pow_add]
  have h1 : v ^ (d2 - d1) ≤ 1 := by
    have := rat_pow_le_pow hv0 hv1 (d2 - d1)
    have h1p : ∀ n : Nat, (1 : Rat) ^ n = 1 := fun n => by induction n with | zero => rfl | succ j ihj => rw [Rat.pow_succ, ihj, Rat.mul_one]
    rwa [h1p] at this
  have := Rat.mul_le_mul_of_nonneg_left h1 (rat_pow_nonneg hv0 d1); grind

private theorem mem_allFinMaps {W : Nat} : ∀ (k : Nat) (f : Fin k → Fin W), f ∈ allFinMaps k W
  | 0, f => by simp only [allFinMaps, List.mem_singleton]; funext i; exact Fin.elim0 i
  | m + 1, f => by
    simp only [allFinMaps, List.mem_flatMap, List.mem_map]
    refine ⟨fun i => f i.castSucc, mem_allFinMaps m _, f (Fin.last m), List.mem_finRange _, ?_⟩
    funext j; unfold snocFin; by_cases hj : j.val < m
    · simp [hj, Fin.castSucc]
    · have : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega); subst this; simp [Fin.last]

private theorem markov_doubleHits_ln {P W : Nat} (hW : 1 ≤ W) {u : Nat → Bool} {y v : Rat}
    (hv0 : 0 < v) (hv1 : v < 1) {A B : List (Fin P)}
    (hA : A.Nodup) (hB : B.Nodup) (hdisj : ∀ i ∈ A, i ∉ B)
    (hAlen : A.length = cutError P u) (hBlen : B.length = cutError P u)
    (hred : ∀ c : Fin P → Fin W, cutError P (applyCEs (laneRoundNet P W c) u) + doubleHits A B c ≤ cutError P u)
    (hbad : 0 < laneBadMaps P W u y) :
    0 < G v (cutError P u) (cutError P u) W / (W : Rat) ^ (2 * cutError P u) ∧
    ln ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) + ((cutError P u : Rat) - y) • ln v ≤
    ln (G v (cutError P u) (cutError P u) W / (W : Rat) ^ (2 * cutError P u)) := by
  let x := cutError P u
  let badP : (Fin P → Fin W) → Bool := fun c => decide (y ≤ (cutError P (applyCEs (laneRoundNet P W c) u) : Rat))
  let L := allFinMaps P W
  let Lbad := L.filter badP
  have hLbad_len : Lbad.length = laneBadMaps P W u y := by
    dsimp only [Lbad, L, badP, laneBadMaps]; rw [← List.countP_eq_length_filter]
  have hLbad_ne : Lbad ≠ [] := fun h => by rw [h] at hLbad_len; simp at hLbad_len; omega
  obtain ⟨cMax, hcMax_mem, hcMax_ge⟩ := exists_max_nat_on_list Lbad (doubleHits A B) hLbad_ne
  let K := doubleHits A B cMax
  have hK_le : (K : Rat) ≤ (x : Rat) - y := by
    have h1 : y ≤ (cutError P (applyCEs (laneRoundNet P W cMax) u) : Rat) :=
      decide_eq_true_eq.mp (List.mem_filter.mp hcMax_mem).2
    have h2 := Rat.natCast_le_natCast.mpr (hred cMax)
    rw [Rat.natCast_add] at h2; grind
  have hsum_le : (laneBadMaps P W u y : Rat) * v ^ K ≤ sumListRat (fun c => v ^ doubleHits A B c) L := by
    rw [show (laneBadMaps P W u y : Rat) = sumListRat (fun c => if badP c then (1 : Rat) else 0) L from
      (sumListRat_ind_eq_countP badP L).symm, Rat.mul_comm, ← sumListRat_smul]
    exact sumListRat_mono fun c _ => by
      cases hbc : badP c
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact rat_pow_nonneg (by grind) _
      · simp only [↓reduceIte, Rat.mul_one]
        exact rat_pow_dec (by grind) (by grind) (hcMax_ge c (List.mem_filter.mpr ⟨mem_allFinMaps P c, hbc⟩))
  have hWpos : (0 : Rat) < (W : Rat) := rat_natCast_pos (by omega)
  have hWP_pos : (0 : Rat) < (W : Rat) ^ P := rat_pow_pos hWpos P
  have h2x_le : 2 * x ≤ P := by have := nodup_disj_len_le hA hB hdisj; omega
  have hrest : sumListRat (fun c => v ^ doubleHits A B c) L / (W : Rat) ^ P = G v x x W / (W : Rat) ^ (2 * x) := by
    rw [allFinMaps_restrict_pair v hA hB hdisj, hAlen, hBlen, show x + x = 2 * x by omega]
    have hsplit : (W : Rat) ^ P = (W : Rat) ^ (P - 2 * x) * (W : Rat) ^ (2 * x) := by
      conv => lhs; rw [show P = (P - 2 * x) + 2 * x by omega]
      exact PolarSweepConc.rat_pow_add (W : Rat) (P - 2 * x) (2 * x)
    rw [hsplit, rat_mul_div_mul_left (by have := rat_pow_pos hWpos (P - 2 * x); grind) (by have := rat_pow_pos hWpos (2 * x); grind)]
  have hdiv_le := rat_div_le_div_of_pos_right hsum_le hWP_pos
  rw [hrest, show (laneBadMaps P W u y : Rat) * v ^ K / (W : Rat) ^ P =
      ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) * v ^ K by rw [Rat.div_def, Rat.div_def]; grind] at hdiv_le
  have hlhs_pos : 0 < ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) * v ^ K :=
    rat_mul_pos (rat_div_pos (rat_natCast_pos hbad) hWP_pos) (rat_pow_pos hv0 K)
  refine ⟨by grind, ?_⟩
  have hln := ln_mono hlhs_pos hdiv_le
  rw [ln_mul (rat_div_pos (rat_natCast_pos hbad) hWP_pos) (rat_pow_pos hv0 K), ln_pow hv0 K] at hln
  have hlnv_le0 : ln v ≤ 0 := by have := ln_mono hv0 (by grind : v ≤ 1); rwa [ln_one] at this
  have hK_lnv : ((x : Rat) - y) • ln v ≤ (K : Rat) • ln v := by
    have hdiff := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((x : Rat) - y) - (K : Rat)) hlnv_le0
    rw [QReal.smul_zero, QReal.sub_smul] at hdiff
    have := QReal.add_le_add hdiff (QReal.le_refl ((K : Rat) • ln v))
    rwa [QReal.zero_add, QReal.sub_eq_add_neg, QReal.add_assoc, QReal.neg_add_cancel, QReal.add_zero] at this
  exact QReal.le_trans (QReal.add_le_add (QReal.le_refl _) hK_lnv) hln

private theorem ln_G_div_le_at_x {W x : Nat} (hW : 1 ≤ W) (hx : 1 ≤ x) {a v : Rat}
    (ha : 0 < a) (hv0 : 0 ≤ v) (hGpos : 0 < G v x x W / (W : Rat) ^ (2 * x)) :
    let t := a * (x : Rat) / (W : Rat)
    ln (G v x x W / (W : Rat) ^ (2 * x)) ≤
      ln (8 * (x : Rat)) - ((2 * (x : Rat)) • (QReal.ofRat 1 + ln a) - (W : Rat) • ln (fQuad v (truncExp x t))) := by
  intro t
  have hx_rpos : (0 : Rat) < (x : Rat) := rat_natCast_pos (by omega)
  have hW_rpos : (0 : Rat) < (W : Rat) := rat_natCast_pos (by omega)
  have ht_pos : 0 < t := rat_div_pos (rat_mul_pos ha hx_rpos) hW_rpos
  have hegf := rat_div_le_div_of_pos_right (G_diag_le_egf x W hv0 ht_pos) (rat_pow_pos hW_rpos (2 * x))
  have htw : t * (W : Rat) = a * (x : Rat) := rat_div_mul_cancel (by grind)
  have hrhs_eq : (fact x : Rat) ^ 2 / t ^ (2 * x) * fQuad v (truncExp x t) ^ W / (W : Rat) ^ (2 * x) =
      (fact x : Rat) ^ 2 / (a * (x : Rat)) ^ (2 * x) * fQuad v (truncExp x t) ^ W := by
    have hpow_mul : ∀ (p q : Rat) (n : Nat), (p * q) ^ n = p ^ n * q ^ n := fun p q n => by
      induction n with | zero => simp [Rat.pow_zero] | succ k ihk => rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ihk]; grind
    rw [← htw, hpow_mul t (W : Rat) (2 * x), Rat.div_def, Rat.div_def, Rat.div_def,
        show (t ^ (2 * x) * (W : Rat) ^ (2 * x))⁻¹ = (t ^ (2 * x))⁻¹ * ((W : Rat) ^ (2 * x))⁻¹ by
          have h1 : (t ^ (2 * x) * (W : Rat) ^ (2 * x)) * ((t ^ (2 * x))⁻¹ * ((W : Rat) ^ (2 * x))⁻¹) = 1 := by
            rw [show t ^ (2 * x) * (W : Rat) ^ (2 * x) * ((t ^ (2 * x))⁻¹ * ((W : Rat) ^ (2 * x))⁻¹) =
                (t ^ (2 * x) * (t ^ (2 * x))⁻¹) * ((W : Rat) ^ (2 * x) * ((W : Rat) ^ (2 * x))⁻¹) by grind,
                Rat.mul_inv_cancel _ (by have := rat_pow_pos ht_pos (2 * x); grind),
                Rat.mul_inv_cancel _ (by have := rat_pow_pos hW_rpos (2 * x); grind), Rat.mul_one]
          have h2 := congrArg (fun z => (t ^ (2 * x) * (W : Rat) ^ (2 * x))⁻¹ * z) h1
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_pow_pos ht_pos (2 * x); have := rat_pow_pos hW_rpos (2 * x); grind),
              Rat.one_mul, Rat.mul_one] at h2; exact h2.symm]
    grind
  rw [hrhs_eq] at hegf
  have hfq_pos : 0 < fQuad v (truncExp x t) := by have := fQuad_ge_one hv0 (truncExp_ge_one x (show 0 ≤ t by grind)); grind
  have hln_egf := ln_mono hGpos hegf
  rw [ln_mul (rat_div_pos (rat_pow_pos (rat_natCast_pos (fact_pos x)) 2) (rat_pow_pos (rat_mul_pos ha hx_rpos) (2 * x))) (rat_pow_pos hfq_pos W),
      ln_div (rat_pow_pos (rat_natCast_pos (fact_pos x)) 2) (rat_pow_pos (rat_mul_pos ha hx_rpos) (2 * x)),
      ln_pow (rat_natCast_pos (fact_pos x)) 2, ln_pow (rat_mul_pos ha hx_rpos) (2 * x),
      ln_mul ha hx_rpos, ln_pow hfq_pos W, show ((2 : Nat) : Rat) = 2 from rfl] at hln_egf
  have hfact := QReal.smul_le_smul_of_nonneg (by decide : (0 : Rat) ≤ 2) (ln_fact_le x hx)
  have h8x : QReal.ofRat 2 + ln (x : Rat) ≤ ln (8 * (x : Rat)) := by
    rw [ln_mul (by decide : (0 : Rat) < 8) hx_rpos]; exact QReal.add_le_add ln_eight_ge_two (QReal.le_refl _)
  have hstep := QReal.le_trans hln_egf (QReal.add_le_add
    (qreal_sub_le_sub hfact (QReal.le_refl _)) (QReal.le_refl _))
  have halg : (2 : Rat) • ((x : Rat) • ln (x : Rat) - QReal.ofRat (x : Rat) + QReal.ofRat 1 + (1 / 2 : Rat) • ln (x : Rat)) -
      ((2 * x : Nat) : Rat) • (ln a + ln (x : Rat)) + (W : Rat) • ln (fQuad v (truncExp x t)) =
      (QReal.ofRat 2 + ln (x : Rat)) - ((2 * (x : Rat)) • (QReal.ofRat 1 + ln a) - (W : Rat) • ln (fQuad v (truncExp x t))) := by
    rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]
    simp only [QReal.smul_add, QReal.smul_neg, QReal.smul_smul, ← qreal_ofRat_mul,
      show (2 : Rat) * 1 = 2 by grind, show (2 : Rat) * (1 / 2) = 1 by grind, QReal.one_smul,
      QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]
    have hc : (2 * (x : Rat)) • ln (x : Rat) + -((2 * (x : Rat)) • ln (x : Rat)) = 0 := QReal.add_neg_cancel _
    have hre : (2 * (x : Rat)) • ln (x : Rat) + -QReal.ofRat (2 * (x : Rat)) + QReal.ofRat 2 + ln (x : Rat) +
        (-((2 * (x : Rat)) • ln a) + -((2 * (x : Rat)) • ln (x : Rat))) + (W : Rat) • ln (fQuad v (truncExp x t)) =
        (QReal.ofRat 2 + ln (x : Rat) + (-QReal.ofRat (2 * (x : Rat)) + -((2 * (x : Rat)) • ln a) +
          (W : Rat) • ln (fQuad v (truncExp x t)))) +
        ((2 * (x : Rat)) • ln (x : Rat) + -((2 * (x : Rat)) • ln (x : Rat))) := by ac_rfl
    rw [hre, hc, QReal.add_zero]
    have h2x1 : (2 * (x : Rat)) * 1 = 2 * (x : Rat) := by grind
    rw [h2x1]
  rw [halg] at hstep
  exact QReal.le_trans hstep (qreal_sub_le_sub h8x (QReal.le_refl _))

theorem lane_pair_egf_bound_le_b {W P : Nat} (hW : 1 ≤ W) (_hP : 1 ≤ P)
    (u : Nat → Bool) {b y a v e_hi : Rat}
    (hx_pos : 1 ≤ cutError P u) (hx_le : (cutError P u : Rat) ≤ b)
    (ha : 0 < a) (hv0 : 0 < v) (hv1 : v < 1)
    (he_hi : QReal.ofRat (a * b / (W : Rat)) ≤ ln e_hi)
    (hbad : 0 < laneBadMaps P W u y) :
    ln ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) ≤ ln (8 * b) - PhiRat (W : Rat) b y a v e_hi := by
  let x := cutError P u
  have hx_rpos : (0 : Rat) < (x : Rat) := rat_natCast_pos (by omega)
  have hW_rpos : (0 : Rat) < (W : Rat) := rat_natCast_pos (by omega)
  have hb_pos : 0 < b := by grind
  obtain ⟨A, B, hA, hB, hdisj, hAlen, hBlen, hred⟩ := prefix_suffix_err_sets P u
  obtain ⟨hGpos, hmk⟩ := markov_doubleHits_ln hW hv0 hv1 hA hB hdisj hAlen hBlen (hred W) hbad
  let t : Rat := a * (x : Rat) / (W : Rat)
  have ht_nn : 0 ≤ t := rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) hW_rpos
  have hcomb := QReal.le_trans hmk (ln_G_div_le_at_x hW hx_pos ha (by grind) hGpos)
  have hat_x : ln ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) ≤
      ln (8 * (x : Rat)) - PhiRat (W : Rat) (x : Rat) y a v (truncExp x t) := by
    have hsub := QReal.add_le_add hcomb (QReal.le_refl (-(((x : Rat) - y) • ln v)))
    rw [QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero] at hsub
    have heq : ln (8 * (x : Rat)) - ((2 * (x : Rat)) • (QReal.ofRat 1 + ln a) - (W : Rat) • ln (fQuad v (truncExp x t))) +
        -(((x : Rat) - y) • ln v) = ln (8 * (x : Rat)) - PhiRat (W : Rat) (x : Rat) y a v (truncExp x t) := by
      unfold PhiRat; simp only [QReal.sub_eq_add_neg, QReal.neg_add, QReal.neg_neg]; ac_rfl
    rwa [heq] at hsub
  have he_ge1 : 1 ≤ e_hi := ge_one_of_pos_le_ln (rat_div_pos (rat_mul_pos ha hb_pos) hW_rpos) he_hi
  have hphi := PhiRat_le_of_le (y := y) hW_rpos hx_le ha hv0 hv1 (truncExp_ge_one x ht_nn) (by grind) (ln_truncExp_le x ht_nn) he_hi
  have h8le := ln_mono (rat_mul_pos (by decide : (0 : Rat) < 8) hx_rpos) (Rat.mul_le_mul_of_nonneg_left hx_le (by decide : (0 : Rat) ≤ 8))
  exact QReal.le_trans hat_x (qreal_sub_le_sub h8le hphi)

theorem lane_pair_egf_bound {W P : Nat} (hW : 1 ≤ W) (hP : 1 ≤ P)
    (u : Nat → Bool) {b y a v e_hi : Rat}
    (hx_pos : 1 ≤ cutError P u) (hx_lt : (cutError P u : Rat) < b)
    (ha : 0 < a) (hv0 : 0 < v) (hv1 : v < 1)
    (he_hi : QReal.ofRat (a * b / (W : Rat)) ≤ ln e_hi)
    (hbad : 0 < laneBadMaps P W u y) :
    ln ((laneBadMaps P W u y : Rat) / (W : Rat) ^ P) ≤ ln (8 * b) - PhiRat (W : Rat) b y a v e_hi :=
  lane_pair_egf_bound_le_b hW hP u hx_pos (by grind) ha hv0 hv1 he_hi hbad

end ReserveLiftLaneEGF

end
