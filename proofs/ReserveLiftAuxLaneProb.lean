module

public import PolarSweepLaneRound
public import ReserveLiftLaneConc
public import ReserveLiftOpeningProb

/-!
# `ReserveLiftAuxLaneProb`: Single Auxiliary Lane Pair Expectation & Concentration

Pure core Lean 4.35.0. Formalizes Section 4 "Auxiliary pairs" of `paper/reserve_lift.tex`:
1. `auxRes w x = x - w * (1 - ((w - 1)/w)^x)^2`, monotonicity `auxRes_mono`, and `auxRes_le_595`.
2. `doubleHits_expect_eq` and `auxLane_expect_cutError_le`: `E_c[cutError_after] ≤ (595/1000) * B`.
3. `auxLane_single_bad_le`: `ln (badMaps / w^P) ≤ QReal.ofRat (-(31/100000) * B)` using
   exact support-masked McDiarmid (`allFinMaps_mcdiarmid_support`).
-/

@[expose] public section

namespace ReserveLiftAuxLaneProb

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow ReserveLiftOpenMean
open PolarSweepConc PolarSweepProdConc PolarSweepLane PolarSweepLaneProb PolarSweepLaneRound
open ReserveLiftAnalytic ReserveLiftHoeffding ReserveLiftOpeningProb ReserveLiftLaneConc

/-! ### Section 1: Residual Bound Function `auxRes` and Analytic Mean Estimate -/

def auxRes (w x : Nat) : Rat :=
  (x : Rat) - (w : Rat) * (1 - (((w - 1 : Nat) : Rat) / (w : Rat)) ^ x) ^ 2

theorem auxRes_mono {w : Nat} (hw : 0 < w) {x y : Nat} (hxy : x ≤ y) :
    auxRes w x ≤ auxRes w y := by
  have hstep : ∀ k : Nat, auxRes w k ≤ auxRes w (k + 1) := fun k => by
    let q : Rat := ((w - 1 : Nat) : Rat) / (w : Rat)
    let u : Rat := q ^ k
    have hwr : (0 : Rat) < (w : Rat) := rat_natCast_pos hw
    have hwne : (w : Rat) ≠ 0 := by grind
    have hwm1 : ((w - 1 : Nat) : Rat) = (w : Rat) - 1 := by
      have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hw); rw [Rat.natCast_add] at this; grind
    have h1mq : 1 - q = 1 / (w : Rat) := by
      have h1 : (1 : Rat) = (w : Rat) / (w : Rat) := by rw [Rat.div_def, Rat.mul_inv_cancel _ hwne]
      dsimp only [q]; rw [hwm1]
      calc 1 - ((w : Rat) - 1) / (w : Rat) = (w : Rat) / (w : Rat) - ((w : Rat) - 1) / (w : Rat) := by rw [← h1]
        _ = 1 / (w : Rat) := by rw [rat_div_sub_div]; congr 1; grind
    have hq0 : 0 ≤ q := rat_div_nonneg (rat_natCast_nonneg (w - 1)) hwr
    have hq1 : q ≤ 1 := by have := rat_div_nonneg (by decide : (0 : Rat) ≤ 1) hwr; grind
    have hu0 : 0 ≤ u := rat_pow_nonneg hq0 k
    have hu1 : u ≤ 1 := by
      have h1 : ∀ n : Nat, (1 : Rat) ^ n = 1 := fun n => by induction n with | zero => rfl | succ t ih => rw [Rat.pow_succ, ih, Rat.mul_one]
      have := rat_pow_le_pow hq0 hq1 k; rwa [h1] at this
    have hw_1mq : (w : Rat) * (1 - q) = 1 := by rw [h1mq, Rat.mul_comm, rat_div_mul_cancel hwne]
    have hdiff : auxRes w (k + 1) - auxRes w k = (1 - u) ^ 2 + u ^ 2 * q := by
      unfold auxRes; rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      have hpow : (((w - 1 : Nat) : Rat) / (w : Rat)) ^ (k + 1) = u * q := Rat.pow_succ _ k
      rw [hpow]
      change ((k : Rat) + 1) - (w : Rat) * (1 - u * q) ^ 2 - ((k : Rat) - (w : Rat) * (1 - u) ^ 2) = _
      have hfac : (w : Rat) * (1 - u * q) ^ 2 - (w : Rat) * (1 - u) ^ 2 = ((w : Rat) * (1 - q)) * u * (2 - u - u * q) := by grind
      rw [show ((k : Rat) + 1) - (w : Rat) * (1 - u * q) ^ 2 - ((k : Rat) - (w : Rat) * (1 - u) ^ 2) =
          1 - ((w : Rat) * (1 - u * q) ^ 2 - (w : Rat) * (1 - u) ^ 2) by grind, hfac, hw_1mq]; grind
    have hnn1 : 0 ≤ (1 - u) ^ 2 := rat_pow_nonneg (by grind) 2
    have hnn2 : 0 ≤ u ^ 2 * q := rat_mul_nonneg (rat_pow_nonneg hu0 2) hq0
    grind
  suffices ∀ d, auxRes w x ≤ auxRes w (x + d) by have := this (y - x); rwa [Nat.add_sub_of_le hxy] at this
  intro d; induction d with
  | zero => exact Rat.le_refl
  | succ t ih => exact Rat.le_trans ih (hstep (x + t))

private theorem ln_125_div_36_le : ln ((125 : Rat) / (36 : Rat)) ≤ QReal.ofRat (1249 / 1000) := by
  have heq : (125 : Rat) / (36 : Rat) = (1 + (1 / 4 : Rat)) ^ 5 * (1 + (31 / 225 : Rat)) := by grind
  rw [heq, ln_mul (rat_pow_pos (by grind) 5) (by grind), ln_pow (by grind) 5]
  have h1 := QReal.smul_le_smul_of_nonneg (by decide : (0 : Rat) ≤ (5 : Nat)) (ln_one_add_le_cubic (by grind : (0 : Rat) ≤ 1 / 4))
  rw [← qreal_ofRat_mul] at h1
  have h2 := ln_one_add_le_cubic (by grind : (0 : Rat) ≤ 31 / 225)
  have hadd := QReal.add_le_add h1 h2; rw [← QReal.ofRat_add] at hadd
  exact QReal.le_trans hadd (QReal.ofRat_le_ofRat.mpr (by grind))

theorem auxWidth_ge2 {B : Rat} (hB : 10000 ≤ B) : 2 ≤ ratCeilNat (4 * B / 5) := by
  have ⟨hw_lo, _⟩ := ratCeilNat_spec (show 0 ≤ 4 * B / 5 by grind)
  exact (Rat.natCast_le_natCast).mp (by grind)

theorem auxRes_le_595 {B : Rat} (hB : 10000 ≤ B) {x : Nat} (hx : (x : Rat) < B) :
    auxRes (ratCeilNat (4 * B / 5)) x ≤ (595 / 1000 : Rat) * B := by
  let w := ratCeilNat (4 * B / 5)
  have h4B : 0 ≤ 4 * B / 5 := by grind
  have ⟨hw_lo, hw_hi⟩ := ratCeilNat_spec h4B
  change 4 * B / 5 ≤ (w : Rat) at hw_lo
  change (w : Rat) < 4 * B / 5 + 1 at hw_hi
  have hw_ge2 : 2 ≤ w := auxWidth_ge2 hB
  have hw_pos : 0 < w := by omega
  have hwr : (0 : Rat) < (w : Rat) := rat_natCast_pos hw_pos
  let x0 := ratFloorNat B
  have ⟨hx0_lo, hx0_hi⟩ := ratFloorNat_spec (show 0 ≤ B by grind)
  change (x0 : Rat) ≤ B at hx0_lo; change B < (x0 : Rat) + 1 at hx0_hi
  have hx_le : x ≤ x0 := by
    by_cases hgt : x0 < x
    · exfalso; have := Rat.natCast_le_natCast.mpr (show x0 + 1 ≤ x by omega); rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at this; grind
    · omega
  refine Rat.le_trans (auxRes_mono hw_pos hx_le) ?_
  have hrat_ge : (1249 / 1000 : Rat) ≤ (x0 : Rat) / (w : Rat) := (rat_le_div_iff hwr).mpr (by grind)
  let q : Rat := ((w - 1 : Nat) : Rat) / (w : Rat)
  have hwm1 : ((w - 1 : Nat) : Rat) = (w : Rat) - 1 := by have := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel hw_pos); rw [Rat.natCast_add] at this; grind
  have hq_pos : 0 < q := rat_div_pos (rat_natCast_pos (by omega)) hwr
  have hq_pow_le : q ^ x0 ≤ 36 / 125 := by
    have hln_q : ln q ≤ QReal.ofRat (-(1 / (w : Rat))) := by
      have h1 := ln_le_sub_one hq_pos; have hself : (w : Rat) / (w : Rat) = 1 := by rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
      have hsub : q - 1 = -(1 / (w : Rat)) := by
        dsimp only [q]; rw [hwm1]
        calc ((w : Rat) - 1) / (w : Rat) - 1 = ((w : Rat) - 1) / (w : Rat) - (w : Rat) / (w : Rat) := by rw [← hself]
          _ = -(1 / (w : Rat)) := by rw [rat_div_sub_div, Rat.div_def, Rat.div_def]; grind
      rwa [hsub] at h1
    have hln_pow : ln (q ^ x0) ≤ QReal.ofRat (-(1249 / 1000 : Rat)) := by
      rw [ln_pow hq_pos x0]; have hsm := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg x0) hln_q
      rw [← qreal_ofRat_mul, show (x0 : Rat) * -(1 / (w : Rat)) = -((x0 : Rat) / (w : Rat)) by rw [Rat.div_def, Rat.div_def]; grind] at hsm
      exact QReal.le_trans hsm (QReal.ofRat_le_ofRat.mpr (by grind))
    have hln_c : QReal.ofRat (-(1249 / 1000 : Rat)) ≤ ln (36 / 125 : Rat) := by
      have hneg := qreal_neg_le_neg ln_125_div_36_le
      rwa [← QReal.ofRat_neg, ← ln_inv (by grind : (0 : Rat) < 125 / 36), show (125 / 36 : Rat)⁻¹ = 36 / 125 by grind] at hneg
    exact le_of_ln_le (rat_pow_pos hq_pos x0) (by grind) (QReal.le_trans hln_pow hln_c)
  have hsq : (89 / 125 : Rat) ^ 2 ≤ (1 - q ^ x0) ^ 2 := by
    have h1 := rat_mul_le_mul_of_nonneg_right (show (89 / 125 : Rat) ≤ 1 - q ^ x0 by grind) (by grind : (0 : Rat) ≤ 89 / 125)
    have h2 := Rat.mul_le_mul_of_nonneg_left (show (89 / 125 : Rat) ≤ 1 - q ^ x0 by grind) (by grind : 0 ≤ 1 - q ^ x0); grind
  have hterm : (4 * B / 5) * (89 / 125 : Rat) ^ 2 ≤ (w : Rat) * (1 - q ^ x0) ^ 2 := by
    have h1 := rat_mul_le_mul_of_nonneg_right hw_lo (by grind : (0 : Rat) ≤ (89 / 125 : Rat) ^ 2)
    have h2 := Rat.mul_le_mul_of_nonneg_left hsq (by grind : 0 ≤ (w : Rat)); grind
  unfold auxRes; change (x0 : Rat) - (w : Rat) * (1 - q ^ x0) ^ 2 ≤ _; grind

/-! ### Section 2: Exact Double-Hit Expectation & Single-Round Auxiliary Concentration -/

theorem doubleHits_expect_eq {P w x : Nat} (hw : 0 < w) {A B : List (Fin P)}
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hAlen : A.length = x) (hBlen : B.length = x)
    (hdisj : ∀ i ∈ A, i ∉ B) :
    sumListRat (fun c => (doubleHits A B c : Rat)) (allFinMaps P w) / ((allFinMaps P w).length : Rat) =
      (w : Rat) * (1 - (((w - 1 : Nat) : Rat) / (w : Rat)) ^ x) ^ 2 := by
  let L := allFinMaps P w
  have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos hw)
  have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hAnd, hBnd, fun u hu y hy e => hdisj u hu (e ▸ hy)⟩
  have hP_ge : 2 * x ≤ P := by
    have h1 := sumListRat_nodup_eq hAB_nd ((List.nodup_finRange P).filter (fun i => (A ++ B).any (· == i)))
      (fun u => by simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
                   exact ⟨fun hu => ⟨u, hu, rfl⟩, fun ⟨y, hy, hyu⟩ => hyu ▸ hy⟩) (fun _ => (1 : Rat))
    rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one, List.length_append, hAlen, hBlen] at h1
    have h2 := Rat.natCast_inj.mp h1; have h3 := List.length_filter_le (fun i => (A ++ B).any (· == i)) (List.finRange P)
    rw [List.length_finRange] at h3; omega
  have hlen_eq : (L.length : Rat) = (w : Rat) ^ P := by rw [show L.length = w ^ P from allFinMaps_length P w, Rat.natCast_pow]
  let q : Rat := ((w - 1 : Nat) : Rat) / (w : Rat); have hwne : (w : Rat) ≠ 0 := by have := rat_natCast_pos hw; grind
  have hfac : ∀ s : Nat, s ≤ P → (((w - 1 : Nat) : Rat) ^ s) * ((w : Rat) ^ (P - s)) = q ^ s * (w : Rat) ^ P := fun s hs => by
    have hqpow : q ^ s * (w : Rat) ^ s = ((w - 1 : Nat) : Rat) ^ s := by
      induction s with | zero => simp [Rat.pow_zero] | succ t ih =>
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]; have : q * (w : Rat) = ((w - 1 : Nat) : Rat) := rat_div_mul_cancel hwne; grind
    have hP_split : (w : Rat) ^ P = (w : Rat) ^ s * (w : Rat) ^ (P - s) := by
      have hsum : s + (P - s) = P := Nat.add_sub_of_le hs; rw [← PolarSweepConc.rat_pow_add (w : Rat) s (P - s), hsum]
    rw [hP_split, ← Rat.mul_assoc, hqpow]
  have hlin : sumListRat (fun c => (doubleHits A B c : Rat)) L =
      sumListRat (fun l => sumListRat (fun c => if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) L) (List.finRange w) := by
    rw [sumListRat_swap]; exact sumListRat_congr fun c _ => by rw [sumListRat_ind_eq_countP]; rfl
  have hper : ∀ l : Fin w,
      sumListRat (fun c => if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) L =
      (1 - q ^ x) ^ 2 * (L.length : Rat) := fun l => by
    have hie : ∀ c : Fin P → Fin w,
        (if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) =
        (1 : Rat) - (if A.any (fun i => c i == l) then (0 : Rat) else 1) -
        (if B.any (fun j => c j == l) then (0 : Rat) else 1) +
        (if (A ++ B).any (fun i => c i == l) then (0 : Rat) else 1) := fun c => by
      rw [List.any_append]; cases A.any (fun i => c i == l) <;> cases B.any (fun j => c j == l) <;> simp <;> grind
    have hsp : ∀ f1 f2 : (Fin P → Fin w) → Rat, sumListRat (fun c => f1 c - f2 c) L = sumListRat f1 L - sumListRat f2 L := fun f1 f2 => by
      have := sumListRat_add (fun c => f1 c - f2 c) f2 L; rw [sumListRat_congr (g := f1) (fun c _ => by grind)] at this; grind
    rw [sumListRat_congr fun c _ => hie c, sumListRat_add, hsp, hsp, sumListRat_const, Rat.mul_one,
        allFinMaps_count_avoid hw l A hAnd, allFinMaps_count_avoid hw l B hBnd, allFinMaps_count_avoid hw l (A ++ B) hAB_nd,
        hAlen, hBlen, show (A ++ B).length = 2 * x by rw [List.length_append, hAlen, hBlen]; omega,
        hfac x (by omega), hfac (2 * x) hP_ge, hlen_eq, show 2 * x = x + x by omega, PolarSweepConc.rat_pow_add q x x]; grind
  rw [hlin, sumListRat_congr fun l _ => hper l, sumListRat_const, List.length_finRange,
      show (w : Rat) * ((1 - q ^ x) ^ 2 * (L.length : Rat)) = ((w : Rat) * (1 - q ^ x) ^ 2) * (L.length : Rat) by grind,
      rat_mul_div_cancel (by grind)]

private theorem errLists_spec (P : Nat) (v : Nat → Bool) :
    let z := countZerosRange 0 P v
    let A := (List.finRange P).filter fun i => decide (i.val < z) && v i.val
    let B := (List.finRange P).filter fun j => decide (z ≤ j.val) && !v j.val
    A.Nodup ∧ B.Nodup ∧ (∀ i ∈ A, i ∉ B) ∧ A.length = cutError P v ∧ B.length = cutError P v ∧
    (∀ i ∈ A, i.val < z ∧ v i.val = true) ∧ (∀ j ∈ B, z ≤ j.val ∧ v j.val = false) := by
  intro z A B
  have hz : z ≤ P := countZerosRange_le 0 P v
  have hAnd : A.Nodup := (List.nodup_finRange P).filter _
  have hBnd : B.Nodup := (List.nodup_finRange P).filter _
  have hA : ∀ i ∈ A, i.val < z ∧ v i.val = true := fun i hi => by
    simp only [A, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi
  have hB : ∀ j ∈ B, z ≤ j.val ∧ v j.val = false := fun j hj => by
    simp only [B, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj; exact hj
  have hdisj : ∀ i ∈ A, i ∉ B := fun i hiA hiB => by have := (hA i hiA).1; have := (hB i hiB).1; omega
  have hcp_fin : ∀ p : Nat → Bool, ((List.finRange P).filter (fun i => p i.val)).length = (List.range P).countP p := fun p => by
    rw [← List.countP_eq_length_filter]
    rw [show List.finRange P = (List.range P).pmap (fun i h => ⟨i, h⟩) (fun _ h => List.mem_range.mp h) by apply List.ext_getElem <;> simp]
    suffices ∀ (l : List Nat) (hl : ∀ a ∈ l, a < P), (l.pmap (fun i h => (⟨i, h⟩ : Fin P)) hl).countP (fun i => p i.val) = l.countP p from this _ _
    intro l; induction l with | nil => intro _; rfl | cons a as ih => intro hl; simp only [List.pmap, List.countP_cons, ih (fun y hy => hl y (List.Mem.tail _ hy))]
  have hAlen : A.length = cutError P v := by
    rw [hcp_fin (fun k => decide (k < z) && v k), range_split_eq hz, List.countP_append, List.countP_map]
    have h1 : (List.range z).countP (fun k => decide (k < z) && v k) = countOnesRange 0 z v := by
      rw [countOnesRange_zero_eq_countP]; exact List.countP_congr fun k hk => by rw [List.mem_range] at hk; simp [hk]
    have h2 : (List.range (P - z)).countP ((fun k => decide (k < z) && v k) ∘ fun i => z + i) = 0 := by
      rw [List.countP_eq_zero]; intro k _; simp [Function.comp, show ¬(z + k < z) by omega]
    rw [h1, h2, Nat.add_zero]; rfl
  have hBlen : B.length = cutError P v := by
    rw [hcp_fin (fun k => decide (z ≤ k) && !v k), range_split_eq hz, List.countP_append, List.countP_map, cutError_eq_suffix_zeros]
    have h1 : (List.range z).countP (fun k => decide (z ≤ k) && !v k) = 0 := by
      rw [List.countP_eq_zero]; intro k hk; rw [List.mem_range] at hk; simp [show ¬(z ≤ k) by omega]
    have h2 : (List.range (P - z)).countP ((fun k => decide (z ≤ k) && !v k) ∘ fun i => z + i) = countZerosRange z (P - z) v := by
      rw [countZerosRange_eq_countP]; exact List.countP_congr fun k _ => by simp [Function.comp]
    rw [h1, h2, Nat.zero_add]
  exact ⟨hAnd, hBnd, hdisj, hAlen, hBlen, hA, hB⟩

theorem auxLane_expect_cutError_le {P : Nat} {B : Rat} (hB : 10000 ≤ B)
    (v : Nat → Bool) (hv : (cutError P v : Rat) < B) :
    let w := ratCeilNat (4 * B / 5)
    sumListRat (fun c => (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) (allFinMaps P w) /
      ((allFinMaps P w).length : Rat) ≤ (595 / 1000 : Rat) * B := by
  intro w
  have hw_pos : 0 < w := by have := auxWidth_ge2 hB; omega
  let L := allFinMaps P w
  have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos hw_pos)
  let z := countZerosRange 0 P v; let A := (List.finRange P).filter fun i => decide (i.val < z) && v i.val; let B_l := (List.finRange P).filter fun j => decide (z ≤ j.val) && !v j.val
  have ⟨hAnd, hBnd, hdisj, hAlen, hBlen, hA, hB'⟩ := errLists_spec P v
  have hsum_le : sumListRat (fun c => (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) L +
      sumListRat (fun c => (doubleHits A B_l c : Rat)) L ≤ (L.length : Rat) * (cutError P v : Rat) := by
    rw [← sumListRat_add, ← sumListRat_const (cutError P v : Rat) L]
    refine sumListRat_mono fun c _ => ?_
    have := Rat.natCast_le_natCast.mpr (cutError_laneRoundNet_le c v hA hB'); rwa [Rat.natCast_add] at this
  have hdiv : sumListRat (fun c => (cutError P (applyCEs (laneRoundNet P w c) v) : Rat)) L / (L.length : Rat) +
      sumListRat (fun c => (doubleHits A B_l c : Rat)) L / (L.length : Rat) ≤ (cutError P v : Rat) := by
    rw [rat_div_add_div]; exact (rat_div_le_iff hLrat).mpr (by rw [Rat.mul_comm]; exact hsum_le)
  have hdh := doubleHits_expect_eq hw_pos hAnd hBnd hAlen hBlen hdisj
  have hres := auxRes_le_595 hB hv; unfold auxRes at hres; rw [hdh] at hdiv; grind

private theorem doubleHits_supp_lip {P w x : Nat} {A B_l : List (Fin P)}
    (hAnd : A.Nodup) (hBnd : B_l.Nodup) (hdisj : ∀ i ∈ A, i ∉ B_l)
    (hAlen : A.length = x) (hBlen : B_l.length = x) :
    let Y : (Fin P → Fin w) → Nat := fun c => w - doubleHits A B_l c
    let supp : Fin P → Bool := fun i => A.any (· == i) || B_l.any (· == i)
    weight supp = 2 * x ∧
    (∀ (g : Fin P → Fin w) (i : Fin P) (u : Fin w), supp i = false → Y (updFin g i u) = Y g) ∧
    (∀ (g : Fin P → Fin w) (i : Fin P) (u : Fin w), (Y g : Rat) - (Y (updFin g i u) : Rat) ≤ 1) := by
  intro Y supp
  have hAB_nd : (A ++ B_l).Nodup := List.nodup_append.mpr ⟨hAnd, hBnd, fun u hu y hy e => hdisj u hu (e ▸ hy)⟩
  have hH_le_w : ∀ c : Fin P → Fin w, doubleHits A B_l c ≤ w := fun c => Nat.le_trans List.countP_le_length (by simp)
  refine ⟨?_, ?_, ?_⟩
  · unfold weight; rw [List.countP_eq_length_filter]
    have h1 := sumListRat_nodup_eq ((List.nodup_finRange P).filter supp) hAB_nd (fun u => by
      simp only [List.mem_filter, List.mem_finRange, true_and, supp, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_append]
      exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => Or.inl (e ▸ ha)) (fun ⟨b, hb, e⟩ => Or.inr (e ▸ hb)),
             fun h => h.elim (fun ha => Or.inl ⟨u, ha, rfl⟩) (fun hb => Or.inr ⟨u, hb, rfl⟩)⟩) (fun _ => (1 : Rat))
    rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one, List.length_append, hAlen, hBlen] at h1
    have := Rat.natCast_inj.mp h1; omega
  · intro g i u hs
    have hiA : i ∉ A := fun h => by simp [supp] at hs; exact hs.1 i h rfl
    have hiB : i ∉ B_l := fun h => by simp [supp] at hs; exact hs.2 i h rfl
    dsimp only [Y]; congr 1; unfold doubleHits; apply List.countP_congr; intro l _
    have h1 : A.any (fun a => updFin g i u a == l) = A.any (fun a => g a == l) :=
      Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨a, ha, hca⟩ => ⟨a, ha, by simpa [updFin, show a ≠ i from fun e => hiA (e ▸ ha)] using hca⟩, fun ⟨a, ha, hca⟩ => ⟨a, ha, by simpa [updFin, show a ≠ i from fun e => hiA (e ▸ ha)] using hca⟩⟩)
    have h2 : B_l.any (fun b => updFin g i u b == l) = B_l.any (fun b => g b == l) :=
      Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨b, hb, hcb⟩ => ⟨b, hb, by simpa [updFin, show b ≠ i from fun e => hiB (e ▸ hb)] using hcb⟩, fun ⟨b, hb, hcb⟩ => ⟨b, hb, by simpa [updFin, show b ≠ i from fun e => hiB (e ▸ hb)] using hcb⟩⟩)
    rw [h1, h2]
  · intro g i u
    have hinc : doubleHits A B_l (updFin g i u) ≤ doubleHits A B_l g + 1 := by
      unfold doubleHits
      have hrm : ∀ (ls : List (Fin w)) (p : Fin w → Bool), ls.Nodup → u ∈ ls → ls.countP p = (if p u then 1 else 0) + (ls.erase u).countP p := by
        intro ls p hnd hu; induction ls with | nil => cases hu | cons a as ih =>
          rw [List.nodup_cons] at hnd; simp only [List.countP_cons, List.erase_cons]
          by_cases hau : a = u; · subst hau; simp; omega
          · have hu' : u ∈ as := by cases hu with | head => exact absurd rfl hau | tail _ h => exact h
            simp only [beq_eq_false_iff_ne.mpr hau, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd.2 hu']; omega
      rw [hrm _ _ (List.nodup_finRange w) (List.mem_finRange u), hrm _ _ (List.nodup_finRange w) (List.mem_finRange u)]
      have hmono := countP_mono ((List.finRange w).erase u)
        (p := fun l => A.any (fun a => updFin g i u a == l) && B_l.any (fun b => updFin g i u b == l))
        (q := fun l => A.any (fun a => g a == l) && B_l.any (fun b => g b == l)) fun l hl h => by
          have hlu : l ≠ u := fun e => (List.nodup_finRange w).not_mem_erase (e ▸ hl)
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h ⊢; rcases h with ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩
          have ha' : g a = l := by
            unfold updFin at hca; by_cases hai : a = i
            · simp [hai] at hca; exact absurd hca.symm hlu
            · simpa [hai] using hca
          have hb' : g b = l := by
            unfold updFin at hcb; by_cases hbi : b = i
            · simp [hbi] at hcb; exact absurd hcb.symm hlu
            · simpa [hbi] using hcb
          exact ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
      split <;> split <;> omega
    have := Rat.natCast_le_natCast.mpr (show Y g ≤ Y (updFin g i u) + 1 by have := hH_le_w g; have := hH_le_w (updFin g i u); dsimp only [Y]; omega)
    rw [Rat.natCast_add] at this; grind

theorem auxLane_single_bad_le {P : Nat} {B : Rat} (hB : 10000 ≤ B)
    (v : Nat → Bool) (hv : (cutError P v : Rat) < B) :
    let w := ratCeilNat (4 * B / 5)
    let bad := (allFinMaps P w).countP fun c =>
      decide ((613 / 1000 : Rat) * B ≤ (cutError P (applyCEs (laneRoundNet P w c) v) : Rat))
    0 < bad →
    ln ((bad : Rat) / ((allFinMaps P w).length : Rat)) ≤ QReal.ofRat (-((31 / 100000 : Rat) * B)) := by
  intro w bad hbad
  have hw_pos : 0 < w := by have := auxWidth_ge2 hB; omega
  let x := cutError P v
  have hx_pos : 0 < x := by
    by_cases hx0 : x = 0
    · exfalso; rcases List.countP_pos_iff.mp hbad with ⟨c, _, hc⟩
      have hle := cutError_applyCEs_le (laneRoundNet_valid P w c) v
      have h0 : cutError P (applyCEs (laneRoundNet P w c) v) = 0 := by dsimp only [x] at hx0; omega
      have hge := decide_eq_true_eq.mp hc; rw [h0, show ((0 : Nat) : Rat) = 0 from rfl] at hge; grind
    · omega
  let L := allFinMaps P w
  have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos (by rw [allFinMaps_length]; exact Nat.pow_pos hw_pos)
  let z := countZerosRange 0 P v; let A := (List.finRange P).filter fun i => decide (i.val < z) && v i.val; let B_l := (List.finRange P).filter fun j => decide (z ≤ j.val) && !v j.val
  have ⟨hAnd, hBnd, hdisj, hAlen, hBlen, hA, hB'⟩ := errLists_spec P v
  let Y : (Fin P → Fin w) → Nat := fun c => w - doubleHits A B_l c
  let supp : Fin P → Bool := fun i => A.any (· == i) || B_l.any (· == i)
  have ⟨hwt_supp, hign, hdiff⟩ := doubleHits_supp_lip (w := w) hAnd hBnd hdisj hAlen hBlen
  have hH_le_w : ∀ c : Fin P → Fin w, doubleHits A B_l c ≤ w := fun c => Nat.le_trans List.countP_le_length (by simp)
  let μ : Rat := (w : Rat) - (x : Rat) + (595 / 1000 : Rat) * B; let s : Rat := (18 / 1000 : Rat) * B
  have hT_nn : 0 ≤ μ + s := by have hw_lo : 4 * B / 5 ≤ (w : Rat) := (ratCeilNat_spec (show 0 ≤ 4 * B / 5 by grind)).1; dsimp only [μ, s, x]; grind
  let T : Nat := ratCeilNat (μ + s)
  have hμY : sumListRat (fun c => (Y c : Rat)) L / (L.length : Rat) ≤ μ := by
    have hsumY : sumListRat (fun c => (Y c : Rat)) L + sumListRat (fun c => (doubleHits A B_l c : Rat)) L = (L.length : Rat) * (w : Rat) := by
      rw [← sumListRat_add, ← sumListRat_const (w : Rat) L]
      exact sumListRat_congr fun c _ => by have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (hH_le_w c)); rwa [Rat.natCast_add] at this
    have hdiv : sumListRat (fun c => (Y c : Rat)) L / (L.length : Rat) + sumListRat (fun c => (doubleHits A B_l c : Rat)) L / (L.length : Rat) = (w : Rat) := by
      rw [rat_div_add_div, hsumY, Rat.mul_comm, rat_mul_div_cancel (by grind)]
    have hdh := doubleHits_expect_eq hw_pos hAnd hBnd hAlen hBlen hdisj
    have hres := auxRes_le_595 hB hv; unfold auxRes at hres; rw [hdh] at hdiv; dsimp only [μ, x]; grind
  have hbad_le : bad ≤ L.countP (fun c => decide (T ≤ Y c)) := by
    refine countP_mono L fun c _ hc => ?_
    have hce := decide_eq_true_eq.mp hc; have hred := cutError_laneRoundNet_le c v hA hB'
    have hYc : (w : Rat) - (x : Rat) + (cutError P (applyCEs (laneRoundNet P w c) v) : Rat) ≤ (Y c : Rat) := by
      have h1 := Rat.natCast_le_natCast.mpr hred; rw [Rat.natCast_add] at h1
      have h2 := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (hH_le_w c)); rw [Rat.natCast_add] at h2
      dsimp only [Y, x]; grind
    exact decide_eq_true ((ratCeilNat_le_iff hT_nn (Y c)).mpr (by dsimp only [μ, s]; grind))
  have hmc := allFinMaps_mcdiarmid_support hw_pos (show 0 ≤ s by dsimp only [s]; grind) (ratCeilNat_spec hT_nn).1 Y supp
    (by rw [hwt_supp]; omega) hμY hign hdiff (Nat.lt_of_lt_of_le hbad hbad_le)
  have hmono := ln_mono (rat_div_pos (rat_natCast_pos hbad) hLrat) (rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr hbad_le) hLrat)
  refine QReal.le_trans (QReal.le_trans hmono hmc) (QReal.ofRat_le_ofRat.mpr ?_)
  rw [hwt_supp, Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]
  have hxr : (0 : Rat) < (x : Rat) := rat_natCast_pos hx_pos
  have hfrac : ((31 / 100000 : Rat) * B) * (2 * (x : Rat)) ≤ 2 * s ^ 2 := by
    dsimp only [s]
    have h1 := rat_mul_le_mul_of_nonneg_right (show (x : Rat) ≤ B by grind) (show 0 ≤ (31 / 100000 : Rat) * B by grind)
    have h2 : 0 ≤ B * B := rat_mul_nonneg (by grind) (by grind); grind
  have hdiv_le := (rat_le_div_iff (show 0 < 2 * (x : Rat) by grind)).mpr hfrac
  rw [show -2 * s ^ 2 / (2 * (x : Rat)) = -(2 * s ^ 2 / (2 * (x : Rat))) by rw [Rat.div_def, Rat.div_def]; grind]; grind

end ReserveLiftAuxLaneProb

end
