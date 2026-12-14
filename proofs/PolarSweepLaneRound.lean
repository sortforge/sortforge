module

public import PolarSweepLane
public import PolarSweepLaneProb
public import ReserveLiftWindow

/-!
# `PolarSweepLaneRound`: Multi-Lane Sweep Round & Double-Hit Concentration

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides `laneRoundNet`, `cutError_laneRoundNet_le`, and `doubleHits_bad_le`
(`Pr[8 * doubleHits < w] ≤ (127/128)^w`).
-/

@[expose] public section

namespace PolarSweepLaneRound

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepProdConc PolarSweepLane PolarSweepLaneProb

def laneWires (N w : Nat) (c : Fin N → Fin w) (l : Fin w) : List Nat :=
  ((List.finRange N).filter (fun i => c i == l)).map Fin.val

def laneRoundNet (N w : Nat) (c : Fin N → Fin w) : List (Nat × Nat) :=
  (List.finRange w).flatMap fun l => laneSweepNet (laneWires N w c l)

def doubleHits {N w : Nat} (A B : List (Fin N)) (c : Fin N → Fin w) : Nat :=
  (List.finRange w).countP fun l => A.any (fun i => c i == l) && B.any (fun j => c j == l)

private theorem laneWires_sorted (N w : Nat) (c : Fin N → Fin w) (l : Fin w) :
    (laneWires N w c l).Pairwise (· < ·) :=
  List.pairwise_map.mpr (((List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simpa using h).filter _).imp fun h => h)

private theorem laneWires_mem (N w : Nat) (c : Fin N → Fin w) (l : Fin w) (x : Nat) :
    x ∈ laneWires N w c l ↔ ∃ h : x < N, c ⟨x, h⟩ = l := by
  simp only [laneWires, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
  exact ⟨fun ⟨i, hi, hix⟩ => ⟨hix ▸ i.isLt, by simpa [← hix] using hi⟩, fun ⟨h, hc⟩ => ⟨⟨x, h⟩, hc, rfl⟩⟩

theorem laneRoundNet_valid (N w : Nat) (c : Fin N → Fin w) :
    ∀ g ∈ laneRoundNet N w c, g.1 < g.2 ∧ g.2 < N := fun g hg => by
  rw [laneRoundNet, List.mem_flatMap] at hg; rcases hg with ⟨l, _, hgl⟩
  have hv := laneSweepNet_valid (laneWires_sorted N w c l) g hgl
  exact ⟨hv.1, ((laneWires_mem N w c l g.2).mp hv.2.2).1⟩

theorem laneRoundNet_length (N w : Nat) (c : Fin N → Fin w) :
    (laneRoundNet N w c).length ≤ 2 * N := by
  have hsum_len : ((List.finRange w).map fun l => (laneWires N w c l).length).sum = N := by
    have hnd : ((List.finRange w).flatMap (laneWires N w c)).Nodup := by
      suffices ∀ ls : List (Fin w), ls.Nodup → (ls.flatMap (laneWires N w c)).Nodup from this _ (List.nodup_finRange w)
      intro ls; induction ls with | nil => intros; exact List.nodup_nil | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨(laneWires_sorted N w c a).imp fun h => Nat.ne_of_lt h, ih hnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy; rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
        obtain ⟨_, hc1⟩ := (laneWires_mem N w c a x).mp hx; obtain ⟨_, hc2⟩ := (laneWires_mem N w c b x).mp hxb
        exact hnd.1 ((hc1.symm.trans hc2) ▸ hb)
    have hmem : ∀ x, x ∈ (List.finRange w).flatMap (laneWires N w c) ↔ x ∈ List.range N := fun x => by
      rw [List.mem_flatMap, List.mem_range]; constructor
      · rintro ⟨l, _, hx⟩; exact ((laneWires_mem N w c l x).mp hx).1
      · intro hx; exact ⟨c ⟨x, hx⟩, List.mem_finRange _, (laneWires_mem N w c _ x).mpr ⟨hx, rfl⟩⟩
    have h1 := countP_eq_of_nodup_mem hnd List.nodup_range hmem (fun _ => true)
    simp only [List.countP_true, List.length_flatMap, List.length_range] at h1; exact h1
  have hle : ∀ (ls : List (Fin w)), (ls.map fun l => (laneSweepNet (laneWires N w c l)).length).sum ≤
      2 * (ls.map fun l => (laneWires N w c l).length).sum := fun ls => by
    induction ls with | nil => simp | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]; have := laneSweepNet_length (laneWires N w c a); omega
  unfold laneRoundNet; rw [List.length_flatMap]; have := hle (List.finRange w); omega

theorem cutError_laneRoundNet_le {N w : Nat} (c : Fin N → Fin w) (v : Nat → Bool)
    {A B : List (Fin N)}
    (hA : ∀ i ∈ A, i.val < countZerosRange 0 N v ∧ v i.val = true)
    (hB : ∀ j ∈ B, countZerosRange 0 N v ≤ j.val ∧ v j.val = false) :
    cutError N (applyCEs (laneRoundNet N w c) v) + doubleHits A B c ≤ cutError N v := by
  let z := countZerosRange 0 N v
  have hval := laneRoundNet_valid N w c
  have hcons : countZerosRange 0 N (applyCEs (laneRoundNet N w c) v) = z := by
    have h1 := countOnesRange_applyCEs_conserved (start := 0) (len := N) (fun g hg => by have := hval g hg; omega) v
    have h2 := countOnesRange_add_zeros 0 N (applyCEs (laneRoundNet N w c) v); have h3 := countOnesRange_add_zeros 0 N v; omega
  have hdisj_lane : ∀ (l : Fin w) (x : Nat), x ∈ laneWires N w c l →
      applyCEs (laneRoundNet N w c) v x = applyCEs (laneSweepNet (laneWires N w c l)) v x := fun l x hx => by
    have hcongr : ∀ (S : List Nat) (gs : List (Nat × Nat)) (u1 u2 : Nat → Bool),
        (∀ g ∈ gs, g.1 ∈ S ∧ g.2 ∈ S) → (∀ y ∈ S, u1 y = u2 y) → ∀ y ∈ S, applyCEs gs u1 y = applyCEs gs u2 y := fun S gs => by
      induction gs with | nil => exact fun _ _ _ h => h | cons g rs ih =>
        intro u1 u2 hin h; have hg := hin g (List.Mem.head _)
        exact ih _ _ (fun g' hg' => hin g' (List.Mem.tail _ hg')) fun y hy => by unfold applyCE; rw [h g.1 hg.1, h g.2 hg.2, h y hy]
    suffices ∀ (ls : List (Fin w)) (u : Nat → Bool), ls.Nodup → l ∈ ls → ∀ y ∈ laneWires N w c l,
        applyCEs (ls.flatMap fun k => laneSweepNet (laneWires N w c k)) u y = applyCEs (laneSweepNet (laneWires N w c l)) u y from
      this (List.finRange w) v (List.nodup_finRange w) (List.mem_finRange l) x hx
    intro ls; induction ls with | nil => intro _ _ h; cases h | cons a as ih =>
      intro u hnd hl y hy; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, applyCEs_append]
      by_cases hal : a = l
      · subst hal; apply applyCEs_frame; intro g hg; rw [List.mem_flatMap] at hg; rcases hg with ⟨b, hb, hgb⟩
        have hv := laneSweepNet_valid (laneWires_sorted N w c b) g hgb
        have hne : ∀ t ∈ laneWires N w c b, t ≠ y := fun t ht e => by
          subst e; obtain ⟨_, h1⟩ := (laneWires_mem N w c b t).mp ht; obtain ⟨_, h2⟩ := (laneWires_mem N w c a t).mp hy
          exact hnd.1 ((h1.symm.trans h2) ▸ hb)
        exact ⟨hne g.1 hv.2.1, hne g.2 hv.2.2⟩
      · have hlas : l ∈ as := by cases hl with | head => exact absurd rfl hal | tail _ h => exact h
        rw [ih _ hnd.2 hlas y hy]
        refine hcongr (laneWires N w c l) _ _ _ (fun g hg => let hv := laneSweepNet_valid (laneWires_sorted N w c l) g hg; ⟨hv.2.1, hv.2.2⟩)
          (fun t ht => applyCEs_frame _ u t fun g hg => by
            have hv := laneSweepNet_valid (laneWires_sorted N w c a) g hg
            have hne : ∀ s ∈ laneWires N w c a, s ≠ t := fun s hs e => by
              subst e; obtain ⟨_, h1⟩ := (laneWires_mem N w c a s).mp hs; obtain ⟨_, h2⟩ := (laneWires_mem N w c l s).mp ht
              exact hal (h1.symm.trans h2)
            exact ⟨hne g.1 hv.2.1, hne g.2 hv.2.2⟩) y hy
  have hpart : ∀ u : Nat → Bool, countOnesRange 0 z u =
      ((List.finRange w).map fun l => ((laneWires N w c l).filter (· < z)).countP u).sum := fun u => by
    rw [countOnesRange_zero_eq_countP]
    have hnd : ((List.finRange w).flatMap fun l => (laneWires N w c l).filter (· < z)).Nodup := by
      suffices ∀ ls : List (Fin w), ls.Nodup → (ls.flatMap fun l => (laneWires N w c l).filter (· < z)).Nodup from this _ (List.nodup_finRange w)
      intro ls; induction ls with | nil => intros; exact List.nodup_nil | cons a as ih =>
        intro hnd; rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
        refine ⟨((laneWires_sorted N w c a).filter _).imp fun h => Nat.ne_of_lt h, ih hnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy; rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
        obtain ⟨_, h1⟩ := (laneWires_mem N w c a x).mp (List.mem_filter.mp hx).1
        obtain ⟨_, h2⟩ := (laneWires_mem N w c b x).mp (List.mem_filter.mp hxb).1
        exact hnd.1 ((h1.symm.trans h2) ▸ hb)
    have hzN : z ≤ N := countZerosRange_le 0 N v
    have hmem : ∀ x, x ∈ List.range z ↔ x ∈ (List.finRange w).flatMap fun l => (laneWires N w c l).filter (· < z) := fun x => by
      rw [List.mem_range, List.mem_flatMap]; constructor
      · intro hx; exact ⟨c ⟨x, by omega⟩, List.mem_finRange _, List.mem_filter.mpr ⟨(laneWires_mem N w c _ x).mpr ⟨by omega, rfl⟩, decide_eq_true hx⟩⟩
      · rintro ⟨l, _, hx⟩; exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    rw [countP_eq_of_nodup_mem List.nodup_range hnd hmem u, List.countP_flatMap]; rfl
  unfold cutError; rw [hcons, hpart (applyCEs (laneRoundNet N w c) v), hpart v]; unfold doubleHits
  suffices ∀ ls : List (Fin w),
      (ls.map fun l => ((laneWires N w c l).filter (· < z)).countP (applyCEs (laneRoundNet N w c) v)).sum +
      ls.countP (fun l => A.any (fun i => c i == l) && B.any (fun j => c j == l)) ≤
      (ls.map fun l => ((laneWires N w c l).filter (· < z)).countP v).sum from this (List.finRange w)
  intro ls; induction ls with | nil => simp | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    have hcon : ((laneWires N w c l).filter (· < z)).countP (applyCEs (laneRoundNet N w c) v) =
        ((laneWires N w c l).filter (· < z)).countP (applyCEs (laneSweepNet (laneWires N w c l)) v) :=
      List.countP_congr fun x hx => by rw [hdisj_lane l x (List.mem_filter.mp hx).1]
    rw [hcon]
    cases hhit : A.any (fun i => c i == l) && B.any (fun j => c j == l)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hle := countP_filter_lt_applyCEs_le ((laneWires_sorted N w c l).imp fun h => Nat.ne_of_lt h) z
        (laneSweepNet_valid (laneWires_sorted N w c l)) v; omega
    · simp only [↓reduceIte]; rcases (Bool.and_eq_true _ _).mp hhit with ⟨hA', hB'⟩
      rcases List.any_eq_true.mp hA' with ⟨i, hiA, hci⟩; rcases List.any_eq_true.mp hB' with ⟨j, hjB, hcj⟩
      have h1 : ((laneWires N w c l).filter (· < z)).any v = true := List.any_eq_true.mpr
        ⟨i.val, List.mem_filter.mpr ⟨(laneWires_mem N w c l i.val).mpr ⟨i.isLt, beq_iff_eq.mp hci⟩, decide_eq_true (hA i hiA).1⟩, (hA i hiA).2⟩
      have h0 : ((laneWires N w c l).filter (fun x => decide (z ≤ x))).any (fun x => !v x) = true := List.any_eq_true.mpr
        ⟨j.val, List.mem_filter.mpr ⟨(laneWires_mem N w c l j.val).mpr ⟨j.isLt, beq_iff_eq.mp hcj⟩, decide_eq_true (hB j hjB).1⟩, by simp [(hB j hjB).2]⟩
      have hred := laneSweepNet_reduces (laneWires_sorted N w c l) z v h1 h0; omega

private theorem one_sub_inv_pow_le_half {w : Nat} (hw : 0 < w) :
    (((w - 1 : Nat) : Rat) / (w : Rat)) ^ w ≤ 1 / 2 := by
  by_cases hw1 : w = 1
  · subst hw1; simp only [Nat.sub_self, Rat.pow_one]; grind
  · have hpos : (0 : Rat) < ((w - 1 : Nat) : Rat) / (w : Rat) :=
      rat_div_pos (rat_natCast_pos (by omega)) (rat_natCast_pos hw)
    have hln : ln ((((w - 1 : Nat) : Rat) / (w : Rat)) ^ w) ≤ ln (1 / 2 : Rat) := by
      rw [ln_pow hpos w]
      have hln_half : ln (1 / 2 : Rat) = -ln 2 := by
        rw [ln_div (by grind) (by grind), ln_one, QReal.sub_eq_add_neg, QReal.zero_add]
      rw [hln_half]
      have h1 := ln_le_sub_one hpos
      have hwne : (w : Rat) ≠ 0 := by have := rat_natCast_pos hw; grind
      have hsub : ((w - 1 : Nat) : Rat) / (w : Rat) - 1 = -(1 / (w : Rat)) := by
        have hwm1 : ((w - 1 : Nat) : Rat) = (w : Rat) - 1 := by
          have := congrArg (fun k : Nat => (k : Rat)) (show w - 1 + 1 = w by omega); rw [Rat.natCast_add] at this; grind
        rw [hwm1, ← rat_div_sub_div, show (w : Rat) / (w : Rat) = 1 by rw [Rat.div_def, Rat.mul_inv_cancel _ hwne]]; grind
      rw [hsub] at h1
      have hs := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg w) h1
      rw [← qreal_ofRat_mul, show (w : Rat) * -(1 / (w : Rat)) = -1 by rw [Rat.div_def]; grind] at hs
      exact QReal.le_trans hs (by have := qreal_neg_le_neg ln_two_le_one; rwa [← QReal.ofRat_neg] at this)
    exact le_of_ln_le (rat_pow_pos hpos w) (by grind) hln

theorem doubleHits_bad_le {N w : Nat} (hw : 0 < w) {A B : List (Fin N)}
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hAlen : A.length = w) (hBlen : B.length = w)
    (hdisj : ∀ i ∈ A, i ∉ B) :
    ((allFinMaps N w).countP (fun c => decide (8 * doubleHits A B c < w)) : Rat) /
      ((allFinMaps N w).length : Rat) ≤ (127 / 128 : Rat) ^ w := by
  let L := allFinMaps N w
  have hLpos : 0 < L.length := by rw [allFinMaps_length]; exact Nat.pow_pos hw
  have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos hLpos
  have hLne : (L.length : Rat) ≠ 0 := by grind
  have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr ⟨hAnd, hBnd, fun x hx y hy e => hdisj x hx (e ▸ hy)⟩
  have hmean : (w : Rat) / 4 ≤ sumListRat (fun c => (doubleHits A B c : Rat)) L / (L.length : Rat) := by
    have hlin : sumListRat (fun c => (doubleHits A B c : Rat)) L =
        sumListRat (fun l => sumListRat (fun c => if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) L) (List.finRange w) := by
      rw [sumListRat_swap]; exact sumListRat_congr fun c _ => by rw [sumListRat_ind_eq_countP]; rfl
    rw [hlin]
    have hN_ge : 2 * w ≤ N := by
      have h1 := sumListRat_nodup_eq hAB_nd ((List.nodup_finRange N).filter (fun i => (A ++ B).any (· == i)))
        (fun x => by simp only [List.mem_filter, List.mem_finRange, true_and, List.any_eq_true, beq_iff_eq]
                     exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩) (fun _ => (1 : Rat))
      rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one, List.length_append, hAlen, hBlen] at h1
      have h2 := Rat.natCast_inj.mp h1; have h3 := List.length_filter_le (fun i => (A ++ B).any (· == i)) (List.finRange N)
      rw [List.length_finRange] at h3; omega
    have hlen_eq : (L.length : Rat) = (w : Rat) ^ N := by
      have hpow : ∀ k : Nat, ((w ^ k : Nat) : Rat) = (w : Rat) ^ k := fun k => by
        induction k with | zero => rfl | succ t ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]
      rw [show L.length = w ^ N from allFinMaps_length N w, hpow]
    let q : Rat := ((w - 1 : Nat) : Rat) / (w : Rat)
    have hqw : q ^ w ≤ 1 / 2 := one_sub_inv_pow_le_half hw
    have hwne : (w : Rat) ≠ 0 := by have := rat_natCast_pos hw; grind
    have hfac : ∀ s : Nat, s ≤ N → (((w - 1 : Nat) : Rat) ^ s) * ((w : Rat) ^ (N - s)) = q ^ s * (w : Rat) ^ N := fun s hs => by
      have hqpow : q ^ s * (w : Rat) ^ s = ((w - 1 : Nat) : Rat) ^ s := by
        induction s with | zero => simp [Rat.pow_zero] | succ t ih =>
          rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]; have : q * (w : Rat) = ((w - 1 : Nat) : Rat) := rat_div_mul_cancel hwne; grind
      have hN_split : (w : Rat) ^ N = (w : Rat) ^ s * (w : Rat) ^ (N - s) := by
        conv => lhs; rw [show N = s + (N - s) by omega]
        exact PolarSweepConc.rat_pow_add (w : Rat) s (N - s)
      rw [hN_split, ← Rat.mul_assoc, hqpow]
    have hper : ∀ l : Fin w, (1 / 4 : Rat) * (L.length : Rat) ≤
        sumListRat (fun c => if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) L := fun l => by
      have hie : ∀ c : Fin N → Fin w,
          (if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) =
          (1 : Rat) - (if A.any (fun i => c i == l) then (0 : Rat) else 1) -
          (if B.any (fun j => c j == l) then (0 : Rat) else 1) +
          (if (A ++ B).any (fun i => c i == l) then (0 : Rat) else 1) := fun c => by
        rw [List.any_append]; cases A.any (fun i => c i == l) <;> cases B.any (fun j => c j == l) <;> simp <;> grind
      have hsp : ∀ f1 f2 : (Fin N → Fin w) → Rat, sumListRat (fun c => f1 c - f2 c) L = sumListRat f1 L - sumListRat f2 L := fun f1 f2 => by
        have := sumListRat_add (fun c => f1 c - f2 c) f2 L; rw [sumListRat_congr (g := f1) (fun c _ => by grind)] at this; grind
      rw [sumListRat_congr fun c _ => hie c, sumListRat_add, hsp, hsp, sumListRat_const, Rat.mul_one,
          allFinMaps_count_avoid hw l A hAnd, allFinMaps_count_avoid hw l B hBnd, allFinMaps_count_avoid hw l (A ++ B) hAB_nd,
          hAlen, hBlen, show (A ++ B).length = 2 * w by rw [List.length_append, hAlen, hBlen]; omega,
          hfac w (by omega), hfac (2 * w) hN_ge, hlen_eq, show 2 * w = w + w by omega, PolarSweepConc.rat_pow_add q w w]
      have hsq : (1 / 4 : Rat) ≤ (1 - q ^ w) * (1 - q ^ w) := by
        have h1 : (1 / 2 : Rat) ≤ 1 - q ^ w := by grind
        have := rat_mul_le_mul_of_nonneg_right h1 (by grind : (0 : Rat) ≤ 1 / 2)
        have := rat_mul_le_mul_of_nonneg_right h1 (by grind : (0 : Rat) ≤ 1 - q ^ w); grind
      have := rat_mul_le_mul_of_nonneg_right hsq (rat_pow_nonneg (rat_natCast_nonneg w) N); grind
    have hsum : sumListRat (fun _ : Fin w => (1 / 4 : Rat) * (L.length : Rat)) (List.finRange w) ≤
        sumListRat (fun l => sumListRat (fun c => if A.any (fun i => c i == l) && B.any (fun j => c j == l) then (1 : Rat) else 0) L) (List.finRange w) :=
      sumListRat_mono fun l _ => hper l
    rw [sumListRat_const, List.length_finRange] at hsum; exact (rat_le_div_iff hLrat).mpr (by grind)
  by_cases hcnt0 : L.countP (fun c => decide (8 * doubleHits A B c < w)) = 0
  · rw [show (allFinMaps N w).countP (fun c => decide (8 * doubleHits A B c < w)) = 0 from hcnt0]
    rw [show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / ((allFinMaps N w).length : Rat) = 0 by rw [Rat.div_def]; grind]
    exact rat_pow_nonneg (show (0 : Rat) ≤ 127 / 128 by grind) w
  · let Y : (Fin N → Fin w) → Nat := fun c => w - doubleHits A B c
    let supp : Fin N → Bool := fun i => A.any (· == i) || B.any (· == i)
    have hH_le_w : ∀ c : Fin N → Fin w, doubleHits A B c ≤ w := fun c => Nat.le_trans List.countP_le_length (by simp)
    have hwt_supp : weight supp = 2 * w := by
      unfold weight; rw [List.countP_eq_length_filter]
      have h1 := sumListRat_nodup_eq ((List.nodup_finRange N).filter supp) hAB_nd (fun x => by
        simp only [List.mem_filter, List.mem_finRange, true_and, supp, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_append]
        exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => Or.inl (e ▸ ha)) (fun ⟨b, hb, e⟩ => Or.inr (e ▸ hb)),
               fun h => h.elim (fun ha => Or.inl ⟨x, ha, rfl⟩) (fun hb => Or.inr ⟨x, hb, rfl⟩)⟩) (fun _ => (1 : Rat))
      rw [sumListRat_const, sumListRat_const, Rat.mul_one, Rat.mul_one, List.length_append, hAlen, hBlen] at h1
      have := Rat.natCast_inj.mp h1; omega
    have hign : ∀ (g : Fin N → Fin w) (i : Fin N) (v : Fin w), supp i = false → Y (updFin g i v) = Y g := fun g i v hs => by
      have hiA : i ∉ A := fun h => by simp [supp] at hs; exact hs.1 i h rfl
      have hiB : i ∉ B := fun h => by simp [supp] at hs; exact hs.2 i h rfl
      dsimp only [Y]; congr 1; unfold doubleHits; apply List.countP_congr; intro l _
      have h1 : A.any (fun a => updFin g i v a == l) = A.any (fun a => g a == l) :=
        Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨a, ha, hca⟩ => ⟨a, ha, by simpa [updFin, show a ≠ i from fun e => hiA (e ▸ ha)] using hca⟩, fun ⟨a, ha, hca⟩ => ⟨a, ha, by simpa [updFin, show a ≠ i from fun e => hiA (e ▸ ha)] using hca⟩⟩)
      have h2 : B.any (fun b => updFin g i v b == l) = B.any (fun b => g b == l) :=
        Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, beq_iff_eq]; exact ⟨fun ⟨b, hb, hcb⟩ => ⟨b, hb, by simpa [updFin, show b ≠ i from fun e => hiB (e ▸ hb)] using hcb⟩, fun ⟨b, hb, hcb⟩ => ⟨b, hb, by simpa [updFin, show b ≠ i from fun e => hiB (e ▸ hb)] using hcb⟩⟩)
      rw [h1, h2]
    have hdiff : ∀ (g : Fin N → Fin w) (i : Fin N) (v : Fin w), (Y g : Rat) - (Y (updFin g i v) : Rat) ≤ 1 := fun g i v => by
      have hinc : doubleHits A B (updFin g i v) ≤ doubleHits A B g + 1 := by
        unfold doubleHits
        have hrm : ∀ (ls : List (Fin w)) (p : Fin w → Bool), ls.Nodup → v ∈ ls → ls.countP p = (if p v then 1 else 0) + (ls.erase v).countP p := by
          intro ls p hnd hv; induction ls with | nil => cases hv | cons a as ih =>
            rw [List.nodup_cons] at hnd; simp only [List.countP_cons, List.erase_cons]
            by_cases hav : a = v; · subst hav; simp; omega
            · have hv' : v ∈ as := by cases hv with | head => exact absurd rfl hav | tail _ h => exact h
              simp only [beq_eq_false_iff_ne.mpr hav, Bool.false_eq_true, ↓reduceIte, List.countP_cons, ih hnd.2 hv']; omega
        rw [hrm _ _ (List.nodup_finRange w) (List.mem_finRange v), hrm _ _ (List.nodup_finRange w) (List.mem_finRange v)]
        have hmono := countP_mono ((List.finRange w).erase v)
          (p := fun l => A.any (fun a => updFin g i v a == l) && B.any (fun b => updFin g i v b == l))
          (q := fun l => A.any (fun a => g a == l) && B.any (fun b => g b == l)) fun l hl h => by
            have hlv : l ≠ v := fun e => (List.nodup_finRange w).not_mem_erase (e ▸ hl)
            simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h ⊢; rcases h with ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩
            have ha' : g a = l := by unfold updFin at hca; by_cases hai : a = i; · simp [hai] at hca; exact absurd hca.symm hlv
                                     · simpa [hai] using hca
            have hb' : g b = l := by unfold updFin at hcb; by_cases hbi : b = i; · simp [hbi] at hcb; exact absurd hcb.symm hlv
                                     · simpa [hbi] using hcb
            exact ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩
        split <;> split <;> omega
      have h1 := hH_le_w g; have h2 := hH_le_w (updFin g i v)
      have := Rat.natCast_le_natCast.mpr (show Y g ≤ Y (updFin g i v) + 1 by dsimp only [Y]; omega)
      rw [Rat.natCast_add] at this; grind
    have hmgf := allFinMaps_mgf_bound_support hw (by grind : (0 : Rat) < 1 / 8) Y supp hign hdiff
    rw [hwt_supp] at hmgf
    have hμY : sumListRat (fun c => (Y c : Rat)) L / (L.length : Rat) ≤ (3 / 4 : Rat) * (w : Rat) := by
      have hsumY : sumListRat (fun c => (Y c : Rat)) L + sumListRat (fun c => (doubleHits A B c : Rat)) L = (L.length : Rat) * (w : Rat) := by
        rw [← sumListRat_add, ← sumListRat_const (w : Rat) L]
        exact sumListRat_congr fun c _ => by
          have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (hH_le_w c)); rwa [Rat.natCast_add] at this
      have hdiv : sumListRat (fun c => (Y c : Rat)) L / (L.length : Rat) + sumListRat (fun c => (doubleHits A B c : Rat)) L / (L.length : Rat) = (w : Rat) := by
        rw [rat_div_add_div, hsumY, Rat.mul_comm, rat_mul_div_cancel hLne]
      grind
    let t := w - (w - 1) / 8
    have hbad_eq : L.countP (fun c => decide (8 * doubleHits A B c < w)) = L.countP (fun c => decide (t ≤ Y c)) :=
      List.countP_congr fun c _ => by have := hH_le_w c; dsimp only [Y, t]; simp only [decide_eq_true_eq]; omega
    have ht_ge : sumListRat (fun c => (Y c : Rat)) L / (L.length : Rat) + (w : Rat) / 8 ≤ (t : Rat) := by
      have hrat := Rat.natCast_le_natCast.mpr (show 7 * w ≤ 8 * t by dsimp only [t]; omega)
      rw [Rat.natCast_mul, Rat.natCast_mul] at hrat; grind
    have hmk := qreal_markov_upper hLpos (by grind : (0 : Rat) < 1 / 8) (show (0 : Rat) ≤ (w : Rat) / 8 by have := rat_natCast_nonneg w; grind)
      ht_ge hmgf (by rw [← hbad_eq]; omega)
    rw [← hbad_eq] at hmk
    have hln_rhs : QReal.ofRat (-((w : Rat) / 8) * (1 / 8 - (1 / 8) ^ 2 / 2)) + QReal.ofRat (((2 * w : Nat) : Rat) * mgfConst (1 / 8)) ≤
        ln ((127 / 128 : Rat) ^ w) := by
      rw [← QReal.ofRat_add, ln_pow (by grind) w]
      have hln127 : QReal.ofRat (-(1 / 127 : Rat)) ≤ ln (127 / 128 : Rat) := by
        have h1 := qreal_neg_le_neg (ln_le_sub_one (by grind : (0 : Rat) < 128 / 127))
        rwa [← ln_inv (by grind : (0 : Rat) < 128 / 127), show (128 / 127 : Rat)⁻¹ = 127 / 128 by grind,
             ← QReal.ofRat_neg, show -(128 / 127 - 1 : Rat) = -(1 / 127) by grind] at h1
      refine QReal.le_trans (QReal.ofRat_le_ofRat.mpr ?_) (by rw [qreal_ofRat_mul]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg w) hln127)
      rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl]; unfold mgfConst
      have hw0 := rat_natCast_nonneg w; grind
    have hcnt_pos : 0 < L.countP (fun c => decide (8 * doubleHits A B c < w)) := Nat.pos_of_ne_zero hcnt0
    exact le_of_ln_le (rat_div_pos (rat_natCast_pos hcnt_pos) hLrat) (rat_pow_pos (show (0 : Rat) < 127 / 128 by grind) w) (QReal.le_trans hmk hln_rhs)

end PolarSweepLaneRound

end
