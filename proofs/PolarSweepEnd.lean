module

public import PolarSweepLaneRound

/-!
# `PolarSweepEnd`: Small-Allowance Lane Sweeps (`paper/polar_sweep.tex` Lemma 4)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves Lemma 4 (`exists_small_allowance_halver`): for `w ≥ T0 ≥ 1`, `N ≥ 1`, and a nonempty
family `F` of binary words on `N` wires with `ln |F| ≤ 16 * T0` and `cutError N x ≤ 2 * w`,
there exists a standard comparator network on `N` wires of size `≤ 2^15 * N` bringing
`cutError N` down to `≤ w` on every `x ∈ F`.
-/

@[expose] public section

namespace PolarSweepEnd

open DarbouxLog SubtreeBudgetLog SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb ReserveLiftCore ReserveLiftWindow
open PolarSweepConc PolarSweepLaneRound

private def potPsi (q : Rat) : Nat → Nat → Rat
  | _, 0 => 0
  | 0, _ + 1 => 1
  | rem + 1, s + 1 => q * potPsi q rem (s + 1) + (1 - q) * potPsi q rem s

private theorem potPsi_mono {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ rem s, potPsi q rem s ≤ potPsi q rem (s + 1)
  | 0, 0 => by simp only [potPsi]; grind
  | 0, _ + 1 => by simp only [potPsi]; grind
  | rem + 1, 0 => by
    simp only [potPsi, Rat.mul_zero, Rat.add_zero]
    have h1 := potPsi_mono hq0 hq1 rem 0; simp only [potPsi] at h1; exact rat_mul_nonneg hq0 h1
  | rem + 1, s + 1 => by
    simp only [potPsi]
    have h1 := potPsi_mono hq0 hq1 rem (s + 1); have h2 := potPsi_mono hq0 hq1 rem s
    have := rat_mul_le_mul_of_nonneg_right h1 hq0; have := rat_mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 - q by grind); grind

private theorem potPsi_le_bound {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ rem s, potPsi q rem s ≤ ((rem + 1 : Nat) : Rat) ^ s * q ^ (rem - s)
  | rem, 0 => by simp only [potPsi, Rat.pow_zero, Rat.one_mul]; exact rat_pow_nonneg hq0 _
  | 0, s + 1 => by
    simp only [potPsi, Nat.zero_add, Nat.zero_sub, Rat.pow_zero, Rat.mul_one, show ((1 : Nat) : Rat) = 1 from rfl]
    have h1 : ∀ k : Nat, (1 : Rat) ^ k = 1 := fun k => by induction k with | zero => rfl | succ t ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    rw [h1]; exact Rat.le_refl
  | rem + 1, s + 1 => by
    simp only [potPsi]
    have ih1 := potPsi_le_bound hq0 hq1 rem (s + 1); have ih2 := potPsi_le_bound hq0 hq1 rem s
    have hpow_step : ((rem + 1 : Nat) : Rat) ^ (s + 1) + ((rem + 1 : Nat) : Rat) ^ s ≤ ((rem + 2 : Nat) : Rat) ^ (s + 1) := by
      have hbi : ∀ a : Rat, 0 ≤ a → ∀ k : Nat, a ^ (k + 1) + a ^ k ≤ (a + 1) ^ (k + 1) := fun a ha k => by
        induction k with
        | zero => simp only [Nat.zero_add, Rat.pow_one, Rat.pow_zero]; grind
        | succ t iht =>
          have h1 : (a + 1) ^ (t + 2) = (a + 1) ^ (t + 1) * a + (a + 1) ^ (t + 1) := by rw [Rat.pow_succ]; grind
          have h2 := rat_mul_le_mul_of_nonneg_right iht ha
          have h3 : (0 : Rat) ≤ (a + 1) ^ (t + 1) := rat_pow_nonneg (by grind) (t + 1)
          have h5 : a ^ (t + 2) + a ^ (t + 1) = (a ^ (t + 1) + a ^ t) * a := by rw [Rat.pow_succ a (t + 1), Rat.pow_succ a t]; grind
          rw [h1, h5]; grind
      have hcast : ((rem + 2 : Nat) : Rat) = ((rem + 1 : Nat) : Rat) + 1 := by
        rw [show rem + 2 = (rem + 1) + 1 by omega, Rat.natCast_add]; rfl
      rw [hcast]; exact hbi ((rem + 1 : Nat) : Rat) (rat_natCast_nonneg _) s
    have hq_nonneg : 0 ≤ q ^ (rem - s) := rat_pow_nonneg hq0 _
    have h1mq : 0 ≤ 1 - q := by grind
    have hbound1 : q * potPsi q rem (s + 1) ≤ ((rem + 1 : Nat) : Rat) ^ (s + 1) * q ^ (rem - s) := by
      have hm := rat_mul_le_mul_of_nonneg_right ih1 hq0
      by_cases hsr : s < rem
      · have heq : rem - s = (rem - (s + 1)) + 1 := by omega
        rw [heq, Rat.pow_succ q (rem - (s + 1)), Rat.mul_comm q, ← Rat.mul_assoc]; exact hm
      · have h0a : rem - (s + 1) = 0 := by omega
        have h0b : rem - s = 0 := by omega
        rw [h0a, Rat.pow_zero, Rat.mul_one] at hm; rw [h0b, Rat.pow_zero, Rat.mul_one]
        have := rat_mul_le_mul_of_nonneg_right hq1 (rat_pow_nonneg (rat_natCast_nonneg (rem + 1)) (s + 1)); grind
    have hbound2 : (1 - q) * potPsi q rem s ≤ ((rem + 1 : Nat) : Rat) ^ s * q ^ (rem - s) := by
      have hm := rat_mul_le_mul_of_nonneg_right ih2 h1mq
      have := rat_mul_le_mul_of_nonneg_right (show 1 - q ≤ 1 by grind) (rat_mul_nonneg (rat_pow_nonneg (rat_natCast_nonneg (rem + 1)) s) hq_nonneg); grind
    rw [show rem + 1 - (s + 1) = rem - s by omega, show rem + 1 + 1 = rem + 2 by omega]
    have := rat_mul_le_mul_of_nonneg_right hpow_step hq_nonneg; grind

private theorem init_pot_lt_one {T0 w F_len : Nat} (hT0 : 1 ≤ T0) (hw : T0 ≤ w) (hFpos : 0 < F_len)
    (hFln : ln (F_len : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat)) :
    (F_len : Rat) * potPsi ((127 / 128 : Rat) ^ w) (2 ^ 14) 8 < 1 := by
  let q : Rat := (127 / 128 : Rat) ^ w
  have hq0 : 0 ≤ q := rat_pow_nonneg (by grind) w
  have hq1 : q ≤ 1 := by
    have h1 : ∀ k : Nat, (1 : Rat) ^ k = 1 := fun k => by induction k with | zero => rfl | succ t ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    have := rat_pow_le_pow (by grind : (0 : Rat) ≤ 127 / 128) (by grind : (127 / 128 : Rat) ≤ 1) w; rwa [h1] at this
  have hqpos : 0 < q := rat_pow_pos (by grind) w
  have hF_rat := rat_natCast_pos hFpos
  have hprod_le : (F_len : Rat) * potPsi q (2 ^ 14) 8 ≤ (F_len : Rat) * (((2 ^ 14 + 1 : Nat) : Rat) ^ 8 * q ^ (2 ^ 14 - 8)) := by
    have := rat_mul_le_mul_of_nonneg_right (potPsi_le_bound hq0 hq1 (2 ^ 14) 8) (by grind : (0 : Rat) ≤ (F_len : Rat)); grind
  have hpos_lhs : 0 < (F_len : Rat) * (((2 ^ 14 + 1 : Nat) : Rat) ^ 8 * q ^ (2 ^ 14 - 8)) :=
    rat_mul_pos hF_rat (rat_mul_pos (rat_pow_pos (by grind) 8) (rat_pow_pos hqpos _))
  by_cases hge : 1 ≤ (F_len : Rat) * (((2 ^ 14 + 1 : Nat) : Rat) ^ 8 * q ^ (2 ^ 14 - 8))
  · exfalso
    have hln0 : (0 : QReal) ≤ ln ((F_len : Rat) * (((2 ^ 14 + 1 : Nat) : Rat) ^ 8 * q ^ (2 ^ 14 - 8))) := ln_nonneg hge
    rw [ln_mul hF_rat (rat_mul_pos (rat_pow_pos (by grind) 8) (rat_pow_pos hqpos _)),
        ln_mul (rat_pow_pos (by grind) 8) (rat_pow_pos hqpos _),
        ln_pow (by grind) 8, ln_pow hqpos (2 ^ 14 - 8), ln_pow (by grind) w] at hln0
    have hpow_le : ln ((2 ^ 14 + 1 : Nat) : Rat) ≤ (15 : Rat) • ln 2 := by
      have hle : ((2 ^ 14 + 1 : Nat) : Rat) ≤ (2 : Rat) ^ 15 := by
        have h1 : (2 ^ 14 + 1 : Nat) ≤ 2 ^ 15 := by decide
        have h2 := Rat.natCast_le_natCast.mpr h1
        have h3 : ((2 ^ 15 : Nat) : Rat) = (2 : Rat) ^ 15 := by
          have : ∀ k : Nat, ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := fun k => by
            induction k with | zero => rfl | succ t ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]; rfl
          exact this 15
        rwa [h3] at h2
      have := ln_mono (by grind) hle; rwa [ln_pow (by grind) 15] at this
    have hln2_hi : ln 2 ≤ QReal.ofRat (7 / 10) := by
      have h2 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 25 / 49) ln_two_upper_1245
      rw [QReal.smul_smul, show (25 / 49 : Rat) * (49 / 25) = 1 by grind, QReal.one_smul, ← qreal_ofRat_mul] at h2
      exact QReal.le_trans h2 (QReal.ofRat_le_ofRat.mpr (by grind))
    have h127_hi : ln (127 / 128 : Rat) ≤ QReal.ofRat (-(253 / 32258 : Rat)) := by
      have h1 := ln_one_add_ge_quad (by grind : (0 : Rat) ≤ 1 / 127)
      rw [show (1 + 1 / 127 : Rat) = 128 / 127 by grind, show (1 / 127 - (1 / 127) ^ 2 / 2 : Rat) = 253 / 32258 by grind] at h1
      have h2 := qreal_neg_le_neg h1
      rwa [← ln_inv (by grind : (0 : Rat) < 128 / 127), show (128 / 127 : Rat)⁻¹ = 127 / 128 by grind, ← QReal.ofRat_neg] at h2
    have ht1 : (8 : Rat) • ln ((2 ^ 14 + 1 : Nat) : Rat) ≤ QReal.ofRat 84 := by
      have := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 8) (QReal.le_trans hpow_le (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 15) hln2_hi))
      rwa [← qreal_ofRat_mul, ← qreal_ofRat_mul, show (8 : Rat) * (15 * (7 / 10)) = 84 by grind] at this
    have ht2 : (((2 ^ 14 - 8 : Nat) : Rat) • ((w : Rat) • ln (127 / 128 : Rat))) ≤ QReal.ofRat (-(128 : Rat) * (w : Rat)) := by
      rw [QReal.smul_smul]
      have := QReal.smul_le_smul_of_nonneg (rat_mul_nonneg (rat_natCast_nonneg (2 ^ 14 - 8)) (rat_natCast_nonneg w)) h127_hi
      rw [← qreal_ofRat_mul] at this
      refine QReal.le_trans this (QReal.ofRat_le_ofRat.mpr ?_)
      rw [show (2 ^ 14 - 8 : Nat) = 16376 by decide]
      have hw0 := rat_natCast_nonneg w; grind
    have htot := QReal.le_trans hln0 (QReal.add_le_add hFln (QReal.add_le_add ht1 ht2))
    rw [← QReal.ofRat_add, ← QReal.ofRat_add] at htot
    have hrat := QReal.ofRat_le_ofRat.mp htot
    have hT0w : (T0 : Rat) ≤ (w : Rat) := Rat.natCast_le_natCast.mpr hw
    have hT01 : (1 : Rat) ≤ (T0 : Rat) := Rat.natCast_le_natCast.mpr hT0
    rw [Rat.natCast_mul, show ((16 : Nat) : Rat) = 16 from rfl] at hrat; grind
  · grind

/-- **Lemma 4 (`paper/polar_sweep.tex`):** For `w ≥ T0 ≥ 1`, `N ≥ 1`, and a nonempty family `F`
    with `ln |F| ≤ 16 * T0` and `cutError N x ≤ 2 * w`, there exists a standard comparator
    network on `N` wires of size `≤ 2^15 * N` bringing `cutError N` down to `≤ w` on `F`. -/
theorem exists_small_allowance_halver {N T0 w : Nat} (_hN : 1 ≤ N) (hT0 : 1 ≤ T0) (hw : T0 ≤ w)
    (F : List (Nat → Bool)) (hFpos : 0 < F.length)
    (hFln : ln (F.length : Rat) ≤ QReal.ofRat ((16 * T0 : Nat) : Rat))
    (hFerr : ∀ x ∈ F, cutError N x ≤ 2 * w) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      net.length ≤ 2 ^ 15 * N ∧
      ∀ x ∈ F, cutError N (applyCEs net x) ≤ w := by
  have hwpos : 0 < w := by omega
  let q : Rat := (127 / 128 : Rat) ^ w
  have hq0 : 0 ≤ q := rat_pow_nonneg (by grind) w
  have hq1 : q ≤ 1 := by
    have h1 : ∀ k : Nat, (1 : Rat) ^ k = 1 := fun k => by induction k with | zero => rfl | succ t ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    have := rat_pow_le_pow (by grind : (0 : Rat) ≤ 127 / 128) (by grind : (127 / 128 : Rat) ≤ 1) w; rwa [h1] at this
  have hstep : ∀ (rem : Nat) (cur : List ((Nat → Bool) × Nat)),
      (∀ p ∈ cur, cutError N p.1 ≤ w + (p.2 * w + 7) / 8 ∧ p.2 ≤ 8) →
      sumListRat (fun p => potPsi q rem p.2) cur < 1 →
      ∃ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧ net.length ≤ 2 * rem * N ∧
        ∀ p ∈ cur, cutError N (applyCEs net p.1) ≤ w := by
    intro rem; induction rem with
    | zero =>
      intro cur hinv hpot; refine ⟨[], fun _ h => (by cases h), Nat.zero_le _, fun p hp => ?_⟩
      have h0 : p.2 = 0 := by
        by_cases hz : p.2 = 0; · exact hz
        · exfalso
          have hmem : ∀ l : List ((Nat → Bool) × Nat), p ∈ l → (∀ x ∈ l, (0 : Rat) ≤ potPsi q 0 x.2) →
              potPsi q 0 p.2 ≤ sumListRat (fun x => potPsi q 0 x.2) l := fun l => by
            induction l with | nil => intro h; cases h | cons a as ihl =>
              intro hp' ha; simp only [sumListRat]
              cases hp' with
              | head => have : 0 ≤ sumListRat (fun x => potPsi q 0 x.2) as := by
                          rw [← show sumListRat (fun _ => (0 : Rat)) as = 0 by rw [sumListRat_const]; grind]
                          exact sumListRat_mono fun x hx => ha x (List.Mem.tail _ hx)
                        grind
              | tail _ h => have := ihl h fun x hx => ha x (List.Mem.tail _ hx); have := ha a (List.Mem.head _); grind
          have h1 := hmem cur hp fun x _ => by cases x.2 <;> simp only [potPsi] <;> grind
          cases hp2 : p.2 with | zero => omega | succ k => simp [potPsi, hp2] at h1; grind
      have hpe := (hinv p hp).1; rw [h0] at hpe; simp only [Nat.zero_mul, Nat.zero_add] at hpe
      have : (7 : Nat) / 8 = 0 := by decide
      simp only [applyCEs]; omega
    | succ r ih =>
      intro cur hinv hpot
      let L := allFinMaps N w
      have hLpos : 0 < L.length := by rw [allFinMaps_length]; exact Nat.pow_pos hwpos
      have hLrat : (0 : Rat) < (L.length : Rat) := rat_natCast_pos hLpos
      let nextBudget : (Nat → Bool) × Nat → (Fin N → Fin w) → Nat := fun p c =>
        if cutError N (applyCEs (laneRoundNet N w c) p.1) ≤ w then 0
        else if 8 * (cutError N p.1 - cutError N (applyCEs (laneRoundNet N w c) p.1)) ≥ w then p.2 - 1 else p.2
      have hexp_p : ∀ p ∈ cur, sumListRat (fun c => potPsi q r (nextBudget p c)) L ≤ (L.length : Rat) * potPsi q (r + 1) p.2 := fun p hp => by
        by_cases hpe : cutError N p.1 ≤ w
        · have h0 : ∀ c, nextBudget p c = 0 := fun c => by
            have := cutError_applyCEs_le (laneRoundNet_valid N w c) p.1; simp [nextBudget, show cutError N (applyCEs (laneRoundNet N w c) p.1) ≤ w by omega]
          rw [sumListRat_congr (g := fun _ => (0 : Rat)) (fun c _ => by simp [h0 c, potPsi]), sumListRat_const, Rat.mul_zero]
          have hnn : 0 ≤ potPsi q (r + 1) p.2 := by
            clear hpe h0; induction p.2 with | zero => simp [potPsi] | succ k ihk => exact Rat.le_trans ihk (potPsi_mono hq0 hq1 (r + 1) k)
          exact rat_mul_nonneg (rat_natCast_nonneg _) hnn
        · have hp2_pos : 0 < p.2 := by
            have := (hinv p hp).1; by_cases hz : p.2 = 0
            · rw [hz] at this; simp only [Nat.zero_mul, Nat.zero_add] at this; omega
            · omega
          let z := countZerosRange 0 N p.1; have hz_le : z ≤ N := countZerosRange_le 0 N p.1
          have hfinMap : (List.finRange N).map Fin.val = List.range N := by apply List.ext_getElem <;> simp
          have hA_cnt : w ≤ ((List.finRange N).filter fun i => decide (i.val < z) && p.1 i.val).length := by
            rw [← List.countP_eq_length_filter]
            have heq : (List.finRange N).countP (fun i => decide (i.val < z) && p.1 i.val) = cutError N p.1 := by
              rw [show (List.finRange N).countP (fun i => decide (i.val < z) && p.1 i.val) =
                  ((List.finRange N).map Fin.val).countP (fun i => decide (i < z) && p.1 i) by rw [List.countP_map]; rfl,
                  hfinMap, range_split_eq hz_le, List.countP_append, List.countP_map]
              have h1 : (List.range z).countP (fun i => decide (i < z) && p.1 i) = (List.range z).countP p.1 :=
                List.countP_congr fun i hi => by simp [List.mem_range.mp hi]
              have h2 : (List.range (N - z)).countP ((fun i => decide (i < z) && p.1 i) ∘ fun i => z + i) = 0 :=
                List.countP_eq_zero.mpr fun i _ => by simp only [Function.comp, show ¬(z + i < z) by omega, decide_false, Bool.false_and]; decide
              rw [h1, h2, Nat.add_zero, ← countOnesRange_zero_eq_countP]; rfl
            omega
          have hB_cnt : w ≤ ((List.finRange N).filter fun j => decide (z ≤ j.val) && !p.1 j.val).length := by
            rw [← List.countP_eq_length_filter]
            have heq : (List.finRange N).countP (fun j => decide (z ≤ j.val) && !p.1 j.val) = cutError N p.1 := by
              rw [show (List.finRange N).countP (fun j => decide (z ≤ j.val) && !p.1 j.val) =
                  ((List.finRange N).map Fin.val).countP (fun j => decide (z ≤ j) && !p.1 j) by rw [List.countP_map]; rfl,
                  hfinMap, range_split_eq hz_le, List.countP_append, List.countP_map, cutError_eq_suffix_zeros, countZerosRange_eq_countP]
              have h1 : (List.range z).countP (fun j => decide (z ≤ j) && !p.1 j) = 0 :=
                List.countP_eq_zero.mpr fun j hj => by have := List.mem_range.mp hj; simp; omega
              have h2 : (List.range (N - z)).countP ((fun j => decide (z ≤ j) && !p.1 j) ∘ fun i => z + i) =
                  (List.range (N - z)).countP (fun i => !p.1 (z + i)) := List.countP_congr fun _ _ => by simp [Function.comp]
              rw [h1, h2, Nat.zero_add]
            omega
          let A := ((List.finRange N).filter fun i => decide (i.val < z) && p.1 i.val).take w
          let B := ((List.finRange N).filter fun j => decide (z ≤ j.val) && !p.1 j.val).take w
          have hA_prop : ∀ i ∈ A, i.val < z ∧ p.1 i.val = true := fun i hi => by
            have := (List.mem_filter.mp (List.mem_of_mem_take hi)).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
          have hB_prop : ∀ j ∈ B, z ≤ j.val ∧ p.1 j.val = false := fun j hj => by
            have := (List.mem_filter.mp (List.mem_of_mem_take hj)).2; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this; exact this
          have hbad_cnt : (L.countP (fun c => decide (8 * doubleHits A B c < w)) : Rat) ≤ q * (L.length : Rat) :=
            (rat_div_le_iff hLrat).mp (doubleHits_bad_le hwpos ((List.nodup_finRange N).filter _).take ((List.nodup_finRange N).filter _).take
              (by simp [A, Nat.min_eq_left hA_cnt]) (by simp [B, Nat.min_eq_left hB_cnt])
              (fun i hiA hiB => by have := (hA_prop i hiA).1; have := (hB_prop i hiB).1; omega))
          have hpt : ∀ c : Fin N → Fin w, potPsi q r (nextBudget p c) ≤
              if decide (8 * doubleHits A B c < w) then potPsi q r p.2 else potPsi q r (p.2 - 1) := fun c => by
            have hred := cutError_laneRoundNet_le c p.1 hA_prop hB_prop
            by_cases hb : 8 * doubleHits A B c < w
            · simp only [decide_eq_true hb, ↓reduceIte]; dsimp only [nextBudget]; split
              · clear hred hb; induction p.2 with | zero => exact Rat.le_refl | succ k ihk => exact Rat.le_trans ihk (potPsi_mono hq0 hq1 r k)
              · split; · rw [show p.2 = (p.2 - 1) + 1 by omega]; exact potPsi_mono hq0 hq1 r (p.2 - 1)
                · exact Rat.le_refl
            · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
              have hge : w ≤ 8 * (cutError N p.1 - cutError N (applyCEs (laneRoundNet N w c) p.1)) := by omega
              dsimp only [nextBudget]; split
              · clear hred hb hge; induction (p.2 - 1) with | zero => exact Rat.le_refl | succ k ihk => exact Rat.le_trans ihk (potPsi_mono hq0 hq1 r k)
              · exact Rat.le_refl
          have hsum_le := sumListRat_mono (l := L) (f := fun c => potPsi q r (nextBudget p c))
            (g := fun c => if decide (8 * doubleHits A B c < w) then potPsi q r p.2 else potPsi q r (p.2 - 1)) fun c _ => hpt c
          have hsplit : sumListRat (fun c => if decide (8 * doubleHits A B c < w) then potPsi q r p.2 else potPsi q r (p.2 - 1)) L =
              (L.countP (fun c => decide (8 * doubleHits A B c < w)) : Rat) * (potPsi q r p.2 - potPsi q r (p.2 - 1)) +
              (L.length : Rat) * potPsi q r (p.2 - 1) := by
            rw [← sumListRat_ind_eq_countP, Rat.mul_comm _ (potPsi q r p.2 - potPsi q r (p.2 - 1)), ← sumListRat_smul, ← sumListRat_const (potPsi q r (p.2 - 1)) L, ← sumListRat_add]
            exact sumListRat_congr fun c _ => by cases decide (8 * doubleHits A B c < w) <;> grind
          rw [hsplit] at hsum_le
          have hmono_p : 0 ≤ potPsi q r p.2 - potPsi q r (p.2 - 1) := by
            have := potPsi_mono hq0 hq1 r (p.2 - 1); rw [show p.2 - 1 + 1 = p.2 by omega] at this; grind
          have hmul_le := rat_mul_le_mul_of_nonneg_right hbad_cnt hmono_p
          have hpsi_eq : potPsi q (r + 1) p.2 = q * potPsi q r p.2 + (1 - q) * potPsi q r (p.2 - 1) := by
            cases hp2 : p.2 with | zero => omega | succ k => simp [potPsi]
          rw [hpsi_eq]; grind
      have htot_exp : sumListRat (fun c => sumListRat (fun p => potPsi q r (nextBudget p c)) cur) L < (L.length : Rat) := by
        rw [sumListRat_swap]; have h1 := sumListRat_mono hexp_p; rw [sumListRat_smul] at h1
        have : 0 < (L.length : Rat) * (1 - sumListRat (fun p => potPsi q (r + 1) p.2) cur) := rat_mul_pos hLrat (by grind)
        grind
      have hex_c : ∃ c ∈ L, sumListRat (fun p => potPsi q r (nextBudget p c)) cur < 1 := by
        by_cases hall : ∀ c ∈ L, (1 : Rat) ≤ sumListRat (fun p => potPsi q r (nextBudget p c)) cur
        · exfalso; have h1 := sumListRat_mono hall; rw [sumListRat_const, Rat.mul_one] at h1; grind
        · classical
          by_cases he : ∃ c ∈ L, sumListRat (fun p => potPsi q r (nextBudget p c)) cur < 1
          · exact he
          · exfalso; exact hall fun c hc => by by_cases hlt : sumListRat (fun p => potPsi q r (nextBudget p c)) cur < 1; exact absurd ⟨c, hc, hlt⟩ he; grind
      obtain ⟨c, _, hc_pot⟩ := hex_c
      let stepNet := laneRoundNet N w c
      let cur' := cur.map fun p => (applyCEs stepNet p.1, nextBudget p c)
      have hinv' : ∀ p' ∈ cur', cutError N p'.1 ≤ w + (p'.2 * w + 7) / 8 ∧ p'.2 ≤ 8 := fun p' hp' => by
        rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        have ⟨he, hb⟩ := hinv p hp; have hle := cutError_applyCEs_le (laneRoundNet_valid N w c) p.1
        dsimp only [nextBudget, stepNet]; split
        · rename_i h1; exact ⟨by omega, Nat.zero_le 8⟩
        · split
          · rename_i h1 h2; refine ⟨?_, by omega⟩
            have hp0 : p.2 ≠ 0 := by intro hz; rw [hz] at he; simp only [Nat.zero_mul, Nat.zero_add] at he; omega
            have hmul : (p.2 - 1) * w + w = p.2 * w := by rw [← Nat.succ_mul, show Nat.succ (p.2 - 1) = p.2 by omega]
            omega
          · exact ⟨by omega, hb⟩
      obtain ⟨restNet, hrv, hrl, hro⟩ := ih cur' hinv' (by dsimp only [cur']; rw [sumListRat_map]; exact hc_pot)
      refine ⟨stepNet ++ restNet, fun g hg => (List.mem_append.mp hg).elim (laneRoundNet_valid N w c g) (hrv g), ?_, ?_⟩
      · simp only [List.length_append]
        have hstep_len : stepNet.length ≤ 2 * N := laneRoundNet_length N w c
        have : 2 * (r + 1) * N = 2 * N + 2 * r * N := by rw [Nat.mul_succ, Nat.add_mul]; omega
        omega
      · intro p hp; rw [applyCEs_append]; exact hro _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨net, hval, hlen, hok⟩ := hstep (2 ^ 14) (F.map (·, 8))
    (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; have := hFerr x hx; dsimp only; omega)
    (by rw [sumListRat_map]; exact (sumListRat_const (potPsi q (2 ^ 14) 8) F).symm ▸ init_pot_lt_one hT0 hw hFpos hFln)
  refine ⟨net, hval, by rw [show 2 ^ 15 = 2 * 2 ^ 14 by decide]; exact hlen, fun x hx => hok (x, 8) (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩

end PolarSweepEnd

end
