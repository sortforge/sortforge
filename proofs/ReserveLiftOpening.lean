module

public import ReserveLiftOpenMeanCert
public import ReserveLiftOpeningExpect

/-!
# `ReserveLiftOpening`: Opening Concentration Theorem (`< 1/4` Failure Fraction)

Pure core Lean 4.35.0. Combines `ReserveLiftOpenMeanCert`, `ReserveLiftOpeningProb`,
`ReserveLiftOpeningNet`, and `ReserveLiftOpeningExpect` to prove:
1. `opening_word_bad_le`: single-word uniform permutation concentration via binomial-mode conditioning
   and exact McDiarmid (`ln (badPerms / P!) ≤ ln (P + 1) - 8 * P * δ²`).
2. `opening_bad_frac_lt_quarter` & `opening_bad_frac_lt_quarter_cert`: union bound `< 1/4` over all
   sorted-`2^i`-run inputs when `P * (8 * δ² - I) > ln (4 * (P + 1))`, with exact opening circuit cost
   `(P / g) * C_g`.
-/

@[expose] public section

namespace ReserveLiftOpening

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetPerm
open ReserveLiftCore PolarSweepConc PolarSweepBern ReserveLiftOpenMean ReserveLiftOpenMeanCert
open ReserveLiftHoeffding ReserveLiftOpeningProb ReserveLiftOpeningWords ReserveLiftOpeningNet ReserveLiftOpeningExpect

theorem opening_word_bad_le {m g : Nat} (hm : 0 < m) (hg : 0 < g)
    {mu δ : Rat} (hmu0 : 0 ≤ mu) (hδ : 0 < δ)
    (hmu : ∀ p : Rat, 0 ≤ p → p ≤ 1 → binomDev g p ≤ mu) (v : Nat → Bool) :
    let P := m * g
    let bad := (perms P).countP fun π => decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat))
    0 < bad →
    ln ((bad : Rat) / ((perms P).length : Rat)) ≤
      ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-8 * (P : Rat) * δ ^ 2) := by
  intro P bad hbad
  have hPpos : 0 < P := Nat.mul_pos hm hg
  have hPr : (0 : Rat) < (P : Rat) := rat_natCast_pos hPpos
  let x0 : Fin P → Bool := fun i => v i.val
  let K := weight x0
  have hK_le : K ≤ P := weight_le P x0
  let p : Rat := (K : Rat) / (P : Rat)
  have hp0 : 0 ≤ p := rat_div_nonneg (rat_natCast_nonneg K) hPr
  have hp1 : p ≤ 1 := (rat_div_le_iff hPr).mpr (by rw [Rat.one_mul]; exact Rat.natCast_le_natCast.mpr hK_le)
  let T : Nat := ratCeilNat (2 * (P : Rat) * (mu + δ))
  have hT_nn : 0 ≤ 2 * (P : Rat) * (mu + δ) := rat_mul_nonneg (by grind) (by grind)
  let ind : (Fin P → Bool) → Rat := fun x => if decide (T ≤ openDev m g K x) then (1 : Rat) else 0
  have hperm_eq : (bad : Rat) = sumListRat (fun π => ind (x0 ∘ π)) (perms P) := by
    rw [← sumListRat_ind_eq_countP]; refine sumListRat_congr fun π hπ => ?_
    have h2ce : 2 * cutError P (openingApply m g π v) = openDev m g K (x0 ∘ π) :=
      two_mul_cutError_openingWord hm (weight_comp_perm x0 hπ)
    have hiff : ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat)) ↔ T ≤ openDev m g K (x0 ∘ π) := by
      rw [ratCeilNat_le_iff hT_nn, ← h2ce, Rat.natCast_mul 2, show ((2 : Nat) : Rat) = 2 from rfl]; grind
    dsimp only [ind]; by_cases h : T ≤ openDev m g K (x0 ∘ π)
    · simp [h, hiff.mpr h]
    · simp [h, show ¬((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat)) from fun hc => h (hiff.mp hc)]
  have hwords := perms_sum_eq_words x0 ind; rw [← hperm_eq] at hwords
  have hbern_ge : p ^ K * (1 - p) ^ (P - K) * sumListRat ind (wordsOfWeight P K) ≤ bernExpect P (1 - p) ind := by
    rw [bernExpect_eq_sum_weights]
    have hle := sumRange_term_le_self (N := P + 1) (j := K)
      (fun k => (1 - (1 - p)) ^ k * (1 - p) ^ (P - k) * sumListRat ind (wordsOfWeight P k))
      (fun k _ => rat_mul_nonneg (rat_mul_nonneg (rat_pow_nonneg (by grind) k) (rat_pow_nonneg (by grind) (P - k)))
        (by rw [← show sumListRat (fun _ => (0 : Rat)) (wordsOfWeight P k) = 0 by rw [sumListRat_const]; grind]
            exact sumListRat_mono fun x _ => by dsimp only [ind]; split <;> grind)) (by omega)
    simpa [show 1 - (1 - p) = p by grind] using hle
  have hfrac_le : (bad : Rat) / ((perms P).length : Rat) ≤ ((P + 1 : Nat) : Rat) * bernExpect P (1 - p) ind := by
    have hch := congrArg (fun n : Nat => (n : Rat)) (choose_mul_fact hK_le); simp only [Rat.natCast_mul] at hch
    have hfact_pos : (0 : Rat) < (fact P : Rat) := rat_natCast_pos (fact_pos P)
    have hbad_div : (bad : Rat) / ((perms P).length : Rat) * (choose P K : Rat) = sumListRat ind (wordsOfWeight P K) := by
      rw [perms_length, hwords, Rat.natCast_mul, Rat.div_def,
          show ((fact K : Rat) * (fact (P - K) : Rat) * sumListRat ind (wordsOfWeight P K)) * (fact P : Rat)⁻¹ * (choose P K : Rat) =
               ((choose P K : Rat) * (fact K : Rat) * (fact (P - K) : Rat)) * (fact P : Rat)⁻¹ * sumListRat ind (wordsOfWeight P K) by grind,
          hch, Rat.mul_inv_cancel _ (by grind), Rat.one_mul]
    have hbad_nn : 0 ≤ (bad : Rat) / ((perms P).length : Rat) := rat_div_nonneg (rat_natCast_nonneg bad) (by rw [perms_length]; exact hfact_pos)
    calc (bad : Rat) / ((perms P).length : Rat)
        = (bad : Rat) / ((perms P).length : Rat) * 1 := by grind
      _ ≤ (bad : Rat) / ((perms P).length : Rat) * (((P + 1 : Nat) : Rat) * ((choose P K : Rat) * (p ^ K * (1 - p) ^ (P - K)))) :=
          Rat.mul_le_mul_of_nonneg_left (binom_mode_prob_lower hPpos hK_le) hbad_nn
      _ = ((P + 1 : Nat) : Rat) * (p ^ K * (1 - p) ^ (P - K) * ((bad : Rat) / ((perms P).length : Rat) * (choose P K : Rat))) := by grind
      _ = ((P + 1 : Nat) : Rat) * (p ^ K * (1 - p) ^ (P - K) * sumListRat ind (wordsOfWeight P K)) := by rw [hbad_div]
      _ ≤ ((P + 1 : Nat) : Rat) * bernExpect P (1 - p) ind := Rat.mul_le_mul_of_nonneg_left hbern_ge (rat_natCast_nonneg _)
  have hbad_pos : 0 < (bad : Rat) / ((perms P).length : Rat) := rat_div_pos (rat_natCast_pos hbad) (by rw [perms_length]; exact rat_natCast_pos (fact_pos P))
  have hP1pos : (0 : Rat) < ((P + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos P)
  have hbern_pos : 0 < bernExpect P (1 - p) ind := by
    by_cases h0 : 0 < bernExpect P (1 - p) ind; · exact h0
    · exfalso; have := Rat.mul_le_mul_of_nonneg_left (show bernExpect P (1 - p) ind ≤ 0 by grind) (rat_natCast_nonneg (P + 1)); grind
  have hln1 := ln_mono hbad_pos hfrac_le; rw [ln_mul hP1pos hbern_pos] at hln1
  have hμ_le : bernExpect P (1 - p) (fun x => (openDev m g K x : Rat)) ≤ 2 * (P : Rat) * mu := by
    rw [bernExpect_openDev_eq hm hg]; exact Rat.mul_le_mul_of_nonneg_left (hmu p hp0 hp1) (by grind)
  have hmc := bern_mcdiarmid hPpos hp0 hp1 (rat_mul_nonneg (by grind : (0 : Rat) ≤ 2 * (P : Rat)) (by grind : 0 ≤ δ))
    (show 2 * (P : Rat) * mu + 2 * (P : Rat) * δ ≤ (T : Rat) by have ⟨h1, _⟩ := ratCeilNat_spec hT_nn; dsimp only [T]; grind)
    hμ_le (openDev_diff_le_one hg) hbern_pos
  have hrate : -2 * (2 * (P : Rat) * δ) ^ 2 / (P : Rat) = -8 * (P : Rat) * δ ^ 2 := by
    rw [show -2 * (2 * (P : Rat) * δ) ^ 2 = (-8 * (P : Rat) * δ ^ 2) * (P : Rat) by grind, rat_mul_div_cancel (by grind)]
  rw [hrate] at hmc
  exact QReal.le_trans hln1 (QReal.add_le_add (QReal.le_refl _) hmc)

private theorem qreal_quarter_contra {P : Nat} {δ : Rat} {I : QReal} {frac : Rat}
    (hfrac : 1 / 4 ≤ frac)
    (hln : ln frac ≤ (P : Rat) • I + ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-8 * (P : Rat) * δ ^ 2)) :
    QReal.ofRat (8 * (P : Rat) * δ ^ 2) - (P : Rat) • I ≤ ln ((4 * (P + 1) : Nat) : Rat) := by
  have hq := QReal.le_trans (ln_mono (by grind : (0 : Rat) < 1 / 4) hfrac) hln
  have hln4 : ln ((4 * (P + 1) : Nat) : Rat) = ln (4 : Rat) + ln ((P + 1 : Nat) : Rat) := by
    rw [Rat.natCast_mul, show ((4 : Nat) : Rat) = 4 from rfl]; exact ln_mul (by decide) (rat_natCast_pos (Nat.succ_pos P))
  have hln_q : ln (1 / 4 : Rat) = -ln (4 : Rat) := by
    rw [ln_div (by decide) (by decide), ln_one, QReal.sub_eq_add_neg, QReal.zero_add]
  rw [hln_q] at hq; rw [hln4]
  have hadd := QReal.add_le_add hq (QReal.le_refl (ln (4 : Rat) + QReal.ofRat (8 * (P : Rat) * δ ^ 2) - (P : Rat) • I))
  have hl : -ln (4 : Rat) + (ln (4 : Rat) + QReal.ofRat (8 * (P : Rat) * δ ^ 2) - (P : Rat) • I) =
      QReal.ofRat (8 * (P : Rat) * δ ^ 2) - (P : Rat) • I := by
    simp only [QReal.sub_eq_add_neg]
    have : -ln (4 : Rat) + (ln (4 : Rat) + QReal.ofRat (8 * (P : Rat) * δ ^ 2) + -((P : Rat) • I)) =
        (-ln (4 : Rat) + ln (4 : Rat)) + (QReal.ofRat (8 * (P : Rat) * δ ^ 2) + -((P : Rat) • I)) := by ac_rfl
    rw [this, QReal.neg_add_cancel, QReal.zero_add]
  have hr : ((P : Rat) • I + ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-8 * (P : Rat) * δ ^ 2)) +
      (ln (4 : Rat) + QReal.ofRat (8 * (P : Rat) * δ ^ 2) - (P : Rat) • I) =
      ln (4 : Rat) + ln ((P + 1 : Nat) : Rat) := by
    simp only [QReal.sub_eq_add_neg, show -8 * (P : Rat) * δ ^ 2 = -(8 * (P : Rat) * δ ^ 2) by grind, QReal.ofRat_neg]
    have : ((P : Rat) • I + ln ((P + 1 : Nat) : Rat) + -QReal.ofRat (8 * (P : Rat) * δ ^ 2)) +
        (ln (4 : Rat) + QReal.ofRat (8 * (P : Rat) * δ ^ 2) + -((P : Rat) • I)) =
        (ln (4 : Rat) + ln ((P + 1 : Nat) : Rat)) + ((P : Rat) • I + -((P : Rat) • I)) +
        (-QReal.ofRat (8 * (P : Rat) * δ ^ 2) + QReal.ofRat (8 * (P : Rat) * δ ^ 2)) := by ac_rfl
    rw [this, QReal.add_neg_cancel, QReal.neg_add_cancel, QReal.add_zero, QReal.add_zero]
  rwa [hl, hr] at hadd

theorem opening_bad_frac_lt_quarter {m g numRuns i : Nat} (hm : 0 < m) (hg : 0 < g)
    (hP : m * g = numRuns * 2 ^ i) {mu δ : Rat} (hmu0 : 0 ≤ mu) (hδ : 0 < δ)
    (hmu : ∀ p : Rat, 0 ≤ p → p ≤ 1 → binomDev g p ≤ mu)
    (hcond : ¬ (QReal.ofRat (8 * ((m * g : Nat) : Rat) * δ ^ 2) - ((m * g : Nat) : Rat) • runEntropy i ≤
      ln ((4 * (m * g + 1) : Nat) : Rat))) :
    let P := m * g
    let badAny : (Fin P → Fin P) → Bool := fun π =>
      (sortedRunWords numRuns (2 ^ i)).any fun w =>
        decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat))
    ((perms P).countP badAny : Rat) / ((perms P).length : Rat) < 1 / 4 ∧
    ∀ π : Fin P → Fin P, badAny π = false →
      ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
        (cutError P (openingApply m g π v) : Rat) < (P : Rat) * (mu + δ) := by
  intro P badAny
  have hflen : (0 : Rat) < ((perms P).length : Rat) := by rw [perms_length]; exact rat_natCast_pos (fact_pos P)
  constructor
  · by_cases h0 : (perms P).countP badAny = 0
    · rw [h0, show ((0 : Nat) : Rat) = 0 from rfl, show (0 : Rat) / ((perms P).length : Rat) = 0 by rw [Rat.div_def]; grind]; grind
    · have hfrac_pos : 0 < ((perms P).countP badAny : Rat) / ((perms P).length : Rat) := rat_div_pos (rat_natCast_pos (Nat.pos_of_ne_zero h0)) hflen
      have hunion : ∀ α : Rat, 0 < α → QReal.ofRat (-8 * (P : Rat) * δ ^ 2) ≤ ln α →
          ((perms P).countP badAny : Rat) / ((perms P).length : Rat) ≤
            ((sortedRunWords numRuns (2 ^ i)).length : Rat) * (((P + 1 : Nat) : Rat) * α) := fun α hα hα_ln => by
        have hstep := countP_any_le_sum (perms P) (sortedRunWords numRuns (2 ^ i))
          (fun π w => decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat)))
        refine Rat.le_trans (rat_div_le_div_of_pos_right hstep hflen) ?_
        rw [rat_div_le_iff hflen, Rat.mul_assoc, ← sumListRat_const (((P + 1 : Nat) : Rat) * α * ((perms P).length : Rat)) (sortedRunWords numRuns (2 ^ i))]
        refine sumListRat_mono fun w _ => ?_
        let v := fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false
        by_cases hbw : (perms P).countP (fun π => decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat))) = 0
        · rw [hbw, show ((0 : Nat) : Rat) = 0 from rfl]; exact rat_mul_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) (by grind)) (by grind)
        · have hbw_pos : 0 < (perms P).countP (fun π => decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat))) := Nat.pos_of_ne_zero hbw
          have hln2 := QReal.le_trans (opening_word_bad_le hm hg hmu0 hδ hmu v hbw_pos) (QReal.add_le_add (QReal.le_refl _) hα_ln)
          rw [← ln_mul (rat_natCast_pos (Nat.succ_pos P)) hα] at hln2
          exact (rat_div_le_iff hflen).mp (le_of_ln_le (rat_div_pos (rat_natCast_pos hbw_pos) hflen) (rat_mul_pos (rat_natCast_pos (Nat.succ_pos P)) hα) hln2)
      have hln_all : ln (((perms P).countP badAny : Rat) / ((perms P).length : Rat)) ≤
          (P : Rat) • runEntropy i + ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-8 * (P : Rat) * δ ^ 2) := by
        refine ReserveLiftAnalytic.qreal_le_of_forall_pos fun ε hε => ?_
        obtain ⟨α, hα, hα_lo, hα_hi⟩ := exists_rat_ln_between (C := 8 * (P : Rat) * δ ^ 2)
          (rat_mul_nonneg (rat_mul_nonneg (by decide) (rat_natCast_nonneg P)) (rat_pow_nonneg (by grind) 2)) hε
        have hα_lo' : QReal.ofRat (-8 * (P : Rat) * δ ^ 2) ≤ ln α := by rwa [show -(8 * (P : Rat) * δ ^ 2) = -8 * (P : Rat) * δ ^ 2 by grind] at hα_lo
        have hsr_pos : (0 : Rat) < ((sortedRunWords numRuns (2 ^ i)).length : Rat) := by
          rw [sortedRunWords_length]; exact rat_natCast_pos (Nat.pow_pos (Nat.succ_pos _))
        have hln_u := ln_mono hfrac_pos (hunion α hα hα_lo')
        rw [ln_mul hsr_pos (rat_mul_pos (rat_natCast_pos (Nat.succ_pos P)) hα),
            ln_mul (rat_natCast_pos (Nat.succ_pos P)) hα, ln_sortedRunWords_length, ← hP] at hln_u
        refine QReal.le_trans hln_u ?_
        have hadd := QReal.add_le_add (QReal.le_refl ((P : Rat) • runEntropy i + ln ((P + 1 : Nat) : Rat))) hα_hi
        have hrew : (P : Rat) • runEntropy i + ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-(8 * (P : Rat) * δ ^ 2) + ε) =
            (P : Rat) • runEntropy i + ln ((P + 1 : Nat) : Rat) + QReal.ofRat (-8 * (P : Rat) * δ ^ 2) + QReal.ofRat ε := by
          rw [QReal.ofRat_add, show -(8 * (P : Rat) * δ ^ 2) = -8 * (P : Rat) * δ ^ 2 by grind]; ac_rfl
        rw [QReal.add_assoc, hrew] at hadd; exact hadd
      by_cases hlt : ((perms P).countP badAny : Rat) / ((perms P).length : Rat) < 1 / 4
      · exact hlt
      · exact absurd (qreal_quarter_contra (by grind) hln_all) hcond
  · intro π hgood v hv
    have hmem := mem_sortedRunWords_of_isSortedRuns hv
    have hnot : decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then v k else false)) : Rat)) = false := by
      cases hb : decide ((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then v k else false)) : Rat))
      · rfl
      · exfalso; have htrue : badAny π = true := List.any_eq_true.mpr ⟨fun j => v j.val, hmem, hb⟩
        rw [htrue] at hgood; cases hgood
    have heq_app : openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then v k else false) = openingApply m g π v := by
      unfold openingApply; congr 1; funext j; simp [show (π j).val < numRuns * 2 ^ i by have := (π j).isLt; omega]
    rw [heq_app] at hnot
    have hge : ¬((P : Rat) * (mu + δ) ≤ (cutError P (openingApply m g π v) : Rat)) := by
      intro hc; rw [decide_eq_true hc] at hnot; cases hnot
    grind

theorem opening_bad_frac_lt_quarter_cert {m g numRuns i C_g : Nat} (hm : 0 < m)
    (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64)
    (hP : m * g = numRuns * 2 ^ i) {sg : List (Nat × Nat)} (hsg_len : sg.length ≤ C_g)
    {δ : Rat} (hδ : 0 < δ)
    (hcond : ¬ (QReal.ofRat (8 * ((m * g : Nat) : Rat) * δ ^ 2) - ((m * g : Nat) : Rat) • runEntropy i ≤
      ln ((4 * (m * g + 1) : Nat) : Rat))) :
    let P := m * g
    let badAny : (Fin P → Fin P) → Bool := fun π =>
      (sortedRunWords numRuns (2 ^ i)).any fun w =>
        decide ((P : Rat) * (muBound g + δ) ≤ (cutError P (openingApply m g π (fun k => if h : k < numRuns * 2 ^ i then w ⟨k, h⟩ else false)) : Rat))
    (∀ π : Fin P → Fin P, (openingDirNet m g sg π).length ≤ m * C_g) ∧
    ((perms P).countP badAny : Rat) / ((perms P).length : Rat) < 1 / 4 ∧
    ∀ π : Fin P → Fin P, badAny π = false →
      ∀ v : Nat → Bool, isSortedRuns numRuns (2 ^ i) v →
        (cutError P (openingApply m g π v) : Rat) < (P : Rat) * (muBound g + δ) := by
  have hgpos : 0 < g := by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide
  have hmu0 : 0 ≤ muBound g := rat_div_nonneg (rat_natCast_nonneg _) (by decide)
  have hmain := opening_bad_frac_lt_quarter hm hgpos hP hmu0 hδ (fun _ hp0 hp1 => binomDev_le_muBound hg hp0 hp1) hcond
  exact ⟨fun π => by rw [openingDirNet_length]; exact Nat.mul_le_mul_left m hsg_len, hmain⟩

end ReserveLiftOpening

end
