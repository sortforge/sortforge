module

public import TwoValueDP

/-!
# `TwoValueDPPrice`: Price-Scaling, Empty/Stop Score Bounds, and Interval Coverage

Rational price-scaling helpers and checker coverage lemmas used by `TwoValueDPSound`.
-/

@[expose] public section

namespace TwoValue

theorem priceOK_scale {d eIdx : Nat} {p : Rat} (hp : priceOK d eIdx p) :
    ((2 ^ 12 : Nat) : Rat) * p ≤ ((pScaled eIdx : Int) : Rat) * ((2 ^ d : Nat) : Rat) := by
  unfold pScaled; rcases hp with ⟨hp0, hp1⟩
  by_cases h0 : eIdx = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Rat.intCast_zero] at hp1 ⊢; rw [hp1]; grind
  · simp only [h0, ↓reduceIte, beq_iff_eq] at hp1 ⊢
    rw [Rat.intCast_natCast, ← Rat.natCast_mul, ← Nat.pow_add, Nat.add_comm eIdx d]; exact hp1

theorem pDivH_mul_pow {h eIdx : Nat} (hle : eIdx = 0 ∨ h ≤ eIdx) :
    ((pDivH h eIdx : Int) : Rat) * ((2 ^ h : Nat) : Rat) = ((pScaled eIdx : Int) : Rat) := by
  unfold pDivH pScaled
  rcases hle with rfl | hle
  · simp only [beq_self_eq_true, ↓reduceIte, Rat.intCast_zero]; grind
  · by_cases h0 : eIdx = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Rat.intCast_zero]; grind
    · simp only [h0, beq_iff_eq, ↓reduceIte, Rat.intCast_natCast, ← Rat.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel hle]

theorem priceOK_unary {d eIdx : Nat} {p : Rat} (hp : priceOK d eIdx p) :
    priceOK (d + 1) (unaryCE eIdx) (p / 2) := by
  rcases hp with ⟨hp0, hp1⟩; refine ⟨by grind, ?_⟩; unfold unaryCE
  by_cases h0 : eIdx = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hp1 ⊢; rw [hp1]; grind
  · simp only [h0, beq_iff_eq, ↓reduceIte] at hp1 ⊢
    by_cases h2 : eIdx ≤ 2
    · simp only [h2, ↓reduceIte, show ¬ ((1 : Nat) = 0) by omega]
      have hpow : 2 ^ (d + eIdx) ≤ 2 * 2 ^ (d + 1 + 1) := by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcast := Rat.natCast_le_natCast.mpr hpow
      rw [Rat.natCast_mul, Rat.natCast_ofNat] at hcast; grind
    · have hne : eIdx - 2 ≠ 0 := by omega
      simp only [h2, ↓reduceIte, hne]
      have hpow : 2 ^ (d + eIdx) = 2 * 2 ^ (d + 1 + (eIdx - 2)) := by rw [← Nat.pow_succ']; congr 1; omega
      have hcast : ((2 ^ (d + eIdx) : Nat) : Rat) = 2 * ((2 ^ (d + 1 + (eIdx - 2)) : Nat) : Rat) := by
        rw [hpow, Rat.natCast_mul, Rat.natCast_ofNat]
      grind

theorem priceOK_binary {d eIdx k : Nat} {p : Rat} (hp : priceOK d eIdx p) (hk : 1 ≤ k) :
    priceOK (d + 1) (binaryCE eIdx k) (max p ((2 ^ (d + k) : Nat) : Rat) / 2) := by
  rcases hp with ⟨hp0, hp1⟩
  have hpow0 : (0 : Rat) ≤ ((2 ^ (d + k) : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have hm0 : 0 ≤ max p ((2 ^ (d + k) : Nat) : Rat) := by
    show 0 ≤ if p ≤ ((2 ^ (d + k) : Nat) : Rat) then _ else _; split <;> grind
  refine ⟨by grind, ?_⟩
  have hne : binaryCE eIdx k ≠ 0 := by unfold binaryCE; omega
  simp only [hne, ↓reduceIte]
  have hce : d + 1 + binaryCE eIdx k + 1 = d + max eIdx (12 + k) := by unfold binaryCE; omega
  have h1 : ((2 ^ 12 : Nat) : Rat) * p ≤ ((2 ^ (d + max eIdx (12 + k)) : Nat) : Rat) := by
    by_cases h0 : eIdx = 0
    · subst h0; simp only [↓reduceIte] at hp1; rw [hp1]
      have := Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ (d + max 0 (12 + k)))); grind
    · simp only [h0, ↓reduceIte] at hp1
      exact Rat.le_trans hp1 (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (n := 2) (by omega)
        (show d + eIdx ≤ d + max eIdx (12 + k) by omega)))
  have h2 : ((2 ^ 12 : Nat) : Rat) * ((2 ^ (d + k) : Nat) : Rat) ≤ ((2 ^ (d + max eIdx (12 + k)) : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Nat.pow_add]; exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by omega) (by omega))
  have hm : ((2 ^ 12 : Nat) : Rat) * max p ((2 ^ (d + k) : Nat) : Rat) ≤ ((2 ^ (d + max eIdx (12 + k)) : Nat) : Rat) := by
    show ((2 ^ 12 : Nat) : Rat) * (if p ≤ ((2 ^ (d + k) : Nat) : Rat) then _ else _) ≤ _
    split; exact h2; exact h1
  have h2mul : ((2 ^ (d + max eIdx (12 + k)) : Nat) : Rat) = 2 * ((2 ^ (d + 1 + binaryCE eIdx k) : Nat) : Rat) := by
    rw [← hce, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat]; grind
  grind

theorem priceOK_weaken {d e1 e2 : Nat} {p : Rat} (hp : priceOK d e1 p)
    (h : e1 = 0 ∨ (e2 ≠ 0 ∧ e1 ≤ e2)) : priceOK d e2 p := by
  rcases hp with ⟨hp0, hp1⟩; refine ⟨hp0, ?_⟩
  rcases h with rfl | ⟨hne2, hle⟩
  · simp only [↓reduceIte] at hp1; rw [hp1]
    split; rfl; have := Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ (d + e2))); grind
  · simp only [hne2, ↓reduceIte]
    by_cases h1 : e1 = 0
    · subst h1; simp only [↓reduceIte] at hp1; rw [hp1]
      have := Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ (d + e2))); grind
    · simp only [h1, ↓reduceIte] at hp1
      exact Rat.le_trans hp1 (Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by omega) (by omega)))

theorem empty_sumPass_bound {n : Nat} (xVal : Nat → Rat) (S : MTree n) {h d eIdx : Nat} {p : Rat}
    (hh : S.height ≤ h) (hle : eIdx = 0 ∨ h ≤ eIdx) (hp : priceOK d eIdx p) :
    ((2 ^ 12 : Nat) : Rat) * S.sumPass xVal (fun _ => false) p ≤
      ((2 * pDivH h eIdx * ((2 ^ h - S.leaves : Nat) : Int) : Int) : Rat) * ((2 ^ d : Nat) : Rat) := by
  have hpm := S.passMass_le h hh; have hsp := S.sumPass_empty xVal h hh p
  have hsc := priceOK_scale hp; have hpdiv := pDivH_mul_pow hle
  have h2h_pos : (0 : Rat) < ((2 ^ h : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  have hpm_rat : ((S.passMass h : Nat) : Rat) ≤ 2 * (((2 ^ h - S.leaves : Nat) : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.mpr hpm; rw [Rat.natCast_mul, Rat.natCast_ofNat] at this; exact this
  have hp12 : 0 ≤ ((2 ^ 12 : Nat) : Rat) * p := Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hp.1
  have hpm0 : 0 ≤ ((S.passMass h : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h1 : (((2 ^ 12 : Nat) : Rat) * S.sumPass xVal (fun _ => false) p) * ((2 ^ h : Nat) : Rat) =
      (((2 ^ 12 : Nat) : Rat) * p) * ((S.passMass h : Nat) : Rat) := by grind
  have h2 : (((2 ^ 12 : Nat) : Rat) * p) * ((S.passMass h : Nat) : Rat) ≤
      (((pScaled eIdx : Int) : Rat) * ((2 ^ d : Nat) : Rat)) * (2 * (((2 ^ h - S.leaves : Nat) : Nat) : Rat)) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hsc hpm0)
      (Rat.mul_le_mul_of_nonneg_left hpm_rat (Rat.le_trans hp12 hsc))
  have h3 : (((pScaled eIdx : Int) : Rat) * ((2 ^ d : Nat) : Rat)) * (2 * (((2 ^ h - S.leaves : Nat) : Nat) : Rat)) =
      (((2 * pDivH h eIdx * ((2 ^ h - S.leaves : Nat) : Int) : Int) : Rat) * ((2 ^ d : Nat) : Rat)) * ((2 ^ h : Nat) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast, ← hpdiv]; grind
  have hmul : (((2 ^ 12 : Nat) : Rat) * S.sumPass xVal (fun _ => false) p) * ((2 ^ h : Nat) : Rat) ≤
      (((2 * pDivH h eIdx * ((2 ^ h - S.leaves : Nat) : Int) : Int) : Rat) * ((2 ^ d : Nat) : Rat)) * ((2 ^ h : Nat) : Rat) := by
    rw [h1, ← h3]; exact h2
  have hne : ((2 ^ h : Nat) : Rat) ≠ 0 := by grind
  have hinv0 : 0 ≤ ((2 ^ h : Nat) : Rat)⁻¹ := by
    by_cases hneg : ((2 ^ h : Nat) : Rat)⁻¹ < 0
    · exfalso; have := Rat.mul_lt_mul_of_pos_left hneg h2h_pos; rw [Rat.mul_inv_cancel _ hne] at this; grind
    · grind
  have hfin := Rat.mul_le_mul_of_nonneg_right hmul hinv0
  rw [Rat.mul_assoc _ ((2 ^ h : Nat) : Rat), Rat.mul_assoc _ ((2 ^ h : Nat) : Rat),
      Rat.mul_inv_cancel _ hne, Rat.mul_one, Rat.mul_one] at hfin
  exact hfin

theorem hasSelectedBranch_false {n : Nat} (S : MTree n) : S.hasSelectedBranch (fun _ => false) = false := by
  induction S with
  | leaf _ => rfl | pass _ _ ih => exact ih
  | branch _ _ _ i1 i2 => simp [MTree.hasSelectedBranch, i1, i2]

theorem ancestorClosed_false {n : Nat} (S : MTree n) : S.AncestorClosed (fun _ => false) := by
  induction S with
  | leaf _ => trivial | pass _ _ ih => exact ih
  | branch _ l r _ _ =>
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => ⟨hasSelectedBranch_false l, hasSelectedBranch_false r⟩⟩

theorem empty_score_bound {n : Nat} (xVal : Nat → Rat) (S : MTree n) {h d eIdx : Nat} {p : Rat}
    (hh : S.height = h) (hle : eIdx = 0 ∨ h ≤ eIdx) (hp : priceOK d eIdx p) :
    ((-2 * pDivH h eIdx * ((2 ^ h - 1 : Nat) : Int) : Int) : Rat) * ((2 ^ d : Nat) : Rat) ≤
      ((2 ^ 12 : Nat) : Rat) * S.score xVal (fun _ => false) p := by
  have hsp := empty_sumPass_bound xVal S (Nat.le_of_eq hh) hle hp
  have hAC := ancestorClosed_false S
  rw [S.score_eq_sub xVal _ hAC, S.sumSel_eq_zero_of_no_branch xVal _ (hasSelectedBranch_false S)]
  have hsub : 2 ^ h - S.leaves ≤ 2 ^ h - 1 := by have := S.leaves_pos; omega
  have hpd0 : (0 : Int) ≤ pDivH h eIdx := by
    unfold pDivH; split
    · omega
    · exact Int.natCast_nonneg _
  have hle_i : 2 * pDivH h eIdx * ((2 ^ h - S.leaves : Nat) : Int) ≤ 2 * pDivH h eIdx * ((2 ^ h - 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsub) (by omega)
  have hmul := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hle_i)
    (Rat.natCast_le_natCast.mpr (Nat.zero_le (2 ^ d)))
  simp only [Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat] at hmul ⊢; grind

theorem checkIntervals_cover {tables : Nat → BinTable DPEntry} {n0 hl hr ceIdx : Nat}
    {own target : Int} {cur hi : Nat} {ws : List IntervalWit}
    (hok : checkIntervals tables n0 hl hr ceIdx own target cur hi ws = true) :
    ∀ a, cur ≤ a → a ≤ hi →
      ∃ w ∈ ws, w.lo ≤ a ∧ a ≤ w.hi ∧
        ∃ vL vR, lookupBound tables hl w.lo ceIdx w.idxL = some vL ∧
          lookupBound tables hr (n0 - w.hi) ceIdx w.idxR = some vR ∧
          target ≤ own + 2 * vL + 2 * vR := by
  induction ws generalizing cur with
  | nil => intro a h1 h2; simp [checkIntervals] at hok; omega
  | cons w rest ih =>
    intro a h1 h2; simp only [checkIntervals, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hlo, hcur⟩, hhi⟩, hmatch⟩
    cases hL : lookupBound tables hl w.lo ceIdx w.idxL with
    | none => rw [hL] at hmatch; cases hmatch
    | some vL =>
      cases hR : lookupBound tables hr (n0 - w.hi) ceIdx w.idxR with
      | none => rw [hL, hR] at hmatch; cases hmatch
      | some vR =>
        rw [hL, hR] at hmatch; simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
        by_cases ha : a ≤ w.hi
        · exact ⟨w, List.mem_cons_self .., by omega, ha, vL, vR, hL, hR, hmatch.1⟩
        · rcases ih hmatch.2 a (by omega) h2 with ⟨w', hw', hlo', hhi', vL', vR', hL', hR', hval'⟩
          exact ⟨w', List.mem_cons_of_mem w hw', hlo', hhi', vL', vR', hL', hR', hval'⟩

theorem checkKSteps_cover {tables : Nat → BinTable DPEntry} {n0 h eIdx hl hr aLo aHi kStop : Nat}
    {target : Int} {curK : Nat} {ss : List KStepWit}
    (hok : checkKSteps tables n0 h eIdx hl hr aLo aHi kStop target curK ss = true) :
    ∀ k, curK ≤ k → k < kStop →
      ∃ s ∈ ss, s.k ≤ k ∧ binaryCE eIdx k ≤ binaryCE eIdx s.k ∧
        checkIntervals tables n0 hl hr (binaryCE eIdx s.k) ((2 ^ (12 + s.k) : Nat) : Int) target aLo aHi s.ivs = true := by
  induction ss generalizing curK with
  | nil => intro k hk1 hk2; simp [checkKSteps] at hok; omega
  | cons s rest ih =>
    intro k hk1 hk2; simp only [checkKSteps, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hsk, hivs, hrest⟩
    rw [← hsk] at hivs hrest
    let nextK := if s.k == 1 + hl + hr && decide (12 + s.k < eIdx) then eIdx - 11 else s.k + 1
    by_cases hlt : k < nextK
    · have hce : binaryCE eIdx k ≤ binaryCE eIdx s.k := by
        unfold binaryCE; dsimp [nextK] at hlt
        by_cases hc : s.k == 1 + hl + hr && decide (12 + s.k < eIdx)
        · simp only [hc, ↓reduceIte] at hlt; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlt; omega
      exact ⟨s, List.mem_cons_self .., by omega, hce, hivs⟩
    · have hrest' : checkKSteps tables n0 h eIdx hl hr aLo aHi kStop target nextK rest = true := by
        simpa [nextK] using hrest
      rcases ih hrest' k (by omega) hk2 with ⟨s', hs', hle', hce', hivs'⟩
      exact ⟨s', List.mem_cons_of_mem s hs', hle', hce', hivs'⟩

end TwoValue
