module

public import SubtreeBudgetProb
public import SubtreeBudgetPerm

/-!
# `SubtreeBudgetSplit`: Pair-Comparison Split Counts and Rational Transition Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines disjoint adjacent-pair comparator halves `leftHalf` (`&&`) and `rightHalf` (`||`),
proves exact weight conservation, exact split multiplicity `words_split_count`, and the
single-step rational permutation probability bound `perm_split_prob_le`.
-/

@[expose] public section

namespace SubtreeBudgetSplit

open DarbouxLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetPerm

def leftHalf {h : Nat} (y : Fin (2 * h) → Bool) : Fin h → Bool :=
  fun i => y ⟨2 * i.val, by omega⟩ && y ⟨2 * i.val + 1, by omega⟩

def rightHalf {h : Nat} (y : Fin (2 * h) → Bool) : Fin h → Bool :=
  fun i => y ⟨2 * i.val, by omega⟩ || y ⟨2 * i.val + 1, by omega⟩

theorem leftHalf_snoc2 {h : Nat} (w : Fin (2 * h) → Bool) (b0 b1 : Bool) :
    leftHalf (snocWord (snocWord w b0) b1) = snocWord (leftHalf w) (b0 && b1) := by
  funext i; unfold leftHalf snocWord
  by_cases hi : i.val < h
  · simp [hi, show 2 * i.val < 2 * h + 1 by omega, show 2 * i.val < 2 * h by omega,
          show 2 * i.val + 1 < 2 * h + 1 by omega, show 2 * i.val + 1 < 2 * h by omega]
  · have hi_eq : i.val = h := by have := i.isLt; omega
    simp [hi_eq, show 2 * h < 2 * h + 1 by omega]

theorem rightHalf_snoc2 {h : Nat} (w : Fin (2 * h) → Bool) (b0 b1 : Bool) :
    rightHalf (snocWord (snocWord w b0) b1) = snocWord (rightHalf w) (b0 || b1) := by
  funext i; unfold rightHalf snocWord
  by_cases hi : i.val < h
  · simp [hi, show 2 * i.val < 2 * h + 1 by omega, show 2 * i.val < 2 * h by omega,
          show 2 * i.val + 1 < 2 * h + 1 by omega, show 2 * i.val + 1 < 2 * h by omega]
  · have hi_eq : i.val = h := by have := i.isLt; omega
    simp [hi_eq, show 2 * h < 2 * h + 1 by omega]

theorem snoc2_decomp {h : Nat} (y : Fin (2 * (h + 1)) → Bool) :
    y = snocWord (snocWord (initWord (initWord y)) (y ⟨2 * h, by omega⟩)) (y ⟨2 * h + 1, by omega⟩) := by
  funext i; unfold snocWord initWord
  have hi := i.isLt
  by_cases h1 : i.val < 2 * h + 1
  · by_cases h2 : i.val < 2 * h
    · simp [h1, h2]
    · have heq : i.val = 2 * h := by omega
      simp [h1, h2]; congr 1; exact Fin.ext heq
  · have heq : i.val = 2 * h + 1 := by omega
    simp [h1]; congr 1; exact Fin.ext heq

theorem weight_leftHalf_add_rightHalf {h : Nat} (y : Fin (2 * h) → Bool) :
    weight (leftHalf y) + weight (rightHalf y) = weight y := by
  induction h with
  | zero => simp [weight]
  | succ m ih =>
    rw [snoc2_decomp y, leftHalf_snoc2, rightHalf_snoc2,
        weight_snoc, weight_snoc, weight_snoc, weight_snoc, ← ih (initWord (initWord y))]
    cases y ⟨2 * m, by omega⟩ <;> cases y ⟨2 * m + 1, by omega⟩ <;> simp <;> omega

theorem weight_leftHalf_le_rightHalf {h : Nat} (y : Fin (2 * h) → Bool) :
    weight (leftHalf y) ≤ weight (rightHalf y) := by
  induction h with
  | zero => simp [weight]
  | succ m ih =>
    rw [snoc2_decomp y, leftHalf_snoc2, rightHalf_snoc2, weight_snoc, weight_snoc]
    have hprev := ih (initWord (initWord y))
    cases y ⟨2 * m, by omega⟩ <;> cases y ⟨2 * m + 1, by omega⟩ <;> simp <;> omega

theorem weight_leftHalf_bounds {h : Nat} (y : Fin (2 * h) → Bool) :
    2 * weight (leftHalf y) ≤ weight y ∧ weight y ≤ h + weight (leftHalf y) := by
  have hsum := weight_leftHalf_add_rightHalf y
  have hle := weight_leftHalf_le_rightHalf y
  have hrm := weight_le h (rightHalf y)
  omega

private def trinom (h a b : Nat) : Nat :=
  if a + b ≤ h then choose h a * choose (h - a) b else 0

private theorem trinom_mul_fact {h a b : Nat} (hab : a + b ≤ h) :
    trinom h a b * fact a * fact b * fact (h - a - b) = fact h := by
  unfold trinom; simp only [hab, ↓reduceIte]
  have h1 := choose_mul_fact (n := h) (k := a) (by omega)
  have h2 := choose_mul_fact (n := h - a) (k := b) (by omega)
  calc choose h a * choose (h - a) b * fact a * fact b * fact (h - a - b)
      = choose h a * fact a * (choose (h - a) b * fact b * fact (h - a - b)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ = choose h a * fact a * fact (h - a) := by rw [h2]
    _ = fact h := h1

private theorem trinom_succ (h a b : Nat) :
    trinom (h + 1) a b =
      trinom h a b + (if 0 < b then trinom h a (b - 1) else 0) +
      (if 0 < a then trinom h (a - 1) b else 0) := by
  by_cases hab : a + b ≤ h + 1
  · have hpos : 0 < fact a * fact b * fact (h + 1 - a - b) :=
      Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf : ∀ k, fact (k + 1) = (k + 1) * fact k := fun _ => rfl
    have hL : trinom (h + 1) a b * (fact a * fact b * fact (h + 1 - a - b)) = (h + 1) * fact h := by
      have := trinom_mul_fact hab
      rw [show trinom (h + 1) a b * (fact a * fact b * fact (h + 1 - a - b)) =
          trinom (h + 1) a b * fact a * fact b * fact (h + 1 - a - b) by simp only [Nat.mul_assoc], this, hf]
    have hT1 : trinom h a b * (fact a * fact b * fact (h + 1 - a - b)) = (h + 1 - a - b) * fact h := by
      by_cases h1 : a + b ≤ h
      · have hsub : h + 1 - a - b = (h - a - b) + 1 := by omega
        rw [hsub, hf, show trinom h a b * (fact a * fact b * ((h - a - b + 1) * fact (h - a - b))) =
            (h - a - b + 1) * (trinom h a b * fact a * fact b * fact (h - a - b)) by
              simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm],
            trinom_mul_fact h1]
      · have h0 : h + 1 - a - b = 0 := by omega
        unfold trinom; simp [h1, h0]
    have hT2 : (if 0 < b then trinom h a (b - 1) else 0) * (fact a * fact b * fact (h + 1 - a - b)) = b * fact h := by
      by_cases hb : 0 < b
      · have hsub : b = (b - 1) + 1 := by omega
        have hsub2 : h - a - (b - 1) = h + 1 - a - b := by omega
        simp only [hb, ↓reduceIte]
        have hfb : fact b = b * fact (b - 1) := by
          have := hf (b - 1); rw [← hsub] at this; exact this
        rw [hfb]
        rw [show trinom h a (b - 1) * (fact a * (b * fact (b - 1)) * fact (h + 1 - a - b)) =
            b * (trinom h a (b - 1) * fact a * fact (b - 1) * fact (h - a - (b - 1))) by
              rw [hsub2]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm],
            trinom_mul_fact (by omega)]
      · have hb0 : b = 0 := by omega
        simp [hb0]
    have hT3 : (if 0 < a then trinom h (a - 1) b else 0) * (fact a * fact b * fact (h + 1 - a - b)) = a * fact h := by
      by_cases ha : 0 < a
      · have hsub : a = (a - 1) + 1 := by omega
        have hsub2 : h - (a - 1) - b = h + 1 - a - b := by omega
        simp only [ha, ↓reduceIte]
        have hfa : fact a = a * fact (a - 1) := by
          have := hf (a - 1); rw [← hsub] at this; exact this
        rw [hfa]
        rw [show trinom h (a - 1) b * (a * fact (a - 1) * fact b * fact (h + 1 - a - b)) =
            a * (trinom h (a - 1) b * fact (a - 1) * fact b * fact (h - (a - 1) - b)) by
              rw [hsub2]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm],
            trinom_mul_fact (by omega)]
      · have ha0 : a = 0 := by omega
        simp [ha0]
    rw [Nat.add_mul, Nat.add_mul, hL, hT1, hT2, hT3, ← Nat.add_mul, ← Nat.add_mul]
    congr 1; omega
  · unfold trinom
    have h1 : ¬(a + b ≤ h) := by omega
    have h2 : ¬(a + (b - 1) ≤ h) := by omega
    have h3 : ¬((a - 1) + b ≤ h) := by omega
    simp [hab, h1, h2, h3]

theorem words_split_count (h k a : Nat) :
    (wordsOfWeight (2 * h) k).countP (fun y => weight (leftHalf y) == a) =
      if 2 * a ≤ k ∧ k ≤ h + a then
        choose h a * choose (h - a) (k - 2 * a) * 2 ^ (k - 2 * a)
      else 0 := by
  have hG : ∀ h k a,
      (if 2 * a ≤ k ∧ k ≤ h + a then choose h a * choose (h - a) (k - 2 * a) * 2 ^ (k - 2 * a) else 0) =
      (if 2 * a ≤ k then trinom h a (k - 2 * a) * 2 ^ (k - 2 * a) else 0) := by
    intro h k a; unfold trinom
    by_cases h1 : 2 * a ≤ k
    · by_cases h2 : k ≤ h + a
      · simp [h1, h2, show a + (k - 2 * a) ≤ h by omega]
      · simp [h1, h2, show ¬(a + (k - 2 * a) ≤ h) by omega]
    · simp [h1]
  rw [hG]
  induction h generalizing k a with
  | zero =>
    unfold wordsOfWeight allWords trinom
    have hw0 : weight (Fin.elim0 : Fin 0 → Bool) = 0 := rfl
    have hl0 : weight (leftHalf (h := 0) Fin.elim0) = 0 := rfl
    cases k with
    | zero =>
      cases a with
      | zero => simp [hw0, hl0, choose]
      | succ a' => simp [hw0, hl0, show ¬(2 * (a' + 1) ≤ 0) by omega]
    | succ k' =>
      cases a with
      | zero => simp [hw0]
      | succ a' => simp [hw0]
  | succ m ih =>
    let mk2 (b0 b1 : Bool) (w : Fin (2 * m) → Bool) : Fin (2 * (m + 1)) → Bool :=
      snocWord (snocWord w b0) b1
    have haw : allWords (2 * (m + 1)) =
        (allWords (2 * m)).map (mk2 false false) ++
        (allWords (2 * m)).map (mk2 true false) ++
        (allWords (2 * m)).map (mk2 false true) ++
        (allWords (2 * m)).map (mk2 true true) := by
      change (allWords (2 * m + 1)).map (fun x => snocWord x false) ++
             (allWords (2 * m + 1)).map (fun x => snocWord x true) = _
      change (((allWords (2 * m)).map (fun w => snocWord w false) ++
               (allWords (2 * m)).map (fun w => snocWord w true)).map (fun x => snocWord x false)) ++
             (((allWords (2 * m)).map (fun w => snocWord w false) ++
               (allWords (2 * m)).map (fun w => snocWord w true)).map (fun x => snocWord x true)) = _
      simp only [List.map_append, List.map_map, List.append_assoc]; rfl
    have hbranch : ∀ (b0 b1 : Bool),
        (((allWords (2 * m)).map (mk2 b0 b1)).filter (fun y => weight y == k)).countP
          (fun y => weight (leftHalf y) == a) =
        let dk := (if b0 then 1 else 0) + (if b1 then 1 else 0)
        let da := if b0 && b1 then 1 else 0
        if dk ≤ k ∧ da ≤ a then
          (wordsOfWeight (2 * m) (k - dk)).countP (fun w => weight (leftHalf w) == a - da)
        else 0 := by
      intro b0 b1
      rw [List.filter_map, List.countP_map]
      by_cases hok : (if b0 then 1 else 0) + (if b1 then 1 else 0) ≤ k ∧ (if b0 && b1 then 1 else 0) ≤ a
      · simp only [hok, and_self, ↓reduceIte]; unfold wordsOfWeight
        have hflt : (allWords (2 * m)).filter ((fun y => weight y == k) ∘ mk2 b0 b1) =
            (allWords (2 * m)).filter (fun w => weight w == k - ((if b0 then 1 else 0) + (if b1 then 1 else 0))) := by
          apply List.filter_congr; intro w _
          dsimp only [Function.comp, mk2]
          rw [weight_snoc, weight_snoc, Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
        rw [hflt]; apply List.countP_congr; intro w _
        dsimp only [Function.comp, mk2]
        rw [leftHalf_snoc2, weight_snoc, beq_iff_eq, beq_iff_eq]; omega
      · simp only [hok, ↓reduceIte]
        rw [List.countP_eq_zero]; intro w hw
        rw [List.mem_filter] at hw
        have h1 : weight (mk2 b0 b1 w) = k := by simpa [Function.comp] using hw.2
        dsimp only [mk2] at h1; rw [weight_snoc, weight_snoc] at h1
        dsimp only [Function.comp, mk2]
        rw [leftHalf_snoc2, weight_snoc, beq_iff_eq]; omega
    unfold wordsOfWeight; rw [haw]
    simp only [List.filter_append, List.countP_append]
    rw [hbranch false false, hbranch true false, hbranch false true, hbranch true true]
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
               Nat.add_zero, Nat.zero_add, Nat.zero_le, Nat.sub_zero, and_true,
               show (1 : Nat) + 1 = 2 from rfl]
    rw [ih k a]
    have h10 : (if 1 ≤ k then (wordsOfWeight (2 * m) (k - 1)).countP (fun w => weight (leftHalf w) == a) else 0) =
        (if 1 ≤ k ∧ 2 * a ≤ k - 1 then trinom m a (k - 1 - 2 * a) * 2 ^ (k - 1 - 2 * a) else 0) := by
      by_cases hk1 : 1 ≤ k
      · simp [hk1, ih (k - 1) a]
      · simp [hk1]
    have h11 : (if 2 ≤ k ∧ 1 ≤ a then (wordsOfWeight (2 * m) (k - 2)).countP (fun w => weight (leftHalf w) == a - 1) else 0) =
        (if 2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2 then trinom m (a - 1) (k - 2 - 2 * (a - 1)) * 2 ^ (k - 2 - 2 * (a - 1)) else 0) := by
      by_cases hka : 2 ≤ k ∧ 1 ≤ a
      · simp [hka.1, hka.2, ih (k - 2) (a - 1)]
      · simp only [hka, ↓reduceIte, show ¬(2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2) by omega]
    rw [h10, h11]
    by_cases h2a : 2 * a ≤ k
    · simp only [h2a, ↓reduceIte, trinom_succ, Nat.add_mul]
      have hb1 : (if 1 ≤ k ∧ 2 * a ≤ k - 1 then trinom m a (k - 1 - 2 * a) * 2 ^ (k - 1 - 2 * a) else 0) +
          (if 1 ≤ k ∧ 2 * a ≤ k - 1 then trinom m a (k - 1 - 2 * a) * 2 ^ (k - 1 - 2 * a) else 0) =
          (if 0 < k - 2 * a then trinom m a (k - 2 * a - 1) else 0) * 2 ^ (k - 2 * a) := by
        by_cases hb : 0 < k - 2 * a
        · have hcond : 1 ≤ k ∧ 2 * a ≤ k - 1 := by omega
          have hsub : k - 1 - 2 * a = k - 2 * a - 1 := by omega
          have hpow : 2 ^ (k - 2 * a) = 2 ^ (k - 2 * a - 1) * 2 := by
            rw [← Nat.pow_succ]; congr 1; omega
          simp only [hb, hcond, and_self, ↓reduceIte, hsub, hpow, ← Nat.mul_assoc]; omega
        · have hcond : ¬(1 ≤ k ∧ 2 * a ≤ k - 1) := by omega
          simp [hb, hcond]
      have hb2 : (if 2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2 then trinom m (a - 1) (k - 2 - 2 * (a - 1)) * 2 ^ (k - 2 - 2 * (a - 1)) else 0) =
          (if 0 < a then trinom m (a - 1) (k - 2 * a) else 0) * 2 ^ (k - 2 * a) := by
        by_cases ha : 0 < a
        · have hcond : 2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2 := by omega
          have hsub : k - 2 - 2 * (a - 1) = k - 2 * a := by omega
          simp [ha, hcond, hsub]
        · have hcond : ¬(2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2) := by omega
          simp [ha, hcond]
      omega
    · have h1 : ¬(1 ≤ k ∧ 2 * a ≤ k - 1) := by omega
      have h2 : ¬(2 ≤ k ∧ 1 ≤ a ∧ 2 * (a - 1) ≤ k - 2) := by omega
      simp [h2a, h1, h2]

theorem perm_split_prob_le {h : Nat} (x : Fin (2 * h) → Bool) (a : Nat) :
    sumListRat (fun π => if weight (leftHalf (x ∘ π)) == a then (1 : Rat) else 0) (perms (2 * h)) /
        (fact (2 * h) : Rat) ≤
      if 2 * a ≤ weight x ∧ weight x ≤ h + a then
        ((2 * h + 1 : Nat) : Rat) / expCost (2 * h) (weight x) a
      else 0 := by
  have hk_le : weight x ≤ 2 * h := weight_le (2 * h) x
  have hsum := perms_sum_eq_words x (fun y => if weight (leftHalf y) == a then (1 : Rat) else 0)
  rw [hsum, sumListRat_ind_eq_countP, words_split_count]
  have hfac := choose_mul_fact hk_le
  have hfac_r : (choose (2 * h) (weight x) : Rat) *
      ((fact (weight x) * fact (2 * h - weight x) : Nat) : Rat) = (fact (2 * h) : Rat) := by
    have := congrArg (fun n : Nat => (n : Rat)) hfac
    simp only [Rat.natCast_mul] at this ⊢; grind
  have hfn_pos : (0 : Rat) < (fact (2 * h) : Rat) := rat_natCast_pos (fact_pos (2 * h))
  have hch_pos : (0 : Rat) < (choose (2 * h) (weight x) : Rat) := rat_natCast_pos (choose_pos hk_le)
  have hff_pos : (0 : Rat) < ((fact (weight x) * fact (2 * h - weight x) : Nat) : Rat) :=
    rat_natCast_pos (Nat.mul_pos (fact_pos _) (fact_pos _))
  by_cases ha : 2 * a ≤ weight x ∧ weight x ≤ h + a
  · simp only [ha, and_self, ↓reduceIte]
    have hdiv : ((fact (weight x) * fact (2 * h - weight x) : Nat) : Rat) *
        ((choose h a * choose (h - a) (weight x - 2 * a) * 2 ^ (weight x - 2 * a) : Nat) : Rat) /
        (fact (2 * h) : Rat) =
        ((choose h a * choose (h - a) (weight x - 2 * a) * 2 ^ (weight x - 2 * a) : Nat) : Rat) /
        (choose (2 * h) (weight x) : Rat) := by
      rw [← hfac_r, Rat.mul_comm (choose (2 * h) (weight x) : Rat)]
      exact rat_mul_div_mul_left (by grind) (by grind)
    rw [hdiv]
    exact split_prob_le_expCost ha.1 ha.2
  · simp only [ha, ↓reduceIte, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.div_def, Rat.zero_mul]
    exact Rat.le_refl

end SubtreeBudgetSplit

end