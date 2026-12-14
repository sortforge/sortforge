module

public import PolarSweepBaseNet

/-!
# `PolarSweepCouple`: Weight-Slice Coupling & Swap-Range Bound for `cutError`

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Couples `Bern((n - k)/n)^n` to `wordsOfWeight n k` via `sum_allWords_insertAt` and
`bernExpect_weight_var`:
1. `wordsOfWeight_mean_cutError_le`: `E_{wordsOfWeight n k}[cutError] ≤ E_{Bern((n-k)/n)^n}[cutError] + r` (`n ≤ r²`).
2. `cutError_swapBit_le`: swap-range `≤ 1` for `y ↦ cutError n (applyCEs net (extWord y))`.
-/

@[expose] public section

namespace PolarSweepCouple

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetNet SubtreeBudget SubQuadraticSort
open ReserveSweepBase ReserveSweep ReserveLiftCore ReserveLiftWindow
open PolarSweepChoices PolarSweepWordsConc PolarSweepBern PolarSweepTreeNet

private theorem countP_le_one_of_unique {N a : Nat} (p : Nat → Bool)
    (h : ∀ i, i < N → p i = true → i = a) : (List.range N).countP p ≤ 1 := by
  suffices ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < N) → l.countP p ≤ 1 from
    this (List.range N) List.nodup_range fun _ hi => List.mem_range.mp hi
  intro l; induction l with
  | nil => intros; exact Nat.zero_le 1
  | cons x xs ih =>
    intro hnd hall; rw [List.nodup_cons] at hnd; simp only [List.countP_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih hnd.2 fun y hy => hall y (List.Mem.tail _ hy)
    · have hxa : x = a := h x (hall x (List.Mem.head _)) hpx
      have hxs : xs.countP p = 0 := List.countP_eq_zero.mpr fun y hy hpy =>
        hnd.1 ((hxa.trans (h y (hall y (List.Mem.tail _ hy)) hpy).symm) ▸ hy)
      simp only [↓reduceIte, hxs]; omega

theorem cutError_applyCEs_diff_le_one {n : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < n ∧ g.2 < n) {u w : Nat → Bool} (hΔ : deltaDisagree n u w ≤ 1) :
    ((cutError n (applyCEs net u) : Rat) - (cutError n (applyCEs net w) : Rat)).abs ≤ 1 := by
  have h1 := Nat.le_trans (cutError_diff_le_deltaDisagree n (applyCEs net u) (applyCEs net w))
    (Nat.add_le_add_left (Nat.le_trans (deltaDisagree_applyCEs_le hin u w) hΔ) _)
  have h2 := Nat.le_trans (cutError_diff_le_deltaDisagree n (applyCEs net w) (applyCEs net u))
    (Nat.add_le_add_left (Nat.le_trans (deltaDisagree_applyCEs_le hin w u) (by rw [deltaDisagree_symm]; exact hΔ)) _)
  have hr1 : (cutError n (applyCEs net u) : Rat) ≤ (cutError n (applyCEs net w) : Rat) + 1 := by
    have := Rat.natCast_le_natCast.mpr h1; simpa [Rat.natCast_add] using this
  have hr2 : (cutError n (applyCEs net w) : Rat) ≤ (cutError n (applyCEs net u) : Rat) + 1 := by
    have := Rat.natCast_le_natCast.mpr h2; simpa [Rat.natCast_add] using this
  rw [rat_abs_le_iff]; grind

theorem cutError_swapBit_le {n : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < n ∧ g.2 < n) (y : Fin n → Bool) (u v : Fin n)
    (hu : y u = true) (hv : y v = false) :
    (cutError n (applyCEs net (extWord y)) : Rat) - (cutError n (applyCEs net (extWord (swapBit y u v))) : Rat) ≤ 1 := by
  have hΔ : deltaDisagree n (extWord y) (extWord (swapBit y u v)) ≤ 1 := by
    unfold deltaDisagree
    refine Nat.max_le.mpr ⟨countP_le_one_of_unique (a := u.val) _ fun i hi h => ?_,
      countP_le_one_of_unique (a := v.val) _ fun i hi h => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', extWord, hi, ↓reduceDIte, swapBit] at h
      by_cases hiu : (⟨i, hi⟩ : Fin n) = u
      · exact congrArg Fin.val hiu
      · by_cases hiv : (⟨i, hi⟩ : Fin n) = v
        · rw [hiv, hv] at h; cases h.1
        · simp [hiu, hiv] at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', extWord, hi, ↓reduceDIte, swapBit] at h
      by_cases hiv : (⟨i, hi⟩ : Fin n) = v
      · exact congrArg Fin.val hiv
      · by_cases hiu : (⟨i, hi⟩ : Fin n) = u
        · rw [hiu, hu] at h; cases h.1
        · simp [hiu, hiv] at h
  have := cutError_applyCEs_diff_le_one hin hΔ
  exact ((rat_abs_le_iff _ _).mp this).2

private theorem meanW_step_le_one {m : Nat} {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < m + 1 ∧ g.2 < m + 1) {k : Nat} (hk : k ≤ m) :
    let f : (Fin (m + 1) → Bool) → Rat := fun y => (cutError (m + 1) (applyCEs net (extWord y)) : Rat)
    (sumListRat f (wordsOfWeight (m + 1) (k + 1)) / ((wordsOfWeight (m + 1) (k + 1)).length : Rat) -
     sumListRat f (wordsOfWeight (m + 1) k) / ((wordsOfWeight (m + 1) k).length : Rat)).abs ≤ 1 := by
  intro f
  have hdiff : ∀ (pos : Fin (m + 1)) (w : Fin m → Bool), (f (insertAt pos true w) - f (insertAt pos false w)).abs ≤ 1 := fun pos w => by
    refine cutError_applyCEs_diff_le_one hin ?_
    unfold deltaDisagree
    refine Nat.max_le.mpr ⟨countP_le_one_of_unique (a := pos.val) _ fun i hi h => ?_,
      countP_le_one_of_unique (a := pos.val) _ fun i hi h => ?_⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', extWord, hi, ↓reduceDIte, insertAt] at h
      by_cases h1 : i < pos.val
      · simp [h1] at h
      · by_cases h2 : i = pos.val
        · exact h2
        · simp [h1, h2] at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', extWord, hi, ↓reduceDIte, insertAt] at h
      by_cases h1 : i < pos.val
      · simp [h1] at h
      · by_cases h2 : i = pos.val
        · exact h2
        · simp [h1, h2] at h
  have hsum_ins : ∀ (b : Bool),
      sumListRat (fun pos => sumListRat (fun w => f (insertAt pos b w)) (wordsOfWeight m k)) (List.finRange (m + 1)) =
      ((if b then k + 1 else m + 1 - k : Nat) : Rat) * sumListRat f (wordsOfWeight (m + 1) (k + if b then 1 else 0)) := fun b => by
    have h1 : sumListRat (fun pos => sumListRat (fun w => f (insertAt pos b w)) (wordsOfWeight m k)) (List.finRange (m + 1)) =
        sumListRat (fun pos => sumListRat (fun w => if weight (insertAt pos b w) == (k + if b then 1 else 0) then f (insertAt pos b w) else 0) (allWords m)) (List.finRange (m + 1)) := by
      refine sumListRat_congr fun pos _ => ?_
      unfold wordsOfWeight; rw [sumListRat_filter_ind]
      refine sumListRat_congr fun w _ => by rw [weight_insertAt]; cases b <;> simp
    rw [h1, sum_allWords_insertAt b (fun y => if weight y == (k + if b then 1 else 0) then f y else 0)]
    unfold wordsOfWeight; rw [sumListRat_filter_ind, ← sumListRat_smul]
    refine sumListRat_congr fun y _ => ?_
    by_cases hy : weight y = k + if b then 1 else 0
    · simp only [hy, beq_self_eq_true, ↓reduceIte]
      have hcnt : (List.finRange (m + 1)).countP (fun pos => y pos == b) = if b then k + 1 else m + 1 - k := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hy ⊢
          have htot : ∀ l : List (Fin (m + 1)), l.countP (fun pos => y pos == false) + l.countP y = l.length := fun l => by
            induction l with | nil => rfl | cons a as ih =>
              simp only [List.countP_cons, List.length_cons]
              cases y a <;> simp only [beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte] <;> omega
          have := htot (List.finRange (m + 1)); rw [List.length_finRange] at this; change (List.finRange (m + 1)).countP y = k at hy; omega
        · simp only [↓reduceIte, beq_true] at hy ⊢; exact hy
      rw [hcnt]
    · simp only [beq_eq_false_iff_ne.mpr hy, Bool.false_eq_true, ↓reduceIte]; grind
  have hT : sumListRat (fun pos => sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k)) (List.finRange (m + 1)) =
      ((k + 1 : Nat) : Rat) * sumListRat f (wordsOfWeight (m + 1) (k + 1)) := hsum_ins true
  have hF : sumListRat (fun pos => sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k)) (List.finRange (m + 1)) =
      ((m + 1 - k : Nat) : Rat) * sumListRat f (wordsOfWeight (m + 1) k) := by simpa using hsum_ins false
  let N : Nat := (m + 1) * choose m k
  have hNpos : 0 < N := Nat.mul_pos (Nat.succ_pos m) (choose_pos hk)
  have hNrat : (0 : Rat) < (N : Rat) := rat_natCast_pos hNpos
  have hcho1 : (k + 1) * choose (m + 1) (k + 1) = N := by
    have h1 := choose_mul_fact (n := m + 1) (k := k + 1) (by omega)
    have h2 := choose_mul_fact (n := m) (k := k) hk
    have hfp : 0 < fact k * fact (m - k) := Nat.mul_pos (fact_pos k) (fact_pos (m - k))
    have hsub : m + 1 - (k + 1) = m - k := by omega
    have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
    have hf2 : fact (m + 1) = (m + 1) * fact m := rfl
    rw [hsub, hf1, hf2] at h1
    have hl : ((k + 1) * choose (m + 1) (k + 1)) * (fact k * fact (m - k)) = choose (m + 1) (k + 1) * ((k + 1) * fact k) * fact (m - k) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hr : N * (fact k * fact (m - k)) = (m + 1) * (choose m k * fact k * fact (m - k)) := by
      dsimp only [N]; simp only [Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hfp (by rw [hl, h1, hr, h2])
  have hcho0 : (m + 1 - k) * choose (m + 1) k = N := by
    have hst := choose_step (n := m + 1) (j := k) (by omega)
    rw [Nat.mul_comm (choose (m + 1) k), Nat.mul_comm (choose (m + 1) (k + 1))] at hst; omega
  have havg1 : sumListRat f (wordsOfWeight (m + 1) (k + 1)) / ((wordsOfWeight (m + 1) (k + 1)).length : Rat) =
      ((k + 1 : Nat) : Rat) * sumListRat f (wordsOfWeight (m + 1) (k + 1)) / (N : Rat) := by
    rw [wordsOfWeight_length, ← hcho1, Rat.natCast_mul]
    exact (rat_mul_div_mul_left (by have := rat_natCast_pos (Nat.succ_pos k); grind)
      (by have := rat_natCast_pos (choose_pos (n := m + 1) (k := k + 1) (by omega)); grind)).symm
  have havg0 : sumListRat f (wordsOfWeight (m + 1) k) / ((wordsOfWeight (m + 1) k).length : Rat) =
      ((m + 1 - k : Nat) : Rat) * sumListRat f (wordsOfWeight (m + 1) k) / (N : Rat) := by
    rw [wordsOfWeight_length, ← hcho0, Rat.natCast_mul]
    exact (rat_mul_div_mul_left (by have := rat_natCast_pos (show 0 < m + 1 - k by omega); grind)
      (by have := rat_natCast_pos (choose_pos (n := m + 1) (k := k) (by omega)); grind)).symm
  rw [havg1, havg0, ← hT, ← hF, rat_div_sub_div, rat_abs_le_iff]
  have hbound : ∀ (c : Rat), (∀ pos w, f (insertAt pos true w) - f (insertAt pos false w) ≤ c) →
      sumListRat (fun pos => sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k)) (List.finRange (m + 1)) -
      sumListRat (fun pos => sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k)) (List.finRange (m + 1)) ≤ (N : Rat) * c := fun c hc => by
    have hle := sumListRat_mono (l := List.finRange (m + 1))
      (f := fun pos => sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k))
      (g := fun pos => sumListRat (fun w => f (insertAt pos false w) + c) (wordsOfWeight m k))
      fun pos _ => sumListRat_mono fun w _ => by have := hc pos w; grind
    have hrew : sumListRat (fun pos => sumListRat (fun w => f (insertAt pos false w) + c) (wordsOfWeight m k)) (List.finRange (m + 1)) =
        sumListRat (fun pos => sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k)) (List.finRange (m + 1)) + (N : Rat) * c := by
      have h1 : ∀ pos, sumListRat (fun w => f (insertAt pos false w) + c) (wordsOfWeight m k) =
          sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k) + ((choose m k : Nat) : Rat) * c := fun pos => by
        rw [sumListRat_add, sumListRat_const, wordsOfWeight_length]
      rw [sumListRat_congr fun pos _ => h1 pos, sumListRat_add, sumListRat_const, List.length_finRange]
      dsimp only [N]; rw [Rat.natCast_mul]; grind
    rw [hrew] at hle; grind
  have hup := hbound 1 fun pos w => ((rat_abs_le_iff _ _).mp (hdiff pos w)).2
  have hlo : -((N : Rat) * 1) ≤ sumListRat (fun pos => sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k)) (List.finRange (m + 1)) -
      sumListRat (fun pos => sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k)) (List.finRange (m + 1)) := by
    have hle := sumListRat_mono (l := List.finRange (m + 1))
      (f := fun pos => sumListRat (fun w => f (insertAt pos false w)) (wordsOfWeight m k))
      (g := fun pos => sumListRat (fun w => f (insertAt pos true w) + 1) (wordsOfWeight m k))
      fun pos _ => sumListRat_mono fun w _ => by have := ((rat_abs_le_iff _ _).mp (hdiff pos w)).1; grind
    have hrew : sumListRat (fun pos => sumListRat (fun w => f (insertAt pos true w) + 1) (wordsOfWeight m k)) (List.finRange (m + 1)) =
        sumListRat (fun pos => sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k)) (List.finRange (m + 1)) + (N : Rat) * 1 := by
      have h1 : ∀ pos, sumListRat (fun w => f (insertAt pos true w) + 1) (wordsOfWeight m k) =
          sumListRat (fun w => f (insertAt pos true w)) (wordsOfWeight m k) + ((choose m k : Nat) : Rat) * 1 := fun pos => by
        rw [sumListRat_add, sumListRat_const, wordsOfWeight_length]
      rw [sumListRat_congr fun pos _ => h1 pos, sumListRat_add, sumListRat_const, List.length_finRange]
      dsimp only [N]; rw [Rat.natCast_mul]; grind
    rw [hrew] at hle; grind
  exact ⟨(rat_le_div_iff hNrat).mpr (by grind), (rat_div_le_iff hNrat).mpr (by grind)⟩

theorem wordsOfWeight_mean_cutError_le {n : Nat} (hn : 0 < n) {net : List (Nat × Nat)}
    (hin : ∀ g ∈ net, g.1 < n ∧ g.2 < n) {M r : Rat} (hr0 : 0 ≤ r) (hr2 : (n : Rat) ≤ r * r)
    (hbern : ∀ p : Rat, 0 ≤ p → p ≤ 1 →
      bernExpect n p (fun x => (cutError n (applyCEs net (extWord x)) : Rat)) ≤ M)
    {k : Nat} (hk : k ≤ n) :
    sumListRat (fun y => (cutError n (applyCEs net (extWord y)) : Rat)) (wordsOfWeight n k) /
      ((wordsOfWeight n k).length : Rat) ≤ M + r := by
  let f : (Fin n → Bool) → Rat := fun y => (cutError n (applyCEs net (extWord y)) : Rat)
  let μ : Nat → Rat := fun j => sumListRat f (wordsOfWeight n j) / ((wordsOfWeight n j).length : Rat)
  have hstep : ∀ j, j < n → (μ (j + 1) - μ j).abs ≤ 1 := fun j hj => by
    cases n with
    | zero => omega
    | succ m => exact meanW_step_le_one hin (by omega)
  have hlip : ∀ j, j ≤ n → μ k ≤ μ j + ((j : Rat) - (k : Rat)).abs := fun j hj => by
    have hwalk : ∀ a b, a ≤ b → b ≤ n → (μ b - μ a).abs ≤ ((b : Rat) - (a : Rat)) := fun a b hab hbn => by
      induction b with
      | zero => rw [show a = 0 by omega, show μ 0 - μ 0 = 0 by grind, rat_abs_zero]; grind
      | succ t ih =>
        by_cases hat : a = t + 1
        · rw [hat, show μ (t + 1) - μ (t + 1) = 0 by grind, rat_abs_zero]; grind
        · have h1 := ih (by omega) (by omega); have h2 := hstep t (by omega)
          have htri := rat_abs_add_le (μ (t + 1) - μ t) (μ t - μ a)
          rw [show (μ (t + 1) - μ t) + (μ t - μ a) = μ (t + 1) - μ a by grind] at htri
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; grind
    by_cases hkj : k ≤ j
    · have h1 := (rat_abs_le_iff _ _).mp (hwalk k j hkj hj)
      have h2 := rat_abs_eq ((j : Rat) - (k : Rat))
      have hle : (k : Rat) ≤ (j : Rat) := Rat.natCast_le_natCast.mpr hkj
      grind
    · have h1 := (rat_abs_le_iff _ _).mp (hwalk j k (by omega) hk)
      have h2 := rat_abs_eq ((j : Rat) - (k : Rat))
      have hlt : (j : Rat) < (k : Rat) := Rat.natCast_lt_natCast.mpr (by omega)
      grind
  have hnpos : (0 : Rat) < (n : Rat) := rat_natCast_pos hn
  let p : Rat := ((n - k : Nat) : Rat) / (n : Rat)
  have hp0 : 0 ≤ p := rat_div_nonneg (rat_natCast_nonneg _) hnpos
  have hp1 : p ≤ 1 := (rat_div_le_iff hnpos).mpr (by rw [Rat.one_mul]; exact Rat.natCast_le_natCast.mpr (by omega))
  have h1mp : (n : Rat) * (1 - p) = (k : Rat) := by
    dsimp only [p]
    have hmul : (n : Rat) * (((n - k : Nat) : Rat) / (n : Rat)) = ((n - k : Nat) : Rat) := by
      rw [Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have hsub : ((n - k : Nat) : Rat) + (k : Rat) = (n : Rat) := by rw [← Rat.natCast_add, Nat.sub_add_cancel hk]
    grind
  have hcoupl : μ k ≤ bernExpect n p f + bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs) := by
    rw [← bernExpect_add, bernExpect_eq_sum_weights]
    have h1 : μ k = sumRange (n + 1) (fun j => (1 - p) ^ j * p ^ (n - j) * ((wordsOfWeight n j).length : Rat) * μ k) := by
      have hconst := bernExpect_const n p (μ k); rw [bernExpect_eq_sum_weights] at hconst
      rw [← hconst]; refine sumRange_congr (n + 1) _ _ fun j _ => by rw [sumListRat_const]; grind
    rw [h1]; refine sumRange_mono (n + 1) _ _ fun j hj => ?_
    have hw_nn : 0 ≤ (1 - p) ^ j * p ^ (n - j) := rat_mul_nonneg (rat_pow_nonneg (by grind) _) (rat_pow_nonneg hp0 _)
    have hlen_pos : 0 < (wordsOfWeight n j).length := by rw [wordsOfWeight_length]; exact choose_pos (by omega)
    have hlen_ne : ((wordsOfWeight n j).length : Rat) ≠ 0 := by have := rat_natCast_pos hlen_pos; grind
    have hsum_eq : sumListRat (fun x => f x + ((weight x : Rat) - (k : Rat)).abs) (wordsOfWeight n j) =
        ((wordsOfWeight n j).length : Rat) * (μ j + ((j : Rat) - (k : Rat)).abs) := by
      rw [sumListRat_add, sumListRat_congr (f := fun x => ((weight x : Rat) - (k : Rat)).abs) (g := fun _ => ((j : Rat) - (k : Rat)).abs)
        (fun x hx => by rw [beq_iff_eq.mp (List.mem_filter.mp hx).2]), sumListRat_const]
      dsimp only [μ]; rw [Rat.mul_add]
      have hdiv : ((wordsOfWeight n j).length : Rat) * (sumListRat f (wordsOfWeight n j) / ((wordsOfWeight n j).length : Rat)) =
          sumListRat f (wordsOfWeight n j) := by rw [Rat.mul_comm, rat_div_mul_cancel hlen_ne]
      rw [hdiv]
    rw [hsum_eq, ← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (hlip j (by omega)) (rat_mul_nonneg hw_nn (rat_natCast_nonneg _))
  have hdev_le : bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs) ≤ r := by
    have hsq := bernExpect_sq_le (n := n) hp0 hp1 (fun x => ((weight x : Rat) - (k : Rat)).abs)
    have heq_sq : bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs * ((weight x : Rat) - (k : Rat)).abs) =
        (n : Rat) * p * (1 - p) := by
      rw [bernExpect_congr (g := fun x => ((weight x : Rat) - (n : Rat) * (1 - p)) * ((weight x : Rat) - (n : Rat) * (1 - p)))
        fun x => by rw [h1mp, rat_abs_eq]; by_cases h : (weight x : Rat) - (k : Rat) < 0 <;> simp [h] <;> grind]
      exact bernExpect_weight_var n p
    rw [heq_sq] at hsq
    have hp1p : p * (1 - p) ≤ 1 := by have := rat_mul_le_mul_of_nonneg_right hp1 (show 0 ≤ 1 - p by grind); grind
    have hnle : (n : Rat) * p * (1 - p) ≤ r * r := by
      have := Rat.mul_le_mul_of_nonneg_left hp1p (rat_natCast_nonneg n); grind
    have hnn := bernExpect_nonneg (n := n) hp0 hp1 (f := fun x => ((weight x : Rat) - (k : Rat)).abs) fun x => rat_abs_nonneg ((weight x : Rat) - (k : Rat))
    exact Classical.byContradiction fun hgt => by
      have := rat_mul_le_mul_of_nonneg_right (show r ≤ bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs) by grind) hr0
      have := Rat.mul_lt_mul_of_pos_left (show r < bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs) by grind) (show 0 < bernExpect n p (fun x => ((weight x : Rat) - (k : Rat)).abs) by grind)
      grind
  have hb := hbern p hp0 hp1; grind

end PolarSweepCouple

end
