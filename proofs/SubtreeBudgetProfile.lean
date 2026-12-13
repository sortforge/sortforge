module

public import SubtreeBudgetTree

/-!
# `SubtreeBudgetProfile`: Split Profiles and Parent-Before-Child Probability Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines binary split profiles `Profile d`, enumerates `allProfiles B d`, defines
`matchesProfile` and `profileCost`, and proves the parent-before-child expectation bound
`treeExp_matchesProfile_le`.
-/

@[expose] public section

namespace SubtreeBudgetProfile

open DarbouxLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree

inductive Profile : Nat → Type where
  | leaf : Profile 0
  | node {d : Nat} (a : Nat) (p0 p1 : Profile d) : Profile (d + 1)

def allProfiles (B : Nat) : (d : Nat) → List (Profile d)
  | 0 => [.leaf]
  | d + 1 =>
      (List.range (B + 1)).flatMap fun a =>
        (allProfiles B d).flatMap fun p0 =>
          (allProfiles B d).map fun p1 => .node a p0 p1

private theorem list_sum_replicate (k v : Nat) : (List.replicate k v).sum = k * v := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  rw [List.length_flatMap]
  have hrep : l.map (fun x => (f x).length) = List.replicate l.length c := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact h _ (List.getElem_mem (by simp at hi1; exact hi1))
  rw [hrep, list_sum_replicate]

theorem allProfiles_length (B d : Nat) : (allProfiles B d).length = (B + 1) ^ (2 ^ d - 1) := by
  induction d with
  | zero => simp [allProfiles]
  | succ k ih =>
    unfold allProfiles
    have h2 : ∀ a ∈ List.range (B + 1),
        ((allProfiles B k).flatMap fun p0 => (allProfiles B k).map fun p1 => Profile.node a p0 p1).length =
        (B + 1) ^ (2 ^ k - 1) * (B + 1) ^ (2 ^ k - 1) := by
      intro a _
      rw [length_flatMap_const _ _ ((B + 1) ^ (2 ^ k - 1)) (fun p0 _ => by simp [ih]), ih]
    rw [length_flatMap_const _ _ _ h2, List.length_range, ← Nat.pow_add, ← Nat.pow_succ']
    congr 1; have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega

def profileOf : {d m : Nat} → Tree d m → (Fin (width d m) → Bool) → Profile d
  | 0, _, .leaf _, _ => .leaf
  | d + 1, m, .node π t0 t1, x =>
      let y : Fin (2 * width d m) → Bool := x ∘ π
      .node (weight (leftHalf y)) (profileOf t0 (leftHalf y)) (profileOf t1 (rightHalf y))

theorem profileOf_mem_allProfiles {d m B : Nat} (hB : width d m ≤ B)
    (T : Tree d m) (x : Fin (width d m) → Bool) :
    profileOf T x ∈ allProfiles B d := by
  induction T with
  | leaf _ => unfold profileOf allProfiles; exact List.Mem.head _
  | @node k m π t0 t1 ih0 ih1 =>
    simp only [profileOf, allProfiles]
    let y : Fin (2 * width k m) → Bool := x ∘ π
    have hle : width k m ≤ B := by change 2 * width k m ≤ B at hB; omega
    have ha : weight (leftHalf y) < B + 1 := by have := weight_le (width k m) (leftHalf y); omega
    rw [List.mem_flatMap]; refine ⟨weight (leftHalf y), List.mem_range.mpr ha, ?_⟩
    rw [List.mem_flatMap]; refine ⟨profileOf t0 (leftHalf y), ih0 hle (leftHalf y), ?_⟩
    rw [List.mem_map]; exact ⟨profileOf t1 (rightHalf y), ih1 hle (rightHalf y), rfl⟩

def matchesProfile : {d m : Nat} → Tree d m → (Fin (width d m) → Bool) → Profile d → Bool
  | 0, _, .leaf _, _, .leaf => true
  | d + 1, m, .node π t0 t1, x, .node a p0 p1 =>
      let y : Fin (2 * width d m) → Bool := x ∘ π
      (weight (leftHalf y) == a) && matchesProfile t0 (leftHalf y) p0 && matchesProfile t1 (rightHalf y) p1

theorem matchesProfile_self {d m : Nat} (T : Tree d m) (x : Fin (width d m) → Bool) :
    matchesProfile T x (profileOf T x) = true := by
  induction T with
  | leaf _ => rfl
  | @node k m π t0 t1 ih0 ih1 =>
    simp only [profileOf, matchesProfile]
    let y : Fin (2 * width k m) → Bool := x ∘ π
    change ((weight (leftHalf y) == weight (leftHalf y)) &&
      matchesProfile t0 (leftHalf y) (profileOf t0 (leftHalf y)) &&
      matchesProfile t1 (rightHalf y) (profileOf t1 (rightHalf y))) = true
    rw [beq_self_eq_true, ih0 (leftHalf y), ih1 (rightHalf y)]; rfl

def profileCost : (d m k : Nat) → Profile d → Rat
  | 0, _, _, .leaf => 1
  | d + 1, m, k, .node a p0 p1 =>
      expCost (2 * width d m) k a * profileCost d m a p0 * profileCost d m (k - a) p1

theorem profileCost_pos {d m k : Nat} (P : Profile d) : 0 < profileCost d m k P := by
  induction P generalizing k with
  | leaf => unfold profileCost; grind
  | node a p0 p1 ih0 ih1 =>
    unfold profileCost
    exact rat_mul_pos (rat_mul_pos (expCost_pos _ _ _) ih0) ih1

theorem profileCost_self {d m : Nat} {T : Tree d m} (hT : ValidTree T) (x : Fin (width d m) → Bool) :
    profileCost d m (weight x) (profileOf T x) = expSubtreeCost T x := by
  induction T with
  | leaf _ => rfl
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    simp only [profileOf, profileCost, expSubtreeCost]
    let y : Fin (2 * width k m) → Bool := x ∘ π
    have hw_sum := weight_leftHalf_add_rightHalf y
    have hw_y : weight y = weight x := weight_comp_perm hπ x
    have hwr : weight x - weight (leftHalf y) = weight (rightHalf y) := by omega
    change expCost (2 * width k m) (weight x) (weight (leftHalf y)) *
      profileCost k m (weight (leftHalf y)) (profileOf t0 (leftHalf y)) *
      profileCost k m (weight x - weight (leftHalf y)) (profileOf t1 (rightHalf y)) = _
    rw [ih0 ht0 (leftHalf y), hwr, ih1 ht1 (rightHalf y)]

theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ k ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (rat_pow_nonneg (by grind) k))

private theorem rat_inv_mul3 {u v w : Rat} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (u * v * w)⁻¹ = u⁻¹ * (v⁻¹ * w⁻¹) := by
  have h1 : (u * v * w) * (u⁻¹ * (v⁻¹ * w⁻¹)) = 1 := by
    calc _ = (u * u⁻¹) * (v * v⁻¹) * (w * w⁻¹) := by grind
      _ = 1 * 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
      _ = 1 := by grind
  have hne : u * v * w ≠ 0 := by have := rat_mul_pos (rat_mul_pos hu hv) hw; grind
  have h2 := congrArg (fun z => (u * v * w)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

theorem treeExp_matchesProfile_le {d m : Nat} (x : Fin (width d m) → Bool) (P : Profile d) :
    treeExp (fun T : Tree d m => if matchesProfile T x P then (1 : Rat) else 0) ≤
      ((width d m + 1 : Nat) : Rat) ^ (2 ^ d - 1) / profileCost d m (weight x) P := by
  induction P with
  | leaf =>
    simp only [treeExp, matchesProfile, profileCost, Nat.pow_zero, Nat.sub_self, Rat.pow_zero,
               ↓reduceIte, Rat.div_def]
    have : (1 : Rat) * 1⁻¹ = 1 := by grind
    rw [this]; exact Rat.le_refl
  | @node k a p0 p1 ih0 ih1 =>
    unfold treeExp
    let h : Nat := width k m
    let x' : Fin (2 * h) → Bool := x
    have hfn_pos : (0 : Rat) < (fact (2 * h) : Rat) := rat_natCast_pos (fact_pos _)
    have hsub_le : ((h + 1 : Nat) : Rat) ^ (2 ^ k - 1) ≤ ((2 * h + 1 : Nat) : Rat) ^ (2 ^ k - 1) :=
      rat_pow_le_pow (rat_natCast_nonneg _)
        (Rat.natCast_le_natCast.mpr (by omega)) (2 ^ k - 1)
    let C : Rat := (((2 * h + 1 : Nat) : Rat) ^ (2 ^ k - 1) / profileCost k m a p0) *
      (((2 * h + 1 : Nat) : Rat) ^ (2 ^ k - 1) / profileCost k m (weight x' - a) p1)
    have hC_nn : 0 ≤ C := rat_mul_nonneg
      (rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (profileCost_pos p0))
      (rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (profileCost_pos p1))
    have hinner : ∀ π ∈ perms (2 * h),
        treeExp (fun t0 => treeExp (fun t1 =>
          if matchesProfile (.node π t0 t1) x' (.node a p0 p1) then (1 : Rat) else 0)) ≤
        (if weight (leftHalf (x' ∘ π)) == a then (1 : Rat) else 0) * C := by
      intro π hπ
      let y : Fin (2 * h) → Bool := x' ∘ π
      by_cases hwa : weight (leftHalf y) = a
      · have hwr : weight (rightHalf y) = weight x' - a := by
          have hs := weight_leftHalf_add_rightHalf y
          have hy : weight y = weight x' := weight_comp_perm hπ x'
          omega
        have hfac : ∀ t0 t1,
            (if matchesProfile (.node π t0 t1) x' (.node a p0 p1) then (1 : Rat) else 0) =
            (if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0) *
            (if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0) := by
          intro t0 t1
          change (if ((weight (leftHalf y) == a) && matchesProfile t0 (leftHalf y) p0 && matchesProfile t1 (rightHalf y) p1) = true then (1 : Rat) else 0) = _
          rw [hwa]; simp only [beq_self_eq_true, Bool.true_and]
          cases matchesProfile t0 (leftHalf y) p0 <;> cases matchesProfile t1 (rightHalf y) p1 <;> simp
        simp only [hfac, treeExp_smul]
        have hpull : treeExp (fun t0 => (if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0) *
            treeExp (fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0)) =
            treeExp (fun t0 => if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0) *
            treeExp (fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0) := by
          rw [show (fun t0 => (if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0) *
              treeExp (fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0)) =
              (fun t0 => treeExp (fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0) *
              (if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0)) by funext t0; exact Rat.mul_comm _ _,
              treeExp_smul, Rat.mul_comm]
        rw [hpull]
        have hb0 := Rat.le_trans (ih0 (leftHalf y))
          (rat_div_le_div_of_pos_right hsub_le (profileCost_pos p0))
        have hb1 := Rat.le_trans (ih1 (rightHalf y))
          (rat_div_le_div_of_pos_right hsub_le (profileCost_pos p1))
        rw [hwa] at hb0; rw [hwr] at hb1
        have h0_nn : 0 ≤ treeExp (fun t0 => if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0) := by
          have := treeExp_mono (d := k) (m := m) (f := fun _ => (0 : Rat))
            (g := fun t0 => if matchesProfile t0 (leftHalf y) p0 then (1 : Rat) else 0)
            (fun t0 _ => by cases matchesProfile t0 (leftHalf y) p0 <;> simp; exact Rat.le_of_lt (rat_natCast_pos (by decide)))
          rwa [treeExp_const] at this
        have h1_nn : 0 ≤ treeExp (fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0) := by
          have := treeExp_mono (d := k) (m := m) (f := fun _ => (0 : Rat))
            (g := fun t1 => if matchesProfile t1 (rightHalf y) p1 then (1 : Rat) else 0)
            (fun t1 _ => by cases matchesProfile t1 (rightHalf y) p1 <;> simp; exact Rat.le_of_lt (rat_natCast_pos (by decide)))
          rwa [treeExp_const] at this
        have hmul := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hb0 h1_nn)
          (Rat.mul_le_mul_of_nonneg_left hb1 (Rat.le_trans h0_nn hb0))
        change _ ≤ (if (weight (leftHalf y) == a) = true then (1 : Rat) else 0) * C
        rw [hwa]; simp only [beq_self_eq_true, ↓reduceIte, Rat.one_mul]; exact hmul
      · have hzero : ∀ t0 t1,
            (if matchesProfile (.node π t0 t1) x' (.node a p0 p1) then (1 : Rat) else 0) = (0 : Rat) := by
          intro t0 t1
          change (if ((weight (leftHalf y) == a) && _ && _) = true then (1 : Rat) else 0) = 0
          have hne : (weight (leftHalf y) == a) = false := beq_false_of_ne hwa
          simp [hne]
        simp only [hzero, treeExp_const]
        change 0 ≤ (if (weight (leftHalf y) == a) = true then (1 : Rat) else 0) * C
        have hne : (weight (leftHalf y) == a) = false := beq_false_of_ne hwa
        simp [hne]
    have hsum_le := rat_div_le_div_of_pos_right (sumListRat_mono hinner) hfn_pos
    have hpull_C : sumListRat (fun π => (if weight (leftHalf (x' ∘ π)) == a then (1 : Rat) else 0) * C)
        (perms (2 * h)) / (fact (2 * h) : Rat) =
        (sumListRat (fun π => if weight (leftHalf (x' ∘ π)) == a then (1 : Rat) else 0)
          (perms (2 * h)) / (fact (2 * h) : Rat)) * C := by
      have hcomm : sumListRat (fun π => (if weight (leftHalf (x' ∘ π)) == a then (1 : Rat) else 0) * C)
          (perms (2 * h)) =
          C * sumListRat (fun π => if weight (leftHalf (x' ∘ π)) == a then (1 : Rat) else 0)
            (perms (2 * h)) := by
        rw [← sumListRat_smul]; exact sumListRat_congr fun _ _ => Rat.mul_comm _ _
      rw [hcomm, Rat.div_def, Rat.div_def]; grind
    rw [hpull_C] at hsum_le
    have hsp := perm_split_prob_le (h := h) x' a
    have hcomb := Rat.le_trans hsum_le (rat_mul_le_mul_of_nonneg_right hsp hC_nn)
    by_cases ha_ok : 2 * a ≤ weight x' ∧ weight x' ≤ h + a
    · simp only [ha_ok, and_self, ↓reduceIte] at hcomb
      have heq : (((2 * h + 1 : Nat) : Rat) / expCost (2 * h) (weight x') a) * C =
          ((2 * h + 1 : Nat) : Rat) ^ (2 ^ (k + 1) - 1) / profileCost (k + 1) m (weight x') (.node a p0 p1) := by
        simp only [C, profileCost]
        have hpow_eq : ((2 * h + 1 : Nat) : Rat) ^ (2 ^ (k + 1) - 1) =
            ((2 * h + 1 : Nat) : Rat) *
            (((2 * h + 1 : Nat) : Rat) ^ (2 ^ k - 1) * ((2 * h + 1 : Nat) : Rat) ^ (2 ^ k - 1)) := by
          have hexp : 2 ^ (k + 1) - 1 = 1 + ((2 ^ k - 1) + (2 ^ k - 1)) := by
            have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
          rw [hexp, rat_pow_add, rat_pow_add, Rat.pow_one]
        rw [hpow_eq, Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def,
            rat_inv_mul3 (expCost_pos _ _ _) (profileCost_pos p0) (profileCost_pos p1)]; grind
      rw [heq] at hcomb; exact hcomb
    · simp only [ha_ok, ↓reduceIte, Rat.zero_mul] at hcomb
      exact Rat.le_trans hcomb (rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (profileCost_pos _))

end SubtreeBudgetProfile

end