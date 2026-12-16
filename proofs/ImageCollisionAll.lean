module

public import SubtreeBudgetAll
public import ImageCollisionFiber
public import ImageCollisionLog

/-!
# `ImageCollisionAll`: Good Pairing Tree with Depth-1 Fiber Bonus

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Combines the parent-before-child profile bound with the Depth-1 mixed-pair fiber
multiplicity (`mixed_fiber_sum_ge_one`) to prove `exists_good_tree_ic` at leaf
width `m = 2 ^ (6 * R)` and its logarithmic corollaries `subtreeCharge_ic_le_of_ok`
and `subtreeCharge_le_of_ok_ic`.
-/

@[expose] public section

namespace ImageCollisionAll

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords
  SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree SubtreeBudgetProfile
  SubtreeBudgetAll ImageCollisionFiber ImageCollisionLog

/-- Mixed-pair count encoded at the root of a split profile. -/
def profileMixed {d : Nat} (k : Nat) : Profile d → Nat
  | .leaf => 0
  | .node a _ _ => k - 2 * a

/-- Single profile-weighted indicator term in `rootBadIC`. -/
def badTermIC (d m R k : Nat) (T : Tree d m) (x : Fin (width d m) → Bool) (P : Profile d) : Rat :=
  if expH (width d m) k * (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R)) < (2 : Rat) ^ (profileMixed k P) * profileCost d m k P then
    (if matchesProfile T x P then ((2 : Rat) ^ (profileMixed k P))⁻¹ else 0)
  else 0

/-- Fiber-weighted bad-event sum at the root of `T`. -/
def rootBadIC (d m R : Nat) (T : Tree d m) : Rat :=
  let n := width d m
  sumListRat (fun k => sumListRat (fun x => sumListRat (badTermIC d m R k T x) (allProfiles n d))
    (wordsOfWeight n k)) (List.range (n + 1))

/-- Sum of `rootBadIC` over all subtrees of `T`. -/
def totalBadIC (R : Nat) : {d m : Nat} → Tree d m → Rat
  | 0, _, .leaf _ => 0
  | d + 1, m, .node π t0 t1 => rootBadIC (d + 1) m R (.node π t0 t1) + totalBadIC R t0 + totalBadIC R t1

/-- All-subtrees fiber-boosted cost bound predicate. -/
def SubtreeOK_IC (R : Nat) : {d m : Nat} → Tree d m → Prop
  | 0, _, .leaf _ => True
  | d + 1, m, .node π t0 t1 =>
      (∀ x : Fin (width (d + 1) m) → Bool,
        (2 : Rat) ^ (weight x - 2 * weight (leftHalf (fun i => x (π i)))) *
          expSubtreeCost (Tree.node π t0 t1) x ≤
          expH (width (d + 1) m) (weight x) * ((2 : Rat) ^ (2 ^ (d + 1) * 2 ^ (3 * R)))) ∧
      SubtreeOK_IC R t0 ∧ SubtreeOK_IC R t1

private theorem rat_inv_mul_eq {u v : Rat} (hu : 0 < u) (hv : 0 < v) : (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  have h1 : (u * v) * (u⁻¹ * v⁻¹) = 1 := by
    rw [show (u * v) * (u⁻¹ * v⁻¹) = (u * u⁻¹) * (v * v⁻¹) by grind, Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]; grind
  have h2 := congrArg (fun z => (u * v)⁻¹ * z) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by have := rat_mul_pos hu hv; grind), Rat.one_mul, Rat.mul_one] at h2; exact h2.symm

private theorem rat_inv_le_of_lt {u v : Rat} (hu : 0 < u) (hlt : u < v) : v⁻¹ ≤ u⁻¹ := by
  have hv : 0 < v := by grind
  have h1 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) (by have := rat_inv_pos hv; grind : 0 ≤ v⁻¹)
  rw [Rat.mul_inv_cancel _ (by grind)] at h1
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by have := rat_inv_pos hu; grind : 0 ≤ u⁻¹)
  rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at h2

private theorem badTermIC_nonneg (d m R k : Nat) (T : Tree d m) (x : Fin (width d m) → Bool) (P : Profile d) :
    0 ≤ badTermIC d m R k T x P := by
  unfold badTermIC
  by_cases hp : expH (width d m) k * (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R)) < (2 : Rat) ^ (profileMixed k P) * profileCost d m k P
  · simp only [hp, ↓reduceIte]; cases matchesProfile T x P
    · exact Rat.le_refl
    · have := rat_inv_pos (rat_pow_pos (by grind : (0 : Rat) < 2) (profileMixed k P)); grind
  · simp only [hp, ↓reduceIte]; exact Rat.le_refl

private theorem sumListRat_nonneg {α : Type} {f : α → Rat} {l : List α} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumListRat f l := by
  have := sumListRat_mono (f := fun _ => (0 : Rat)) (g := f) h; rw [sumListRat_const, Rat.mul_zero] at this; exact this

private theorem mem_term_le_sumListRat {α : Type} {f : α → Rat} {l : List α} {a : α}
    (ha : a ∈ l) (hnn : ∀ x ∈ l, 0 ≤ f x) : f a ≤ sumListRat f l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumListRat]
    cases ha with
    | head => have := sumListRat_nonneg (fun y hy => hnn y (List.Mem.tail _ hy)); grind
    | tail _ hmem => have := hnn x (List.Mem.head _); have := ih hmem (fun y hy => hnn y (List.Mem.tail _ hy)); grind

private theorem rootBadIC_nonneg (d m R : Nat) (T : Tree d m) : 0 ≤ rootBadIC d m R T := by
  unfold rootBadIC; dsimp only []
  exact sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => badTermIC_nonneg _ _ _ _ _ _ _

private theorem totalBadIC_nonneg {R d m : Nat} (T : Tree d m) : 0 ≤ totalBadIC R T := by
  induction T with | leaf _ => exact Rat.le_refl | node π t0 t1 _ _ => simp only [totalBadIC]; have := rootBadIC_nonneg _ _ R (.node π t0 t1); grind

private theorem treeExp_badTermIC_le {d m R k : Nat} {x : Fin (width d m) → Bool}
    (hwx : weight x = k) (P : Profile d) :
    treeExp (fun T => badTermIC d m R k T x P) ≤
      ((width d m + 1 : Nat) : Rat) ^ (2 ^ d - 1) / (expH (width d m) k * (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R))) := by
  have hden_pos : 0 < expH (width d m) k * (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R)) :=
    rat_mul_pos (expH_pos (width d m) k) (rat_pow_pos (by grind : (0 : Rat) < 2) _)
  unfold badTermIC
  by_cases hbad : expH (width d m) k * (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R)) < (2 : Rat) ^ (profileMixed k P) * profileCost d m k P
  · simp only [hbad, ↓reduceIte]
    have hfac : (fun T : Tree d m => if matchesProfile T x P then ((2 : Rat) ^ (profileMixed k P))⁻¹ else 0) =
        (fun T : Tree d m => ((2 : Rat) ^ (profileMixed k P))⁻¹ * (if matchesProfile T x P then (1 : Rat) else 0)) := by
      funext T; cases matchesProfile T x P <;> simp [Rat.mul_zero, Rat.mul_one]
    rw [hfac, treeExp_smul]
    have h2b_pos : (0 : Rat) < (2 : Rat) ^ (profileMixed k P) := rat_pow_pos (by grind : (0 : Rat) < 2) _
    have h1 := treeExp_matchesProfile_le x P; rw [hwx] at h1
    have hmul := Rat.mul_le_mul_of_nonneg_left h1 (by have := rat_inv_pos h2b_pos; grind : 0 ≤ ((2 : Rat) ^ (profileMixed k P))⁻¹)
    have hrew : ((2 : Rat) ^ (profileMixed k P))⁻¹ * (((width d m + 1 : Nat) : Rat) ^ (2 ^ d - 1) / profileCost d m k P) =
        ((width d m + 1 : Nat) : Rat) ^ (2 ^ d - 1) * ((2 : Rat) ^ (profileMixed k P) * profileCost d m k P)⁻¹ := by
      rw [Rat.div_def, rat_inv_mul_eq h2b_pos (profileCost_pos P)]; grind
    rw [hrew] at hmul
    exact Rat.le_trans hmul
      (by rw [Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_left (rat_inv_le_of_lt hden_pos hbad) (rat_pow_nonneg (rat_natCast_nonneg _) _))
  · simp only [hbad, ↓reduceIte, treeExp_const]
    exact rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) hden_pos

theorem treeExp_rootBadIC_le (d m R : Nat) :
    treeExp (rootBadIC d m R) ≤
      ((width d m + 1 : Nat) : Rat) ^ (2 * 2 ^ d - 1) / ((2 : Rat) ^ (2 ^ d * 2 ^ (3 * R))) := by
  let n := width d m; let M : Rat := (2 : Rat) ^ (2 ^ d * 2 ^ (3 * R))
  have hM_pos : 0 < M := rat_pow_pos (by grind : (0 : Rat) < 2) _
  unfold rootBadIC; dsimp only []; rw [treeExp_sumList]
  have hk_bound : ∀ k ∈ List.range (n + 1),
      treeExp (fun T => sumListRat (fun x => sumListRat (badTermIC d m R k T x) (allProfiles n d))
        (wordsOfWeight n k)) ≤ ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / M := by
    intro k hk_mem
    have hk_le : k ≤ n := by have := List.mem_range.mp hk_mem; omega
    rw [treeExp_sumList]
    have hx_bound : ∀ x ∈ wordsOfWeight n k,
        treeExp (fun T => sumListRat (badTermIC d m R k T x) (allProfiles n d)) ≤
          ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / (expH n k * M) := by
      intro x hx_mem
      have hwx : weight x = k := by
        unfold wordsOfWeight at hx_mem; rw [List.mem_filter] at hx_mem; exact eq_of_beq hx_mem.2
      rw [treeExp_sumList]
      have hsumP := sumListRat_mono (l := allProfiles n d) (fun P _ => treeExp_badTermIC_le (R := R) hwx P)
      rw [sumListRat_const, allProfiles_length, Rat.natCast_pow, Rat.div_def, ← Rat.mul_assoc,
          ← rat_pow_add, show (2 ^ d - 1) + (2 ^ d - 1) = 2 * (2 ^ d - 1) by omega, ← Rat.div_def] at hsumP
      exact hsumP
    have hsumX := sumListRat_mono hx_bound
    rw [sumListRat_const, wordsOfWeight_length] at hsumX
    have hstep := Rat.le_trans hsumX (rat_mul_le_mul_of_nonneg_right (choose_le_expH hk_le)
      (rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (rat_mul_pos (expH_pos n k) hM_pos)))
    have hcancel : expH n k * (((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / (expH n k * M)) =
        ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / M := by
      have hHpos := expH_pos n k; rw [Rat.div_def, Rat.div_def, rat_inv_mul_eq hHpos hM_pos]
      calc _ = (expH n k * (expH n k)⁻¹) * (((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) * M⁻¹) := by grind
        _ = 1 * _ := by rw [Rat.mul_inv_cancel _ (by grind)]
        _ = _ := by grind
    rwa [hcancel] at hstep
  have hsumK := sumListRat_mono hk_bound
  rw [sumListRat_const, List.length_range, Rat.div_def, ← Rat.mul_assoc,
      Rat.mul_comm ((n + 1 : Nat) : Rat), ← Rat.pow_succ, ← Rat.div_def] at hsumK
  have hexp : 2 * (2 ^ d - 1) + 1 = 2 * 2 ^ d - 1 := by have : 1 ≤ 2 ^ d := Nat.pow_pos (by decide); omega
  rwa [hexp] at hsumK

theorem totalBadIC_lt_one_imp_ok {R d m : Nat} {T : Tree d m}
    (hT : ValidTree T) (hlt : totalBadIC R T < 1) : SubtreeOK_IC R T := by
  induction T with
  | leaf _ => trivial
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩; simp only [totalBadIC] at hlt
    have hr_nn := rootBadIC_nonneg (k + 1) m R (.node π t0 t1)
    have h0_nn := totalBadIC_nonneg (R := R) t0; have h1_nn := totalBadIC_nonneg (R := R) t1
    refine ⟨fun x => ?_, ih0 ht0 (by grind), ih1 ht1 (by grind)⟩
    exact Classical.byContradiction fun hnot => by
      let n := width (k + 1) m
      let P := profileOf (.node π t0 t1) x
      let b := weight x - 2 * weight (leftHalf (fun i => x (π i)))
      have hgt : expH (width (k + 1) m) (weight x) * (2 : Rat) ^ (2 ^ (k + 1) * 2 ^ (3 * R)) <
          (2 : Rat) ^ b * expSubtreeCost (.node π t0 t1) x := by grind
      have hvalid : ValidTree (.node π t0 t1) := ⟨hπ, ht0, ht1⟩
      have hk_mem : weight x ∈ List.range (n + 1) := List.mem_range.mpr (by have := weight_le n x; omega)
      have hP_mem : P ∈ allProfiles n (k + 1) := profileOf_mem_allProfiles (Nat.le_refl _) _ x
      have h1 := mem_term_le_sumListRat hk_mem
        (f := fun j => sumListRat (fun y => sumListRat (badTermIC (k + 1) m R j (.node π t0 t1) y)
          (allProfiles n (k + 1))) (wordsOfWeight n j))
        (fun _ _ => sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => badTermIC_nonneg _ _ _ _ _ _ _)
      have h2 : sumListRat (fun y => if matchesProfile (.node π t0 t1) y P then ((2 : Rat) ^ b)⁻¹ else 0)
          (wordsOfWeight n (weight x)) ≤
          sumListRat (fun y => sumListRat (badTermIC (k + 1) m R (weight x) (.node π t0 t1) y)
            (allProfiles n (k + 1))) (wordsOfWeight n (weight x)) := by
        refine sumListRat_mono fun y _ => ?_
        have hm := mem_term_le_sumListRat hP_mem (f := badTermIC (k + 1) m R (weight x) (.node π t0 t1) y)
          (fun _ _ => badTermIC_nonneg _ _ _ _ _ _ _)
        have hpm : profileMixed (weight x) P = b := rfl
        have hbt : badTermIC (k + 1) m R (weight x) (.node π t0 t1) y P =
            if matchesProfile (.node π t0 t1) y P then ((2 : Rat) ^ b)⁻¹ else 0 := by
          unfold badTermIC; rw [hpm, profileCost_self hvalid x]; simp only [hgt, ↓reduceIte]
        rwa [hbt] at hm
      have h1' : sumListRat (fun y => sumListRat (badTermIC (k + 1) m R (weight x) (.node π t0 t1) y)
          (allProfiles n (k + 1))) (wordsOfWeight n (weight x)) ≤ rootBadIC (k + 1) m R (.node π t0 t1) := h1
      have hge1 : 1 ≤ rootBadIC (k + 1) m R (.node π t0 t1) :=
        Rat.le_trans (mixed_fiber_sum_ge_one hvalid x) (Rat.le_trans h2 h1')
      grind

private theorem nat_40R_lt_pow3 {R : Nat} (hR : 4 ≤ R) : 40 * R < 2 ^ (3 * R) := by
  induction R with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · have := ih (by omega); have : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by rw [show 3 * (k + 1) = 3 * k + 3 by omega, Nat.pow_add]; omega
      omega

private theorem treeExp_rootBadIC_le_inv {R D k : Nat} (hR : 4 ≤ R) (hD : D < 12 * R) (hk : k + 1 ≤ D) :
    treeExp (rootBadIC (k + 1) (2 ^ (6 * R)) R) ≤ 1 / ((2 ^ (20 * R) : Nat) : Rat) := by
  have hn_le : width (k + 1) (2 ^ (6 * R)) + 1 ≤ 2 ^ (20 * R) := by
    rw [width_eq, ← Nat.pow_add]
    have h1 : 2 ^ (k + 1 + 6 * R) * 2 ≤ 2 ^ (20 * R) := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2 ^ (k + 1 + 6 * R) := Nat.pow_pos (by decide); omega
  have hnum_le : (width (k + 1) (2 ^ (6 * R)) + 1) ^ (2 * 2 ^ (k + 1) - 1) * 2 ^ (20 * R) ≤ 2 ^ (2 ^ (k + 1) * 2 ^ (3 * R)) := by
    have h2 := Nat.mul_le_mul_right (2 ^ (20 * R)) (Nat.pow_le_pow_left hn_le (2 * 2 ^ (k + 1) - 1))
    rw [← Nat.pow_mul, ← Nat.pow_add] at h2
    refine Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) ?_)
    have hq : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have hmul40 : 2 ^ (k + 1) * (40 * R) ≤ 2 ^ (k + 1) * 2 ^ (3 * R) := Nat.mul_le_mul_left _ (Nat.le_of_lt (nat_40R_lt_pow3 hR))
    have hlin : 20 * R * (2 * 2 ^ (k + 1) - 1) + 20 * R = 2 ^ (k + 1) * (40 * R) := by
      have hsuc : (2 * 2 ^ (k + 1) - 1).succ = 2 * 2 ^ (k + 1) := by omega
      rw [← Nat.mul_succ, hsuc, show 20 * R * (2 * 2 ^ (k + 1)) = 2 ^ (k + 1) * ((20 * 2) * R) by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
    omega
  refine Rat.le_trans (treeExp_rootBadIC_le (k + 1) (2 ^ (6 * R)) R) ?_
  have hden1 : (0 : Rat) < (2 : Rat) ^ (2 ^ (k + 1) * 2 ^ (3 * R)) := rat_pow_pos (by grind) _
  have hden2 : (0 : Rat) < ((2 ^ (20 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  rw [rat_div_le_iff hden1]
  have hcast := Rat.natCast_le_natCast.mpr hnum_le; rw [Rat.natCast_mul] at hcast
  conv at hcast => lhs; arg 1; rw [Rat.natCast_pow]
  conv at hcast => rhs; rw [Rat.natCast_pow]
  have hinv := rat_mul_le_mul_of_nonneg_right (by simpa only [show ((2 : Nat) : Rat) = 2 from rfl] using hcast)
    (by have := rat_inv_pos hden2; grind : 0 ≤ ((2 ^ (20 * R) : Nat) : Rat)⁻¹)
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hinv
  simpa only [Rat.div_def, Rat.one_mul, Rat.mul_comm ((2 : Rat) ^ _)] using hinv

private theorem treeExp_totalBadIC_le {R D : Nat} (hR : 4 ≤ R) (hD : D < 12 * R) :
    ∀ d, d ≤ D → treeExp (totalBadIC R (d := d) (m := 2 ^ (6 * R))) ≤ ((2 ^ d - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) := by
  intro d hd; induction d with
  | zero =>
    have h0 : totalBadIC R (d := 0) (m := 2 ^ (6 * R)) = fun _ => 0 := by funext T; cases T; rfl
    rw [h0, treeExp_const]; simp only [Nat.pow_zero, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul]; exact Rat.le_refl
  | succ k ih =>
    have hdecomp : totalBadIC R (d := k + 1) (m := 2 ^ (6 * R)) =
        fun T => rootBadIC (k + 1) (2 ^ (6 * R)) R T +
          (match T with | .node _ t0 _ => totalBadIC R t0) + (match T with | .node _ _ t1 => totalBadIC R t1) := by funext T; cases T; rfl
    rw [hdecomp, treeExp_add, treeExp_add]
    have hroot_le := treeExp_rootBadIC_le_inv hR hD hd; have ihk := ih (by omega)
    have hfp : (0 : Rat) < (fact (width (k + 1) (2 ^ (6 * R))) : Rat) := rat_natCast_pos (fact_pos _)
    have hnorm : ∀ c : Rat, (fact (width (k + 1) (2 ^ (6 * R))) : Rat) * c / (fact (width (k + 1) (2 ^ (6 * R))) : Rat) = c := fun c => by
      rw [Rat.div_def, Rat.mul_comm ((fact _ : Rat)), Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    have ht0 : treeExp (fun T : Tree (k + 1) (2 ^ (6 * R)) => match T with | .node _ t0 _ => totalBadIC R t0) =
        treeExp (totalBadIC R (d := k) (m := 2 ^ (6 * R))) := by
      conv => lhs; unfold treeExp
      simp only [treeExp_const, sumListRat_const, perms_length]; exact hnorm _
    have ht1 : treeExp (fun T : Tree (k + 1) (2 ^ (6 * R)) => match T with | .node _ _ t1 => totalBadIC R t1) =
        treeExp (totalBadIC R (d := k) (m := 2 ^ (6 * R))) := by
      conv => lhs; unfold treeExp
      simp only [treeExp_const, sumListRat_const, perms_length]; exact hnorm _
    have h1 : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
    have hsum_eq : 1 / ((2 ^ (20 * R) : Nat) : Rat) + ((2 ^ k - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) +
        ((2 ^ k - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) = ((2 ^ (k + 1) - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) := by
      rw [rat_div_add_div, rat_div_add_div]; congr 1
      have hc := congrArg (fun x : Nat => (x : Rat)) h1; simpa only [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] using hc
    rw [ht0, ht1, ← hsum_eq]; grind

/-- **Existence of a fiber-boosted good pairing tree:** for `R ≥ 4` and `D < 12 * R`,
    there exists a valid pairing tree `T : Tree D (2 ^ (6 * R))` satisfying `SubtreeOK_IC R T`. -/
theorem exists_good_tree_ic {R D : Nat} (hR : 4 ≤ R) (hD : D < 12 * R) :
    ∃ T : Tree D (2 ^ (6 * R)), ValidTree T ∧ SubtreeOK_IC R T := by
  have hle := treeExp_totalBadIC_le hR hD D (Nat.le_refl D)
  have hpow_lt : 2 ^ D - 1 < 2 ^ (20 * R) := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : D < 20 * R); have := Nat.sub_le (2 ^ D) 1; omega
  have hden_pos : (0 : Rat) < ((2 ^ (20 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
  have hfrac_lt : ((2 ^ D - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) < 1 := by
    have hc := Rat.natCast_lt_natCast.mpr hpow_lt
    have hmul := rat_mul_pos (by grind : 0 < ((2 ^ (20 * R) : Nat) : Rat) - ((2 ^ D - 1 : Nat) : Rat)) (rat_inv_pos hden_pos)
    have hinv := Rat.mul_inv_cancel ((2 ^ (20 * R) : Nat) : Rat) (by grind)
    rw [show (((2 ^ (20 * R) : Nat) : Rat) - ((2 ^ D - 1 : Nat) : Rat)) * ((2 ^ (20 * R) : Nat) : Rat)⁻¹ =
      1 - ((2 ^ D - 1 : Nat) : Rat) / ((2 ^ (20 * R) : Nat) : Rat) by rw [Rat.div_def]; grind] at hmul; grind
  obtain ⟨T, hvalid, hbad⟩ := exists_valid_of_treeExp_lt (by grind : treeExp (totalBadIC R (d := D) (m := 2 ^ (6 * R))) < 1)
  exact ⟨T, hvalid, totalBadIC_lt_one_imp_ok hvalid hbad⟩

/-- Logarithmic fiber-boosted subtree charge bound at any internal node. -/
theorem subtreeCharge_ic_le_of_ok {R d : Nat}
    {π : Fin (width (d + 1) (2 ^ (6 * R))) → Fin (width (d + 1) (2 ^ (6 * R)))}
    {t0 t1 : Tree d (2 ^ (6 * R))}
    (hT : ValidTree (Tree.node π t0 t1)) (hok : SubtreeOK_IC R (Tree.node π t0 t1))
    (x : Fin (width (d + 1) (2 ^ (6 * R))) → Bool) :
    let n := width (d + 1) (2 ^ (6 * R))
    let p : Rat := (weight x : Rat) / (n : Rat)
    let dRat : Rat := ((weight x - 2 * weight (leftHalf (fun i => x (π i))) : Nat) : Rat) / (n : Rat)
    subtreeCharge (Tree.node π t0 t1) x + dRat • ln 2 ≤ HRat p + QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
  intro n p dRat
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  have hn_pos : 0 < n := width_pos hm_pos; have hn_r : (0 : Rat) < (n : Rat) := rat_natCast_pos hn_pos
  let b := weight x - 2 * weight (leftHalf (fun i => x (π i)))
  have h2b_pos : (0 : Rat) < (2 : Rat) ^ b := rat_pow_pos (by grind : (0 : Rat) < 2) b
  have hln_le := ln_mono (rat_mul_pos h2b_pos (expSubtreeCost_pos (.node π t0 t1) x)) (hok.1 x)
  rw [ln_mul h2b_pos (expSubtreeCost_pos (.node π t0 t1) x), ln_pow (by grind : (0 : Rat) < 2),
      ln_expSubtreeCost hm_pos hT x, ln_mul (expH_pos _ _) (rat_pow_pos (by grind : (0 : Rat) < 2) _),
      ln_expH hn_pos (weight_le _ x), ln_pow (by grind : (0 : Rat) < 2)] at hln_le
  have hslack := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (2 ^ (d + 1) * 2 ^ (3 * R))) ln_two_le_one
  rw [← qreal_ofRat_mul, Rat.mul_one] at hslack
  have hsc := QReal.smul_le_smul_of_nonneg (by have := rat_inv_pos hn_r; grind : 0 ≤ (n : Rat)⁻¹)
    (QReal.le_trans hln_le (QReal.add_le_add (QReal.le_refl _) hslack))
  rw [QReal.smul_add, QReal.smul_smul, QReal.smul_smul, Rat.inv_mul_cancel _ (by grind), QReal.one_smul,
      QReal.smul_add, QReal.smul_smul, Rat.inv_mul_cancel _ (by grind), QReal.one_smul, ← qreal_ofRat_mul] at hsc
  have hratio : (n : Rat)⁻¹ * ((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat) = ((2 ^ (3 * R) : Nat) : Rat)⁻¹ := by
    have hw : n = (2 ^ (d + 1) * 2 ^ (3 * R)) * 2 ^ (3 * R) := by
      dsimp only [n]; rw [width_eq, show 2 ^ (6 * R) = 2 ^ (3 * R) * 2 ^ (3 * R) by rw [← Nat.pow_add, show 3 * R + 3 * R = 6 * R by omega], ← Nat.mul_assoc]
    have h1_pos : (0 : Rat) < ((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat) := rat_natCast_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    have h2_pos : (0 : Rat) < ((2 ^ (3 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    rw [hw, Rat.natCast_mul, rat_inv_mul_eq h1_pos h2_pos]
    rw [show (((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat)⁻¹ * ((2 ^ (3 * R) : Nat) : Rat)⁻¹) * ((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat) =
        (((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat)⁻¹ * ((2 ^ (d + 1) * 2 ^ (3 * R) : Nat) : Rat)) * ((2 ^ (3 * R) : Nat) : Rat)⁻¹ by grind,
        Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
  rwa [hratio, show (n : Rat)⁻¹ * (b : Rat) = dRat by dsimp only [dRat, b]; rw [Rat.div_def]; grind, QReal.add_comm] at hsc

/-- Standard subtree charge upper bound at any node (leaf or internal) under `SubtreeOK_IC`. -/
theorem subtreeCharge_le_of_ok_ic {R d : Nat} {T : Tree d (2 ^ (6 * R))}
    (hT : ValidTree T) (hok : SubtreeOK_IC R T) (x : Fin (width d (2 ^ (6 * R))) → Bool) :
    subtreeCharge T x ≤ HRat ((weight x : Rat) / (width d (2 ^ (6 * R)) : Rat)) + QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) := by
  have hm_pos : 0 < 2 ^ (6 * R) := Nat.pow_pos (by decide)
  have hn_r : (0 : Rat) < (width d (2 ^ (6 * R)) : Rat) := rat_natCast_pos (width_pos hm_pos)
  cases T with
  | leaf _ =>
    unfold subtreeCharge
    have hp0 : (0 : Rat) ≤ (weight x : Rat) / (width 0 (2 ^ (6 * R)) : Rat) := rat_div_nonneg (rat_natCast_nonneg _) hn_r
    have hp1 : (weight x : Rat) / (width 0 (2 ^ (6 * R)) : Rat) ≤ 1 := by
      rw [rat_div_le_iff hn_r]; have := Rat.natCast_le_natCast.mpr (weight_le _ x); grind
    have hη : (0 : QReal) ≤ QReal.ofRat (((2 ^ (3 * R) : Nat) : Rat)⁻¹) :=
      QReal.ofRat_le_ofRat.mpr (by have := rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by decide) : 0 < 2 ^ (3 * R))); grind)
    simpa only [QReal.add_zero] using QReal.add_le_add (HRat_nonneg hp0 hp1) hη
  | @node k _ π t0 t1 =>
    have hln2_nn : (0 : QReal) ≤ ln 2 := by have h := ln_mono (by grind : (0 : Rat) < 1) (by grind : (1 : Rat) ≤ 2); rwa [ln_one] at h
    have hd_nn : (0 : Rat) ≤ ((weight x - 2 * weight (leftHalf (fun i => x (π i))) : Nat) : Rat) / (width (k + 1) (2 ^ (6 * R)) : Rat) :=
      rat_div_nonneg (rat_natCast_nonneg _) hn_r
    have hterm_nn := QReal.smul_le_smul_of_nonneg hd_nn hln2_nn; rw [QReal.smul_zero] at hterm_nn
    have hle := QReal.add_le_add (QReal.le_refl (subtreeCharge (Tree.node π t0 t1) x)) hterm_nn; rw [QReal.add_zero] at hle
    exact QReal.le_trans hle (subtreeCharge_ic_le_of_ok hT hok x)

end ImageCollisionAll

end
