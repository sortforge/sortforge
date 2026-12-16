module

public import SubtreeBudgetPerm
public import SubtreeBudgetSplit
public import SubtreeBudgetTree
public import SubtreeBudgetProfile

/-!
# `ImageCollisionFiber`: Depth-1 Mixed-Pair Fiber Multiplicity

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Proves that any binary word `x` with `b = weight x - 2 * weight (leftHalf (x ∘ π))`
mixed pairs at the root of a valid pairing tree has at least `2 ^ b` distinct
same-weight words sharing its full split profile (`mixed_fiber_sum_ge_one`).
-/

@[expose] public section

namespace ImageCollisionFiber

open DarbouxLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree SubtreeBudgetProfile

/-- Computable extensional equality of binary words on `Fin n`. -/
def wordEq {n : Nat} (u v : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => u i == v i)

theorem wordEq_eq_true_iff {n : Nat} (u v : Fin n → Bool) :
    wordEq u v = true ↔ u = v := by
  unfold wordEq
  rw [List.all_eq_true]
  constructor
  · intro h; funext i
    exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _; subst h; exact beq_self_eq_true (u i)

/-- Predicate checking that two even-length words have identical comparator halves. -/
def sameHalves {h : Nat} (y y' : Fin (2 * h) → Bool) : Bool :=
  wordEq (leftHalf y') (leftHalf y) && wordEq (rightHalf y') (rightHalf y)

theorem sameHalves_eq_true_iff {h : Nat} (y y' : Fin (2 * h) → Bool) :
    sameHalves y y' = true ↔ leftHalf y' = leftHalf y ∧ rightHalf y' = rightHalf y := by
  unfold sameHalves
  rw [Bool.and_eq_true, wordEq_eq_true_iff, wordEq_eq_true_iff]

theorem weight_leftHalf_mul_two_le {h : Nat} {π : Fin (2 * h) → Fin (2 * h)}
    (hπ : π ∈ perms (2 * h)) (x : Fin (2 * h) → Bool) :
    weight (leftHalf (fun i => x (π i))) * 2 ≤ weight x := by
  have hb := weight_leftHalf_bounds (fun i => x (π i))
  have hwy : weight (fun i => x (π i)) = weight x := weight_comp_perm hπ x
  omega

theorem profileOf_mixed_eq {d m : Nat}
    {π : Fin (width (d + 1) m) → Fin (width (d + 1) m)} {t0 t1 : Tree d m}
    (x : Fin (width (d + 1) m) → Bool) :
    (match profileOf (Tree.node π t0 t1) x with
      | .node a _ _ => weight x - 2 * a) =
      weight x - 2 * weight (leftHalf (fun i => x (π i))) := rfl

private theorem initWord_snocWord {n : Nat} (w : Fin n → Bool) (b : Bool) :
    initWord (snocWord w b) = w := by
  funext i; unfold initWord snocWord; simp [i.isLt]

private theorem snocWord_last {n : Nat} (w : Fin n → Bool) (b : Bool) :
    snocWord w b (Fin.last n) = b := by
  unfold snocWord Fin.last; simp

private theorem snocWord_eq_iff {n : Nat} (w1 w2 : Fin n → Bool) (b1 b2 : Bool) :
    snocWord w1 b1 = snocWord w2 b2 ↔ w1 = w2 ∧ b1 = b2 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := congrArg initWord h
      rwa [initWord_snocWord, initWord_snocWord] at hi
    · have hl := congrArg (fun f => f (Fin.last n)) h
      rwa [snocWord_last, snocWord_last] at hl
  · rintro ⟨rfl, rfl⟩; rfl

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hba⟩
    exact h.1 (hinj b a hba ▸ hb)

private theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => unfold allWords; simp
  | succ m ih =>
    unfold allWords
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => ((snocWord_eq_iff _ _ _ _).mp h).1) ih
    · exact nodup_map_of_inj (fun _ _ h => ((snocWord_eq_iff _ _ _ _).mp h).1) ih
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨w1, _, rfl⟩
      rcases hy with ⟨w2, _, rfl⟩
      have hb := ((snocWord_eq_iff _ _ _ _).mp hxy).2
      cases hb

private theorem mem_split {α : Type} {a : α} {m : List α} (h : a ∈ m) :
    ∃ m1 m2, m = m1 ++ a :: m2 := by
  induction m with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact ⟨[], xs, rfl⟩
    | tail _ hm =>
      obtain ⟨m1, m2, rfl⟩ := ih hm
      exact ⟨x :: m1, m2, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} {l m : List α}
    (hn : l.Nodup) (hsub : ∀ a ∈ l, a ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l' ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨m1, m2, rfl⟩ := mem_split (hsub a (List.Mem.head _))
    have hsub' : ∀ x ∈ l', x ∈ m1 ++ m2 := by
      intro x hx
      have hxm := hsub x (List.Mem.tail _ hx)
      rw [List.mem_append, List.mem_cons] at hxm
      rcases hxm with h1 | rfl | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact absurd hx hn.1
      · exact List.mem_append.mpr (Or.inr h2)
    have hlen := ih hn.2 hsub'
    simp only [List.length_cons, List.length_append] at hlen ⊢
    omega

private def mk2 {m : Nat} (c0 c1 : Bool) (w : Fin (2 * m) → Bool) : Fin (2 * (m + 1)) → Bool :=
  snocWord (snocWord w c0) c1

private theorem allWords_even_split (m : Nat) :
    allWords (2 * (m + 1)) =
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

private theorem sameHalves_mk2 {m : Nat} (y0 : Fin (2 * m) → Bool) (b0 b1 c0 c1 : Bool)
    (w : Fin (2 * m) → Bool) :
    sameHalves (h := m + 1) (mk2 b0 b1 y0) (mk2 c0 c1 w) =
      (sameHalves y0 w && ((c0 && c1) == (b0 && b1)) && ((c0 || c1) == (b0 || b1))) := by
  unfold mk2
  apply Bool.eq_iff_iff.mpr
  rw [sameHalves_eq_true_iff, Bool.and_eq_true, Bool.and_eq_true, sameHalves_eq_true_iff,
      beq_iff_eq, beq_iff_eq, leftHalf_snoc2, leftHalf_snoc2, rightHalf_snoc2, rightHalf_snoc2,
      snocWord_eq_iff, snocWord_eq_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩,
         fun ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

private theorem countP_sameHalves_branch {m : Nat} (y0 : Fin (2 * m) → Bool) (b0 b1 c0 c1 : Bool) :
    ((allWords (2 * m)).map (mk2 c0 c1)).countP (sameHalves (h := m + 1) (mk2 b0 b1 y0)) =
      if (c0 && c1) == (b0 && b1) && (c0 || c1) == (b0 || b1) then
        (allWords (2 * m)).countP (sameHalves y0)
      else 0 := by
  rw [List.countP_map]
  by_cases h : ((c0 && c1) == (b0 && b1) && (c0 || c1) == (b0 || b1)) = true
  · simp only [h, ↓reduceIte]
    rw [Bool.and_eq_true] at h
    apply List.countP_congr; intro w _
    dsimp only [Function.comp]
    rw [sameHalves_mk2, h.1, h.2, Bool.and_true, Bool.and_true]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [List.countP_eq_zero]; intro w _
    dsimp only [Function.comp]
    rw [sameHalves_mk2]
    cases h1 : ((c0 && c1) == (b0 && b1)) <;> cases h2 : ((c0 || c1) == (b0 || b1)) <;> simp_all

theorem countP_sameHalves {h : Nat} (y : Fin (2 * h) → Bool) :
    (allWords (2 * h)).countP (sameHalves y) = 2 ^ (weight y - 2 * weight (leftHalf y)) := by
  induction h with
  | zero =>
    unfold allWords
    have hsh : sameHalves y Fin.elim0 = true := by
      rw [sameHalves_eq_true_iff]
      exact ⟨funext fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
    have hwy : weight y = 0 := rfl
    simp [hsh, hwy]
  | succ m ih =>
    let y0 := initWord (initWord y)
    let b0 := y ⟨2 * m, by omega⟩
    let b1 := y ⟨2 * m + 1, by omega⟩
    have hy : y = mk2 b0 b1 y0 := snoc2_decomp y
    have hwy : weight y = weight y0 + (if b0 then 1 else 0) + (if b1 then 1 else 0) := by
      conv => lhs; rw [hy]
      unfold mk2; rw [weight_snoc, weight_snoc]
    have hwl : weight (leftHalf y) = weight (leftHalf y0) + (if b0 && b1 then 1 else 0) := by
      conv => lhs; rw [hy]
      unfold mk2; rw [leftHalf_snoc2, weight_snoc]
    have hlb : 2 * weight (leftHalf y0) ≤ weight y0 := (weight_leftHalf_bounds y0).1
    rw [allWords_even_split]
    simp only [List.countP_append]
    conv => lhs; rw [hy]
    rw [countP_sameHalves_branch, countP_sameHalves_branch,
        countP_sameHalves_branch, countP_sameHalves_branch, ih y0, hwy, hwl]
    cases b0 <;> cases b1
    · simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_or, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, show (true == false) = false from rfl,
        Nat.add_zero]
    · simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, show (false == true) = false from rfl,
        show (true == false) = false from rfl, Nat.add_zero, Nat.zero_add]
      have hexp : weight y0 + 1 - 2 * weight (leftHalf y0) = (weight y0 - 2 * weight (leftHalf y0)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    · simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, show (false == true) = false from rfl,
        show (true == false) = false from rfl, Nat.add_zero, Nat.zero_add]
      have hexp : weight y0 + 1 - 2 * weight (leftHalf y0) = (weight y0 - 2 * weight (leftHalf y0)) + 1 := by omega
      rw [hexp, Nat.pow_succ]; omega
    · simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true, show (false == true) = false from rfl, Nat.add_zero, Nat.zero_add]
      have hexp : weight y0 + 1 + 1 - 2 * (weight (leftHalf y0) + 1) = weight y0 - 2 * weight (leftHalf y0) := by omega
      rw [hexp]

private theorem matchesProfile_of_sameHalves {d m : Nat}
    {π : Fin (width (d + 1) m) → Fin (width (d + 1) m)} {t0 t1 : Tree d m}
    {x x' : Fin (width (d + 1) m) → Bool}
    (hl : leftHalf (x' ∘ π) = leftHalf (x ∘ π))
    (hr : rightHalf (x' ∘ π) = rightHalf (x ∘ π)) :
    matchesProfile (Tree.node π t0 t1) x' (profileOf (Tree.node π t0 t1) x) = true := by
  have hself := matchesProfile_self (Tree.node π t0 t1) x
  simp only [profileOf, matchesProfile] at hself ⊢
  rwa [hl, hr]

private theorem fiber_count_ge_pow_aux {h : Nat}
    {π : Fin (2 * h) → Fin (2 * h)} (hπ : π ∈ perms (2 * h))
    (x : Fin (2 * h) → Bool) (P : (Fin (2 * h) → Bool) → Bool)
    (hP : ∀ x', leftHalf (x' ∘ π) = leftHalf (x ∘ π) → rightHalf (x' ∘ π) = rightHalf (x ∘ π) → P x' = true) :
    2 ^ (weight x - 2 * weight (leftHalf (fun i => x (π i)))) ≤
      (wordsOfWeight (2 * h) (weight x)).countP P := by
  let y : Fin (2 * h) → Bool := fun i => x (π i)
  have ⟨hinj, hsurj⟩ := perms_bijective hπ
  let πinv : Fin (2 * h) → Fin (2 * h) := fun z => Classical.choose (hsurj z)
  have hright : ∀ z, π (πinv z) = z := fun z => Classical.choose_spec (hsurj z)
  have hleft : ∀ i, πinv (π i) = i := fun i => hinj _ _ (hright (π i))
  have hcomp_inv : ∀ y' : Fin (2 * h) → Bool, (y' ∘ πinv) ∘ π = y' := fun y' => by
    funext i; simp only [Function.comp, hleft]
  let fiberY : List (Fin (2 * h) → Bool) := (allWords (2 * h)).filter (sameHalves y)
  let fiberX : List (Fin (2 * h) → Bool) := fiberY.map (fun y' => y' ∘ πinv)
  have hnodupX : fiberX.Nodup := by
    have hnodupY : fiberY.Nodup := (allWords_nodup (2 * h)).filter _
    refine nodup_map_of_inj (fun y1 y2 heq => ?_) hnodupY
    have := congrArg (fun f => f ∘ π) heq
    rwa [hcomp_inv y1, hcomp_inv y2] at this
  have hlenX : fiberX.length = 2 ^ (weight x - 2 * weight (leftHalf y)) := by
    have hwy : weight y = weight x := weight_comp_perm hπ x
    dsimp only [fiberX, fiberY]
    rw [List.length_map, ← List.countP_eq_length_filter, countP_sameHalves y, hwy]
  have hsub : ∀ x' ∈ fiberX, x' ∈ (wordsOfWeight (2 * h) (weight x)).filter P := by
    intro x' hx'
    dsimp only [fiberX, fiberY] at hx'
    rw [List.mem_map] at hx'
    rcases hx' with ⟨y', hy', rfl⟩
    rw [List.mem_filter] at hy'
    obtain ⟨hl, hr⟩ := (sameHalves_eq_true_iff y y').mp hy'.2
    have hwy' : weight y' = weight x := by
      have h1 := weight_leftHalf_add_rightHalf y'
      have h2 := weight_leftHalf_add_rightHalf y
      have h3 : weight y = weight x := weight_comp_perm hπ x
      rw [hl, hr] at h1; omega
    have hwx' : weight (y' ∘ πinv) = weight x := by
      have h1 := weight_comp_perm hπ (y' ∘ πinv)
      rw [hcomp_inv y'] at h1; omega
    rw [List.mem_filter]
    exact ⟨mem_wordsOfWeight hwx', hP _ (by rw [hcomp_inv]; exact hl) (by rw [hcomp_inv]; exact hr)⟩
  rw [List.countP_eq_length_filter, ← hlenX]
  exact nodup_length_le_of_subset hnodupX hsub

private theorem fiber_count_ge_pow {d m : Nat}
    {π : Fin (width (d + 1) m) → Fin (width (d + 1) m)} {t0 t1 : Tree d m}
    (hT : ValidTree (Tree.node π t0 t1)) (x : Fin (width (d + 1) m) → Bool) :
    2 ^ (weight x - 2 * weight (leftHalf (fun i => x (π i)))) ≤
      (wordsOfWeight (width (d + 1) m) (weight x)).countP
        (fun x' => matchesProfile (Tree.node π t0 t1) x' (profileOf (Tree.node π t0 t1) x)) :=
  fiber_count_ge_pow_aux hT.1 x _ (fun _ hl hr => matchesProfile_of_sameHalves hl hr)

/-- **Depth-1 mixed-pair fiber multiplicity theorem:** summing `2 ^ (-b)` over all
    same-weight words matching the profile of `x` is at least `1`. -/
theorem mixed_fiber_sum_ge_one {d m : Nat}
    {π : Fin (width (d + 1) m) → Fin (width (d + 1) m)}
    {t0 t1 : Tree d m} (hT : ValidTree (Tree.node π t0 t1))
    (x : Fin (width (d + 1) m) → Bool) :
    let n := width (d + 1) m
    let k := weight x
    let P := profileOf (Tree.node π t0 t1) x
    let b := k - 2 * weight (leftHalf (fun i => x (π i)))
    (1 : Rat) ≤ sumListRat
      (fun x' => if matchesProfile (Tree.node π t0 t1) x' P then ((2 : Rat) ^ b)⁻¹ else 0)
      (wordsOfWeight n k) := by
  intro n k P b
  have hfactor :
      sumListRat (fun x' => if matchesProfile (Tree.node π t0 t1) x' P then ((2 : Rat) ^ b)⁻¹ else 0)
        (wordsOfWeight n k) =
      ((2 : Rat) ^ b)⁻¹ *
        ((wordsOfWeight n k).countP (fun x' => matchesProfile (Tree.node π t0 t1) x' P) : Rat) := by
    rw [← sumListRat_ind_eq_countP, ← sumListRat_smul]
    refine sumListRat_congr fun x' _ => ?_
    cases matchesProfile (Tree.node π t0 t1) x' P <;> simp [Rat.mul_zero, Rat.mul_one]
  rw [hfactor]
  have hcnt := fiber_count_ge_pow hT x
  have hcast : ((2 : Rat) ^ b) ≤
      ((wordsOfWeight n k).countP (fun x' => matchesProfile (Tree.node π t0 t1) x' P) : Rat) := by
    have hc := Rat.natCast_le_natCast.mpr hcnt
    rw [Rat.natCast_pow] at hc
    simpa only [show ((2 : Nat) : Rat) = 2 from rfl] using hc
  have h2b_pos : (0 : Rat) < (2 : Rat) ^ b := rat_pow_pos (by grind : (0 : Rat) < 2) b
  have hinv_nn : (0 : Rat) ≤ ((2 : Rat) ^ b)⁻¹ := by have := rat_inv_pos h2b_pos; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hcast hinv_nn
  rwa [Rat.inv_mul_cancel _ (by grind)] at hmul

end ImageCollisionFiber

end
