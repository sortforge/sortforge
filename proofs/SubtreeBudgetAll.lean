module

public import SubtreeBudgetProfile

/-!
# `SubtreeBudgetAll`: Existence of a Good Pairing Tree (Lemma `all`)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Proves `exists_good_tree` (Lemma `all` of `paper/subtree_budget.tex`) via an exact
rational union bound over split profiles, binary words, and all subtree roots.
-/

@[expose] public section

namespace SubtreeBudgetAll

open DarbouxLog SubtreeBudgetComb SubtreeBudgetProb SubtreeBudgetWords SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetTree SubtreeBudgetProfile

def rootBad (d m R : Nat) (T : Tree d m) : Rat :=
  let n := width d m
  let M : Rat := (2 : Rat) ^ (2 ^ d * 2 ^ (2 * R))
  sumListRat (fun k =>
    sumListRat (fun x =>
      sumListRat (fun P =>
        if expH n k * M < profileCost d m k P then
          (if matchesProfile T x P then (1 : Rat) else 0)
        else 0) (allProfiles n d)) (wordsOfWeight n k)) (List.range (n + 1))

private theorem ind2_nonneg (p : Prop) [Decidable p] (b : Bool) :
    (0 : Rat) ≤ if p then (if b then 1 else 0) else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; cases b <;> grind
  · simp only [hp, ↓reduceIte]; exact Rat.le_refl

private theorem sumListRat_nonneg {α : Type} {f : α → Rat} {l : List α} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumListRat f l := by
  have := sumListRat_mono (f := fun _ => (0 : Rat)) (g := f) h
  rw [sumListRat_const, Rat.mul_zero] at this; exact this

private theorem mem_term_le_sumListRat {α : Type} {f : α → Rat} {l : List α} {a : α}
    (ha : a ∈ l) (hnn : ∀ x ∈ l, 0 ≤ f x) : f a ≤ sumListRat f l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumListRat]
    cases ha with
    | head => have := sumListRat_nonneg (fun y hy => hnn y (List.Mem.tail _ hy)); grind
    | tail _ hmem =>
      have h1 := hnn x (List.Mem.head _)
      have h2 := ih hmem (fun y hy => hnn y (List.Mem.tail _ hy)); grind

theorem treeExp_rootBad_le (d m R : Nat) :
    treeExp (rootBad d m R) ≤
      ((width d m + 1 : Nat) : Rat) ^ (2 * 2 ^ d - 1) / ((2 : Rat) ^ (2 ^ d * 2 ^ (2 * R))) := by
  let n := width d m
  let M : Rat := (2 : Rat) ^ (2 ^ d * 2 ^ (2 * R))
  have hM_pos : 0 < M := rat_pow_pos (by grind : (0 : Rat) < 2) _
  unfold rootBad; dsimp only []
  rw [treeExp_sumList]
  have hk_bound : ∀ k ∈ List.range (n + 1),
      treeExp (fun T => sumListRat (fun x => sumListRat (fun P =>
        if expH n k * M < profileCost d m k P then (if matchesProfile T x P then (1 : Rat) else 0) else 0)
        (allProfiles n d)) (wordsOfWeight n k)) ≤
      ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / M := by
    intro k hk_mem
    have hk_le : k ≤ n := by have := List.mem_range.mp hk_mem; omega
    rw [treeExp_sumList]
    have hx_bound : ∀ x ∈ wordsOfWeight n k,
        treeExp (fun T => sumListRat (fun P =>
          if expH n k * M < profileCost d m k P then (if matchesProfile T x P then (1 : Rat) else 0) else 0)
          (allProfiles n d)) ≤
        ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / (expH n k * M) := by
      intro x hx_mem
      have hwx : weight x = k := by
        unfold wordsOfWeight at hx_mem; rw [List.mem_filter] at hx_mem
        exact eq_of_beq hx_mem.2
      rw [treeExp_sumList]
      have hP_bound : ∀ P ∈ allProfiles n d,
          treeExp (fun T => if expH n k * M < profileCost d m k P then (if matchesProfile T x P then (1 : Rat) else 0) else 0) ≤
          ((n + 1 : Nat) : Rat) ^ (2 ^ d - 1) / (expH n k * M) := by
        intro P _
        by_cases hbad : expH n k * M < profileCost d m k P
        · simp only [hbad, ↓reduceIte]
          have h1 := treeExp_matchesProfile_le x P
          rw [hwx] at h1
          have hden_pos : 0 < expH n k * M := rat_mul_pos (expH_pos n k) hM_pos
          have hP_pos := profileCost_pos (d := d) (m := m) (k := k) P
          have hinv_le : (profileCost d m k P)⁻¹ ≤ (expH n k * M)⁻¹ := by
            have hlt := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hbad)
              (by have := rat_inv_pos hP_pos; grind : 0 ≤ (profileCost d m k P)⁻¹)
            rw [Rat.mul_inv_cancel _ (by grind)] at hlt
            have hlt2 := Rat.mul_le_mul_of_nonneg_left hlt (by have := rat_inv_pos hden_pos; grind : 0 ≤ (expH n k * M)⁻¹)
            rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.mul_one] at hlt2
            exact hlt2
          exact Rat.le_trans h1 (by rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_left hinv_le (rat_pow_nonneg (rat_natCast_nonneg _) _))
        · simp only [hbad, ↓reduceIte, treeExp_const]
          exact rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (rat_mul_pos (expH_pos n k) hM_pos)
      have hsumP := sumListRat_mono hP_bound
      rw [sumListRat_const, allProfiles_length, Rat.natCast_pow, Rat.div_def, ← Rat.mul_assoc,
          ← rat_pow_add, show (2 ^ d - 1) + (2 ^ d - 1) = 2 * (2 ^ d - 1) by omega, ← Rat.div_def] at hsumP
      exact hsumP
    have hsumX := sumListRat_mono hx_bound
    rw [sumListRat_const, wordsOfWeight_length] at hsumX
    have hch := choose_le_expH hk_le
    have hstep := Rat.le_trans hsumX (rat_mul_le_mul_of_nonneg_right hch
      (rat_div_nonneg (rat_pow_nonneg (rat_natCast_nonneg _) _) (rat_mul_pos (expH_pos n k) hM_pos)))
    have hcancel : expH n k * (((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / (expH n k * M)) =
        ((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) / M := by
      have hHpos := expH_pos n k
      have hinv : (expH n k * M)⁻¹ = (expH n k)⁻¹ * M⁻¹ := by
        have h1 : (expH n k * M) * ((expH n k)⁻¹ * M⁻¹) = 1 := by
          calc _ = (expH n k * (expH n k)⁻¹) * (M * M⁻¹) := by grind
            _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.mul_inv_cancel _ (by grind)]
            _ = 1 := by grind
        have hne : expH n k * M ≠ 0 := by have := rat_mul_pos hHpos hM_pos; grind
        have h2 := congrArg (fun z => (expH n k * M)⁻¹ * z) h1
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
        exact h2.symm
      rw [Rat.div_def, Rat.div_def, hinv]
      calc _ = (expH n k * (expH n k)⁻¹) * (((n + 1 : Nat) : Rat) ^ (2 * (2 ^ d - 1)) * M⁻¹) := by grind
        _ = 1 * _ := by rw [Rat.mul_inv_cancel _ (by grind)]
        _ = _ := by grind
    rwa [hcancel] at hstep
  have hsumK := sumListRat_mono hk_bound
  rw [sumListRat_const, List.length_range, Rat.div_def, ← Rat.mul_assoc,
      Rat.mul_comm ((n + 1 : Nat) : Rat), ← Rat.pow_succ, ← Rat.div_def] at hsumK
  have hexp : 2 * (2 ^ d - 1) + 1 = 2 * 2 ^ d - 1 := by have : 1 ≤ 2 ^ d := Nat.pow_pos (by decide); omega
  rwa [hexp] at hsumK

def totalBad (R : Nat) : {d m : Nat} → Tree d m → Rat
  | 0, _, .leaf _ => 0
  | d + 1, m, .node π t0 t1 => rootBad (d + 1) m R (.node π t0 t1) + totalBad R t0 + totalBad R t1

private theorem rootBad_nonneg (d m R : Nat) (T : Tree d m) : 0 ≤ rootBad d m R T :=
  sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => ind2_nonneg _ _

private theorem totalBad_nonneg {R d m : Nat} (T : Tree d m) : 0 ≤ totalBad R T := by
  induction T with
  | leaf _ => exact Rat.le_refl
  | node π t0 t1 ih0 ih1 =>
    simp only [totalBad]
    have hr := rootBad_nonneg _ _ R (.node π t0 t1)
    grind

private theorem subtreeOK_of_totalBad_lt_one {R d m : Nat} {T : Tree d m}
    (hT : ValidTree T) (hlt : totalBad R T < 1) : SubtreeOK R T := by
  induction T with
  | leaf _ => trivial
  | @node k m π t0 t1 ih0 ih1 =>
    rcases hT with ⟨hπ, ht0, ht1⟩
    simp only [totalBad] at hlt
    have hr_nn := rootBad_nonneg (k + 1) m R (.node π t0 t1)
    have h0_nn := totalBad_nonneg (R := R) t0
    have h1_nn := totalBad_nonneg (R := R) t1
    refine ⟨fun x => ?_, ih0 ht0 (by grind), ih1 ht1 (by grind)⟩
    exact Classical.byContradiction fun hnot => by
      have hgt : expH (width (k + 1) m) (weight x) * ((2 : Rat) ^ (2 ^ (k + 1) * 2 ^ (2 * R))) <
          expSubtreeCost (.node π t0 t1) x := by grind
      have hk_mem : weight x ∈ List.range (width (k + 1) m + 1) :=
        List.mem_range.mpr (by have := weight_le (width (k + 1) m) x; omega)
      have hx_mem : x ∈ wordsOfWeight (width (k + 1) m) (weight x) := mem_wordsOfWeight rfl
      have hP_mem : profileOf (.node π t0 t1) x ∈ allProfiles (width (k + 1) m) (k + 1) :=
        profileOf_mem_allProfiles (Nat.le_refl _) _ x
      let fP (j : Nat) (y : Fin (width (k + 1) m) → Bool) (P : Profile (k + 1)) : Rat :=
        if expH (width (k + 1) m) j * ((2 : Rat) ^ (2 ^ (k + 1) * 2 ^ (2 * R))) < profileCost (k + 1) m j P then
          (if matchesProfile (.node π t0 t1) y P then (1 : Rat) else 0) else 0
      have h1 := mem_term_le_sumListRat hk_mem
        (f := fun j => sumListRat (fun y => sumListRat (fP j y) (allProfiles (width (k + 1) m) (k + 1)))
          (wordsOfWeight (width (k + 1) m) j))
        (fun _ _ => sumListRat_nonneg fun _ _ => sumListRat_nonneg fun _ _ => ind2_nonneg _ _)
      have h2 := mem_term_le_sumListRat hx_mem
        (f := fun y => sumListRat (fP (weight x) y) (allProfiles (width (k + 1) m) (k + 1)))
        (fun _ _ => sumListRat_nonneg fun _ _ => ind2_nonneg _ _)
      have h3 := mem_term_le_sumListRat hP_mem (f := fP (weight x) x) (fun _ _ => ind2_nonneg _ _)
      dsimp only [fP] at h3
      have hvalid_node : ValidTree (.node π t0 t1) := ⟨hπ, ht0, ht1⟩
      rw [profileCost_self hvalid_node x, matchesProfile_self] at h3
      simp only [hgt, ↓reduceIte] at h3
      have hge1 : 1 ≤ rootBad (k + 1) m R (.node π t0 t1) := Rat.le_trans h3 (Rat.le_trans h2 h1)
      grind

private theorem nat_48R_lt_pow {R : Nat} (hR : 4 ≤ R) : 48 * R < 2 ^ (2 * R) := by
  induction R with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · have hprev := ih (by omega)
      have hstep : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add]; omega
      omega

/-- **Lemma `all`:** For any `R ≥ 4` and `D < 12 * R`, there exists a valid pairing tree
    `T : Tree D (2 ^ (4 * R))` satisfying `SubtreeOK R T`. -/
theorem exists_good_tree {R D : Nat} (hR : 4 ≤ R) (hD : D < 12 * R) :
    ∃ T : Tree D (2 ^ (4 * R)), ValidTree T ∧ SubtreeOK R T := by
  have hstep : ∀ d, d ≤ D →
      treeExp (totalBad R (d := d) (m := 2 ^ (4 * R))) ≤
        ((2 ^ d - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) := by
    intro d hd
    induction d with
    | zero =>
      have h0 : totalBad R (d := 0) (m := 2 ^ (4 * R)) = fun _ => 0 := by funext T; cases T; rfl
      rw [h0, treeExp_const]
      simp only [Nat.pow_zero, Nat.sub_self, show ((0 : Nat) : Rat) = 0 from rfl, Rat.div_def, Rat.zero_mul]
      exact Rat.le_refl
    | succ k ih =>
      have hdecomp : totalBad R (d := k + 1) (m := 2 ^ (4 * R)) =
          fun T => rootBad (k + 1) (2 ^ (4 * R)) R T +
            (match T with | .node _ t0 _ => totalBad R t0) +
            (match T with | .node _ _ t1 => totalBad R t1) := by
        funext T; cases T; rfl
      rw [hdecomp, treeExp_add, treeExp_add]
      have hroot := treeExp_rootBad_le (k + 1) (2 ^ (4 * R)) R
      have hn_le : width (k + 1) (2 ^ (4 * R)) + 1 ≤ 2 ^ (16 * R) := by
        rw [width_eq, ← Nat.pow_add]
        have h1 : 2 ^ (k + 1 + 4 * R) * 2 ≤ 2 ^ (16 * R) := by
          rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ (k + 1 + 4 * R) := Nat.pow_pos (by decide)
        omega
      have hnum_le : (width (k + 1) (2 ^ (4 * R)) + 1) ^ (2 * 2 ^ (k + 1) - 1) * 2 ^ (16 * R) ≤
          2 ^ (2 ^ (k + 1) * 2 ^ (2 * R)) := by
        have h2 := Nat.mul_le_mul_right (2 ^ (16 * R)) (Nat.pow_le_pow_left hn_le (2 * 2 ^ (k + 1) - 1))
        rw [← Nat.pow_mul, ← Nat.pow_add] at h2
        refine Nat.le_trans h2 (Nat.pow_le_pow_right (by decide) ?_)
        have h48 := nat_48R_lt_pow hR
        have hq : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide)
        have hmul48 : 2 ^ (k + 1) * (48 * R) ≤ 2 ^ (k + 1) * 2 ^ (2 * R) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt h48)
        have hlin : 16 * R * (2 * 2 ^ (k + 1) - 1) + 16 * R ≤ 2 ^ (k + 1) * (48 * R) := by
          have hsuc : (2 * 2 ^ (k + 1) - 1).succ = 2 * 2 ^ (k + 1) := by omega
          rw [← Nat.mul_succ, hsuc,
              show 16 * R * (2 * 2 ^ (k + 1)) = 2 ^ (k + 1) * (32 * R) by
                calc 16 * R * (2 * 2 ^ (k + 1)) = 2 ^ (k + 1) * ((16 * 2) * R) := by
                      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
                  _ = 2 ^ (k + 1) * (32 * R) := rfl]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      have hroot_le : treeExp (rootBad (k + 1) (2 ^ (4 * R)) R) ≤ 1 / ((2 ^ (16 * R) : Nat) : Rat) := by
        refine Rat.le_trans hroot ?_
        have hden1 : (0 : Rat) < (2 : Rat) ^ (2 ^ (k + 1) * 2 ^ (2 * R)) := rat_pow_pos (by grind) _
        have hden2 : (0 : Rat) < ((2 ^ (16 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
        rw [rat_div_le_iff hden1]
        have hcast := Rat.natCast_le_natCast.mpr hnum_le
        rw [Rat.natCast_mul] at hcast
        conv at hcast => lhs; arg 1; rw [Rat.natCast_pow]
        conv at hcast => rhs; rw [Rat.natCast_pow]
        have h2r : ((2 : Nat) : Rat) = 2 := rfl
        rw [h2r] at hcast
        have hinv := rat_mul_le_mul_of_nonneg_right hcast
          (by have := rat_inv_pos hden2; grind : 0 ≤ ((2 ^ (16 * R) : Nat) : Rat)⁻¹)
        rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at hinv
        simpa only [Rat.div_def, Rat.one_mul, Rat.mul_comm ((2 : Rat) ^ _)] using hinv
      have ihk := ih (by omega)
      have ht0 : treeExp (fun T : Tree (k + 1) (2 ^ (4 * R)) => match T with | .node _ t0 _ => totalBad R t0) =
          treeExp (totalBad R (d := k) (m := 2 ^ (4 * R))) := by
        conv => lhs; unfold treeExp
        simp only [treeExp_const, sumListRat_const, perms_length]
        have hfp : (0 : Rat) < (fact (width (k + 1) (2 ^ (4 * R))) : Rat) := rat_natCast_pos (fact_pos _)
        rw [Rat.div_def, Rat.mul_comm ((fact _ : Rat)), Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      have ht1 : treeExp (fun T : Tree (k + 1) (2 ^ (4 * R)) => match T with | .node _ _ t1 => totalBad R t1) =
          treeExp (totalBad R (d := k) (m := 2 ^ (4 * R))) := by
        conv => lhs; unfold treeExp
        simp only [treeExp_const, sumListRat_const, perms_length]
        have hfp : (0 : Rat) < (fact (width (k + 1) (2 ^ (4 * R))) : Rat) := rat_natCast_pos (fact_pos _)
        rw [Rat.div_def, Rat.mul_comm ((fact _ : Rat)), Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      have hsum_eq : 1 / ((2 ^ (16 * R) : Nat) : Rat) + ((2 ^ k - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) +
          ((2 ^ k - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) =
          ((2 ^ (k + 1) - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) := by
        rw [rat_div_add_div, rat_div_add_div]; congr 1
        have h1 : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
        have hc := congrArg (fun x : Nat => (x : Rat)) h1
        simp only [Rat.natCast_add] at hc; exact hc
      rw [ht0, ht1, ← hsum_eq]; grind
  have hlt1 : treeExp (totalBad R (d := D) (m := 2 ^ (4 * R))) < 1 := by
    have hle := hstep D (Nat.le_refl D)
    have hpow_lt : 2 ^ D - 1 < 2 ^ (16 * R) := by
      have h1 : 2 ^ D < 2 ^ (16 * R) := Nat.pow_lt_pow_right (by decide) (by omega)
      have h2 : 2 ^ D - 1 ≤ 2 ^ D := Nat.sub_le _ _
      omega
    have hden_pos : (0 : Rat) < ((2 ^ (16 * R) : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have hfrac_lt : ((2 ^ D - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) < 1 := by
      have hc := Rat.natCast_lt_natCast.mpr hpow_lt
      have hmul := rat_mul_pos (by grind : 0 < ((2 ^ (16 * R) : Nat) : Rat) - ((2 ^ D - 1 : Nat) : Rat)) (rat_inv_pos hden_pos)
      have hdist : (((2 ^ (16 * R) : Nat) : Rat) - ((2 ^ D - 1 : Nat) : Rat)) * ((2 ^ (16 * R) : Nat) : Rat)⁻¹ =
          1 - ((2 ^ D - 1 : Nat) : Rat) / ((2 ^ (16 * R) : Nat) : Rat) := by
        have hinv := Rat.mul_inv_cancel ((2 ^ (16 * R) : Nat) : Rat) (by grind)
        rw [Rat.div_def]; grind
      rw [hdist] at hmul; grind
    grind
  obtain ⟨T, hvalid, hbad⟩ := exists_valid_of_treeExp_lt hlt1
  exact ⟨T, hvalid, subtreeOK_of_totalBad_lt_one hvalid hbad⟩

end SubtreeBudgetAll

end