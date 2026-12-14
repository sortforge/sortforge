module

public import ReserveSweepBase

/-!
# `ReserveSweepProb`: Finite Bipartite Expander Existence & Survivor-Neighborhood Law

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Provides:
1. Finite enumeration `allFinMaps` and `allNbrMaps` of bipartite neighbor maps with exact counts.
2. `exists_bipartite_expander`: probabilistic existence of a bipartite multigraph avoiding all
   bad `(A, B)` pairs whenever the rational union bound is `< 1`.
3. `bipartiteNet` compilation and its deterministic survivor-neighborhood law, plus subset
   adjustment helpers (`exists_subset_of_weight`, `exists_superset_of_weight`).
-/

@[expose] public section

namespace ReserveSweepProb

open DarbouxLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort ReserveSweepBase

/-! ### Section 1: Finite Neighbor-Map Enumeration & Expander Existence -/

def snocFin {a b : Nat} (f : Fin a → Fin b) (y : Fin b) : Fin (a + 1) → Fin b :=
  fun i => if h : i.val < a then f ⟨i.val, h⟩ else y

def allFinMaps : (a b : Nat) → List (Fin a → Fin b)
  | 0, _ => [Fin.elim0]
  | a + 1, b => (allFinMaps a b).flatMap fun f => (List.finRange b).map (snocFin f)

private theorem sum_replicate (m v : Nat) : (List.replicate m v).sum = m * v := by
  induction m with | zero => simp | succ t iht => simp [List.replicate_succ, iht, Nat.succ_mul]; omega

private theorem sum_map_ite {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map fun x => if p x then c else 0).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; cases p x <;> simp [Nat.add_mul] <;> omega

theorem allFinMaps_length (a b : Nat) : (allFinMaps a b).length = b ^ a := by
  induction a with
  | zero => simp [allFinMaps]
  | succ k ih =>
    simp only [allFinMaps, List.length_flatMap]
    have hmap : ((allFinMaps k b).map fun f => ((List.finRange b).map (snocFin f)).length) =
        List.replicate (b ^ k) b := by apply List.ext_getElem <;> simp [ih, List.length_finRange]
    rw [hmap, sum_replicate, Nat.pow_succ]

theorem allFinMaps_count_in (d nR : Nat) (B : Fin nR → Bool) :
    ((allFinMaps d nR).countP fun f => (List.finRange d).all fun r => B (f r)) =
      (weight B) ^ d := by
  induction d with
  | zero => simp [allFinMaps]
  | succ k ih =>
    simp only [allFinMaps, List.countP_flatMap]
    have hmap : ∀ f : Fin k → Fin nR,
        ((List.finRange nR).map (snocFin f)).countP (fun g => (List.finRange (k + 1)).all fun r => B (g r)) =
        if (List.finRange k).all (fun r => B (f r)) then weight B else 0 := by
      intro f
      rw [List.countP_map]
      have hpred : ((fun g => (List.finRange (k + 1)).all fun r => B (g r)) ∘ snocFin f) =
          (fun y : Fin nR => ((List.finRange k).all fun r => B (f r)) && B y) := by
        funext y
        simp only [Function.comp]
        rw [finRange_succ_eq_append, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true]
        congr 1
        · congr 1; funext r; simp [Function.comp, snocFin, r.isLt]
        · simp [snocFin]
      rw [hpred]
      cases hall : (List.finRange k).all (fun r => B (f r))
      · simp [List.countP_false]
      · simp [weight]
    have hcongr : (allFinMaps k nR).map
        ((List.countP fun g => (List.finRange (k + 1)).all fun r => B (g r)) ∘
          fun f => (List.finRange nR).map (snocFin f)) =
        (allFinMaps k nR).map (fun f => if (List.finRange k).all (fun r => B (f r)) then weight B else 0) :=
      List.map_congr_left fun f _ => hmap f
    rw [hcongr, sum_map_ite, ih, Nat.pow_succ]

def snocNbr {nL d nR : Nat} (nbr : Fin nL → Fin d → Fin nR) (f : Fin d → Fin nR) :
    Fin (nL + 1) → Fin d → Fin nR :=
  fun i => if h : i.val < nL then nbr ⟨i.val, h⟩ else f

def allNbrMaps : (nL d nR : Nat) → List (Fin nL → Fin d → Fin nR)
  | 0, _, _ => [Fin.elim0]
  | nL + 1, d, nR => (allNbrMaps nL d nR).flatMap fun nbr => (allFinMaps d nR).map (snocNbr nbr)

theorem allNbrMaps_length (nL d nR : Nat) : (allNbrMaps nL d nR).length = nR ^ (d * nL) := by
  induction nL with
  | zero => simp [allNbrMaps]
  | succ k ih =>
    simp only [allNbrMaps, List.length_flatMap]
    have hmap : ((allNbrMaps k d nR).map fun nbr => ((allFinMaps d nR).map (snocNbr nbr)).length) =
        List.replicate (nR ^ (d * k)) (nR ^ d) := by
      apply List.ext_getElem <;> simp [ih, allFinMaps_length]
    rw [hmap, sum_replicate, ← Nat.pow_add, show d * k + d = d * (k + 1) by rw [Nat.mul_succ]]

def nbrMapsInto {nL d nR : Nat} (A : Fin nL → Bool) (B : Fin nR → Bool) (nbr : Fin nL → Fin d → Fin nR) : Bool :=
  (List.finRange nL).all fun i => !A i || (List.finRange d).all fun r => B (nbr i r)

theorem allNbrMaps_count_into (nL d nR : Nat) (A : Fin nL → Bool) (B : Fin nR → Bool) :
    ((allNbrMaps nL d nR).countP (nbrMapsInto A B)) =
      (weight B) ^ (d * weight A) * nR ^ (d * (nL - weight A)) := by
  induction nL with
  | zero => simp [allNbrMaps, nbrMapsInto, weight]
  | succ k ih =>
    let A0 : Fin k → Bool := initWord A
    let bLast : Bool := A (Fin.last k)
    have hA : A = snocWord A0 bLast := by
      funext i; unfold snocWord A0 initWord bLast
      by_cases hi : i.val < k
      · simp [hi]
      · have : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        simp [this]
    have hwA : weight A = weight A0 + (if bLast then 1 else 0) := by rw [hA, weight_snoc]
    have hwA0 : weight A0 ≤ k := weight_le k A0
    simp only [allNbrMaps, List.countP_flatMap]
    have hmap : ∀ nbr : Fin k → Fin d → Fin nR,
        ((allFinMaps d nR).map (snocNbr nbr)).countP (nbrMapsInto A B) =
        if nbrMapsInto A0 B nbr then (if bLast then (weight B) ^ d else nR ^ d) else 0 := by
      intro nbr
      rw [List.countP_map]
      have hpred : (nbrMapsInto A B ∘ snocNbr nbr) =
          fun f => nbrMapsInto A0 B nbr && (!bLast || (List.finRange d).all fun r => B (f r)) := by
        funext f; simp only [Function.comp]; unfold nbrMapsInto
        rw [finRange_succ_eq_append, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true]
        congr 1
        · congr 1; funext i; simp [Function.comp, snocNbr, A0, initWord, i.isLt]
        · simp [snocNbr, bLast, Fin.last]
      rw [hpred]
      cases h0 : nbrMapsInto A0 B nbr
      · simp [List.countP_false]
      · cases bLast
        · simp [List.countP_true, allFinMaps_length]
        · simp [allFinMaps_count_in]
    have hcongr : (allNbrMaps k d nR).map
        (List.countP (nbrMapsInto A B) ∘ fun nbr => (allFinMaps d nR).map (snocNbr nbr)) =
        (allNbrMaps k d nR).map (fun nbr => if nbrMapsInto A0 B nbr then
          (if bLast then (weight B) ^ d else nR ^ d) else 0) :=
      List.map_congr_left fun nbr _ => hmap nbr
    rw [hcongr, sum_map_ite, ih A0]
    cases hb : bLast
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwA ⊢
      rw [hwA, show k + 1 - weight A0 = (k - weight A0) + 1 by omega, Nat.mul_succ, Nat.pow_add, Nat.mul_assoc]
    · simp only [hb, ↓reduceIte] at hwA ⊢
      rw [hwA, show k + 1 - (weight A0 + 1) = k - weight A0 by omega, Nat.mul_succ, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_comm]

theorem exists_bipartite_expander {nL nR d : Nat} (hnR : 0 < nR) (bad : List (Nat × Nat))
    (hbad : ∀ p ∈ bad, p.1 ≤ nL ∧ p.2 ≤ nR)
    (hbound : sumListRat (fun p =>
      (choose nL p.1 : Rat) * (choose nR p.2 : Rat) * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1)) bad < 1) :
    ∃ nbr : Fin nL → Fin d → Fin nR,
      ∀ p ∈ bad, ∀ (A : Fin nL → Bool) (B : Fin nR → Bool),
        weight A = p.1 → weight B = p.2 →
        ¬(∀ i : Fin nL, A i = true → ∀ r : Fin d, B (nbr i r) = true) := by
  let tot : Rat := ((nR : Rat) ^ (d * nL))
  have htot_pos : 0 < tot := rat_pow_pos (rat_natCast_pos hnR) (d * nL)
  let badCount : (Fin nL → Fin d → Fin nR) → Rat := fun nbr =>
    sumListRat (fun p => sumListRat (fun A => sumListRat (fun B => if nbrMapsInto A B nbr then (1 : Rat) else 0)
      (wordsOfWeight nR p.2)) (wordsOfWeight nL p.1)) bad
  have hsum_eq : sumListRat badCount (allNbrMaps nL d nR) =
      tot * sumListRat (fun p => (choose nL p.1 : Rat) * (choose nR p.2 : Rat) * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1)) bad := by
    dsimp only [badCount]; rw [sumListRat_swap, ← sumListRat_smul]
    refine sumListRat_congr fun p hp => ?_
    have ⟨hp1, _⟩ := hbad p hp; rw [sumListRat_swap]
    have hinner : ∀ A ∈ wordsOfWeight nL p.1,
        sumListRat (fun nbr => sumListRat (fun B => if nbrMapsInto A B nbr then (1 : Rat) else 0)
          (wordsOfWeight nR p.2)) (allNbrMaps nL d nR) =
        (choose nR p.2 : Rat) * (tot * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1)) := by
      intro A hA
      have hwA : weight A = p.1 := by unfold wordsOfWeight at hA; exact beq_iff_eq.mp (List.mem_filter.mp hA).2
      rw [sumListRat_swap]
      have hB : ∀ B ∈ wordsOfWeight nR p.2,
          sumListRat (fun nbr => if nbrMapsInto A B nbr then (1 : Rat) else 0) (allNbrMaps nL d nR) =
          tot * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1) := by
        intro B hBmem
        have hwB : weight B = p.2 := by unfold wordsOfWeight at hBmem; exact beq_iff_eq.mp (List.mem_filter.mp hBmem).2
        rw [sumListRat_ind_eq_countP, allNbrMaps_count_into, hwA, hwB, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow]
        have hdiv : ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1) * (nR : Rat) ^ (d * p.1) = (p.2 : Rat) ^ (d * p.1) := by
          rw [← rat_pow_mul, rat_div_mul_cancel (by have := rat_natCast_pos hnR; grind)]
        have hpow_split : (nR : Rat) ^ (d * nL) = (nR : Rat) ^ (d * p.1) * (nR : Rat) ^ (d * (nL - p.1)) := by
          rw [← rat_pow_add, ← Nat.mul_add, Nat.add_sub_of_le hp1]
        dsimp only [tot]; rw [hpow_split, ← hdiv]; grind
      rw [sumListRat_congr hB, sumListRat_const, wordsOfWeight_length]
    rw [sumListRat_congr hinner, sumListRat_const, wordsOfWeight_length]; grind
  have hlt_tot : sumListRat badCount (allNbrMaps nL d nR) < ((allNbrMaps nL d nR).length : Rat) * 1 := by
    rw [hsum_eq, allNbrMaps_length, Rat.natCast_pow, Rat.mul_one]
    have hsub := rat_mul_pos htot_pos (by grind : 0 < 1 - sumListRat (fun p =>
      (choose nL p.1 : Rat) * (choose nR p.2 : Rat) * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1)) bad)
    grind
  have hex : ∃ nbr ∈ allNbrMaps nL d nR, badCount nbr < 1 := by
    suffices ∀ l : List (Fin nL → Fin d → Fin nR), sumListRat badCount l < (l.length : Rat) * 1 →
        ∃ nbr ∈ l, badCount nbr < 1 from this _ hlt_tot
    intro l; induction l with
    | nil => simp [sumListRat]
    | cons x xs ih =>
      intro hlt; simp only [sumListRat, List.length_cons, Rat.natCast_add] at hlt
      by_cases hx : badCount x < 1
      · exact ⟨x, List.Mem.head _, hx⟩
      · obtain ⟨y, hy, hylt⟩ := ih (by grind); exact ⟨y, List.Mem.tail _ hy, hylt⟩
  obtain ⟨nbr, _, hnbr⟩ := hex
  refine ⟨nbr, fun p hp A B hwA hwB hall => ?_⟩
  have htrue : nbrMapsInto A B nbr = true := by
    unfold nbrMapsInto; rw [List.all_eq_true]; intro i _
    cases hAi : A i
    · rfl
    · simp only [Bool.not_true, Bool.false_or, List.all_eq_true]; intro r _; exact hall i hAi r
  have hmem_le : ∀ {α : Type} (f : α → Rat) (l : List α) (x : α),
      (∀ y ∈ l, 0 ≤ f y) → x ∈ l → f x ≤ sumListRat f l := by
    intro α f l x hnn hx; induction l with
    | nil => cases hx
    | cons a as ihl =>
      simp only [sumListRat]
      cases hx with
      | head =>
        have := sumListRat_mono (f := fun _ => (0 : Rat)) (g := f) (l := as) (fun y hy => hnn y (List.Mem.tail _ hy))
        rw [sumListRat_const] at this; grind
      | tail _ hxt => have h1 := hnn a (List.Mem.head _); have h2 := ihl (fun y hy => hnn y (List.Mem.tail _ hy)) hxt; grind
  have hnnB : ∀ (p' : Nat × Nat) (A' : Fin nL → Bool) (B' : Fin nR → Bool),
      0 ≤ (if nbrMapsInto A' B' nbr then (1 : Rat) else 0) := fun _ _ _ => by split <;> grind
  have hnnA : ∀ (p' : Nat × Nat) (A' : Fin nL → Bool),
      0 ≤ sumListRat (fun B' => if nbrMapsInto A' B' nbr then (1 : Rat) else 0) (wordsOfWeight nR p'.2) := fun p' A' => by
    have := sumListRat_mono (f := fun _ => (0 : Rat)) (l := wordsOfWeight nR p'.2) (fun B' _ => hnnB p' A' B')
    rw [sumListRat_const] at this; grind
  have hnnP : ∀ p' : Nat × Nat,
      0 ≤ sumListRat (fun A' => sumListRat (fun B' => if nbrMapsInto A' B' nbr then (1 : Rat) else 0)
        (wordsOfWeight nR p'.2)) (wordsOfWeight nL p'.1) := fun p' => by
    have := sumListRat_mono (f := fun _ => (0 : Rat)) (l := wordsOfWeight nL p'.1) (fun A' _ => hnnA p' A')
    rw [sumListRat_const] at this; grind
  have h1 := hmem_le _ bad p (fun p' _ => hnnP p') hp
  have h2 := hmem_le _ (wordsOfWeight nL p.1) A (fun A' _ => hnnA p A') (mem_wordsOfWeight hwA)
  have h3 := hmem_le _ (wordsOfWeight nR p.2) B (fun B' _ => hnnB p A B') (mem_wordsOfWeight hwB)
  rw [htrue] at h3; simp only [↓reduceIte] at h3; grind

/-! ### Section 2: Subset/Superset Adjustment & Bipartite Network Law -/

theorem exists_subset_of_weight {n s : Nat} (f : Fin n → Bool) (hs : s ≤ weight f) :
    ∃ A : Fin n → Bool, weight A = s ∧ ∀ i, A i = true → f i = true := by
  induction n generalizing s with
  | zero =>
    have hs0 : s = 0 := by unfold weight at hs; simp at hs; omega
    subst hs0; exact ⟨f, by unfold weight; rfl, fun _ h => h⟩
  | succ k ih =>
    let f0 := initWord f; let b := f (Fin.last k)
    have hf : f = snocWord f0 b := by
      funext i; unfold snocWord f0 initWord b
      by_cases hi : i.val < k
      · simp [hi]
      · simp [show i = Fin.last k from Fin.ext (by simp [Fin.last]; omega)]
    have hwf : weight f = weight f0 + (if b then 1 else 0) := by rw [hf, weight_snoc]
    by_cases hs0 : s ≤ weight f0
    · obtain ⟨A0, hA0w, hA0sub⟩ := ih f0 hs0
      refine ⟨snocWord A0 false, by rw [weight_snoc, hA0w]; simp, fun i hi => ?_⟩
      rw [hf]; unfold snocWord at hi ⊢
      by_cases hlt : i.val < k
      · simp only [hlt, ↓reduceDIte] at hi ⊢; exact hA0sub _ hi
      · simp only [hlt, ↓reduceDIte] at hi; cases hi
    · have hb : b = true := by
        cases hbv : b
        · simp [hbv] at hwf; omega
        · rfl
      obtain ⟨A0, hA0w, hA0sub⟩ := ih (s := s - 1) f0 (by simp [hb] at hwf; omega)
      refine ⟨snocWord A0 true, by rw [weight_snoc, hA0w]; simp; omega, fun i hi => ?_⟩
      rw [hf]; unfold snocWord at hi ⊢
      by_cases hlt : i.val < k
      · simp only [hlt, ↓reduceDIte] at hi ⊢; exact hA0sub _ hi
      · simp only [hlt, ↓reduceDIte, hb]

theorem exists_superset_of_weight {n t : Nat} (f : Fin n → Bool) (h1 : weight f ≤ t) (h2 : t ≤ n) :
    ∃ B : Fin n → Bool, weight B = t ∧ ∀ i, f i = true → B i = true := by
  have hcomp : ∀ g : Fin n → Bool, weight g + weight (fun i => !g i) = n := by
    intro g; unfold weight
    have : ∀ l : List (Fin n), l.countP g + l.countP (fun i => !g i) = l.length := by
      intro l; induction l with | nil => rfl | cons a as ihl => simp only [List.countP_cons, List.length_cons]; cases g a <;> simp <;> omega
    simpa [List.length_finRange] using this (List.finRange n)
  obtain ⟨A, hAw, hAsub⟩ := exists_subset_of_weight (s := n - t) (fun i => !f i) (by have := hcomp f; omega)
  refine ⟨fun i => !A i, by have := hcomp A; omega, fun i hfi => ?_⟩
  cases hAi : A i
  · simp [hAi]
  · have := hAsub i hAi; simp [hfi] at this

def bipartiteNet {nL d nR : Nat} (offL offR : Nat) (nbr : Fin nL → Fin d → Fin nR) : List (Nat × Nat) :=
  (List.finRange nL).flatMap fun i => (List.finRange d).map fun r => (offL + i.val, offR + (nbr i r).val)

theorem bipartiteNet_length {nL d nR : Nat} (offL offR : Nat) (nbr : Fin nL → Fin d → Fin nR) :
    (bipartiteNet offL offR nbr).length = d * nL := by
  unfold bipartiteNet; rw [List.length_flatMap]
  have hmap : ((List.finRange nL).map fun i => ((List.finRange d).map fun r => (offL + i.val, offR + (nbr i r).val)).length) =
      List.replicate nL d := by apply List.ext_getElem <;> simp [List.length_finRange]
  rw [hmap, sum_replicate, Nat.mul_comm]

theorem bipartiteNet_valid {nL d nR : Nat} (offL offR : Nat) (nbr : Fin nL → Fin d → Fin nR) :
    ∀ g ∈ bipartiteNet offL offR nbr,
      offL ≤ g.1 ∧ g.1 < offL + nL ∧ offR ≤ g.2 ∧ g.2 < offR + nR := by
  intro g hg; unfold bipartiteNet at hg
  rw [List.mem_flatMap] at hg; rcases hg with ⟨i, _, hm⟩
  rw [List.mem_map] at hm; rcases hm with ⟨r, _, rfl⟩
  exact ⟨by omega, by have := i.isLt; omega, by omega, by have := (nbr i r).isLt; omega⟩

theorem bipartite_left_noninc {mid : Nat} {net : List (Nat × Nat)}
    (hbip : ∀ g ∈ net, g.1 < mid ∧ mid ≤ g.2) (v : Nat → Bool) {w : Nat} (hw : w < mid) :
    applyCEs net v w = true → v w = true := by
  induction net generalizing v with
  | nil => exact id
  | cons g rest ih =>
    intro h; have hg := hbip g (List.Mem.head _)
    have h1 := ih (fun g' hg' => hbip g' (List.Mem.tail _ hg')) (applyCE g.1 g.2 v) h
    unfold applyCE at h1; have hne : w ≠ g.2 := by omega
    by_cases heq : w = g.1
    · subst heq; simp only [↓reduceIte, Bool.and_eq_true] at h1; exact h1.1
    · simp only [heq, hne, ↓reduceIte] at h1; exact h1

theorem bipartite_right_nondec {mid : Nat} {net : List (Nat × Nat)}
    (hbip : ∀ g ∈ net, g.1 < mid ∧ mid ≤ g.2) (v : Nat → Bool) {w : Nat} (hw : mid ≤ w) :
    v w = true → applyCEs net v w = true := by
  induction net generalizing v with
  | nil => exact id
  | cons g rest ih =>
    intro h; have hg := hbip g (List.Mem.head _)
    apply ih (fun g' hg' => hbip g' (List.Mem.tail _ hg')) (applyCE g.1 g.2 v)
    unfold applyCE; have hne : w ≠ g.1 := by omega
    by_cases heq : w = g.2
    · subst heq; simp only [hne, ↓reduceIte, h, Bool.or_true]
    · simp only [hne, heq, ↓reduceIte, h]

theorem bipartite_survivors_hit {mid : Nat} {net : List (Nat × Nat)}
    (hbip : ∀ g ∈ net, g.1 < mid ∧ mid ≤ g.2) (v : Nat → Bool)
    {a b : Nat} (hg : (a, b) ∈ net) (ha : applyCEs net v a = true) :
    applyCEs net v b = true := by
  induction net generalizing v with
  | nil => cases hg
  | cons g rest ih =>
    have hrest := fun g' hg' => hbip g' (List.Mem.tail _ hg')
    have hcur := hbip g (List.Mem.head _)
    cases hg with
    | head =>
      simp only [applyCEs] at ha ⊢
      have ha_mid : applyCE a b v a = true := bipartite_left_noninc hrest (applyCE a b v) hcur.1 ha
      have hb_mid : applyCE a b v b = true := by
        unfold applyCE at ha_mid ⊢; have hba : b ≠ a := by omega
        simp only [↓reduceIte, Bool.and_eq_true] at ha_mid
        simp only [hba, ↓reduceIte, ha_mid.1, Bool.true_or]
      exact bipartite_right_nondec hrest (applyCE a b v) hcur.2 hb_mid
    | tail _ hmem => exact ih hrest (applyCE g.1 g.2 v) hmem ha

end ReserveSweepProb

end
