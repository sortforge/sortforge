module

public import SubtreeBudgetWords

/-!
# `SubtreeBudgetPerm`: Uniform Permutations via Fisher–Yates Insertion

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Constructs the list `perms n` of all `n!` bijections on `Fin n` and proves
uniform word distribution (`perms_sum_eq_words`).
-/

@[expose] public section

namespace SubtreeBudgetPerm

open DarbouxLog SubtreeBudgetComb SubtreeBudgetWords

def insertPerm {n : Nat} (pos : Fin (n + 1)) (π : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  fun i =>
    if h1 : i.val < pos.val then (π ⟨i.val, by omega⟩).castSucc
    else if h2 : i.val = pos.val then Fin.last n
    else (π ⟨i.val - 1, by omega⟩).castSucc

def perms : (n : Nat) → List (Fin n → Fin n)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange (n + 1)).flatMap fun pos => (perms n).map (insertPerm pos)

theorem perms_length (n : Nat) : (perms n).length = fact n := by
  induction n with
  | zero => decide
  | succ m ih =>
    unfold perms fact
    rw [List.length_flatMap]
    have hmap : ((List.finRange (m + 1)).map fun pos => ((perms m).map (insertPerm pos)).length) =
        List.replicate (m + 1) (fact m) := by
      apply List.ext_getElem <;> simp [ih]
    have hsum_rep : ∀ k v : Nat, (List.replicate k v).sum = k * v := by
      intro k v; induction k with
      | zero => simp
      | succ k ihk => simp [List.replicate_succ, ihk, Nat.succ_mul]; omega
    rw [hmap, hsum_rep]

theorem perms_bijective {n : Nat} {π : Fin n → Fin n} (hmem : π ∈ perms n) :
    (∀ i j : Fin n, π i = π j → i = j) ∧ (∀ y : Fin n, ∃ i : Fin n, π i = y) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun y => Fin.elim0 y⟩
  | succ m ih =>
    unfold perms at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨pos, _, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨σ, hσ, rfl⟩
    have ⟨hinj, hsurj⟩ := ih hσ
    constructor
    · intro i j hij
      unfold insertPerm at hij
      have hcast_ne_last : ∀ k : Fin m, k.castSucc ≠ Fin.last m := fun k h => by
        have := congrArg Fin.val h; simp [Fin.castSucc, Fin.last] at this; have := k.isLt; omega
      have hcast_inj : ∀ k1 k2 : Fin m, k1.castSucc = k2.castSucc → k1 = k2 := fun k1 k2 h =>
        Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
      split at hij
      · split at hij
        · have := hinj _ _ (hcast_inj _ _ hij); apply Fin.ext; simpa using congrArg Fin.val this
        · split at hij
          · exact absurd hij (hcast_ne_last _)
          · have := hinj _ _ (hcast_inj _ _ hij); apply Fin.ext; have := congrArg Fin.val this; dsimp at this; omega
      · split at hij
        · split at hij
          · exact absurd hij.symm (hcast_ne_last _)
          · split at hij
            · apply Fin.ext; omega
            · exact absurd hij.symm (hcast_ne_last _)
        · split at hij
          · have := hinj _ _ (hcast_inj _ _ hij); apply Fin.ext; have := congrArg Fin.val this; dsimp at this; omega
          · split at hij
            · exact absurd hij (hcast_ne_last _)
            · have := hinj _ _ (hcast_inj _ _ hij); apply Fin.ext; have := congrArg Fin.val this; dsimp at this; omega
    · intro y
      by_cases hy : y.val = m
      · refine ⟨pos, ?_⟩
        unfold insertPerm; simp [Fin.ext_iff, Fin.last, hy]
      · obtain ⟨k, hk⟩ := hsurj ⟨y.val, by omega⟩
        by_cases hkpos : k.val < pos.val
        · refine ⟨⟨k.val, by omega⟩, ?_⟩
          unfold insertPerm; simp [hkpos, Fin.castSucc, hk]
        · refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
          unfold insertPerm
          have h1 : ¬(k.val + 1 < pos.val) := by omega
          have h2 : ¬(k.val + 1 = pos.val) := by omega
          simp [h1, h2, Fin.castSucc, hk]

/-- Uniform word distribution under `perms n`:
    `∑_{π ∈ perms n} f (x ∘ π) = k! (n - k)! ∑_{y ∈ wordsOfWeight n k} f y`. -/
theorem perms_sum_eq_words {n : Nat} (x : Fin n → Bool) (f : (Fin n → Bool) → Rat) :
    sumListRat (fun π => f (x ∘ π)) (perms n) =
      ((fact (weight x) * fact (n - weight x) : Nat) : Rat) *
        sumListRat f (wordsOfWeight n (weight x)) := by
  induction n with
  | zero =>
    unfold perms wordsOfWeight allWords weight
    simp [sumListRat, fact]
    have hx : x ∘ Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [hx]
  | succ m ih =>
    unfold perms
    rw [sumListRat_flatMap]
    let x' : Fin m → Bool := initWord x
    let b : Bool := x (Fin.last m)
    have hcomp : ∀ (pos : Fin (m + 1)) (σ : Fin m → Fin m),
        x ∘ insertPerm pos σ = insertAt pos b (x' ∘ σ) := by
      intro pos σ; funext i; unfold insertPerm insertAt x' initWord b
      by_cases h1 : i.val < pos.val
      · simp only [Function.comp, h1, ↓reduceDIte]; congr 1
      · by_cases h2 : i.val = pos.val
        · simp only [Function.comp, h2, Nat.lt_irrefl, ↓reduceDIte]
        · simp only [Function.comp, h1, h2, ↓reduceDIte]; congr 1
    have hstep1 :
        sumListRat (fun pos => sumListRat (fun π => f (x ∘ π)) ((perms m).map (insertPerm pos))) (List.finRange (m + 1)) =
        ((fact (weight x') * fact (m - weight x') : Nat) : Rat) *
          sumListRat (fun pos => sumListRat (fun w => if weight w == weight x' then f (insertAt pos b w) else 0) (allWords m)) (List.finRange (m + 1)) := by
      rw [← sumListRat_smul]
      refine sumListRat_congr fun pos _ => ?_
      rw [sumListRat_map]
      have hcon : sumListRat (fun σ => f (x ∘ insertPerm pos σ)) (perms m) =
          sumListRat (fun σ => f (insertAt pos b (x' ∘ σ))) (perms m) :=
        sumListRat_congr fun σ _ => by rw [hcomp]
      rw [hcon, ih x' (fun w => f (insertAt pos b w))]
      unfold wordsOfWeight; rw [sumListRat_filter_ind]
    rw [hstep1]
    have hwx : weight x = weight x' + (if b then 1 else 0) := by
      have hx_eq : x = snocWord x' b := by
        funext i; unfold snocWord x' initWord b
        by_cases hi : i.val < m
        · simp [hi]
        · have : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          simp [this]
      rw [hx_eq, weight_snoc]
    have hpush :
        sumListRat (fun pos => sumListRat (fun w => if weight w == weight x' then f (insertAt pos b w) else 0) (allWords m)) (List.finRange (m + 1)) =
        sumListRat (fun pos => sumListRat (fun w => if weight (insertAt pos b w) == weight x then f (insertAt pos b w) else 0) (allWords m)) (List.finRange (m + 1)) := by
      refine sumListRat_congr fun pos _ => sumListRat_congr fun w _ => ?_
      rw [weight_insertAt, hwx]
      cases b <;> simp
    rw [hpush, sum_allWords_insertAt b (fun y => if weight y == weight x then f y else 0)]
    unfold wordsOfWeight; rw [sumListRat_filter_ind, ← sumListRat_smul]
    have hcnt_eq : ∀ y : Fin (m + 1) → Bool, weight y = weight x →
        (List.finRange (m + 1)).countP (fun pos => y pos == b) =
          if b then weight x else (m + 1 - weight x) := by
      intro y hy
      cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htot : (List.finRange (m + 1)).countP (fun pos => y pos == false) +
            (List.finRange (m + 1)).countP y = m + 1 := by
          have : ∀ (l : List (Fin (m + 1))), l.countP (fun pos => y pos == false) + l.countP y = l.length := by
            intro l; induction l with
            | nil => rfl
            | cons a as iha =>
              simp only [List.countP_cons, List.length_cons]
              cases hya : y a
              · simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
          simpa [List.length_finRange] using this (List.finRange (m + 1))
        change (List.finRange (m + 1)).countP y = weight x at hy
        omega
      · simp only [↓reduceIte, beq_true]; exact hy
    rw [← sumListRat_smul]
    refine sumListRat_congr fun y _ => ?_
    by_cases hy : weight y = weight x
    · simp only [hy, beq_self_eq_true, ↓reduceIte, hcnt_eq y hy]
      have hf_succ : ∀ k, fact (k + 1) = (k + 1) * fact k := fun _ => rfl
      have hfac :
          fact (weight x') * fact (m - weight x') * (if b then weight x else m + 1 - weight x) =
          fact (weight x) * fact (m + 1 - weight x) := by
        cases hb : b
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwx ⊢
          have hw_le : weight x' ≤ m := weight_le m x'
          rw [hwx, show m + 1 - weight x' = (m - weight x') + 1 by omega, hf_succ]
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        · simp only [hb, ↓reduceIte] at hwx ⊢
          rw [hwx, show m + 1 - (weight x' + 1) = m - weight x' by omega, hf_succ]
          simp only [Nat.mul_assoc, Nat.mul_comm]
      have hc := congrArg (fun k : Nat => (k : Rat)) hfac
      simp only [Rat.natCast_mul] at hc; grind
    · simp [hy]

end SubtreeBudgetPerm

end