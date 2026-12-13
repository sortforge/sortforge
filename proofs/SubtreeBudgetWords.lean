module

public import SubtreeBudgetComb

/-!
# `SubtreeBudgetWords`: List Rational Sums and Binary Word Operations

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Provides `sumListRat` algebra, `weight`, `allWords`, `wordsOfWeight`, `insertAt`,
and the insertion-counting identity `sum_allWords_insertAt`.
-/

@[expose] public section

namespace SubtreeBudgetWords

open DarbouxLog SubtreeBudgetComb

/-! ### List Rational Sums & Averages -/

def sumListRat {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + sumListRat f xs

theorem sumListRat_append {α : Type} (f : α → Rat) (l1 l2 : List α) :
    sumListRat f (l1 ++ l2) = sumListRat f l1 + sumListRat f l2 := by
  induction l1 with | nil => simp only [List.nil_append, sumListRat]; grind | cons _ _ ih => simp only [List.cons_append, sumListRat, ih]; grind

theorem sumListRat_map {α β : Type} (g : α → β) (f : β → Rat) (l : List α) :
    sumListRat f (l.map g) = sumListRat (fun x => f (g x)) l := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, sumListRat, ih]

theorem sumListRat_flatMap {α β : Type} (g : α → List β) (f : β → Rat) (l : List α) :
    sumListRat f (l.flatMap g) = sumListRat (fun x => sumListRat f (g x)) l := by
  induction l with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, sumListRat_append, sumListRat, ih]

theorem sumListRat_congr {α : Type} {f g : α → Rat} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    sumListRat f l = sumListRat g l := by
  induction l with | nil => rfl | cons x _ ih => simp only [sumListRat]; rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumListRat_add {α : Type} (f g : α → Rat) (l : List α) :
    sumListRat (fun x => f x + g x) l = sumListRat f l + sumListRat g l := by
  induction l with | nil => simp only [sumListRat]; grind | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListRat_smul {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    sumListRat (fun x => c * f x) l = c * sumListRat f l := by
  induction l with | nil => simp only [sumListRat]; grind | cons _ _ ih => simp only [sumListRat, ih]; grind

theorem sumListRat_mono {α : Type} {f g : α → Rat} {l : List α} (h : ∀ x ∈ l, f x ≤ g x) :
    sumListRat f l ≤ sumListRat g l := by
  induction l with | nil => exact Rat.le_refl | cons x _ ih => simp only [sumListRat]; have h1 := h x (List.Mem.head _); have h2 := ih (fun y hy => h y (List.Mem.tail _ hy)); grind

theorem sumListRat_const {α : Type} (c : Rat) (l : List α) :
    sumListRat (fun _ => c) l = (l.length : Rat) * c := by
  induction l with | nil => simp only [sumListRat, List.length_nil]; grind | cons _ _ ih => simp only [sumListRat, List.length_cons, Rat.natCast_add, ih]; grind

theorem sumListRat_filter_ind {α : Type} (p : α → Bool) (f : α → Rat) (l : List α) :
    sumListRat f (l.filter p) = sumListRat (fun x => if p x then f x else 0) l := by
  induction l with | nil => rfl | cons x _ ih => simp only [List.filter_cons, sumListRat]; cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte, sumListRat, ih] <;> grind

theorem sumListRat_ind_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    sumListRat (fun x => if p x then (1 : Rat) else 0) l = (l.countP p : Rat) := by
  induction l with | nil => rfl | cons x _ ih => simp only [sumListRat, List.countP_cons, ih]; cases p x <;> simp [Rat.natCast_add] <;> grind

theorem sumListRat_swap {α β : Type} (f : α → β → Rat) (la : List α) (lb : List β) :
    sumListRat (fun a => sumListRat (fun b => f a b) lb) la =
    sumListRat (fun b => sumListRat (fun a => f a b) la) lb := by
  induction la with | nil => simp only [sumListRat]; rw [sumListRat_const]; grind | cons _ _ ih => simp only [sumListRat, ih, ← sumListRat_add]

/-! ### Binary Words, Weights, and Insertion -/

def weight {n : Nat} (x : Fin n → Bool) : Nat :=
  (List.finRange n).countP x

def snocWord {n : Nat} (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else b

def initWord {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val, by omega⟩

def allWords : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allWords n).map (fun x => snocWord x false) ++ (allWords n).map (fun x => snocWord x true)

def wordsOfWeight (n k : Nat) : List (Fin n → Bool) :=
  (allWords n).filter (fun x => weight x == k)

def insertAt {n : Nat} (pos : Fin (n + 1)) (b : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i =>
    if h1 : i.val < pos.val then w ⟨i.val, by omega⟩
    else if h2 : i.val = pos.val then b
    else w ⟨i.val - 1, by omega⟩

theorem finRange_succ_eq_append (n : Nat) :
    List.finRange (n + 1) =
      (List.finRange n).map (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + 1))) ++
      [⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i h1 h2
    simp only [List.getElem_finRange]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [List.length_finRange]; omega)]
      simp [List.getElem_finRange]
    · rw [List.getElem_append_right (by simp [List.length_finRange]; omega)]
      have : i = n := by simp [List.length_finRange] at h1; omega
      subst this; simp [List.length_finRange]

theorem weight_snoc {n : Nat} (x : Fin n → Bool) (b : Bool) :
    weight (snocWord x b) = weight x + (if b then 1 else 0) := by
  unfold weight
  rw [finRange_succ_eq_append, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
  have h1 : (List.finRange n).countP (snocWord x b ∘ fun i : Fin n => ⟨i.val, by omega⟩) =
      (List.finRange n).countP x := by
    congr 1; funext i; simp [snocWord, i.isLt]
  rw [h1]; simp [snocWord]

theorem weight_le (n : Nat) (x : Fin n → Bool) : weight x ≤ n := by
  unfold weight
  exact Nat.le_trans List.countP_le_length (by simp [List.length_finRange])

private theorem countP_finRange_split {m k : Nat} (hk : k ≤ m) (f : Fin m → Bool) :
    (List.finRange m).countP f =
      ((List.range k).countP (fun i => if h : i < m then f ⟨i, h⟩ else false)) +
      ((List.range (m - k)).countP (fun j => if h : k + j < m then f ⟨k + j, h⟩ else false)) := by
  have hcp : (List.finRange m).countP f =
      (List.range m).countP (fun i => if h : i < m then f ⟨i, h⟩ else false) := by
    rw [show List.finRange m = (List.range m).pmap (fun i h => ⟨i, h⟩) (fun _ h => List.mem_range.mp h) by
      apply List.ext_getElem <;> simp]
    suffices ∀ (l : List Nat) (hl : ∀ a ∈ l, a < m),
        (l.pmap (fun i h => (⟨i, h⟩ : Fin m)) hl).countP f =
        l.countP (fun i => if h : i < m then f ⟨i, h⟩ else false) from this _ _
    intro l; induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hl; have ha : a < m := hl a (List.Mem.head _)
      simp only [List.pmap, List.countP_cons, ha, ↓reduceDIte]
      rw [ih (fun x hx => hl x (List.Mem.tail _ hx))]
  have hr : List.range m = List.range k ++ (List.range (m - k)).map (fun j => k + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2; simp only [List.getElem_range]
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hcp, hr, List.countP_append, List.countP_map]; rfl

theorem weight_insertAt {n : Nat} (pos : Fin (n + 1)) (b : Bool) (w : Fin n → Bool) :
    weight (insertAt pos b w) = weight w + (if b then 1 else 0) := by
  unfold weight
  rw [countP_finRange_split (k := pos.val) (by omega) (insertAt pos b w),
      countP_finRange_split (k := pos.val) (by omega) w]
  have hleft : (List.range pos.val).countP (fun i => if h : i < n + 1 then insertAt pos b w ⟨i, h⟩ else false) =
      (List.range pos.val).countP (fun i => if h : i < n then w ⟨i, h⟩ else false) := by
    apply List.countP_congr; intro i hi
    have hil : i < pos.val := List.mem_range.mp hi
    have hlt1 : i < n + 1 := by omega
    have hlt2 : i < n := by omega
    simp [hlt1, hlt2, insertAt, hil]
  have hright : (List.range (n + 1 - pos.val)).countP (fun j => if h : pos.val + j < n + 1 then insertAt pos b w ⟨pos.val + j, h⟩ else false) =
      (if b then 1 else 0) + (List.range (n - pos.val)).countP (fun j => if h : pos.val + j < n then w ⟨pos.val + j, h⟩ else false) := by
    rw [show n + 1 - pos.val = 1 + (n - pos.val) by omega,
        show List.range (1 + (n - pos.val)) = 0 :: (List.range (n - pos.val)).map (· + 1) by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; cases i with | zero => simp | succ k => simp,
        List.countP_cons, List.countP_map]
    have h0 : (if h : pos.val + 0 < n + 1 then insertAt pos b w ⟨pos.val + 0, h⟩ else false) = b := by
      simp [insertAt]
    rw [h0]
    have htl : (List.range (n - pos.val)).countP
        ((fun j => if h : pos.val + j < n + 1 then insertAt pos b w ⟨pos.val + j, h⟩ else false) ∘ (· + 1)) =
        (List.range (n - pos.val)).countP (fun j => if h : pos.val + j < n then w ⟨pos.val + j, h⟩ else false) := by
      apply List.countP_congr; intro j hj
      have hjl : j < n - pos.val := List.mem_range.mp hj
      have hlt1 : pos.val + (j + 1) < n + 1 := by omega
      have hlt2 : pos.val + j < n := by omega
      have hne1 : ¬(pos.val + (j + 1) < pos.val) := by omega
      have hne2 : ¬(pos.val + (j + 1) = pos.val) := by omega
      simp only [Function.comp, hlt1, hlt2, ↓reduceDIte, insertAt, hne1, hne2]
      have hfin : (⟨pos.val + (j + 1) - 1, by omega⟩ : Fin n) = ⟨pos.val + j, hlt2⟩ :=
        Fin.ext (Nat.add_sub_cancel _ 1)
      rw [hfin]
    rw [htl]; cases b <;> simp <;> omega
  omega

theorem sum_allWords_insertAt {n : Nat} (b : Bool) (f : (Fin (n + 1) → Bool) → Rat) :
    sumListRat (fun pos => sumListRat (fun w => f (insertAt pos b w)) (allWords n)) (List.finRange (n + 1)) =
    sumListRat (fun y => ((List.finRange (n + 1)).countP (fun pos => y pos == b) : Rat) * f y) (allWords (n + 1)) := by
  induction n with
  | zero =>
    have h0 : insertAt (⟨0, by decide⟩ : Fin 1) false Fin.elim0 = snocWord Fin.elim0 false := by
      funext i; rcases i with ⟨v, hv⟩
      have hv0 : v = 0 := by omega
      subst hv0; rfl
    have h1 : insertAt (⟨0, by decide⟩ : Fin 1) true Fin.elim0 = snocWord Fin.elim0 true := by
      funext i; rcases i with ⟨v, hv⟩
      have hv0 : v = 0 := by omega
      subst hv0; rfl
    have hfr1 : List.finRange 1 = [⟨0, by decide⟩] := rfl
    have haw1 : allWords 1 = [snocWord Fin.elim0 false, snocWord Fin.elim0 true] := rfl
    have haw0 : allWords 0 = [Fin.elim0] := rfl
    rw [hfr1, haw1, haw0]
    simp only [sumListRat, List.countP_cons, List.countP_nil]
    cases b
    · rw [h0]; simp only [snocWord, Nat.not_lt_zero, ↓reduceDIte, beq_self_eq_true,
        show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]; grind
    · rw [h1]; simp only [snocWord, Nat.not_lt_zero, ↓reduceDIte, beq_self_eq_true,
        show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]; grind
  | succ m ih =>
    conv => lhs; rw [finRange_succ_eq_append (m + 1)]
    rw [sumListRat_append, sumListRat_map, sumListRat, sumListRat]
    have hlast : sumListRat (fun w => f (insertAt ⟨m + 1, Nat.lt_succ_self _⟩ b w)) (allWords (m + 1)) =
        sumListRat (fun w => f (snocWord w b)) (allWords (m + 1)) := by
      refine sumListRat_congr fun w _ => ?_
      congr 1; funext i; unfold insertAt snocWord
      by_cases hi : i.val < m + 1 <;> simp [hi]
      · omega
    have hearly :
        sumListRat (fun pos : Fin (m + 1) =>
          sumListRat (fun w => f (insertAt ⟨pos.val, by omega⟩ b w)) (allWords (m + 1))) (List.finRange (m + 1)) =
        sumListRat (fun y => ((List.finRange (m + 1)).countP (fun pos => y pos == b) : Rat) * f (snocWord y false)) (allWords (m + 1)) +
        sumListRat (fun y => ((List.finRange (m + 1)).countP (fun pos => y pos == b) : Rat) * f (snocWord y true)) (allWords (m + 1)) := by
      have hsplit : ∀ pos : Fin (m + 1),
          sumListRat (fun w => f (insertAt ⟨pos.val, by omega⟩ b w)) (allWords (m + 1)) =
          sumListRat (fun w => f (snocWord (insertAt pos b w) false)) (allWords m) +
          sumListRat (fun w => f (snocWord (insertAt pos b w) true)) (allWords m) := by
        intro pos
        change sumListRat _ ((allWords m).map (fun x => snocWord x false) ++ (allWords m).map (fun x => snocWord x true)) = _
        rw [sumListRat_append, sumListRat_map, sumListRat_map]
        have hcomm : ∀ (c : Bool) (w : Fin m → Bool),
            insertAt ⟨pos.val, by omega⟩ b (snocWord w c) = snocWord (insertAt pos b w) c := by
          intro c w; funext i; unfold insertAt snocWord
          have hpi := pos.isLt; have hii := i.isLt
          by_cases h1 : i.val < pos.val
          · simp [h1, show i.val < m + 1 by omega, show i.val < m by omega]
          · by_cases h2 : i.val = pos.val
            · simp [h2]
            · by_cases h3 : i.val < m + 1
              · simp [h1, h2, h3, show i.val - 1 < m by omega]
              · simp [h1, h2, h3, show ¬(i.val - 1 < m) by omega]
        congr 1 <;> refine sumListRat_congr fun w _ => by rw [hcomm]
      rw [sumListRat_congr (fun pos _ => hsplit pos), sumListRat_add,
          ih (fun y => f (snocWord y false)), ih (fun y => f (snocWord y true))]
    rw [hlast, hearly]
    change _ = sumListRat _ ((allWords (m + 1)).map (fun x => snocWord x false) ++ (allWords (m + 1)).map (fun x => snocWord x true))
    rw [sumListRat_append, sumListRat_map, sumListRat_map]
    have hcnt : ∀ (y : Fin (m + 1) → Bool) (c : Bool),
        (List.finRange (m + 2)).countP (fun pos => snocWord y c pos == b) =
        (List.finRange (m + 1)).countP (fun pos => y pos == b) + (if c == b then 1 else 0) := by
      intro y c
      rw [finRange_succ_eq_append (m + 1), List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
      have h1 : (List.finRange (m + 1)).countP ((fun pos => snocWord y c pos == b) ∘ fun i : Fin (m + 1) => ⟨i.val, by omega⟩) =
          (List.finRange (m + 1)).countP (fun pos => y pos == b) := by
        congr 1; funext i; simp [snocWord, i.isLt]
      rw [h1]; simp [snocWord]
    have hr0 : sumListRat (fun x => ((List.finRange (m + 2)).countP (fun pos => snocWord x false pos == b) : Rat) * f (snocWord x false)) (allWords (m + 1)) =
        sumListRat (fun x => ((List.finRange (m + 1)).countP (fun pos => x pos == b) : Rat) * f (snocWord x false)) (allWords (m + 1)) +
        (if false == b then sumListRat (fun x => f (snocWord x false)) (allWords (m + 1)) else 0) := by
      cases b
      · simp only [beq_self_eq_true, ↓reduceIte, ← sumListRat_add]
        refine sumListRat_congr fun x _ => ?_
        rw [hcnt, beq_self_eq_true]; simp only [↓reduceIte, Rat.natCast_add]; grind
      · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
        refine sumListRat_congr fun x _ => ?_
        rw [hcnt, show (false == true) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hr1 : sumListRat (fun x => ((List.finRange (m + 2)).countP (fun pos => snocWord x true pos == b) : Rat) * f (snocWord x true)) (allWords (m + 1)) =
        sumListRat (fun x => ((List.finRange (m + 1)).countP (fun pos => x pos == b) : Rat) * f (snocWord x true)) (allWords (m + 1)) +
        (if true == b then sumListRat (fun x => f (snocWord x true)) (allWords (m + 1)) else 0) := by
      cases b
      · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
        refine sumListRat_congr fun x _ => ?_
        rw [hcnt, show (true == false) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [beq_self_eq_true, ↓reduceIte, ← sumListRat_add]
        refine sumListRat_congr fun x _ => ?_
        rw [hcnt, beq_self_eq_true]; simp only [↓reduceIte, Rat.natCast_add]; grind
    rw [hr0, hr1]; cases b <;> simp <;> grind

theorem mem_allWords {n : Nat} (x : Fin n → Bool) : x ∈ allWords n := by
  induction n with
  | zero =>
    unfold allWords
    have : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [this]; exact List.Mem.head _
  | succ m ih =>
    unfold allWords; rw [List.mem_append, List.mem_map, List.mem_map]
    have hx : x = snocWord (initWord x) (x (Fin.last m)) := by
      funext i; unfold snocWord initWord
      by_cases hi : i.val < m
      · simp [hi]
      · have : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        simp [this]
    cases hb : x (Fin.last m)
    · left; exact ⟨initWord x, ih _, by rw [← hb, ← hx]⟩
    · right; exact ⟨initWord x, ih _, by rw [← hb, ← hx]⟩

theorem mem_wordsOfWeight {n k : Nat} {x : Fin n → Bool} (hx : weight x = k) :
    x ∈ wordsOfWeight n k := by
  unfold wordsOfWeight; rw [List.mem_filter]
  exact ⟨mem_allWords x, by simp [hx]⟩

theorem wordsOfWeight_length (n k : Nat) : (wordsOfWeight n k).length = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => unfold wordsOfWeight allWords choose; simp [weight]
  | succ m ih =>
    unfold wordsOfWeight allWords
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    have h0 : ((allWords m).filter ((fun x => weight x == k) ∘ fun x => snocWord x false)).length =
        (wordsOfWeight m k).length := by
      congr 1; apply List.filter_congr; intro x _
      simp [Function.comp, weight_snoc]
    rw [h0, ih k]
    cases k with
    | zero =>
      have h1 : ((allWords m).filter ((fun x => weight x == 0) ∘ fun x => snocWord x true)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x _; simp [Function.comp, weight_snoc]
      rw [h1, Nat.add_zero]; simp only [choose]
    | succ j =>
      have h1 : ((allWords m).filter ((fun x => weight x == j + 1) ∘ fun x => snocWord x true)).length =
          (wordsOfWeight m j).length := by
        congr 1; apply List.filter_congr; intro x _
        simp [Function.comp, weight_snoc]
      rw [h1, ih j]; change choose m (j + 1) + choose m j = choose m j + choose m (j + 1); omega

end SubtreeBudgetWords

end