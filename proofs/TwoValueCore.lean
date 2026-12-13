module

/-!
# `TwoValueCore`: Comparator Networks, `ceilLog2`, Finite Sums, and 0-1 Principle

Core definitions and foundational lemmas for the two-value sorting-network lower bound,
in pure core Lean 4.35 (zero Mathlib, zero custom axioms).
-/

@[expose] public section

namespace TwoValue

/-! ### Part 1: Comparator Networks, Boolean & `Nat` Semantics -/

/-- A directed comparator putting `min` on `lo` and `max` on `hi`. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

abbrev Net (n : Nat) := List (CE n)

def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

def CE.applyNat {n : Nat} (c : CE n) (v : Fin n → Nat) : Fin n → Nat :=
  fun w =>
    if w = c.lo then min (v c.lo) (v c.hi)
    else if w = c.hi then max (v c.lo) (v c.hi)
    else v w

def applyNetNat {n : Nat} : Net n → (Fin n → Nat) → (Fin n → Nat)
  | [], v => v
  | c :: cs, v => applyNetNat cs (c.applyNat v)

def IsSortNet {n : Nat} (net : Net n) : Prop :=
  ∀ (v : Fin n → Nat) (i j : Fin n), i.val ≤ j.val →
    applyNetNat net v i ≤ applyNetNat net v j

/-! ### Part 2: Two-Value Probes, Touch Counts, and `P(2, n)` -/

/-- 2-value probe placing `2` on `x`, `1` on `y`, and `0` elsewhere. -/
def probe2 {n : Nat} (x y : Fin n) : Fin n → Nat :=
  fun w => if w = x then 2 else if w = y then 1 else 0

def CE.touched {n : Nat} (c : CE n) (v : Fin n → Nat) : Bool :=
  decide (v c.lo ≠ 0 ∨ v c.hi ≠ 0)

def touchedCount {n : Nat} : Net n → (Fin n → Nat) → Nat
  | [], _ => 0
  | c :: cs, v => (if c.touched v then 1 else 0) + touchedCount cs (c.applyNat v)

/-- Every distinct pair `(x, y)` routes `(2, 1)` to `(o1, o2)`. -/
def Top2Correct {n : Nat} (net : Net n) (o1 o2 : Fin n) : Prop :=
  ∀ x y : Fin n, x ≠ y →
    let out := applyNetNat net (probe2 x y)
    out o1 = 2 ∧ out o2 = 1

/-- Every non-degenerate `Top2Correct` network on `n` wires has a distinct pair touching `≥ B`. -/
def P2AtLeast (n B : Nat) : Prop :=
  ∀ (net : Net n) (o1 o2 : Fin n),
    (∀ c ∈ net, c.lo ≠ c.hi) → o1 ≠ o2 → Top2Correct net o1 o2 →
    ∃ x y : Fin n, x ≠ y ∧ B ≤ touchedCount net (probe2 x y)

/-- There exists a non-degenerate `Top2Correct` network on `n` wires with all pairs touching `≤ B`. -/
def P2AtMost (n B : Nat) : Prop :=
  ∃ (net : Net n) (o1 o2 : Fin n),
    (∀ c ∈ net, c.lo ≠ c.hi) ∧ o1 ≠ o2 ∧ Top2Correct net o1 o2 ∧
    ∀ x y : Fin n, x ≠ y → touchedCount net (probe2 x y) ≤ B

def P2Exact (n B : Nat) : Prop := P2AtLeast n B ∧ P2AtMost n B

theorem applyNetNat_append {n : Nat} (net1 net2 : Net n) (v : Fin n → Nat) :
    applyNetNat (net1 ++ net2) v = applyNetNat net2 (applyNetNat net1 v) := by
  induction net1 generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyNat v)

theorem touchedCount_append {n : Nat} (net1 net2 : Net n) (v : Fin n → Nat) :
    touchedCount (net1 ++ net2) v =
      touchedCount net1 v + touchedCount net2 (applyNetNat net1 v) := by
  induction net1 generalizing v with
  | nil => simp [touchedCount, applyNetNat]
  | cons c cs ih => simp only [List.cons_append, touchedCount, applyNetNat, ih]; omega

theorem touchedCount_le_length {n : Nat} (net : Net n) (v : Fin n → Nat) :
    touchedCount net v ≤ net.length := by
  induction net generalizing v with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [touchedCount, List.length_cons]
    have := ih (c.applyNat v)
    cases c.touched v <;> simp <;> omega

/-! ### Part 3: `ceilLog2`, Finite Sums, and Wire Transpositions -/

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

/-- Exact `⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n n

private theorem ceilLog2Aux_fuel_irrel : ∀ f1 f2 n, n ≤ f1 + 1 → n ≤ f2 + 1 →
    ceilLog2Aux f1 n = ceilLog2Aux f2 n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, n, h1, _ => by simp [ceilLog2Aux, h1]
  | _ + 1, 0, n, _, h2 => by simp [ceilLog2Aux, h2]
  | k1 + 1, k2 + 1, n, h1, h2 => by
    simp only [ceilLog2Aux]; split
    · rfl
    · rw [ceilLog2Aux_fuel_irrel k1 k2 ((n + 1) / 2) (by omega) (by omega)]

theorem ceilLog2_eq (n : Nat) :
    ceilLog2 n = if n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2) := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [ceilLog2, ceilLog2Aux]; split
    · rfl
    · congr 1; exact ceilLog2Aux_fuel_irrel k ((k + 2) / 2) ((k + 2) / 2) (by omega) (by omega)

theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  rw [ceilLog2_eq]; split
  · simp; omega
  · have := le_pow_ceilLog2 ((n + 1) / 2)
    rw [Nat.add_comm 1, Nat.pow_succ]; omega
termination_by n

theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  rw [ceilLog2_eq]; split
  · exact Nat.zero_le _
  · cases k with
    | zero => simp at h; omega
    | succ m =>
      rw [Nat.pow_succ] at h
      have := ceilLog2_le_of_le_pow (n := (n + 1) / 2) (k := m) (by omega)
      omega
termination_by n

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  ceilLog2_le_of_le_pow (Nat.le_trans h (le_pow_ceilLog2 b))

def sumList {α : Type} (g : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => g x + sumList g xs

def sumFin {n : Nat} (g : Fin n → Nat) : Nat := sumList g (List.finRange n)

theorem sumList_congr {α : Type} {g1 g2 : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, g1 x = g2 x) → sumList g1 l = sumList g2 l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), sumList_congr (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_map {α β : Type} (g : β → Nat) (f : α → β) :
    ∀ l : List α, sumList g (l.map f) = sumList (fun x => g (f x)) l
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, sumList, sumList_map g f xs]

theorem sumFin_mono {n : Nat} (g1 g2 : Fin n → Nat) (h : ∀ i, g1 i ≤ g2 i) :
    sumFin g1 ≤ sumFin g2 := by
  suffices ∀ l : List (Fin n), sumList g1 l ≤ sumList g2 l from this _
  intro l; induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem sumFin_zero_of {n : Nat} {g : Fin n → Nat} (h : ∀ i, g i = 0) : sumFin g = 0 := by
  suffices ∀ l : List (Fin n), sumList g l = 0 from this _
  intro l; induction l with
  | nil => rfl
  | cons x xs ih => simp [sumList, h x, ih]

theorem sumFin_split_one {n : Nat} (a : Fin n) (g : Fin n → Nat) :
    sumFin g = g a + sumFin (fun i => if i = a then 0 else g i) := by
  suffices ∀ l : List (Fin n), l.Nodup → a ∈ l →
      sumList g l = g a + sumList (fun i => if i = a then 0 else g i) l from
    this _ (List.nodup_finRange n) (List.mem_finRange a)
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro hnd hmem; rcases List.nodup_cons.mp hnd with ⟨hxnot, hxs⟩
    simp only [sumList]
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte, Nat.zero_add]; congr 1
      exact sumList_congr fun y hy => by simp [show y ≠ x from fun h => hxnot (h ▸ hy)]
    · simp only [hxa, ↓reduceIte]
      have := ih hxs ((List.mem_cons.mp hmem).resolve_left (Ne.symm hxa)); omega

theorem sumFin_split_two {n : Nat} (a b : Fin n) (hab : a ≠ b) (g : Fin n → Nat) :
    sumFin g = g a + g b + sumFin (fun i => if i = a ∨ i = b then 0 else g i) := by
  rw [sumFin_split_one a g, sumFin_split_one b (fun i => if i = a then 0 else g i)]
  simp only [Ne.symm hab, ↓reduceIte]
  rw [show (fun i => if i = b then 0 else if i = a then 0 else g i) =
           (fun i => if i = a ∨ i = b then 0 else g i) from funext fun i => by grind]
  omega

def swapFin {n : Nat} (a b w : Fin n) : Fin n :=
  if w = a then b else if w = b then a else w

theorem swapFin_involutive {n : Nat} (a b w : Fin n) : swapFin a b (swapFin a b w) = w := by
  unfold swapFin; grind

theorem swapFin_right {n : Nat} {a b : Fin n} (hab : a ≠ b) : swapFin a b b = a := by
  simp [swapFin, Ne.symm hab]

theorem sumFin_swap {n : Nat} (a b : Fin n) (g : Fin n → Nat) :
    sumFin (fun i => g (swapFin a b i)) = sumFin g := by
  by_cases hab : a = b
  · subst hab; exact congrArg sumFin (funext fun i => by unfold swapFin; grind)
  · rw [sumFin_split_two a b hab, sumFin_split_two a b hab g]
    rw [show (fun i => if i = a ∨ i = b then 0 else g (swapFin a b i)) =
             (fun i => if i = a ∨ i = b then 0 else g i) from funext fun i => by unfold swapFin; grind,
        swapFin_right hab]
    simp only [swapFin, ↓reduceIte]; omega

def permVecNat {n : Nat} (pi : Fin n → Fin n) (v : Fin n → Nat) : Fin n → Nat :=
  fun w => v (pi w)

theorem ce_applyNat_eq_ite_swap {n : Nat} (c : CE n) (v : Fin n → Nat) :
    c.applyNat v = if v c.hi < v c.lo then permVecNat (swapFin c.lo c.hi) v else v := by
  funext w; split
  · unfold CE.applyNat permVecNat swapFin; grind
  · unfold CE.applyNat; grind

def CE.permute {n : Nat} (pi : Fin n → Fin n) (c : CE n) : CE n := ⟨pi c.lo, pi c.hi⟩

theorem ce_applyNat_permVecNat {n : Nat} {pi : Fin n → Fin n}
    (hpi : ∀ x y, pi x = pi y → x = y) (c : CE n) (v : Fin n → Nat) :
    c.applyNat (permVecNat pi v) = permVecNat pi ((c.permute pi).applyNat v) := by
  funext w; unfold CE.applyNat CE.permute permVecNat
  simp only [show (w = c.lo) ↔ (pi w = pi c.lo) from ⟨congrArg pi, hpi w c.lo⟩,
             show (w = c.hi) ↔ (pi w = pi c.hi) from ⟨congrArg pi, hpi w c.hi⟩]

theorem applyNetNat_filter_ne {n : Nat} (net : Net n) (v : Fin n → Nat) :
    applyNetNat (net.filter (fun c => decide (c.lo ≠ c.hi))) v = applyNetNat net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.lo = c.hi
    · have hnoop : c.applyNat v = v := by funext w; unfold CE.applyNat; grind
      simp only [List.filter_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                 ↓reduceIte, applyNetNat, hnoop]
      exact ih v
    · simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, applyNetNat]
      exact ih (c.applyNat v)

/-! ### Part 4: Monotone Homomorphisms and 0-1 Principle -/

/-- Monotone threshold maps commute with comparator networks (`Nat → Bool`). -/
theorem applyNet_threshold {n : Nat} (k : Nat) (net : Net n) (v : Fin n → Nat) :
    applyNet net (fun w => decide (k ≤ v w)) = fun w => decide (k ≤ applyNetNat net v w) := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyNet, applyNetNat]
    have hstep : c.applyBool (fun w => decide (k ≤ v w)) = fun w => decide (k ≤ c.applyNat v w) := by
      funext w; unfold CE.applyBool CE.applyNat
      by_cases h1 : w = c.lo
      · subst h1; simp only [↓reduceIte]; grind
      · by_cases h2 : w = c.hi
        · subst h2; simp only [h1, ↓reduceIte]; grind
        · simp [h1, h2]
    rw [hstep]; exact ih (c.applyNat v)

/-- **Knuth's 0-1 Principle:** Sorting all Boolean inputs implies sorting all `Nat` inputs. -/
theorem sorts_implies_isSortNet {n : Nat} {net : Net n} (hs : Sorts n net) : IsSortNet net := by
  intro v i j hij
  have h := hs (fun w => decide (applyNetNat net v i ≤ v w)) i j hij
  rw [applyNet_threshold] at h
  exact of_decide_eq_true (h (decide_eq_true (Nat.le_refl _)))

theorem isSortNet_implies_sorts {n : Nat} {net : Net n} (hs : IsSortNet net) : Sorts n net := by
  intro v i j hij hi
  let vNat : Fin n → Nat := fun w => if v w then 1 else 0
  have heq : v = fun w => decide (1 ≤ vNat w) := funext fun w => by cases h : v w <;> simp [vNat, h]
  rw [heq, applyNet_threshold] at hi ⊢
  exact decide_eq_true (Nat.le_trans (of_decide_eq_true hi) (hs vNat i j hij))

/-- Monotone `Nat → Nat` maps commute with comparator networks. -/
theorem applyNetNat_map {n : Nat} (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (net : Net n) (v : Fin n → Nat) :
    applyNetNat net (fun w => f (v w)) = fun w => f (applyNetNat net v w) := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [applyNetNat]
    have hstep : c.applyNat (fun w => f (v w)) = fun w => f (c.applyNat v w) := by
      funext w; unfold CE.applyNat
      by_cases h1 : w = c.lo
      · subst h1; simp only [↓reduceIte]
        by_cases hle : v c.lo ≤ v c.hi
        · rw [Nat.min_eq_left hle, Nat.min_eq_left (hf _ _ hle)]
        · have hge : v c.hi ≤ v c.lo := by omega
          rw [Nat.min_eq_right (hf _ _ hge), Nat.min_eq_right hge]
      · by_cases h2 : w = c.hi
        · subst h2; simp only [h1, ↓reduceIte]
          by_cases hle : v c.lo ≤ v c.hi
          · rw [Nat.max_eq_right (hf _ _ hle), Nat.max_eq_right hle]
          · have hge : v c.hi ≤ v c.lo := by omega
            rw [Nat.max_eq_left (hf _ _ hge), Nat.max_eq_left hge]
        · simp [h1, h2]
    rw [hstep]; exact ih (c.applyNat v)

end TwoValue
