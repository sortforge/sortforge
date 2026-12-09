module

import PeriodicMerge

/-!
# Machine-Checked Sorting Networks Beating Van Voorhis (1974)

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`, zero SAT solver in the TCB) establishing:
1. `exists_sort16_60`: `S(16) ≤ 60` (explicit 60-comparator sorting network).
2. `exists_m16_16_2679`: `M_16(16) ≤ 2,679` via 2D Young-diagram quarter-split and
   coupled-corner compression (`16 * 60 + 4 * 221 + 835 = 2,679`).
3. `exists_sort256_3639`: `S(256) ≤ 3,639` across all `2^256` Boolean inputs
   (improving Van Voorhis's 1974 bound `3,651` by `12` comparators).
4. `exists_m16_pow4_step` and `exists_m16_pow4_exact`: exact recursive 16-way merger
   `M_16(4^j) = (1536 * j * 4^j + 919 * 4^j + 440) / 24` for every `j ≥ 2`, using
   the promoted periodic cleanup template `F(4, 16)` (`C = 16`, `sigma = 55`).
5. `exists_sort_pow16_exact`: explicit sorting network on `N = 16^k` wires for every
   `k ≥ 2` with exact comparator count
     `2304 * |net| + 3702 * k * 16^k + 2816 = 9216 * k^2 * 16^k + 3302 * 16^k`,
   i.e. `S(N) ≤ (1/4) N (log_2 N)^2 - (617/1536) N log_2 N + (1651/1152) N - 11/9`
   (`-617/1536 ≈ -0.401693`, improving Van Voorhis's 1974 constant `-0.395367`).
6. `exists_sort4096_133581`: `S(4096) ≤ 133,581` (`k = 3` instantiation).
-/

@[expose] public section

namespace YoungCornerSort

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w => if w = a then (v a && v b) else if w = b then (v a || v b) else v w

/-- Sequential evaluation of a comparator list on a Boolean wire array. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- Boolean sortedness on `[0, N)`: `false`s precede `true`s. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard comparator sorting network on `N` wires: every gate satisfies `a < b < N`
    and every Boolean input `v : Nat → Bool` is sorted on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧ ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- A column wire bijection partitioning `[0, 16 * m)` into 16 strictly increasing columns of length `m`. -/
def IsColBijection (m : Nat) (colWire : Nat → Nat → Nat) : Prop :=
  (∀ c r, c < 16 → r < m → colWire c r < 16 * m) ∧
  (∀ c r1 r2, c < 16 → r1 < r2 → r2 < m → colWire c r1 < colWire c r2) ∧
  (∀ c1 r1 c2 r2, c1 < 16 → r1 < m → c2 < 16 → r2 < m →
    colWire c1 r1 = colWire c2 r2 → c1 = c2 ∧ r1 = r2) ∧
  (∀ w, w < 16 * m → ∃ c r, c < 16 ∧ r < m ∧ colWire c r = w)

/-- A standard 16-way merging network on `16 * m` wires with column layout `colWire`:
    every gate satisfies `a < b < 16 * m`, and whenever each of the 16 input columns
    `r ↦ v (colWire c r)` is sorted, `applyCEs net v` is sorted on `[0, 16 * m)`. -/
def IsMerger16 (m : Nat) (colWire : Nat → Nat → Nat) (net : List (Nat × Nat)) : Prop :=
  IsColBijection m colWire ∧
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 16 * m) ∧
  ∀ v : Nat → Bool,
    (∀ c r1 r2, c < 16 → r1 ≤ r2 → r2 < m → v (colWire c r1) = true → v (colWire c r2) = true) →
    IsSorted (16 * m) (applyCEs net v)

end YoungCornerSort

end

namespace YoungCornerSort

/-! ### Section 1: Basic Comparator Network Algebra, Relabeling, and Zero-Counting -/

private theorem applyCEs_append (xs ys : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs (xs ++ ys) v = applyCEs ys (applyCEs xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons p rest ih => exact ih (applyCE p.1 p.2 v)

private theorem applyCE_eq_pm (a b : Nat) (v : Nat → Bool) :
    applyCE a b v = PeriodicMerge.applyCE a b v := rfl

private theorem applyCEs_eq_pm (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = PeriodicMerge.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons p rest ih => exact ih (applyCE p.1 p.2 v)

private theorem applyCE_monotone (a b : Nat) {u v : Nat → Bool}
    (h : ∀ w, u w = true → v w = true) :
    ∀ w, applyCE a b u w = true → applyCE a b v w = true := by
  intro w; unfold applyCE; grind

private theorem applyCEs_monotone (net : List (Nat × Nat)) {u v : Nat → Bool}
    (h : ∀ w, u w = true → v w = true) :
    ∀ w, applyCEs net u w = true → applyCEs net v w = true := by
  induction net generalizing u v with
  | nil => exact h
  | cons p rest ih => exact ih (applyCE_monotone p.1 p.2 h)

private theorem applyCEs_congr (W : Nat) (net : List (Nat × Nat)) (u v : Nat → Bool)
    (hb : ∀ g ∈ net, g.1 < W ∧ g.2 < W) (heq : ∀ w, w < W → u w = v w) :
    ∀ w, w < W → applyCEs net u w = applyCEs net v w := by
  induction net generalizing u v with
  | nil => exact heq
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    refine ih _ _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)) fun w hw => ?_
    unfold applyCE; rw [heq g.1 hg.1, heq g.2 hg.2, heq w hw]

private def countZeros (N : Nat) (v : Nat → Bool) : Nat :=
  PeriodicMerge.sumRange (fun i => if v i = false then 1 else 0) N

private theorem sumRange_eq_add_split (f : Nat → Nat) (N a : Nat) (ha : a < N) :
    PeriodicMerge.sumRange f N =
      PeriodicMerge.sumRange (fun i => if i = a then 0 else f i) N + f a := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [PeriodicMerge.sumRange]
    by_cases h : a = m
    · subst h
      have h0 : PeriodicMerge.sumRange (fun i => if i = a then 0 else f i) a = PeriodicMerge.sumRange f a := by
        clear ih ha
        induction a with
        | zero => rfl
        | succ k ihk =>
          simp only [PeriodicMerge.sumRange]
          have : PeriodicMerge.sumRange (fun i => if i = k + 1 then 0 else f i) k = PeriodicMerge.sumRange f k := by
            clear ihk
            have hgen : ∀ n, n ≤ k → PeriodicMerge.sumRange (fun i => if i = k + 1 then 0 else f i) n = PeriodicMerge.sumRange f n := by
              intro n hn; induction n with
              | zero => rfl
              | succ j ihj =>
                simp only [PeriodicMerge.sumRange, ihj (by omega)]
                have : j ≠ k + 1 := by omega
                simp [this]
            exact hgen k (Nat.le_refl k)
          simp [this]
      simp [h0]
    · have ha' : a < m := by omega
      have hne : m ≠ a := fun heq => h heq.symm
      rw [ih ha']; simp [hne]; omega

private theorem sumRange_congr_v {f g : Nat → Nat} {N : Nat}
    (h : ∀ i, i < N → f i = g i) : PeriodicMerge.sumRange f N = PeriodicMerge.sumRange g N := by
  induction N with
  | zero => rfl
  | succ m ih => simp only [PeriodicMerge.sumRange, ih fun i hi => h i (by omega), h m (by omega)]

private theorem countZeros_applyCE (N a b : Nat) (ha : a < N) (hb : b < N) (v : Nat → Bool) :
    countZeros N (applyCE a b v) = countZeros N v := by
  by_cases hab : a = b
  · subst hab
    refine sumRange_congr_v fun i _ => ?_
    unfold applyCE; grind
  · unfold countZeros
    rw [sumRange_eq_add_split _ N a ha,
        sumRange_eq_add_split (fun i => if i = a then 0 else if applyCE a b v i = false then 1 else 0) N b hb,
        sumRange_eq_add_split (fun i => if v i = false then 1 else 0) N a ha,
        sumRange_eq_add_split (fun i => if i = a then 0 else if v i = false then 1 else 0) N b hb]
    have hrem : PeriodicMerge.sumRange (fun i => if i = b then 0 else if i = a then 0 else if applyCE a b v i = false then 1 else 0) N =
        PeriodicMerge.sumRange (fun i => if i = b then 0 else if i = a then 0 else if v i = false then 1 else 0) N := by
      refine sumRange_congr_v fun i _ => ?_
      by_cases h1 : i = b
      · simp [h1]
      · by_cases h2 : i = a
        · simp [h2]
        · simp [h1, h2, applyCE]
    rw [hrem]
    have hba : b ≠ a := fun h => hab h.symm
    have hv1 : applyCE a b v a = (v a && v b) := by simp [applyCE]
    have hv2 : applyCE a b v b = (v a || v b) := by simp [applyCE, hba]
    simp only [hba, ↓reduceIte, hv1, hv2]
    cases v a <;> cases v b <;> simp <;> omega

private theorem countZeros_applyCEs (N : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < N ∧ g.2 < N) (v : Nat → Bool) :
    countZeros N (applyCEs net v) = countZeros N v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    rw [applyCEs, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)), countZeros_applyCE N g.1 g.2 hg.1 hg.2]

private theorem countZeros_le (N : Nat) (v : Nat → Bool) : countZeros N v ≤ N := by
  unfold countZeros
  induction N with
  | zero => exact Nat.le_refl 0
  | succ m ih => simp only [PeriodicMerge.sumRange]; cases v m <;> simp <;> omega

private theorem isSorted_iff_decide_countZeros (N : Nat) (v : Nat → Bool) (hs : IsSorted N v) :
    ∀ w, w < N → v w = decide (countZeros N v ≤ w) := by
  -- Find first true index (or N if all false)
  have hex : ∃ z, z ≤ N ∧ ∀ w, w < N → v w = decide (z ≤ w) := by
    induction N with
    | zero => exact ⟨0, Nat.le_refl 0, fun _ hw => nomatch hw⟩
    | succ m ih =>
      have hsm : IsSorted m v := fun i j hij hj hv => hs i j hij (by omega) hv
      rcases ih hsm with ⟨z, hzm, hvz⟩
      by_cases hvm : v m = true
      · refine ⟨z, by omega, fun w hw => ?_⟩
        by_cases hwm : w < m
        · exact hvz w hwm
        · have : w = m := by omega
          subst this; simp [hvm, hzm]
      · have hvmf : v m = false := by cases h : v m <;> simp_all
        have hall : ∀ w, w < m → v w = false := by
          intro w hwm
          cases h : v w
          · rfl
          · exact absurd (hs w m (by omega) (by omega) h) (by simp [hvmf])
        refine ⟨m + 1, Nat.le_refl _, fun w hw => ?_⟩
        have hlt : ¬ (m + 1 ≤ w) := by omega
        simp only [hlt, decide_false]
        by_cases hwm : w < m
        · exact hall w hwm
        · have : w = m := by omega
          subst this; exact hvmf
  rcases hex with ⟨z, hzN, hvz⟩
  have hcz : countZeros N v = z := by
    unfold countZeros
    have h1 : PeriodicMerge.sumRange (fun i => if v i = false then 1 else 0) N =
        PeriodicMerge.sumRange (fun i => if i < z then 1 else 0) N := by
      refine sumRange_congr_v fun i hi => ?_
      rw [hvz i hi]; by_cases h : i < z
      · have : ¬ (z ≤ i) := by omega
        simp [h, this]
      · have : z ≤ i := by omega
        simp [h, this]
    rw [h1]
    clear h1 hvz hs v
    induction N generalizing z with
    | zero =>
      have : z = 0 := by omega
      subst this; rfl
    | succ m ih =>
      simp only [PeriodicMerge.sumRange]
      by_cases hzm : z ≤ m
      · rw [ih z hzm]
        have hnm : ¬ (m < z) := by omega
        simp [hnm]
      · have hzeq : z = m + 1 := by omega
        subst hzeq
        have h2 : PeriodicMerge.sumRange (fun i => if i < m + 1 then 1 else 0) m =
            PeriodicMerge.sumRange (fun i => if i < m then 1 else 0) m :=
          sumRange_congr_v fun i hi => by
            have h1 : i < m + 1 := by omega
            simp only [hi, h1, ↓reduceIte]
        rw [h2, ih m (Nat.le_refl m)]; simp
  rw [hcz]; exact hvz

private def relabelNet (f : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (f g.1, f g.2)

private theorem relabelNet_length (f : Nat → Nat) (net : List (Nat × Nat)) :
    (relabelNet f net).length = net.length := List.length_map ..

private theorem applyCE_relabel (n : Nat) (f : Nat → Nat)
    (hinj : ∀ x y, x < n → y < n → f x = f y → x = y)
    (a b : Nat) (ha : a < n) (hb : b < n) (v : Nat → Bool) :
    (∀ i, i < n → applyCE (f a) (f b) v (f i) = applyCE a b (fun k => v (f k)) i) ∧
    (∀ w, (∀ i, i < n → f i ≠ w) → applyCE (f a) (f b) v w = v w) := by
  constructor
  · intro i hi; unfold applyCE
    by_cases h1 : i = a
    · subst h1; simp
    · have hf1 : f i ≠ f a := fun heq => h1 (hinj i a hi ha heq)
      by_cases h2 : i = b
      · subst h2; simp [h1, hf1]
      · have hf2 : f i ≠ f b := fun heq => h2 (hinj i b hi hb heq)
        simp [h1, h2, hf1, hf2]
  · intro w hw; unfold applyCE
    have h1 : w ≠ f a := fun h => hw a ha h.symm
    have h2 : w ≠ f b := fun h => hw b hb h.symm
    simp [h1, h2]

private theorem applyCEs_relabel (n : Nat) (f : Nat → Nat)
    (hinj : ∀ x y, x < n → y < n → f x = f y → x = y)
    (net : List (Nat × Nat)) (hb : ∀ g ∈ net, g.1 < n ∧ g.2 < n) (v : Nat → Bool) :
    (∀ i, i < n → applyCEs (relabelNet f net) v (f i) = applyCEs net (fun k => v (f k)) i) ∧
    (∀ w, (∀ i, i < n → f i ≠ w) → applyCEs (relabelNet f net) v w = v w) := by
  induction net generalizing v with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 < n ∧ x.2 < n := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hstep := applyCE_relabel n f hinj g.1 g.2 hg.1 hg.2 v
    have hih := ih hrest (applyCE (f g.1) (f g.2) v)
    change (∀ i, i < n → applyCEs (relabelNet f rest) (applyCE (f g.1) (f g.2) v) (f i) = applyCEs rest (applyCE g.1 g.2 (fun k => v (f k))) i) ∧
           (∀ w, (∀ i, i < n → f i ≠ w) → applyCEs (relabelNet f rest) (applyCE (f g.1) (f g.2) v) w = v w)
    constructor
    · intro i hi
      rw [hih.1 i hi]
      exact applyCEs_congr n rest (fun k => applyCE (f g.1) (f g.2) v (f k))
        (applyCE g.1 g.2 (fun k => v (f k))) hrest hstep.1 i hi
    · intro w hw
      rw [hih.2 w hw, hstep.2 w hw]

/-- Apply `m` copies of `sub` on disjoint wire maps `f 0, ..., f (m - 1)`. -/
private def mapCopies (m : Nat) (f : Nat → Nat → Nat) (sub : List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range m).flatMap fun c => relabelNet (f c) sub

private theorem mapCopies_length (m : Nat) (f : Nat → Nat → Nat) (sub : List (Nat × Nat)) :
    (mapCopies m f sub).length = m * sub.length := by
  unfold mapCopies
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [relabelNet_length, Nat.succ_mul]

private theorem mapCopies_mem (m : Nat) (f : Nat → Nat → Nat) (sub : List (Nat × Nat))
    (g : Nat × Nat) (hg : g ∈ mapCopies m f sub) :
    ∃ c, c < m ∧ ∃ p ∈ sub, g = (f c p.1, f c p.2) := by
  unfold mapCopies at hg
  rcases List.mem_flatMap.mp hg with ⟨c, hc, hrel⟩
  rcases List.mem_map.mp hrel with ⟨p, hp, rfl⟩
  exact ⟨c, List.mem_range.mp hc, p, hp, rfl⟩

private theorem applyCEs_mapCopies (m n : Nat) (f : Nat → Nat → Nat)
    (hinj : ∀ c1 i1 c2 i2, c1 < m → i1 < n → c2 < m → i2 < n → f c1 i1 = f c2 i2 → c1 = c2 ∧ i1 = i2)
    (sub : List (Nat × Nat)) (hb : ∀ g ∈ sub, g.1 < n ∧ g.2 < n) (v : Nat → Bool) :
    (∀ c i, c < m → i < n → applyCEs (mapCopies m f sub) v (f c i) = applyCEs sub (fun k => v (f c k)) i) ∧
    (∀ w, (∀ c i, c < m → i < n → f c i ≠ w) → applyCEs (mapCopies m f sub) v w = v w) := by
  unfold mapCopies
  induction m generalizing v with
  | zero =>
    constructor
    · intro _ _ h _; nomatch h
    · intro _ _; rfl
  | succ k ih =>
    have hinj_k : ∀ c1 i1 c2 i2, c1 < k → i1 < n → c2 < k → i2 < n → f c1 i1 = f c2 i2 → c1 = c2 ∧ i1 = i2 :=
      fun c1 i1 c2 i2 h1 hi1 h2 hi2 heq => hinj c1 i1 c2 i2 (by omega) hi1 (by omega) hi2 heq
    have hih := ih hinj_k v
    have hinj_last : ∀ x y, x < n → y < n → f k x = f k y → x = y :=
      fun x y hx hy heq => (hinj k x k y (by omega) hx (by omega) hy heq).2
    have hlast := applyCEs_relabel n (f k) hinj_last sub hb (applyCEs ((List.range k).flatMap fun c => relabelNet (f c) sub) v)
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, applyCEs_append]
    constructor
    · intro c i hc hi
      by_cases hck : c < k
      · have hnot : ∀ j, j < n → f k j ≠ f c i := fun j hj heq => by
          have := (hinj k j c i (by omega) hj (by omega) hi heq).1; omega
        rw [hlast.2 (f c i) hnot, hih.1 c i hck hi]
      · have hceq : c = k := by omega
        subst hceq
        rw [hlast.1 i hi]
        refine applyCEs_congr n sub _ _ hb (fun j hj => ?_) i hi
        exact hih.2 (f c j) fun c' i' hc' hi' heq => by
          have := (hinj c' i' c j (by omega) hi' (by omega) hj heq).1; omega
    · intro w hw
      rw [hlast.2 w (fun j hj => hw k j (by omega) hj),
          hih.2 w (fun c i hc hi => hw c i (by omega) hi)]

/-! ### Section 2: Universal Pure-Kernel Bit-Parallel SWAR `Tree Nat` Engine -/

private inductive Tree (α : Type) where
  | leaf (x : α)
  | node (l r : Tree α)

private def Tree.full {α : Type} : Nat → Tree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => Tree.full d l ∧ Tree.full d r
  | _, _ => False

private def Tree.get {α : Type} : Nat → Tree α → Nat → α
  | _, .leaf x, _ => x
  | 0, .node l _, _ => Tree.get 0 l 0
  | d + 1, .node l r, i =>
    let half := Nat.shiftLeft 1 d
    if Nat.blt i half then Tree.get d l i
    else Tree.get d r (i - half)

private def Tree.set {α : Type} : Nat → Tree α → Nat → α → Tree α
  | _, .leaf _, _, v => .leaf v
  | 0, .node l r, _, v => .node (Tree.set 0 l 0 v) r
  | d + 1, .node l r, i, v =>
    let half := Nat.shiftLeft 1 d
    if Nat.blt i half then .node (Tree.set d l i v) r
    else .node l (Tree.set d r (i - half) v)

private theorem shiftLeft_one (d : Nat) : Nat.shiftLeft 1 d = 2 ^ d := by
  change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_band (a b i : Nat) : Nat.testBit (Nat.land a b) i = (Nat.testBit a i && Nat.testBit b i) := by
  change (a &&& b).testBit i = _; exact Nat.testBit_and a b i

private theorem testBit_bor (a b i : Nat) : Nat.testBit (Nat.lor a b) i = (Nat.testBit a i || Nat.testBit b i) := by
  change (a ||| b).testBit i = _; exact Nat.testBit_or a b i

private theorem testBit_shl (a m i : Nat) : Nat.testBit (Nat.shiftLeft a m) i = (decide (m ≤ i) && Nat.testBit a (i - m)) := by
  change (a <<< m).testBit i = _; exact Nat.testBit_shiftLeft a

private theorem Tree.set_full {α : Type} :
    ∀ (d : Nat) (t : Tree α) (i : Nat) (v : α), Tree.full d t → Tree.full d (Tree.set d t i v)
  | 0, .leaf _, _, _, _ => trivial
  | d + 1, .node l r, i, v, ⟨hl, hr⟩ => by
    unfold Tree.set; dsimp only; split
    · exact ⟨Tree.set_full d l i v hl, hr⟩
    · exact ⟨hl, Tree.set_full d r (i - Nat.shiftLeft 1 d) v hr⟩

private theorem Tree.get_set_eq {α : Type} :
    ∀ (d : Nat) (t : Tree α) (i : Nat) (v : α), Tree.full d t → i < 2 ^ d →
      Tree.get d (Tree.set d t i v) i = v
  | 0, .leaf _, _, _, _, _ => rfl
  | d + 1, .node l r, i, v, ⟨hl, hr⟩, hi => by
    unfold Tree.set; dsimp only
    by_cases h : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hlt : i < 2 ^ d := by
        rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      simp only [h, ↓reduceIte, Tree.get]
      exact Tree.get_set_eq d l i v hl hlt
    · have hge : ¬ (i < 2 ^ d) := by
        rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      have hsub : i - Nat.shiftLeft 1 d < 2 ^ d := by
        rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h, Bool.false_eq_true, ↓reduceIte, Tree.get]
      exact Tree.get_set_eq d r (i - Nat.shiftLeft 1 d) v hr hsub

private theorem Tree.get_set_ne {α : Type} :
    ∀ (d : Nat) (t : Tree α) (i j : Nat) (v : α), Tree.full d t →
      i < 2 ^ d → j < 2 ^ d → j ≠ i →
      Tree.get d (Tree.set d t i v) j = Tree.get d t j
  | 0, .leaf _, i, j, _, _, hi, hj, hne => by omega
  | d + 1, .node l r, i, j, v, ⟨hl, hr⟩, hi, hj, hne => by
    unfold Tree.set; dsimp only
    by_cases h1 : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hi' : i < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h1; exact h1
      simp only [h1, ↓reduceIte, Tree.get]
      by_cases h2 : Nat.blt j (Nat.shiftLeft 1 d) = true
      · have hj' : j < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h2; exact h2
        simp only [h2, ↓reduceIte]
        exact Tree.get_set_ne d l i j v hl hi' hj' hne
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    · have hge1 : ¬ (i < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h1; exact h1
      have hi' : i - Nat.shiftLeft 1 d < 2 ^ d := by rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, Tree.get]
      by_cases h2 : Nat.blt j (Nat.shiftLeft 1 d) = true
      · simp only [h2, ↓reduceIte]
      · have hge2 : ¬ (j < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h2; exact h2
        have hj' : j - Nat.shiftLeft 1 d < 2 ^ d := by rw [shiftLeft_one]; rw [Nat.pow_succ] at hj; omega
        have hne' : j - Nat.shiftLeft 1 d ≠ i - Nat.shiftLeft 1 d := by rw [shiftLeft_one]; omega
        simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact Tree.get_set_ne d r (i - Nat.shiftLeft 1 d) (j - Nat.shiftLeft 1 d) v hr hi' hj' hne'

private theorem eagerReduce_eq {α : Type} (x : α) : eagerReduce x = x := rfl

private def stepGate (d : Nat) (t : Tree Nat) (g : Nat × Nat) : Tree Nat :=
  let va := Tree.get d t g.1
  let vb := Tree.get d t g.2
  let mn := eagerReduce (Nat.land va vb)
  let mx := eagerReduce (Nat.lor va vb)
  let t1 := eagerReduce (Tree.set d t g.1 mn)
  eagerReduce (Tree.set d t1 g.2 mx)

private def applyGates (d : Nat) : List (Nat × Nat) → Tree Nat → Tree Nat
  | [], t => t
  | g :: gs, t => applyGates d gs (stepGate d t g)

private theorem testBit_stepGate (d : Nat) (t : Tree Nat) (ht : Tree.full d t)
    (g : Nat × Nat) (h1 : g.1 < g.2) (h2 : g.2 < 2 ^ d) (idx : Nat) :
    Tree.full d (stepGate d t g) ∧
    ∀ w, w < 2 ^ d →
      Nat.testBit (Tree.get d (stepGate d t g) w) idx =
        applyCE g.1 g.2 (fun u => Nat.testBit (Tree.get d t u) idx) w := by
  have hg1 : g.1 < 2 ^ d := Nat.lt_trans h1 h2
  have ht1 : Tree.full d (Tree.set d t g.1 (Nat.land (Tree.get d t g.1) (Tree.get d t g.2))) :=
    Tree.set_full d t g.1 _ ht
  constructor
  · unfold stepGate; exact Tree.set_full d _ g.2 _ ht1
  · intro w hw
    unfold stepGate applyCE
    change Nat.testBit (Tree.get d (Tree.set d (Tree.set d t g.1 (Nat.land (Tree.get d t g.1) (Tree.get d t g.2)))
      g.2 (Nat.lor (Tree.get d t g.1) (Tree.get d t g.2))) w) idx = _
    by_cases hwa : w = g.1
    · rw [hwa]
      have hne : g.1 ≠ g.2 := Nat.ne_of_lt h1
      rw [Tree.get_set_ne d _ g.2 g.1 _ ht1 h2 hg1 hne, Tree.get_set_eq d t g.1 _ ht hg1]
      simp
    · by_cases hwb : w = g.2
      · rw [hwb]
        rw [Tree.get_set_eq d _ g.2 _ ht1 h2]
        simp [Nat.ne_of_gt h1]
      · rw [Tree.get_set_ne d _ g.2 w _ ht1 h2 hw hwb, Tree.get_set_ne d t g.1 w _ ht hg1 hw hwa]
        simp [hwa, hwb]

private theorem testBit_applyGates (d : Nat) (net : List (Nat × Nat))
    (hb : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ d) (t : Tree Nat) (ht : Tree.full d t)
    (v : Nat → Bool) (idx : Nat) (hinit : ∀ w, w < 2 ^ d → Nat.testBit (Tree.get d t w) idx = v w) :
    ∀ w, w < 2 ^ d → Nat.testBit (Tree.get d (applyGates d net t) w) idx = applyCEs net v w := by
  induction net generalizing t v with
  | nil => exact hinit
  | cons g rest ih =>
    have hg := hb g (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 < x.2 ∧ x.2 < 2 ^ d := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hstep := testBit_stepGate d t ht g hg.1 hg.2 idx
    refine ih hrest (stepGate d t g) hstep.1 (applyCE g.1 g.2 v) fun w hw => ?_
    rw [hstep.2 w hw]
    unfold applyCE; dsimp only
    rw [hinit g.1 (Nat.lt_trans hg.1 hg.2), hinit g.2 hg.2, hinit w hw]

private def checkSortedTree (d : Nat) (t : Tree Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let a := Tree.get d t k
    let b := Tree.get d t (k + 1)
    if Nat.beq (Nat.land a b) a then checkSortedTree d t k else false

private theorem adj_of_checkSortedTree (d : Nat) (t : Tree Nat) :
    ∀ (m : Nat), checkSortedTree d t m = true →
      ∀ k, k < m → Nat.land (Tree.get d t k) (Tree.get d t (k + 1)) = Tree.get d t k
  | 0, _, _, hk => nomatch hk
  | m + 1, hchk, k, hk => by
    unfold checkSortedTree at hchk; dsimp only at hchk
    split at hchk
    · rename_i heq
      by_cases hkm : k < m
      · exact adj_of_checkSortedTree d t m hchk k hkm
      · have hkeq : k = m := by omega
        subst hkeq; exact Nat.eq_of_beq_eq_true heq
    · cases hchk

private theorem isSorted_of_checkSortedTree (d : Nat) (t : Tree Nat) (idx : Nat)
    (hchk : checkSortedTree d t (2 ^ d - 1) = true) :
    IsSorted (2 ^ d) (fun w => Nat.testBit (Tree.get d t w) idx) := by
  have hadj := adj_of_checkSortedTree d t (2 ^ d - 1) hchk
  have hstep : ∀ k, k + 1 < 2 ^ d →
      Nat.testBit (Tree.get d t k) idx = true → Nat.testBit (Tree.get d t (k + 1)) idx = true := by
    intro k hk htk
    have hland := hadj k (by omega)
    have htb : Nat.testBit (Nat.land (Tree.get d t k) (Tree.get d t (k + 1))) idx =
        Nat.testBit (Tree.get d t k) idx := congrArg (fun n => Nat.testBit n idx) hland
    rw [testBit_band, htk] at htb
    simpa using htb
  intro i j hij hj hi
  have hlen : ∀ gap, i + gap < 2 ^ d → Nat.testBit (Tree.get d t (i + gap)) idx = true := by
    intro gap
    induction gap with
    | zero => intro _; simpa using hi
    | succ g ihg => intro hlt; exact hstep (i + g) hlt (ihg (by omega))
  have hjeq : i + (j - i) = j := by omega
  rw [← hjeq]; exact hlen (j - i) (by omega)

private def buildTreeFn (f : Nat → Nat) : Nat → Nat → Tree Nat
  | 0, idx => .leaf (f idx)
  | d + 1, idx =>
    let half := Nat.shiftLeft 1 d
    .node (buildTreeFn f d idx) (buildTreeFn f d (idx + half))

private theorem buildTreeFn_full (f : Nat → Nat) :
    ∀ (d idx : Nat), Tree.full d (buildTreeFn f d idx)
  | 0, _ => trivial
  | d + 1, idx => ⟨buildTreeFn_full f d idx, buildTreeFn_full f d (idx + Nat.shiftLeft 1 d)⟩

private theorem buildTreeFn_get (f : Nat → Nat) :
    ∀ (d idx i : Nat), i < 2 ^ d → Tree.get d (buildTreeFn f d idx) i = f (idx + i)
  | 0, idx, i, hi => by have hi0 : i = 0 := by omega
                        rw [hi0]; simp [buildTreeFn, Tree.get]
  | d + 1, idx, i, hi => by
    unfold buildTreeFn Tree.get; dsimp only
    by_cases h : Nat.blt i (Nat.shiftLeft 1 d) = true
    · have hlt : i < 2 ^ d := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      simp only [h, ↓reduceIte]
      exact buildTreeFn_get f d idx i hlt
    · have hge : ¬ (i < 2 ^ d) := by rw [Nat.blt_eq, shiftLeft_one] at h; exact h
      have hsub : i - Nat.shiftLeft 1 d < 2 ^ d := by rw [shiftLeft_one]; rw [Nat.pow_succ] at hi; omega
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [buildTreeFn_get f d (idx + Nat.shiftLeft 1 d) (i - Nat.shiftLeft 1 d) hsub]
      congr 1; rw [shiftLeft_one]; omega

/-! ### Section 3: Exact 60-Comparator `Sort_16` Verified on All `2^16 = 65,536` Inputs -/

private def sort16Gates : List (Nat × Nat) := [
  (0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10), (0, 5), (1, 7),
  (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12), (0, 1), (2, 3), (4, 5), (6, 8),
  (7, 9), (10, 11), (12, 13), (14, 15), (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9),
  (12, 14), (13, 15), (1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14), (1, 4),
  (2, 6), (5, 8), (7, 10), (9, 13), (11, 14), (2, 4), (3, 6), (9, 12), (11, 13), (3, 5),
  (6, 8), (7, 9), (10, 12), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (6, 7), (8, 9)
]

private def repPow2 : Nat → Nat → Nat → Nat
  | 0, _, pat => pat
  | k + 1, len, pat =>
    let p := repPow2 k len pat
    eagerReduce (Nat.lor p (Nat.shiftLeft p (len * Nat.shiftLeft 1 k)))

private theorem testBit_two_pow_sub_one (n i : Nat) :
    Nat.testBit ((Nat.shiftLeft 1 n) - 1) i = decide (i < n) := by
  rw [shiftLeft_one]
  exact Nat.testBit_two_pow_sub_one n i

private theorem testBit_repPow2 (len pat : Nat) (hpat : ∀ y, len ≤ y → Nat.testBit pat y = false) :
    ∀ (k x : Nat),
      Nat.testBit (repPow2 k len pat) x = if x < len * 2 ^ k then Nat.testBit pat (x % len) else false
  | 0, x => by
    unfold repPow2
    have hmul : len * 2 ^ 0 = len := Nat.mul_one len
    rw [hmul]
    by_cases h : x < len
    · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]
    · have hge : len ≤ x := by omega
      simp only [h, ↓reduceIte, hpat x hge]
  | k + 1, x => by
    unfold repPow2; dsimp only
    change Nat.testBit (Nat.lor (repPow2 k len pat) (Nat.shiftLeft (repPow2 k len pat) (len * Nat.shiftLeft 1 k))) x = _
    rw [testBit_bor, testBit_shl, shiftLeft_one]
    have ih1 := testBit_repPow2 len pat hpat k x
    have ih2 := testBit_repPow2 len pat hpat k (x - len * 2 ^ k)
    rw [ih1, ih2]
    have hpow : len * 2 ^ (k + 1) = 2 * (len * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (len * 2 ^ k) 2]
    by_cases h1 : x < len * 2 ^ k
    · have h2 : x < len * 2 ^ (k + 1) := by omega
      have hge : ¬ (len * 2 ^ k ≤ x) := by omega
      simp [h1, h2, hge]
    · by_cases h2 : x < len * 2 ^ (k + 1)
      · have hge : len * 2 ^ k ≤ x := by omega
        have hsub : x - len * 2 ^ k < len * 2 ^ k := by omega
        have hmod : (x - len * 2 ^ k) % len = x % len := by
          have hadd : x = (x - len * 2 ^ k) + len * 2 ^ k := by omega
          have h1 : x % len = ((x - len * 2 ^ k) + len * 2 ^ k) % len := congrArg (· % len) hadd
          rw [h1, Nat.add_mul_mod_self_left]
        simp [h1, h2, hge, hsub, hmod]
      · have hge : len * 2 ^ k ≤ x := by omega
        have hsub : ¬ (x - len * 2 ^ k < len * 2 ^ k) := by omega
        simp [h1, h2, hge, hsub]

private def initMask16 (w : Nat) : Nat :=
  let half := Nat.shiftLeft 1 w
  let pat := eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 half) - 1) half)
  repPow2 (15 - w) (2 * half) pat

private theorem testBit_initMask16 (w x : Nat) (hw : w < 16) (hx : x < 65536) :
    Nat.testBit (initMask16 w) x = Nat.testBit x w := by
  unfold initMask16; dsimp only
  have hhalf : Nat.shiftLeft 1 w = 2 ^ w := shiftLeft_one w
  have hpat_tb : ∀ y, Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (2 ^ w)) - 1) (2 ^ w)) y =
      decide (2 ^ w ≤ y ∧ y < 2 * 2 ^ w) := by
    intro y; rw [testBit_shl, testBit_two_pow_sub_one]
    by_cases h1 : 2 ^ w ≤ y
    · by_cases h2 : y < 2 * 2 ^ w
      · have hsub : y - 2 ^ w < 2 ^ w := by omega
        simp [h1, h2, hsub]
      · have hsub : ¬ (y - 2 ^ w < 2 ^ w) := by omega
        simp [h1, h2, hsub]
    · simp [h1]
  have hpat_hi : ∀ y, 2 * Nat.shiftLeft 1 w ≤ y →
      Nat.testBit (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 (Nat.shiftLeft 1 w)) - 1) (Nat.shiftLeft 1 w))) y = false := by
    intro y hy
    change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (Nat.shiftLeft 1 w)) - 1) (Nat.shiftLeft 1 w)) y = false
    rw [hhalf] at hy ⊢; rw [hpat_tb]; simp; omega
  rw [testBit_repPow2 (2 * Nat.shiftLeft 1 w) _ hpat_hi (15 - w) x]
  have htot : 2 * Nat.shiftLeft 1 w * 2 ^ (15 - w) = 65536 := by
    rw [hhalf, Nat.mul_comm 2 (2 ^ w), ← Nat.pow_succ, ← Nat.pow_add,
        show w + 1 + (15 - w) = 16 by omega]
  rw [htot]; simp only [hx, ↓reduceIte]
  change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (Nat.shiftLeft 1 w)) - 1) (Nat.shiftLeft 1 w)) (x % (2 * Nat.shiftLeft 1 w)) = _
  rw [hhalf, hpat_tb]
  have hmod_lt : x % (2 * 2 ^ w) < 2 * 2 ^ w := Nat.mod_lt x (by have := Nat.two_pow_pos w; omega)
  simp only [hmod_lt, and_true]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : (x / 2 ^ w) % 2 = 1 ↔ 2 ^ w ≤ x % (2 * 2 ^ w) := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hq := Nat.div_add_mod x (2 * 2 ^ w)
    have h1 : x / 2 ^ w = 2 * (x / (2 * 2 ^ w)) + (x % (2 * 2 ^ w)) / 2 ^ w := by
      have hsplit : x = 2 ^ w * (2 * (x / (2 * 2 ^ w))) + x % (2 * 2 ^ w) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ w) 2]; exact hq.symm
      have h1 : x / 2 ^ w = (2 ^ w * (2 * (x / (2 * 2 ^ w))) + x % (2 * 2 ^ w)) / 2 ^ w := congrArg (· / 2 ^ w) hsplit
      rw [h1, Nat.mul_add_div hpos]
    rw [h1, Nat.mul_add_mod]
    have hlt2 : (x % (2 * 2 ^ w)) / 2 ^ w < 2 := Nat.div_lt_of_lt_mul (by omega)
    rw [Nat.mod_eq_of_lt hlt2]
    constructor
    · intro heq
      have hdm := Nat.div_add_mod (x % (2 * 2 ^ w)) (2 ^ w)
      rw [heq, Nat.mul_one] at hdm; omega
    · intro hge
      have hge1 : 1 ≤ (x % (2 * 2 ^ w)) / 2 ^ w := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
  by_cases h : (x / 2 ^ w) % 2 = 1
  · simp [h, hdiv.mp h]
  · have h2 : ¬ (2 ^ w ≤ x % (2 * 2 ^ w)) := fun hp => h (hdiv.mpr hp)
    simp [h, h2]

private def checkSort16 : Bool :=
  let t0 := buildTreeFn initMask16 4 0
  let t1 := applyGates 4 sort16Gates t0
  checkSortedTree 4 t1 15

set_option maxRecDepth 20000 in
private theorem checkSort16_eq_true : checkSort16 = true := rfl

private theorem sort16Gates_valid_gates : ∀ g ∈ sort16Gates, g.1 < g.2 ∧ g.2 < 16 := by
  have hall : sort16Gates.all (fun g => decide (g.1 < g.2) && decide (g.2 < 16)) = true := rfl
  intro g hg
  have h := List.all_eq_true.mp hall g hg
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

private theorem sort16Gates_length : sort16Gates.length = 60 := rfl

private def packBits16 (v : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packBits16 v k + if v k then 2 ^ k else 0

private theorem packBits16_lt (v : Nat → Bool) : ∀ k, packBits16 v k < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    unfold packBits16; have ih := packBits16_lt v k
    rw [Nat.pow_succ]; cases v k <;> simp <;> omega

private theorem testBit_packBits16 (v : Nat → Bool) :
    ∀ k w, w < k → Nat.testBit (packBits16 v k) w = v w
  | 0, _, hw => nomatch hw
  | k + 1, w, hw => by
    unfold packBits16
    have hlt := packBits16_lt v k
    have hbit : ∀ (a b : Nat), a < 2 ^ k →
        Nat.testBit (a + (if b = 1 then 2 ^ k else 0)) w =
          if w = k then decide (b = 1) else Nat.testBit a w := by
      intro a b ha
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte, decide_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        by_cases hwk : w = k
        · subst hwk
          simp only [↓reduceIte]
          have hdiv : (a + 2 ^ w) / 2 ^ w = 1 := by
            have h1 : a + 2 ^ w = 2 ^ w * 1 + a := by omega
            rw [h1, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt ha]
          rw [hdiv]; rfl
        · simp only [hwk, ↓reduceIte]
          have hpow : 2 ^ k = 2 ^ w * (2 * 2 ^ (k - w - 1)) := by
            rw [Nat.mul_comm 2 (2 ^ (k - w - 1)), ← Nat.pow_succ, ← Nat.pow_add,
                show w + (k - w - 1 + 1) = k by omega]
          rw [hpow, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.mul_add_mod]
      · simp only [hb, ↓reduceIte, Nat.add_zero, decide_false]
        by_cases hwk : w = k
        · subst hwk; simp [Nat.testBit_lt_two_pow ha]
        · simp [hwk]
    by_cases hvk : v k = true
    · have h1 := hbit (packBits16 v k) 1 hlt
      simp only [hvk, ↓reduceIte] at h1 ⊢
      rw [h1]
      by_cases hwk : w = k
      · subst hwk; simp [hvk]
      · simp [hwk, testBit_packBits16 v k w (by omega)]
    · have hvkf : v k = false := by cases h : v k <;> simp_all
      have h1 := hbit (packBits16 v k) 0 hlt
      simp only [hvkf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
      by_cases hwk : w = k
      · rw [hwk, hvkf]; simpa [hwk] using h1
      · exact testBit_packBits16 v k w (by omega)

private theorem sort16_isSortingNet : IsSortingNet 16 sort16Gates := by
  refine ⟨sort16Gates_valid_gates, fun v => ?_⟩
  let x := packBits16 v 16
  have hx : x < 65536 := by simpa using packBits16_lt v 16
  let t0 := buildTreeFn initMask16 4 0
  have ht0 : Tree.full 4 t0 := buildTreeFn_full initMask16 4 0
  have hinit : ∀ w, w < 16 → Nat.testBit (Tree.get 4 t0 w) x = v w := by
    intro w hw
    rw [buildTreeFn_get initMask16 4 0 w hw, Nat.zero_add,
        testBit_initMask16 w x hw hx, testBit_packBits16 v 16 w hw]
  have hev := testBit_applyGates 4 sort16Gates sort16Gates_valid_gates t0 ht0 v x hinit
  have hsort := isSorted_of_checkSortedTree 4 (applyGates 4 sort16Gates t0) x checkSort16_eq_true
  intro i j hij hj hi
  rw [← hev j hj]
  rw [← hev i (Nat.lt_of_le_of_lt hij hj)] at hi
  exact hsort i j hij hj hi

/-! ### Section 4: Exact 221-Comparator `M_8^{C_8}(8)` Verified on All `12,870` `8 × 8` Young Diagrams -/

private def m8YoungGates : List (Nat × Nat) := [
  (7, 35), (28, 56), (14, 42), (21, 49), (20, 48), (7, 21), (3, 17), (23, 51), (10, 24), (14, 28),
  (39, 53), (4, 32), (42, 56), (11, 25), (30, 58), (15, 43), (2, 16), (6, 34), (18, 32), (47, 61),
  (35, 49), (12, 40), (44, 56), (23, 49), (31, 59), (26, 40), (13, 41), (29, 57), (9, 16), (30, 44),
  (3, 10), (12, 24), (22, 50), (31, 45), (38, 52), (6, 20), (31, 43), (38, 50), (27, 41), (34, 48),
  (14, 26), (46, 60), (30, 42), (44, 56), (15, 29), (26, 40), (5, 33), (28, 40), (19, 33), (30, 40),
  (20, 32), (7, 33), (6, 20), (36, 48), (23, 37), (22, 36), (47, 54), (23, 35), (29, 41), (31, 57),
  (46, 58), (21, 33), (5, 17), (53, 60), (36, 48), (46, 56), (23, 33), (6, 18), (39, 51), (21, 28),
  (22, 34), (4, 16), (7, 19), (19, 26), (38, 48), (13, 25), (31, 41), (33, 40), (23, 30), (22, 32),
  (55, 62), (15, 29), (47, 59), (45, 52), (1, 8), (37, 49), (15, 27), (35, 42), (15, 25), (27, 34),
  (5, 12), (39, 49), (49, 56), (43, 57), (14, 24), (39, 46), (43, 50), (51, 58), (31, 38), (29, 36),
  (39, 43), (7, 17), (45, 57), (46, 50), (37, 44), (6, 16), (25, 32), (15, 22), (41, 48), (17, 24),
  (11, 18), (47, 57), (13, 20), (22, 26), (45, 49), (6, 10), (7, 14), (52, 56), (20, 24), (23, 27),
  (12, 16), (7, 11), (29, 33), (44, 48), (11, 16), (37, 41), (30, 34), (21, 25), (45, 46), (49, 50),
  (31, 35), (13, 17), (14, 18), (47, 51), (36, 40), (2, 8), (15, 19), (55, 59), (28, 32), (27, 32),
  (43, 48), (13, 14), (31, 36), (30, 32), (54, 58), (47, 52), (29, 30), (5, 9), (11, 13), (30, 32),
  (46, 48), (25, 26), (17, 18), (27, 29), (38, 42), (15, 20), (7, 10), (33, 34), (13, 16), (58, 60),
  (18, 20), (15, 18), (39, 44), (31, 34), (43, 45), (34, 36), (35, 40), (21, 22), (41, 42), (37, 38),
  (53, 57), (21, 24), (4, 8), (19, 24), (35, 37), (23, 26), (22, 24), (42, 44), (45, 46), (19, 21),
  (23, 28), (39, 42), (47, 49), (53, 56), (3, 5), (54, 56), (3, 4), (10, 12), (37, 40), (55, 58),
  (5, 8), (59, 61), (43, 44), (51, 53), (35, 36), (38, 40), (31, 33), (11, 12), (19, 20), (39, 41),
  (59, 60), (49, 50), (50, 52), (55, 57), (7, 9), (39, 40), (6, 8), (15, 17), (7, 8), (9, 10),
  (23, 25), (53, 54), (31, 32), (51, 52), (55, 56), (26, 28), (27, 28), (14, 16), (23, 24), (15, 16),
  (47, 48)
]

private def listGetD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n

private def zipOrShift (sh : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => eagerReduce (Nat.lor x (Nat.shiftLeft y sh)) :: zipOrShift sh xs ys

private theorem zipOrShift_length (sh : Nat) :
    ∀ (xs ys : List Nat), xs.length = ys.length → (zipOrShift sh xs ys).length = xs.length
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by simp [zipOrShift, zipOrShift_length sh xs ys (Nat.succ.inj h)]

private theorem listGetD_zipOrShift (sh : Nat) :
    ∀ (xs ys : List Nat) (i : Nat), i < xs.length → xs.length = ys.length →
      listGetD (zipOrShift sh xs ys) i = Nat.lor (listGetD xs i) (Nat.shiftLeft (listGetD ys i) sh)
  | [], _, _, hi, _ => nomatch hi
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: ys, i + 1, hi, hlen =>
    listGetD_zipOrShift sh xs ys i (Nat.lt_of_succ_lt_succ hi) (Nat.succ.inj hlen)

private def youngRowMasks (z cnt : Nat) : List Nat :=
  let allOnes := eagerReduce ((Nat.shiftLeft 1 cnt) - 1)
  (List.range 8).map fun c => if Nat.blt c z then 0 else allOnes

private theorem youngRowMasks_length (z cnt : Nat) : (youngRowMasks z cnt).length = 8 := by
  simp [youngRowMasks]

private theorem listGetD_map_range (n : Nat) (f : Nat → Nat) :
    ∀ i, i < n → listGetD ((List.range n).map f) i = f i := by
  induction n with
  | zero => intro _ hi; nomatch hi
  | succ m ih =>
    intro i hi
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have hgetApp : ∀ (a b : List Nat) (k : Nat),
        listGetD (a ++ b) k = if k < a.length then listGetD a k else listGetD b (k - a.length) := by
      intro a b; induction a with
      | nil => intro k; simp
      | cons x xs ihx =>
        intro k; cases k with
        | zero => simp [listGetD]
        | succ k' => simp [listGetD, ihx k']
    rw [hgetApp]; simp only [List.length_map, List.length_range]
    by_cases him : i < m
    · simp [him, ih i him]
    · have : i = m := by omega
      subst this; simp [listGetD]

private theorem listGetD_append (a b : List Nat) (k : Nat) :
    listGetD (a ++ b) k = if k < a.length then listGetD a k else listGetD b (k - a.length) := by
  induction a generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp [listGetD]
    | succ k' => simp [listGetD, ih k']

private def concatBlock (b1 b2 : Nat × List Nat) : Nat × List Nat :=
  (eagerReduce (b1.1 + b2.1), zipOrShift b1.1 b1.2 b2.2)

private def young8NextScan : Nat → (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | _, _, [] => []
  | z, acc, (cnt, tail) :: rest =>
    let cur := (cnt, youngRowMasks z cnt ++ tail)
    let nextAcc := if Nat.beq z 0 then cur else concatBlock acc cur
    nextAcc :: young8NextScan (z + 1) nextAcc rest

private def young8Next (prev : List (Nat × List Nat)) : List (Nat × List Nat) :=
  young8NextScan 0 (0, []) prev

private def young8Iter : Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, layer => layer
  | r + 1, layer => young8Iter r (young8Next layer)

private theorem young8Iter_succ (r : Nat) (layer : List (Nat × List Nat)) :
    young8Iter (r + 1) layer = young8Next (young8Iter r layer) := by
  induction r generalizing layer with
  | zero => rfl
  | succ r' ih => exact ih (young8Next layer)

private def young8Layers (r : Nat) : List (Nat × List Nat) :=
  young8Iter r ((List.range 9).map fun _ => (1, []))

private def young8Masks : List Nat :=
  match (young8Layers 8)[8]? with
  | some (_, ms) => ms
  | none => []

private def m8InitTree : Tree Nat :=
  let ms := eagerReduce young8Masks
  buildTreeFn (fun i => listGetD ms i) 6 0

private def checkM8Young : Bool :=
  checkSortedTree 6 (applyGates 6 m8YoungGates m8InitTree) 63

set_option maxRecDepth 20000 in
private theorem checkM8Young_eq_true : checkM8Young = true := rfl

set_option maxRecDepth 4000 in
private theorem m8YoungGates_valid_gates : ∀ g ∈ m8YoungGates, g.1 < g.2 ∧ g.2 < 64 := by
  have hall : m8YoungGates.all (fun g => decide (g.1 < g.2) && decide (g.2 < 64)) = true := rfl
  intro g hg
  have h := List.all_eq_true.mp hall g hg
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

set_option maxRecDepth 4000 in
private theorem m8YoungGates_length : m8YoungGates.length = 221 := rfl

/-- Completeness invariant for `young8Layers r`: for every `maxZ ≤ 8`, entry `maxZ` has
    `ms.length = 8 * r`, all masks zero at indices `≥ cnt`, and contains every non-increasing
    `r`-row profile `zs` bounded by `maxZ`. -/
private def Young8Inv (r : Nat) (layer : List (Nat × List Nat)) : Prop :=
  layer.length = 9 ∧
  ∀ maxZ, maxZ ≤ 8 →
    ∃ blk, layer[maxZ]? = some blk ∧
      blk.2.length = 8 * r ∧
      (∀ w, w < 8 * r → ∀ idx, blk.1 ≤ idx → Nat.testBit (listGetD blk.2 w) idx = false) ∧
      ∀ (zs : Nat → Nat),
        (∀ i, i < r → zs i ≤ maxZ) →
        (∀ i j, i ≤ j → j < r → zs j ≤ zs i) →
        ∃ idx, idx < blk.1 ∧
          ∀ row col, row < r → col < 8 →
            Nat.testBit (listGetD blk.2 (8 * row + col)) idx = decide (zs row ≤ col)

private theorem young8Layers_inv : ∀ r, Young8Inv r (young8Layers r)
  | 0 => by
    refine ⟨by simp [young8Layers, young8Iter], fun maxZ hm => ?_⟩
    have hm9 : maxZ < 9 := by omega
    refine ⟨(1, []), by simp [young8Layers, young8Iter, hm9], rfl, ?_, ?_⟩
    · intro _ hw _ _; nomatch hw
    · intro _ _ _; exact ⟨0, Nat.zero_lt_one, fun _ _ hr _ => nomatch hr⟩
  | r + 1 => by
    have ih := young8Layers_inv r
    change Young8Inv (r + 1) (young8Iter (r + 1) ((List.range 9).map fun _ => (1, [])))
    rw [young8Iter_succ]
    change Young8Inv (r + 1) (young8Next (young8Layers r))
    unfold young8Next
    have hstep : ∀ z (blk : Nat × List Nat), z ≤ 8 → (young8Layers r)[z]? = some blk →
        let cur := (blk.1, youngRowMasks z blk.1 ++ blk.2)
        cur.2.length = 8 * (r + 1) ∧
        (∀ w, w < 8 * (r + 1) → ∀ idx, cur.1 ≤ idx → Nat.testBit (listGetD cur.2 w) idx = false) ∧
        ∀ (zs : Nat → Nat), zs 0 = z →
          (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
          ∃ idx, idx < cur.1 ∧
            ∀ row col, row < r + 1 → col < 8 →
              Nat.testBit (listGetD cur.2 (8 * row + col)) idx = decide (zs row ≤ col) := by
      intro z blk hz hget
      rcases ih.2 z hz with ⟨blk', hget', hlen, hhi, hcomp⟩
      rw [hget] at hget'; cases hget'
      dsimp only
      refine ⟨by simp [youngRowMasks_length, hlen]; omega, ?_, ?_⟩
      · intro w hw idx hidx
        rw [listGetD_append, youngRowMasks_length]
        by_cases hw8 : w < 8
        · simp only [hw8, ↓reduceIte, youngRowMasks]
          rw [listGetD_map_range 8 _ w hw8]
          by_cases hlt : w < z
          · have hblt : Nat.blt w z = true := Nat.blt_eq.mpr hlt
            simp [hblt]
          · have hblt : Nat.blt w z = false := by
              cases h : Nat.blt w z
              · rfl
              · exact absurd (Nat.blt_eq.mp h) hlt
            simp only [hblt, Bool.false_eq_true, ↓reduceIte]
            change Nat.testBit ((Nat.shiftLeft 1 blk.1) - 1) idx = false
            rw [testBit_two_pow_sub_one]; simp; omega
        · simp only [hw8, ↓reduceIte]
          exact hhi (w - 8) (by omega) idx hidx
      · intro zs hz0 hmono
        have htail_le : ∀ i, i < r → zs (i + 1) ≤ z := fun i hi => by
          rw [← hz0]; exact hmono 0 (i + 1) (Nat.zero_le _) (by omega)
        have htail_mono : ∀ i j, i ≤ j → j < r → zs (j + 1) ≤ zs (i + 1) :=
          fun i j hij hj => hmono (i + 1) (j + 1) (Nat.succ_le_succ hij) (by omega)
        rcases hcomp (fun i => zs (i + 1)) htail_le htail_mono with ⟨idx, hidx, hbits⟩
        refine ⟨idx, hidx, fun row col hrow hcol => ?_⟩
        rw [listGetD_append, youngRowMasks_length]
        cases row with
        | zero =>
          rw [show 8 * 0 + col = col by omega]
          simp only [hcol, ↓reduceIte, youngRowMasks]
          rw [listGetD_map_range 8 _ col hcol, hz0]
          by_cases hlt : col < z
          · have hblt : Nat.blt col z = true := Nat.blt_eq.mpr hlt
            have hge : ¬ (z ≤ col) := by omega
            simp [hblt, hge]
          · have hblt : Nat.blt col z = false := by
              cases h : Nat.blt col z
              · rfl
              · exact absurd (Nat.blt_eq.mp h) hlt
            have hge : z ≤ col := by omega
            simp only [hblt, Bool.false_eq_true, ↓reduceIte, hge, decide_true]
            change Nat.testBit ((Nat.shiftLeft 1 blk.1) - 1) idx = true
            rw [testBit_two_pow_sub_one]; simp [hidx]
        | succ row' =>
          have hw8 : ¬ (8 * (row' + 1) + col < 8) := by omega
          simp only [hw8, ↓reduceIte]
          rw [show 8 * (row' + 1) + col - 8 = 8 * row' + col by omega]
          exact hbits row' col (by omega) hcol
    -- Helper for `concatBlock`
    have hcat : ∀ (a b : Nat × List Nat) (ma : Nat),
        a.2.length = 8 * (r + 1) → b.2.length = 8 * (r + 1) →
        (∀ w, w < 8 * (r + 1) → ∀ idx, a.1 ≤ idx → Nat.testBit (listGetD a.2 w) idx = false) →
        (∀ w, w < 8 * (r + 1) → ∀ idx, b.1 ≤ idx → Nat.testBit (listGetD b.2 w) idx = false) →
        (∀ (zs : Nat → Nat), (∀ i, i < r + 1 → zs i ≤ ma) → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
          ∃ idx, idx < a.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD a.2 (8 * row + col)) idx = decide (zs row ≤ col)) →
        (∀ (zs : Nat → Nat), zs 0 = ma + 1 → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
          ∃ idx, idx < b.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD b.2 (8 * row + col)) idx = decide (zs row ≤ col)) →
        let c := concatBlock a b
        c.2.length = 8 * (r + 1) ∧
        (∀ w, w < 8 * (r + 1) → ∀ idx, c.1 ≤ idx → Nat.testBit (listGetD c.2 w) idx = false) ∧
        (∀ (zs : Nat → Nat), (∀ i, i < r + 1 → zs i ≤ ma + 1) → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
          ∃ idx, idx < c.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD c.2 (8 * row + col)) idx = decide (zs row ≤ col)) := by
      intro a b ma ha_len hb_len ha_hi hb_hi ha_comp hb_comp
      dsimp only [concatBlock]
      refine ⟨by rw [zipOrShift_length a.1 a.2 b.2 (by omega), ha_len], ?_, ?_⟩
      · intro w hw idx hidx
        change a.1 + b.1 ≤ idx at hidx
        rw [listGetD_zipOrShift a.1 a.2 b.2 w (by omega) (by omega),
            testBit_bor, testBit_shl]
        have h1 : Nat.testBit (listGetD a.2 w) idx = false := ha_hi w hw idx (by omega)
        have h2 : Nat.testBit (listGetD b.2 w) (idx - a.1) = false := hb_hi w hw (idx - a.1) (by omega)
        simp [h1, h2]
      · intro zs hle hmono
        by_cases hz0 : zs 0 ≤ ma
        · have hle' : ∀ i, i < r + 1 → zs i ≤ ma := fun i hi =>
            Nat.le_trans (hmono 0 i (Nat.zero_le _) hi) hz0
          rcases ha_comp zs hle' hmono with ⟨idx, hidx, hbits⟩
          refine ⟨idx, by change idx < a.1 + b.1; omega, fun row col hrow hcol => ?_⟩
          rw [listGetD_zipOrShift a.1 a.2 b.2 (8 * row + col) (by omega) (by omega),
              testBit_bor, testBit_shl]
          have hlt : ¬ (a.1 ≤ idx) := by omega
          simp [hlt, hbits row col hrow hcol]
        · have hz0eq : zs 0 = ma + 1 := by have := hle 0 (Nat.zero_lt_succ r); omega
          rcases hb_comp zs hz0eq hmono with ⟨idx, hidx, hbits⟩
          refine ⟨a.1 + idx, by change a.1 + idx < a.1 + b.1; omega, fun row col hrow hcol => ?_⟩
          rw [listGetD_zipOrShift a.1 a.2 b.2 (8 * row + col) (by omega) (by omega),
              testBit_bor, testBit_shl]
          have h1 : Nat.testBit (listGetD a.2 (8 * row + col)) (a.1 + idx) = false :=
            ha_hi (8 * row + col) (by omega) (a.1 + idx) (by omega)
          have hge : a.1 ≤ a.1 + idx := by omega
          have hsub : a.1 + idx - a.1 = idx := by omega
          simp [h1, hge, hsub, hbits row col hrow hcol]
    -- Induction on the suffix `xs` of `young8Layers r` starting at index `z`
    have hscan : ∀ (xs : List (Nat × List Nat)) (z : Nat) (acc : Nat × List Nat),
        z + xs.length = 9 →
        (∀ j, j < xs.length → xs[j]? = (young8Layers r)[z + j]?) →
        (0 < z →
          acc.2.length = 8 * (r + 1) ∧
          (∀ w, w < 8 * (r + 1) → ∀ idx, acc.1 ≤ idx → Nat.testBit (listGetD acc.2 w) idx = false) ∧
          (∀ (zs : Nat → Nat), (∀ i, i < r + 1 → zs i ≤ z - 1) → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
            ∃ idx, idx < acc.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD acc.2 (8 * row + col)) idx = decide (zs row ≤ col))) →
        (young8NextScan z acc xs).length = xs.length ∧
        ∀ j, j < xs.length →
          ∃ blk, (young8NextScan z acc xs)[j]? = some blk ∧
            blk.2.length = 8 * (r + 1) ∧
            (∀ w, w < 8 * (r + 1) → ∀ idx, blk.1 ≤ idx → Nat.testBit (listGetD blk.2 w) idx = false) ∧
            (∀ (zs : Nat → Nat), (∀ i, i < r + 1 → zs i ≤ z + j) → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
              ∃ idx, idx < blk.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD blk.2 (8 * row + col)) idx = decide (zs row ≤ col)) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _; exact ⟨rfl, fun _ hj => nomatch hj⟩
      | cons head tail ihxs =>
        intro z acc hlen_eq hxs hacc
        rcases head with ⟨cnt, tms⟩
        unfold young8NextScan
        dsimp only
        have hhead_eq : (young8Layers r)[z]? = some (cnt, tms) := by
          have h0 := hxs 0 (by simp)
          simpa using h0.symm
        have hz8 : z ≤ 8 := by simp at hlen_eq; omega
        have hcur := hstep z (cnt, tms) hz8 hhead_eq
        let cur := (cnt, youngRowMasks z cnt ++ tms)
        let nextAcc := if Nat.beq z 0 then cur else concatBlock acc cur
        have hnext : nextAcc.2.length = 8 * (r + 1) ∧
            (∀ w, w < 8 * (r + 1) → ∀ idx, nextAcc.1 ≤ idx → Nat.testBit (listGetD nextAcc.2 w) idx = false) ∧
            (∀ (zs : Nat → Nat), (∀ i, i < r + 1 → zs i ≤ z) → (∀ i j, i ≤ j → j < r + 1 → zs j ≤ zs i) →
              ∃ idx, idx < nextAcc.1 ∧ ∀ row col, row < r + 1 → col < 8 → Nat.testBit (listGetD nextAcc.2 (8 * row + col)) idx = decide (zs row ≤ col)) := by
          by_cases hz0 : z = 0
          · subst hz0
            simp only [nextAcc, Nat.beq_refl, ↓reduceIte]
            refine ⟨hcur.1, hcur.2.1, fun zs hle hmono => ?_⟩
            have hzs0 : zs 0 = 0 := by have := hle 0 (Nat.zero_lt_succ r); omega
            exact hcur.2.2 zs hzs0 hmono
          · have hbeq : Nat.beq z 0 = false := by
              cases h : Nat.beq z 0
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true h) hz0
            simp only [nextAcc, hbeq, Bool.false_eq_true, ↓reduceIte]
            have ha := hacc (by omega)
            have hma : z - 1 + 1 = z := by omega
            have hcat_res := hcat acc cur (z - 1) ha.1 hcur.1 ha.2.1 hcur.2.1 ha.2.2
              (fun zs hzs0 => hcur.2.2 zs (by omega))
            rw [hma] at hcat_res
            exact hcat_res
        have htail_xs : ∀ j, j < tail.length → tail[j]? = (young8Layers r)[z + 1 + j]? := by
          intro j hj
          have h := hxs (j + 1) (by simp; omega)
          have heq : z + (j + 1) = z + 1 + j := by omega
          simpa [heq] using h
        have hrec := ihxs (z + 1) nextAcc (by simp at hlen_eq; omega) htail_xs (fun _ => by
          have : z + 1 - 1 = z := by omega
          rw [this]; exact hnext)
        refine ⟨?_, fun j hj => ?_⟩
        · change (nextAcc :: young8NextScan (z + 1) nextAcc tail).length = tail.length + 1
          rw [List.length_cons, hrec.1]
        · cases j with
          | zero =>
            refine ⟨nextAcc, rfl, hnext.1, hnext.2.1, ?_⟩
            simpa using hnext.2.2
          | succ j' =>
            have hj' : j' < tail.length := by simp at hj; omega
            rcases hrec.2 j' hj' with ⟨blk, hget, h1, h2, h3⟩
            have hbound : z + (j' + 1) = z + 1 + j' := by omega
            refine ⟨blk, hget, h1, h2, ?_⟩
            rw [hbound]; exact h3
    have hres := hscan (young8Layers r) 0 (0, []) (by rw [ih.1]) (fun j _ => by simp) (fun h => nomatch h)
    refine ⟨by rw [hres.1, ih.1], fun maxZ hm => ?_⟩
    simpa using hres.2 maxZ (by rw [ih.1]; omega)

private theorem m8Young_sorts_young8 (M : Nat → Nat → Bool) (hY : PeriodicMerge.IsYoungDiagram 8 8 M) :
    IsSorted 64 (applyCEs m8YoungGates (fun w => M (w / 8) (w % 8))) := by
  have hinv := young8Layers_inv 8
  rcases hinv.2 8 (Nat.le_refl 8) with ⟨blk, hget, hlen, _, hcomp⟩
  let zs (row : Nat) : Nat := countZeros 8 (M row)
  have hrow_sorted : ∀ row, row < 8 → IsSorted 8 (M row) := fun row hrow c1 c2 hc12 hc2 hm =>
    hY row row c1 c2 (Nat.le_refl row) hrow hc12 hc2 hm
  have hrow_eq : ∀ row col, row < 8 → col < 8 → M row col = decide (zs row ≤ col) :=
    fun row col hrow hcol => isSorted_iff_decide_countZeros 8 (M row) (hrow_sorted row hrow) col hcol
  have hzs_le : ∀ row, row < 8 → zs row ≤ 8 := fun row _ => countZeros_le 8 (M row)
  have hzs_mono : ∀ r1 r2, r1 ≤ r2 → r2 < 8 → zs r2 ≤ zs r1 := by
    intro r1 r2 hr12 hr2
    unfold zs countZeros
    -- sumRange monotonicity: M r1 c = true -> M r2 c = true, so (M r2 c = false) -> (M r1 c = false)
    have hpt : ∀ c, c < 8 → (if M r2 c = false then 1 else 0) ≤ (if M r1 c = false then 1 else 0) := by
      intro c hc
      by_cases h1 : M r1 c = true
      · have h2 := hY r1 r2 c c hr12 hr2 (Nat.le_refl c) hc h1
        simp [h1, h2]
      · have h1f : M r1 c = false := by cases h : M r1 c <;> simp_all
        cases M r2 c <;> simp [h1f]
    have hsm : ∀ k, k ≤ 8 →
        PeriodicMerge.sumRange (fun c => if M r2 c = false then 1 else 0) k ≤
        PeriodicMerge.sumRange (fun c => if M r1 c = false then 1 else 0) k := by
      intro k hk; induction k with
      | zero => exact Nat.le_refl 0
      | succ k' ihk =>
        simp only [PeriodicMerge.sumRange]
        exact Nat.add_le_add (ihk (by omega)) (hpt k' (by omega))
    exact hsm 8 (Nat.le_refl 8)
  rcases hcomp zs hzs_le hzs_mono with ⟨idx, _, hbits⟩
  have hms : young8Masks = blk.2 := by unfold young8Masks; rw [hget]
  have ht0 : Tree.full 6 m8InitTree := buildTreeFn_full _ 6 0
  have hinit : ∀ w, w < 64 → Nat.testBit (Tree.get 6 m8InitTree w) idx = M (w / 8) (w % 8) := by
    intro w hw
    unfold m8InitTree
    dsimp only
    rw [buildTreeFn_get _ 6 0 w hw, Nat.zero_add, eagerReduce_eq, hms,
        hrow_eq (w / 8) (w % 8) (by omega) (by omega)]
    have hwdecomp : 8 * (w / 8) + w % 8 = w := by omega
    have h := hbits (w / 8) (w % 8) (by omega) (by omega)
    rwa [hwdecomp] at h
  have hev := testBit_applyGates 6 m8YoungGates m8YoungGates_valid_gates m8InitTree ht0 (fun w => M (w / 8) (w % 8)) idx hinit
  have hsort := isSorted_of_checkSortedTree 6 (applyGates 6 m8YoungGates m8InitTree) idx checkM8Young_eq_true
  intro i j hij hj hi
  rw [← hev j hj]
  rw [← hev i (Nat.lt_of_le_of_lt hij hj)] at hi
  exact hsort i j hij hj hi

/-! ### Section 5: Exact 835-Comparator `Young4_16x16_835` Verified on All `24,968` Reachable `16 × 16` Tuples -/

private def young4Gates : List (Nat × Nat) := [
  (13, 14), (21, 22), (23, 52), (37, 38), (11, 40), (25, 26), (19, 48), (33, 34), (3, 32), (17, 18),
  (15, 44), (29, 30), (5, 6), (9, 10), (27, 41), (42, 56), (31, 45), (46, 60), (35, 49), (50, 64),
  (1, 2), (39, 53), (54, 68), (58, 72), (43, 57), (47, 61), (62, 76), (55, 69), (70, 84), (66, 80),
  (51, 65), (95, 109), (91, 105), (87, 101), (83, 97), (106, 120), (102, 116), (98, 112), (94, 108), (79, 93),
  (107, 121), (103, 117), (99, 113), (110, 124), (59, 73), (74, 88), (71, 85), (67, 81), (63, 77), (86, 100),
  (82, 96), (78, 92), (111, 125), (75, 89), (90, 104), (119, 133), (123, 137), (127, 141), (118, 132), (115, 129),
  (114, 128), (122, 136), (126, 140), (241, 242), (233, 234), (203, 232), (217, 218), (215, 244), (229, 230), (207, 236),
  (221, 222), (223, 252), (237, 238), (211, 240), (225, 226), (249, 250), (245, 246), (214, 228), (199, 213), (210, 224),
  (195, 209), (206, 220), (191, 205), (253, 254), (202, 216), (187, 201), (183, 197), (198, 212), (194, 208), (179, 193),
  (186, 200), (171, 185), (175, 189), (190, 204), (146, 160), (150, 164), (154, 168), (158, 172), (135, 149), (139, 153),
  (143, 157), (147, 161), (162, 176), (134, 148), (138, 152), (142, 156), (131, 145), (182, 196), (167, 181), (170, 184),
  (174, 188), (178, 192), (155, 169), (159, 173), (163, 177), (130, 144), (166, 180), (151, 165), (7, 13), (38, 52),
  (23, 37), (11, 25), (19, 33), (18, 32), (3, 17), (15, 29), (14, 28), (6, 12), (10, 24), (26, 40),
  (30, 44), (27, 42), (34, 48), (31, 46), (35, 41), (50, 56), (2, 16), (39, 45), (54, 60), (58, 64),
  (43, 49), (47, 53), (62, 68), (55, 61), (70, 76), (66, 72), (51, 57), (95, 101), (106, 112), (102, 108),
  (91, 97), (87, 93), (118, 124), (107, 113), (103, 109), (59, 65), (74, 80), (71, 77), (67, 73), (63, 69),
  (86, 92), (82, 88), (78, 84), (119, 125), (115, 121), (111, 117), (99, 105), (83, 89), (79, 85), (75, 81),
  (114, 120), (110, 116), (98, 104), (94, 100), (90, 96), (127, 133), (123, 129), (122, 128), (126, 132), (242, 248),
  (203, 217), (218, 232), (230, 244), (222, 236), (223, 237), (238, 252), (226, 240), (227, 241), (243, 249), (231, 245),
  (215, 229), (211, 225), (213, 228), (207, 221), (209, 224), (214, 220), (199, 205), (239, 253), (210, 216), (195, 201),
  (191, 197), (206, 212), (202, 208), (187, 193), (194, 200), (179, 185), (183, 189), (198, 204), (154, 160), (143, 149),
  (147, 153), (158, 164), (162, 168), (131, 137), (142, 148), (146, 152), (190, 196), (175, 181), (178, 184), (182, 188),
  (186, 192), (163, 169), (167, 173), (171, 177), (130, 136), (134, 140), (138, 144), (150, 156), (166, 172), (170, 176),
  (174, 180), (135, 141), (139, 145), (151, 157), (155, 161), (159, 165), (13, 36), (19, 32), (15, 28), (7, 12),
  (11, 17), (27, 40), (31, 44), (42, 48), (35, 50), (3, 16), (46, 52), (2, 4), (54, 56), (39, 41),
  (45, 58), (43, 60), (47, 49), (62, 64), (55, 72), (57, 70), (106, 108), (95, 97), (91, 93), (107, 124),
  (109, 122), (71, 73), (67, 69), (63, 65), (86, 88), (82, 84), (78, 80), (61, 76), (59, 74), (51, 53),
  (66, 68), (123, 125), (119, 121), (115, 117), (111, 113), (103, 105), (99, 101), (87, 89), (83, 85), (79, 81),
  (75, 77), (118, 120), (114, 116), (110, 112), (102, 104), (98, 100), (94, 96), (90, 92), (126, 128), (127, 129),
  (219, 242), (223, 236), (227, 240), (243, 248), (238, 244), (215, 228), (211, 224), (207, 213), (205, 220), (239, 252),
  (203, 209), (251, 253), (199, 201), (214, 216), (197, 210), (195, 212), (206, 208), (191, 193), (183, 200), (185, 198),
  (147, 149), (158, 160), (162, 164), (131, 148), (133, 146), (182, 184), (186, 188), (190, 192), (167, 169), (171, 173),
  (175, 177), (179, 194), (181, 196), (202, 204), (187, 189), (130, 132), (134, 136), (138, 140), (142, 144), (150, 152),
  (154, 156), (166, 168), (170, 172), (174, 176), (178, 180), (135, 137), (139, 141), (143, 145), (151, 153), (155, 157),
  (159, 161), (163, 165), (22, 36), (19, 25), (12, 20), (11, 24), (13, 21), (26, 32), (27, 33), (34, 40),
  (38, 44), (31, 37), (35, 42), (10, 16), (46, 48), (3, 9), (39, 54), (50, 52), (43, 45), (41, 56),
  (47, 62), (70, 72), (55, 57), (49, 64), (93, 108), (122, 124), (107, 109), (69, 84), (65, 80), (73, 88),
  (74, 76), (59, 61), (58, 60), (53, 68), (51, 66), (111, 126), (105, 120), (103, 118), (101, 116), (99, 114),
  (97, 112), (95, 110), (91, 106), (89, 104), (87, 102), (85, 100), (83, 98), (81, 96), (79, 94), (77, 92),
  (75, 90), (71, 86), (67, 82), (63, 78), (119, 134), (117, 132), (115, 130), (113, 128), (121, 136), (123, 138),
  (125, 140), (127, 142), (219, 233), (230, 236), (235, 243), (231, 244), (234, 242), (223, 229), (222, 228), (215, 221),
  (211, 217), (218, 224), (213, 220), (239, 245), (207, 209), (246, 252), (201, 216), (203, 205), (210, 212), (199, 214),
  (193, 208), (183, 185), (198, 200), (191, 206), (147, 162), (131, 133), (146, 148), (171, 186), (175, 190), (167, 182),
  (179, 181), (194, 196), (195, 197), (187, 202), (189, 204), (129, 144), (135, 150), (137, 152), (139, 154), (141, 156),
  (143, 158), (145, 160), (149, 164), (151, 166), (153, 168), (155, 170), (157, 172), (159, 174), (161, 176), (163, 178),
  (165, 180), (169, 184), (173, 188), (177, 192), (23, 36), (17, 24), (15, 21), (13, 20), (27, 32), (22, 28),
  (37, 38), (31, 34), (35, 40), (10, 12), (11, 16), (3, 5), (7, 9), (42, 44), (39, 46), (43, 50),
  (45, 52), (41, 48), (47, 54), (49, 56), (73, 80), (69, 76), (59, 66), (57, 64), (55, 62), (51, 58),
  (53, 60), (119, 126), (117, 124), (115, 122), (113, 120), (111, 118), (109, 116), (107, 114), (105, 112), (103, 110),
  (101, 108), (99, 106), (97, 104), (95, 102), (93, 100), (91, 98), (89, 96), (87, 94), (85, 92), (83, 90),
  (81, 88), (79, 86), (77, 84), (75, 82), (71, 78), (67, 74), (65, 72), (63, 70), (61, 68), (123, 130),
  (121, 128), (125, 132), (127, 134), (219, 232), (231, 238), (234, 240), (235, 242), (223, 228), (227, 233), (217, 218),
  (221, 224), (215, 220), (243, 245), (239, 244), (250, 252), (246, 248), (211, 213), (209, 216), (205, 212), (203, 210),
  (207, 214), (201, 208), (199, 206), (175, 182), (179, 186), (189, 196), (191, 198), (193, 200), (197, 204), (195, 202),
  (129, 136), (131, 138), (133, 140), (135, 142), (137, 144), (139, 146), (141, 148), (143, 150), (145, 152), (147, 154),
  (149, 156), (151, 158), (153, 160), (155, 162), (157, 164), (159, 166), (161, 168), (163, 170), (165, 172), (167, 174),
  (169, 176), (171, 178), (173, 180), (177, 184), (181, 188), (183, 190), (185, 192), (187, 194), (18, 24), (14, 20),
  (23, 29), (30, 36), (26, 28), (19, 22), (35, 37), (38, 40), (11, 13), (3, 4), (9, 10), (39, 42),
  (45, 48), (43, 46), (41, 44), (47, 50), (49, 52), (73, 76), (51, 54), (59, 62), (57, 60), (53, 56),
  (123, 126), (121, 124), (119, 122), (117, 120), (115, 118), (113, 116), (111, 114), (109, 112), (107, 110), (105, 108),
  (103, 106), (101, 104), (99, 102), (97, 100), (95, 98), (93, 96), (91, 94), (89, 92), (87, 90), (85, 88),
  (83, 86), (81, 84), (79, 82), (77, 80), (75, 78), (71, 74), (69, 72), (67, 70), (65, 68), (63, 66),
  (61, 64), (55, 58), (125, 128), (127, 130), (231, 237), (235, 241), (226, 232), (219, 225), (227, 229), (233, 236),
  (218, 220), (215, 217), (242, 244), (251, 252), (245, 246), (213, 216), (207, 210), (209, 212), (211, 214), (205, 208),
  (203, 206), (179, 182), (201, 204), (193, 196), (195, 198), (199, 202), (129, 132), (131, 134), (133, 136), (135, 138),
  (137, 140), (139, 142), (141, 144), (143, 146), (145, 148), (147, 150), (149, 152), (151, 154), (153, 156), (155, 158),
  (157, 160), (159, 162), (161, 164), (163, 166), (165, 168), (167, 170), (169, 172), (171, 174), (173, 176), (175, 178),
  (177, 180), (181, 184), (183, 186), (185, 188), (187, 190), (189, 192), (191, 194), (197, 200), (21, 24), (15, 20),
  (29, 30), (23, 25), (33, 36), (37, 38), (14, 16), (11, 12), (4, 8), (39, 40), (45, 46), (43, 44),
  (47, 48), (59, 60), (53, 54), (125, 126), (123, 124), (121, 122), (119, 120), (117, 118), (115, 116), (113, 114),
  (111, 112), (109, 110), (107, 108), (105, 106), (103, 104), (101, 102), (99, 100), (97, 98), (95, 96), (93, 94),
  (91, 92), (89, 90), (87, 88), (85, 86), (83, 84), (81, 82), (79, 80), (77, 78), (75, 76), (73, 74),
  (71, 72), (69, 70), (67, 68), (65, 66), (63, 64), (61, 62), (57, 58), (55, 56), (51, 52), (49, 50),
  (41, 42), (127, 128), (231, 234), (235, 240), (225, 226), (230, 232), (219, 222), (217, 218), (239, 241), (243, 244),
  (247, 251), (215, 216), (209, 210), (211, 212), (207, 208), (195, 196), (201, 202), (129, 130), (131, 132), (133, 134),
  (135, 136), (137, 138), (139, 140), (141, 142), (143, 144), (145, 146), (147, 148), (149, 150), (151, 152), (153, 154),
  (155, 156), (157, 158), (159, 160), (161, 162), (163, 164), (165, 166), (167, 168), (169, 170), (171, 172), (173, 174),
  (175, 176), (177, 178), (179, 180), (181, 182), (183, 184), (185, 186), (187, 188), (189, 190), (191, 192), (193, 194),
  (197, 198), (199, 200), (203, 204), (205, 206), (213, 214), (30, 32), (27, 29), (25, 28), (23, 26), (18, 20),
  (15, 17), (34, 36), (31, 33), (22, 24), (19, 21), (13, 14), (5, 8), (223, 225), (226, 228), (227, 230),
  (229, 232), (235, 237), (238, 240), (219, 221), (222, 224), (231, 233), (234, 236), (241, 242), (247, 250), (29, 30),
  (25, 26), (17, 18), (33, 34), (21, 22), (35, 36), (15, 16), (19, 20), (31, 32), (23, 24), (27, 28),
  (6, 8), (225, 226), (229, 230), (237, 238), (221, 222), (233, 234), (219, 220), (239, 240), (235, 236), (223, 224),
  (231, 232), (227, 228), (247, 249), (7, 8), (247, 248)
]

private def dpIdx (z00 d01 d10 d11 : Nat) : Nat :=
  ((z00 * 9 + d01) * 9 + d10) * 17 + d11

private theorem dpIdx_add (a1 b1 c1 d1 a2 b2 c2 d2 : Nat) :
    dpIdx (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) = dpIdx a1 b1 c1 d1 + dpIdx a2 b2 c2 d2 := by
  unfold dpIdx; omega

private def pairShift (a b : Nat) : Nat :=
  let d00 := (a + 1) / 2
  let dd01 := a % 2
  let dd10 := d00 - (b + 1) / 2
  let dd11 := d00 - b / 2
  dpIdx d00 dd01 dd10 dd11

private def suffixOrRev : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, acc =>
    let acc' := eagerReduce (Nat.lor x acc)
    acc' :: suffixOrRev xs acc'

private def suffixOr (dp : List Nat) : List Nat := (suffixOrRev dp.reverse 0).reverse

private def computeBucket (suff : List Nat) (b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let a := b + k
    let term := eagerReduce (Nat.shiftLeft (listGetD suff a) (pairShift a b))
    computeBucket suff b k (eagerReduce (Nat.lor acc term))

private def dpStep (dp : List Nat) : List Nat :=
  let suff := suffixOr dp
  (List.range 17).map fun b => computeBucket suff b (17 - b) 0

private def runDp : Nat → List Nat → List Nat
  | 0, dp => dp
  | k + 1, dp => runDp k (dpStep dp)

private theorem runDp_succ (k : Nat) (dp : List Nat) :
    runDp (k + 1) dp = dpStep (runDp k dp) := by
  induction k generalizing dp with
  | zero => rfl
  | succ k' ih => exact ih (dpStep dp)

private def initDp : List Nat := (List.range 16).map (fun _ => 0) ++ [1]

private def reachMask : Nat :=
  (runDp 8 initDp).foldl (fun acc x => eagerReduce (Nat.lor acc x)) 0

private def rep3 (stride pat : Nat) : Nat :=
  let a := eagerReduce (Nat.lor pat (Nat.shiftLeft pat stride))
  eagerReduce (Nat.lor a (Nat.shiftLeft pat (2 * stride)))

private def rep9 (stride pat : Nat) : Nat := rep3 (3 * stride) (rep3 stride pat)
private def rep81 (stride pat : Nat) : Nat := rep9 (9 * stride) (rep9 stride pat)

private def q1Tbl : List Nat :=
  (List.range 9).map fun lo =>
    eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 153)) - 1) (lo * 153))

private def q2Tbl : List Nat :=
  (List.range 9).map fun lo =>
    rep9 153 (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17)))

private def q3Tbl : List Nat :=
  (List.range 17).map fun lo =>
    rep81 17 (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo))

private def mkExtra (tbl : List Nat) (maxD : Nat) : Nat :=
  (List.range maxD).foldl (fun acc d =>
    eagerReduce (Nat.lor acc (Nat.shiftLeft (listGetD tbl (d + 1)) (d * 1377)))) 0

private def extraQ1 : Nat := mkExtra q1Tbl 8
private def extraQ2 : Nat := mkExtra q2Tbl 8
private def extraQ3 : Nat := mkExtra q3Tbl 16

private def wireMaskRaw (e1 e2 e3 t q : Nat) : Nat :=
  let sh := (t + 1) * 1377
  let base := eagerReduce ((Nat.shiftLeft 1 sh) - 1)
  if q == 0 then base
  else if q == 1 then eagerReduce (Nat.lor base (Nat.shiftLeft e1 sh))
  else if q == 2 then eagerReduce (Nat.lor base (Nat.shiftLeft e2 sh))
  else eagerReduce (Nat.lor base (Nat.shiftLeft e3 sh))

private def y4InitMask (rm e1 e2 e3 w : Nat) : Nat :=
  eagerReduce (Nat.land rm (wireMaskRaw e1 e2 e3 (w / 4) (w % 4)))

private theorem y4InitMask_eq (rm e1 e2 e3 w : Nat) :
    y4InitMask rm e1 e2 e3 w = Nat.land rm (wireMaskRaw e1 e2 e3 (w / 4) (w % 4)) := rfl

private def y4InitTree : Tree Nat :=
  let rm := eagerReduce reachMask
  let e1 := eagerReduce extraQ1
  let e2 := eagerReduce extraQ2
  let e3 := eagerReduce extraQ3
  buildTreeFn (y4InitMask rm e1 e2 e3) 8 0

private def checkY4Full : Bool :=
  checkSortedTree 8 (applyGates 8 young4Gates y4InitTree) 255

set_option maxRecDepth 20000 in
private theorem checkY4Full_eq_true : checkY4Full = true := rfl

set_option maxRecDepth 4000 in
private theorem young4Gates_valid_gates : ∀ g ∈ young4Gates, g.1 < g.2 ∧ g.2 < 256 := by
  have hall : young4Gates.all (fun g => decide (g.1 < g.2) && decide (g.2 < 256)) = true := rfl
  intro g hg
  have h := List.all_eq_true.mp hall g hg
  simpa [Bool.and_eq_true, decide_eq_true_eq] using h

set_option maxRecDepth 4000 in
private theorem young4Gates_length : young4Gates.length = 835 := rfl

-- Helper lemmas for `suffixOr`, `computeBucket`, `foldl lor`, and `wireMaskRaw`

private theorem testBit_foldl_lor (xs : List Nat) (init idx : Nat) :
    Nat.testBit (xs.foldl (fun acc x => eagerReduce (Nat.lor acc x)) init) idx = true ↔
      Nat.testBit init idx = true ∨ ∃ x ∈ xs, Nat.testBit x idx = true := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    change (Nat.testBit (Nat.lor init a) idx = true ∨ _) ↔ _
    rw [testBit_bor, Bool.or_eq_true]
    constructor
    · rintro ((h1 | h2) | ⟨x, hx, htb⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, Or.inl rfl, h2⟩
      · exact Or.inr ⟨x, Or.inr hx, htb⟩
    · rintro (h1 | ⟨x, rfl | hx, htb⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr htb)
      · exact Or.inr ⟨x, hx, htb⟩

private theorem listGetD_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    listGetD xs i = xs[i] := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

private theorem suffixOrRev_length (xs : List Nat) (acc : Nat) :
    (suffixOrRev xs acc).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => simp [suffixOrRev, ih]

private theorem testBit_suffixOrRev (xs : List Nat) (acc idx : Nat) :
    ∀ k, k < xs.length →
      (Nat.testBit (listGetD (suffixOrRev xs acc) k) idx = true ↔
        Nat.testBit acc idx = true ∨ ∃ j, j ≤ k ∧ Nat.testBit (listGetD xs j) idx = true) := by
  induction xs generalizing acc with
  | nil => intro _ hk; nomatch hk
  | cons x rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [suffixOrRev, listGetD]
      change Nat.testBit (Nat.lor x acc) idx = true ↔ _
      rw [testBit_bor, Bool.or_eq_true]
      constructor
      · rintro (h1 | h2)
        · exact Or.inr ⟨0, Nat.le_refl 0, h1⟩
        · exact Or.inl h2
      · rintro (h | ⟨j, hj, htb⟩)
        · exact Or.inr h
        · have : j = 0 := by omega
          subst this; exact Or.inl htb
    | succ k' =>
      simp only [suffixOrRev, listGetD]
      rw [ih (eagerReduce (Nat.lor x acc)) k' (Nat.lt_of_succ_lt_succ hk)]
      change (Nat.testBit (Nat.lor x acc) idx = true ∨ _) ↔ _
      rw [testBit_bor, Bool.or_eq_true]
      constructor
      · rintro ((hx | ha) | ⟨j, hj, htb⟩)
        · exact Or.inr ⟨0, Nat.zero_le _, hx⟩
        · exact Or.inl ha
        · exact Or.inr ⟨j + 1, Nat.succ_le_succ hj, htb⟩
      · rintro (ha | ⟨j, hj, htb⟩)
        · exact Or.inl (Or.inr ha)
        · cases j with
          | zero => exact Or.inl (Or.inl htb)
          | succ j' => exact Or.inr ⟨j', Nat.le_of_succ_le_succ hj, htb⟩

private theorem testBit_suffixOr (dp : List Nat) (a j idx : Nat)
    (ha : a ≤ j) (hj : j < dp.length)
    (htb : Nat.testBit (listGetD dp j) idx = true) :
    Nat.testBit (listGetD (suffixOr dp) a) idx = true := by
  unfold suffixOr
  have hlen1 : (suffixOrRev dp.reverse 0).length = dp.length := by
    rw [suffixOrRev_length, List.length_reverse]
  have ha_lt : a < dp.length := Nat.lt_of_le_of_lt ha hj
  rw [listGetD_eq_getElem _ a (by rw [List.length_reverse, hlen1]; exact ha_lt),
      List.getElem_reverse (by rw [List.length_reverse, hlen1]; exact ha_lt),
      ← listGetD_eq_getElem _ ((suffixOrRev dp.reverse 0).length - 1 - a) (by rw [hlen1]; omega),
      hlen1]
  rw [testBit_suffixOrRev dp.reverse 0 idx (dp.length - 1 - a) (by rw [List.length_reverse]; omega)]
  refine Or.inr ⟨dp.length - 1 - j, by omega, ?_⟩
  rw [listGetD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
      List.getElem_reverse (by rw [List.length_reverse]; omega)]
  have hidx : dp.length - 1 - (dp.length - 1 - j) = j := by omega
  simpa [hidx, listGetD_eq_getElem dp j hj] using htb

private theorem testBit_computeBucket (suff : List Nat) (b : Nat) :
    ∀ (k acc a idx : Nat), b ≤ a → a < b + k →
      Nat.testBit (listGetD suff a) idx = true →
      Nat.testBit (computeBucket suff b k acc) (idx + pairShift a b) = true
  | 0, _, _, _, _, hlt, _ => by omega
  | k + 1, acc, a, idx, hba, hlt, htb => by
    unfold computeBucket; dsimp only
    by_cases heq : a = b + k
    · subst heq
      have hrec : ∀ (m acc0 x : Nat), Nat.testBit acc0 x = true → Nat.testBit (computeBucket suff b m acc0) x = true := by
        intro m; induction m with
        | zero => intro _ _ h; exact h
        | succ m' ihm =>
          intro acc0 x hx; unfold computeBucket; dsimp only
          apply ihm
          change Nat.testBit (Nat.lor acc0 _) x = true
          rw [testBit_bor, hx]; rfl
      apply hrec k
      change Nat.testBit (Nat.lor acc (Nat.shiftLeft (listGetD suff (b + k)) (pairShift (b + k) b))) (idx + pairShift (b + k) b) = true
      rw [testBit_bor, testBit_shl]
      have hge : pairShift (b + k) b ≤ idx + pairShift (b + k) b := by omega
      have hsub : idx + pairShift (b + k) b - pairShift (b + k) b = idx := by omega
      simp [hge, hsub, htb]
    · exact testBit_computeBucket suff b k _ a idx hba (by omega) htb

private theorem runDp_length : ∀ t, (runDp t initDp).length = 17
  | 0 => rfl
  | t + 1 => by rw [runDp_succ]; simp [dpStep]

private theorem testBit_reachMask_of_young16 (M : Nat → Nat → Bool)
    (hY : PeriodicMerge.IsYoungDiagram 16 16 M) :
    let z00 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j))
    let z01 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j + 1))
    let z10 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j))
    let z11 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j + 1))
    z00 ≤ 64 ∧ z01 ≤ z00 ∧ z00 ≤ z01 + 8 ∧ z10 ≤ z00 ∧ z00 ≤ z10 + 8 ∧
    z11 ≤ z00 ∧ z00 ≤ z11 + 16 ∧
    Nat.testBit reachMask (dpIdx z00 (z00 - z01) (z00 - z10) (z00 - z11)) = true := by
  -- Express quadrant row zero-counts from full row zero-counts `rc r = countZeros 16 (M r)`
  let rc (r : Nat) : Nat := countZeros 16 (M r)
  have hrc_le : ∀ r, r < 16 → rc r ≤ 16 := fun r _ => countZeros_le 16 (M r)
  have hrc_mono : ∀ r1 r2, r1 ≤ r2 → r2 < 16 → rc r2 ≤ rc r1 := by
    intro r1 r2 hr12 hr2; unfold rc countZeros
    have hpt : ∀ c, c < 16 → (if M r2 c = false then 1 else 0) ≤ (if M r1 c = false then 1 else 0) := by
      intro c hc; by_cases h1 : M r1 c = true
      · have h2 := hY r1 r2 c c hr12 hr2 (Nat.le_refl c) hc h1; simp [h1, h2]
      · have h1f : M r1 c = false := by cases h : M r1 c <;> simp_all
        cases M r2 c <;> simp [h1f]
    have hsm : ∀ k, k ≤ 16 →
        PeriodicMerge.sumRange (fun c => if M r2 c = false then 1 else 0) k ≤
        PeriodicMerge.sumRange (fun c => if M r1 c = false then 1 else 0) k := by
      intro k hk; induction k with
      | zero => exact Nat.le_refl 0
      | succ k' ihk => simp only [PeriodicMerge.sumRange]; exact Nat.add_le_add (ihk (by omega)) (hpt k' (by omega))
    exact hsm 16 (Nat.le_refl 16)
  have hrow_eq : ∀ r c, r < 16 → c < 16 → M r c = decide (rc r ≤ c) := fun r c hr hc =>
    isSorted_iff_decide_countZeros 16 (M r) (fun c1 c2 hc12 hc2 hm => hY r r c1 c2 (Nat.le_refl r) hr hc12 hc2 hm) c hc
  have hhalf_even : ∀ r, r < 16 →
      PeriodicMerge.countZeros1D 8 (fun j => M r (2 * j)) = (rc r + 1) / 2 := by
    intro r hr; unfold PeriodicMerge.countZeros1D
    have h1 : PeriodicMerge.sumRange (fun j => if M r (2 * j) = false then 1 else 0) 8 =
        PeriodicMerge.sumRange (fun j => if 2 * j < rc r then 1 else 0) 8 :=
      sumRange_congr_v fun j hj => by
        rw [hrow_eq r (2 * j) hr (by omega)]
        by_cases h : 2 * j < rc r
        · have h2 : ¬ (rc r ≤ 2 * j) := by omega
          simp [h, h2]
        · have h2 : rc r ≤ 2 * j := by omega
          simp [h, h2]
    rw [h1]
    have hrc := hrc_le r hr
    clear h1 hrow_eq hrc_mono hrc_le hY
    have hgen : ∀ k z, z ≤ 16 →
        PeriodicMerge.sumRange (fun j => if 2 * j < z then 1 else 0) k = min k ((z + 1) / 2) := by
      intro k; induction k with
      | zero => intro z _; simp [PeriodicMerge.sumRange]
      | succ k' ihk =>
        intro z hz; simp only [PeriodicMerge.sumRange, ihk z hz]
        by_cases h : 2 * k' < z <;> simp [h] <;> omega
    rw [hgen 8 (rc r) hrc]; omega
  have hhalf_odd : ∀ r, r < 16 →
      PeriodicMerge.countZeros1D 8 (fun j => M r (2 * j + 1)) = rc r / 2 := by
    intro r hr; unfold PeriodicMerge.countZeros1D
    have h1 : PeriodicMerge.sumRange (fun j => if M r (2 * j + 1) = false then 1 else 0) 8 =
        PeriodicMerge.sumRange (fun j => if 2 * j + 1 < rc r then 1 else 0) 8 :=
      sumRange_congr_v fun j hj => by
        rw [hrow_eq r (2 * j + 1) hr (by omega)]
        by_cases h : 2 * j + 1 < rc r
        · have h2 : ¬ (rc r ≤ 2 * j + 1) := by omega
          simp [h, h2]
        · have h2 : rc r ≤ 2 * j + 1 := by omega
          simp [h, h2]
    rw [h1]
    have hrc := hrc_le r hr
    clear h1 hrow_eq hrc_mono hrc_le hY
    have hgen : ∀ k z, z ≤ 16 →
        PeriodicMerge.sumRange (fun j => if 2 * j + 1 < z then 1 else 0) k = min k (z / 2) := by
      intro k; induction k with
      | zero => intro z _; simp [PeriodicMerge.sumRange]
      | succ k' ihk =>
        intro z hz; simp only [PeriodicMerge.sumRange, ihk z hz]
        by_cases h : 2 * k' + 1 < z <;> simp [h] <;> omega
    rw [hgen 8 (rc r) hrc]; omega
  -- Induction on t = 0..8 for DP reachability
  let Z00 (t : Nat) := PeriodicMerge.sumRange (fun i => (rc (2 * i) + 1) / 2) t
  let Z01 (t : Nat) := PeriodicMerge.sumRange (fun i => rc (2 * i) / 2) t
  let Z10 (t : Nat) := PeriodicMerge.sumRange (fun i => (rc (2 * i + 1) + 1) / 2) t
  let Z11 (t : Nat) := PeriodicMerge.sumRange (fun i => rc (2 * i + 1) / 2) t
  let lastB (t : Nat) := if t = 0 then 16 else rc (2 * (t - 1) + 1)
  have hdp : ∀ t, t ≤ 8 →
      Z00 t ≤ 8 * t ∧ Z01 t ≤ Z00 t ∧ Z00 t ≤ Z01 t + t ∧
      Z10 t ≤ Z00 t ∧ Z00 t ≤ Z10 t + 8 ∧
      Z11 t ≤ Z10 t ∧ Z10 t ≤ Z11 t + t ∧
      lastB t ≤ 16 ∧
      Nat.testBit (listGetD (runDp t initDp) (lastB t))
        (dpIdx (Z00 t) (Z00 t - Z01 t) (Z00 t - Z10 t) (Z00 t - Z11 t)) = true := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.zero_le 8,
        Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 16, ?_⟩
      simp only [Z00, Z01, Z10, Z11, PeriodicMerge.sumRange, lastB, dpIdx, runDp, initDp, ↓reduceIte]
      rfl
    | succ t' iht =>
      intro ht
      rcases iht (by omega) with ⟨h00, h01l, h01u, h10l, h10u, h11l, h11u, hlb, hbit⟩
      let a := rc (2 * t')
      let b := rc (2 * t' + 1)
      have ha_le : a ≤ lastB t' := by
        cases t' with
        | zero => exact hrc_le 0 (by omega)
        | succ s => exact hrc_mono (2 * s + 1) (2 * (s + 1)) (by omega) (by omega)
      have hb_le : b ≤ a := hrc_mono (2 * t') (2 * t' + 1) (by omega) (by omega)
      have ha16 : a ≤ 16 := Nat.le_trans ha_le hlb
      have hb16 : b ≤ 16 := Nat.le_trans hb_le ha16
      -- Bound Z00(t'+1) - Z10(t'+1) ≤ 8 directly via telescoping:
      -- Z10(t'+1) + (rc 0 + 1)/2 ≥ Z00(t'+1) because rc(2*i+1) ≥ rc(2*(i+1))!
      have htel : ∀ k, k ≤ 8 → Z00 k ≤ Z10 k + 8 := by
        intro k hk
        cases k with
        | zero => simp [Z00, Z10, PeriodicMerge.sumRange]
        | succ k' =>
          have hshift : PeriodicMerge.sumRange (fun i => (rc (2 * (i + 1)) + 1) / 2) k' ≤
              PeriodicMerge.sumRange (fun i => (rc (2 * i + 1) + 1) / 2) k' := by
            have hgen : ∀ n, n ≤ k' →
                PeriodicMerge.sumRange (fun i => (rc (2 * (i + 1)) + 1) / 2) n ≤
                PeriodicMerge.sumRange (fun i => (rc (2 * i + 1) + 1) / 2) n := by
              intro n hn; induction n with
              | zero => exact Nat.le_refl 0
              | succ m ihm =>
                simp only [PeriodicMerge.sumRange]
                have hm := hrc_mono (2 * m + 1) (2 * (m + 1)) (by omega) (by omega)
                exact Nat.add_le_add (ihm (by omega)) (Nat.div_le_div_right (Nat.add_le_add_right hm 1))
            exact hgen k' (Nat.le_refl k')
          have hsplit : ∀ (f : Nat → Nat) (n : Nat),
              PeriodicMerge.sumRange f (n + 1) = f 0 + PeriodicMerge.sumRange (fun i => f (i + 1)) n := by
            intro f n; induction n with
            | zero => simp [PeriodicMerge.sumRange]
            | succ m ihm =>
              have h1 : PeriodicMerge.sumRange f (m + 1 + 1) = PeriodicMerge.sumRange f (m + 1) + f (m + 1) := rfl
              have h2 : PeriodicMerge.sumRange (fun i => f (i + 1)) (m + 1) =
                  PeriodicMerge.sumRange (fun i => f (i + 1)) m + f (m + 1) := rfl
              rw [h1, h2, ihm]; omega
          have h0 : (rc 0 + 1) / 2 ≤ 8 := by have := hrc_le 0 (by omega); omega
          have h1 : Z00 (k' + 1) = (rc 0 + 1) / 2 + PeriodicMerge.sumRange (fun i => (rc (2 * (i + 1)) + 1) / 2) k' := by
            simpa [Z00] using hsplit (fun i => (rc (2 * i) + 1) / 2) k'
          have h2 : Z10 (k' + 1) = PeriodicMerge.sumRange (fun i => (rc (2 * i + 1) + 1) / 2) k' + (rc (2 * k' + 1) + 1) / 2 := rfl
          omega
      have ha_def : rc (2 * t') = a := rfl
      have hb_def : rc (2 * t' + 1) = b := rfl
      have h00' : Z00 (t' + 1) ≤ 8 * (t' + 1) := by
        simp only [Z00, PeriodicMerge.sumRange, ha_def] at h00 ⊢; omega
      have h01l' : Z01 (t' + 1) ≤ Z00 (t' + 1) := by
        simp only [Z00, Z01, PeriodicMerge.sumRange, ha_def] at h01l ⊢; omega
      have h01u' : Z00 (t' + 1) ≤ Z01 (t' + 1) + (t' + 1) := by
        simp only [Z00, Z01, PeriodicMerge.sumRange, ha_def] at h01u ⊢; omega
      have h10l' : Z10 (t' + 1) ≤ Z00 (t' + 1) := by
        simp only [Z00, Z10, PeriodicMerge.sumRange, ha_def, hb_def] at h10l ⊢; omega
      have h10u' : Z00 (t' + 1) ≤ Z10 (t' + 1) + 8 := htel (t' + 1) ht
      have h11l' : Z11 (t' + 1) ≤ Z10 (t' + 1) := by
        simp only [Z10, Z11, PeriodicMerge.sumRange, hb_def] at h11l ⊢; omega
      have h11u' : Z10 (t' + 1) ≤ Z11 (t' + 1) + (t' + 1) := by
        simp only [Z10, Z11, PeriodicMerge.sumRange, hb_def] at h11u ⊢; omega
      refine ⟨h00', h01l', h01u', h10l', h10u', h11l', h11u', hb16, ?_⟩
      -- Step DP bitset
      have hidx_eq : dpIdx (Z00 (t' + 1)) (Z00 (t' + 1) - Z01 (t' + 1))
          (Z00 (t' + 1) - Z10 (t' + 1)) (Z00 (t' + 1) - Z11 (t' + 1)) =
        dpIdx (Z00 t') (Z00 t' - Z01 t') (Z00 t' - Z10 t') (Z00 t' - Z11 t') + pairShift a b := by
        unfold pairShift
        rw [← dpIdx_add]
        congr 1 <;> simp only [Z00, Z01, Z10, Z11, PeriodicMerge.sumRange, ha_def, hb_def] at h01l h10l h11l ⊢ <;> omega
      have hlast_eq : lastB (t' + 1) = b := rfl
      rw [hlast_eq, hidx_eq, runDp_succ]
      unfold dpStep
      rw [listGetD_map_range 17 _ b (by omega)]
      have hsuff := testBit_suffixOr (runDp t' initDp) a (lastB t')
        (dpIdx (Z00 t') (Z00 t' - Z01 t') (Z00 t' - Z10 t') (Z00 t' - Z11 t'))
        ha_le (by rw [runDp_length]; omega) hbit
      exact testBit_computeBucket (suffixOr (runDp t' initDp)) b (17 - b) 0 a _ hb_le (by omega) hsuff
  -- Final assembly at t = 8
  rcases hdp 8 (Nat.le_refl 8) with ⟨h00, h01l, h01u, h10l, h10u, h11l, h11u, hlb, hbit⟩
  have hEq00 : PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j)) = Z00 8 :=
    sumRange_congr_v fun i hi => hhalf_even (2 * i) (by omega)
  have hEq01 : PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j + 1)) = Z01 8 :=
    sumRange_congr_v fun i hi => hhalf_odd (2 * i) (by omega)
  have hEq10 : PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j)) = Z10 8 :=
    sumRange_congr_v fun i hi => hhalf_even (2 * i + 1) (by omega)
  have hEq11 : PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j + 1)) = Z11 8 :=
    sumRange_congr_v fun i hi => hhalf_odd (2 * i + 1) (by omega)
  rw [hEq00, hEq01, hEq10, hEq11]
  refine ⟨h00, h01l, h01u, h10l, h10u, Nat.le_trans h11l h10l, by omega, ?_⟩
  unfold reachMask
  rw [testBit_foldl_lor]
  refine Or.inr ⟨listGetD (runDp 8 initDp) (lastB 8), ?_, hbit⟩
  rw [listGetD_eq_getElem _ _ (by rw [runDp_length]; omega)]
  exact List.getElem_mem _


-- Exact `Nat.testBit` specification for `rep3`, `rep9`, `rep81`, `q1Tbl`, `q2Tbl`, `q3Tbl`, `extraQ1/2/3`, `wireMaskRaw`

private theorem testBit_rep3 (stride pat x : Nat) (hpat : ∀ y, stride ≤ y → Nat.testBit pat y = false) :
    Nat.testBit (rep3 stride pat) x = if x < 3 * stride then Nat.testBit pat (x % stride) else false := by
  unfold rep3; dsimp only
  change Nat.testBit (Nat.lor (Nat.lor pat (Nat.shiftLeft pat stride)) (Nat.shiftLeft pat (2 * stride))) x = _
  rw [testBit_bor, testBit_bor, testBit_shl, testBit_shl]
  by_cases h1 : x < stride
  · have h2 : ¬ (stride ≤ x) := by omega
    have h3 : ¬ (2 * stride ≤ x) := by omega
    have h4 : x < 3 * stride := by omega
    simp [h2, h3, h4, Nat.mod_eq_of_lt h1]
  · by_cases h2 : x < 2 * stride
    · have hge1 : stride ≤ x := by omega
      have hge2 : ¬ (2 * stride ≤ x) := by omega
      have h4 : x < 3 * stride := by omega
      have hp0 : Nat.testBit pat x = false := hpat x hge1
      have hmod : (x - stride) % stride = x % stride := by
        have hx : x = (x - stride) + stride := by omega
        have h1 : x % stride = ((x - stride) + stride) % stride := congrArg (· % stride) hx
        rw [h1, Nat.add_mod_right]
      have hsub : x - stride < stride := by omega
      simp [hge1, hge2, h4, hp0, ← hmod, Nat.mod_eq_of_lt hsub]
    · by_cases h3 : x < 3 * stride
      · have hge1 : stride ≤ x := by omega
        have hge2 : 2 * stride ≤ x := by omega
        have hp0 : Nat.testBit pat x = false := hpat x hge1
        have hp1 : Nat.testBit pat (x - stride) = false := hpat (x - stride) (by omega)
        have hsub : x - 2 * stride < stride := by omega
        have hmod : (x - 2 * stride) % stride = x % stride := by
          have hx : x = (x - 2 * stride) + stride * 2 := by omega
          have h1 : x % stride = ((x - 2 * stride) + stride * 2) % stride := congrArg (· % stride) hx
          rw [h1, Nat.add_mul_mod_self_left]
        simp [hge1, hge2, h3, hp0, hp1, ← hmod, Nat.mod_eq_of_lt hsub]
      · have hge1 : stride ≤ x := by omega
        have hge2 : 2 * stride ≤ x := by omega
        have hp0 : Nat.testBit pat x = false := hpat x hge1
        have hp1 : Nat.testBit pat (x - stride) = false := hpat (x - stride) (by omega)
        have hp2 : Nat.testBit pat (x - 2 * stride) = false := hpat (x - 2 * stride) (by omega)
        simp [hge1, hge2, h3, hp0, hp1, hp2]

private theorem testBit_rep9 (stride pat x : Nat) (hs : 0 < stride)
    (hpat : ∀ y, stride ≤ y → Nat.testBit pat y = false) :
    Nat.testBit (rep9 stride pat) x = if x < 9 * stride then Nat.testBit pat (x % stride) else false := by
  unfold rep9
  have h3hi : ∀ y, 3 * stride ≤ y → Nat.testBit (rep3 stride pat) y = false := by
    intro y hy; rw [testBit_rep3 stride pat y hpat]; simp [show ¬ (y < 3 * stride) by omega]
  rw [testBit_rep3 (3 * stride) (rep3 stride pat) x h3hi]
  by_cases h9 : x < 9 * stride
  · have h9' : x < 3 * (3 * stride) := by omega
    simp only [h9, h9', ↓reduceIte]
    rw [testBit_rep3 stride pat (x % (3 * stride)) hpat]
    have hlt3 : x % (3 * stride) < 3 * stride := Nat.mod_lt x (by omega)
    simp only [hlt3, ↓reduceIte]
    congr 1
    exact Nat.mod_mul_left_mod x 3 stride
  · have h9' : ¬ (x < 3 * (3 * stride)) := by omega
    simp [h9, h9']

private theorem testBit_rep81 (stride pat x : Nat) (hs : 0 < stride)
    (hpat : ∀ y, stride ≤ y → Nat.testBit pat y = false) :
    Nat.testBit (rep81 stride pat) x = if x < 81 * stride then Nat.testBit pat (x % stride) else false := by
  unfold rep81
  have h9hi : ∀ y, 9 * stride ≤ y → Nat.testBit (rep9 stride pat) y = false := by
    intro y hy; rw [testBit_rep9 stride pat y hs hpat]; simp [show ¬ (y < 9 * stride) by omega]
  rw [testBit_rep9 (9 * stride) (rep9 stride pat) x (by omega) h9hi]
  by_cases h81 : x < 81 * stride
  · have h81' : x < 9 * (9 * stride) := by omega
    simp only [h81, h81', ↓reduceIte]
    rw [testBit_rep9 stride pat (x % (9 * stride)) hs hpat]
    have hlt9 : x % (9 * stride) < 9 * stride := Nat.mod_lt x (by omega)
    simp only [hlt9, ↓reduceIte]
    congr 1
    exact Nat.mod_mul_left_mod x 9 stride
  · have h81' : ¬ (x < 9 * (9 * stride)) := by omega
    simp [h81, h81']

private theorem testBit_q1Tbl (lo r : Nat) (hlo : lo < 9) (hr : r < 1377) :
    Nat.testBit (listGetD q1Tbl lo) r = decide (lo ≤ r / 153) := by
  unfold q1Tbl; rw [listGetD_map_range 9 _ lo hlo]
  change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 153)) - 1) (lo * 153)) r = _
  rw [testBit_shl, testBit_two_pow_sub_one]
  by_cases h : lo ≤ r / 153
  · have h1 : lo * 153 ≤ r := by omega
    have h2 : r - lo * 153 < (9 - lo) * 153 := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (lo * 153 ≤ r) := by omega
    simp [h, h1]

private theorem testBit_q2Tbl (lo r : Nat) (hlo : lo < 9) (hr : r < 1377) :
    Nat.testBit (listGetD q2Tbl lo) r = decide (lo ≤ (r % 153) / 17) := by
  unfold q2Tbl; rw [listGetD_map_range 9 _ lo hlo]
  have hhi : ∀ y, 153 ≤ y →
      Nat.testBit (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17))) y = false := by
    intro y hy
    change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17)) y = false
    rw [testBit_shl, testBit_two_pow_sub_one]
    by_cases h1 : lo * 17 ≤ y
    · have h2 : ¬ (y - lo * 17 < (9 - lo) * 17) := by omega
      simp [h1, h2]
    · simp [h1]
  rw [testBit_rep9 153 _ r (by omega) hhi]
  have hr9 : r < 9 * 153 := by omega
  simp only [hr9, ↓reduceIte]
  change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17)) (r % 153) = _
  rw [testBit_shl, testBit_two_pow_sub_one]
  have hmod : r % 153 < 153 := Nat.mod_lt r (by omega)
  by_cases h : lo ≤ (r % 153) / 17
  · have h1 : lo * 17 ≤ r % 153 := by omega
    have h2 : r % 153 - lo * 17 < (9 - lo) * 17 := by omega
    simp [h, h1, h2]
  · have h1 : ¬ (lo * 17 ≤ r % 153) := by omega
    simp [h, h1]

private theorem testBit_q3Tbl (lo r : Nat) (hlo : lo < 17) (hr : r < 1377) :
    Nat.testBit (listGetD q3Tbl lo) r = decide (lo ≤ r % 17) := by
  unfold q3Tbl; rw [listGetD_map_range 17 _ lo hlo]
  have hhi : ∀ y, 17 ≤ y →
      Nat.testBit (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo)) y = false := by
    intro y hy
    change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo) y = false
    rw [testBit_shl, testBit_two_pow_sub_one]
    by_cases h1 : lo ≤ y
    · have h2 : ¬ (y - lo < 17 - lo) := by omega
      simp [h1, h2]
    · simp [h1]
  rw [testBit_rep81 17 _ r (by omega) hhi]
  have hr81 : r < 81 * 17 := by omega
  simp only [hr81, ↓reduceIte]
  change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo) (r % 17) = _
  rw [testBit_shl, testBit_two_pow_sub_one]
  have hmod : r % 17 < 17 := Nat.mod_lt r (by omega)
  by_cases h : lo ≤ r % 17
  · have h2 : r % 17 - lo < 17 - lo := by omega
    simp [h, h2]
  · simp [h]

private theorem q1Tbl_hi (lo y : Nat) (hlo : lo < 9) (hy : 1377 ≤ y) :
    Nat.testBit (listGetD q1Tbl lo) y = false := by
  unfold q1Tbl; rw [listGetD_map_range 9 _ lo hlo]
  change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 153)) - 1) (lo * 153)) y = false
  rw [testBit_shl, testBit_two_pow_sub_one]
  by_cases h1 : lo * 153 ≤ y
  · have : ¬ (y - lo * 153 < (9 - lo) * 153) := by omega
    simp [h1, this]
  · simp [h1]

private theorem q2Tbl_hi (lo y : Nat) (hlo : lo < 9) (hy : 1377 ≤ y) :
    Nat.testBit (listGetD q2Tbl lo) y = false := by
  unfold q2Tbl; rw [listGetD_map_range 9 _ lo hlo]
  have hhi : ∀ z, 153 ≤ z →
      Nat.testBit (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17))) z = false := by
    intro z hz; change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 ((9 - lo) * 17)) - 1) (lo * 17)) z = false
    rw [testBit_shl, testBit_two_pow_sub_one]
    by_cases h1 : lo * 17 ≤ z
    · have h2 : ¬ (z - lo * 17 < (9 - lo) * 17) := by omega
      simp [h1, h2]
    · simp [h1]
  rw [testBit_rep9 153 _ y (by omega) hhi]; simp [show ¬ (y < 9 * 153) by omega]

private theorem q3Tbl_hi (lo y : Nat) (hlo : lo < 17) (hy : 1377 ≤ y) :
    Nat.testBit (listGetD q3Tbl lo) y = false := by
  unfold q3Tbl; rw [listGetD_map_range 17 _ lo hlo]
  have hhi : ∀ z, 17 ≤ z →
      Nat.testBit (eagerReduce (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo)) z = false := by
    intro z hz; change Nat.testBit (Nat.shiftLeft ((Nat.shiftLeft 1 (17 - lo)) - 1) lo) z = false
    rw [testBit_shl, testBit_two_pow_sub_one]
    by_cases h1 : lo ≤ z
    · have h2 : ¬ (z - lo < 17 - lo) := by omega
      simp [h1, h2]
    · simp [h1]
  rw [testBit_rep81 17 _ y (by omega) hhi]; simp [show ¬ (y < 81 * 17) by omega]

private theorem testBit_mkExtra (tbl : List Nat) (maxD : Nat)
    (hhi : ∀ d y, d < maxD → 1377 ≤ y → Nat.testBit (listGetD tbl (d + 1)) y = false)
    (k r : Nat) (hr : r < 1377) :
    Nat.testBit (mkExtra tbl maxD) (k * 1377 + r) =
      if k < maxD then Nat.testBit (listGetD tbl (k + 1)) r else false := by
  unfold mkExtra
  have hgen : ∀ (n init : Nat),
      (∀ d y, d < n → 1377 ≤ y → Nat.testBit (listGetD tbl (d + 1)) y = false) →
      Nat.testBit ((List.range n).foldl (fun acc d =>
        eagerReduce (Nat.lor acc (Nat.shiftLeft (listGetD tbl (d + 1)) (d * 1377)))) init) (k * 1377 + r) =
      (Nat.testBit init (k * 1377 + r) || if k < n then Nat.testBit (listGetD tbl (k + 1)) r else false) := by
    intro n
    induction n with
    | zero => intro init _; simp
    | succ m ihm =>
      intro init hhi_m
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change Nat.testBit (Nat.lor _ (Nat.shiftLeft (listGetD tbl (m + 1)) (m * 1377))) (k * 1377 + r) = _
      rw [testBit_bor, testBit_shl,
          ihm init (fun d y hd hy => hhi_m d y (by omega) hy)]
      by_cases hkm : k < m
      · have hkm1 : k < m + 1 := by omega
        have hlt : ¬ (m * 1377 ≤ k * 1377 + r) := by omega
        simp [hkm, hkm1, hlt]
      · by_cases hkeq : k = m
        · subst hkeq
          have hkm1 : k < k + 1 := Nat.lt_succ_self k
          have hge : k * 1377 ≤ k * 1377 + r := by omega
          have hsub : k * 1377 + r - k * 1377 = r := by omega
          simp [hkm, hkm1, hge, hsub]
        · have hkm1 : ¬ (k < m + 1) := by omega
          have hge : m * 1377 ≤ k * 1377 + r := by omega
          have hy : 1377 ≤ k * 1377 + r - m * 1377 := by omega
          have h0 := hhi_m m (k * 1377 + r - m * 1377) (Nat.lt_succ_self m) hy
          simp [hkm, hkm1, hge, h0]
  simpa using hgen maxD 0 hhi

private theorem testBit_wireMaskRaw (z00 d01 d10 d11 t q : Nat)
    (hd01 : d01 ≤ 8) (hd10 : d10 ≤ 8) (hd11 : d11 ≤ 16) (hq : q < 4) :
    Nat.testBit (wireMaskRaw extraQ1 extraQ2 extraQ3 t q) (dpIdx z00 d01 d10 d11) =
      if q = 0 then decide (z00 ≤ t)
      else if q = 1 then decide (z00 - d01 ≤ t)
      else if q = 2 then decide (z00 - d10 ≤ t)
      else decide (z00 - d11 ≤ t) := by
  let r := (d01 * 9 + d10) * 17 + d11
  have hr : r < 1377 := by omega
  have hidx : dpIdx z00 d01 d10 d11 = z00 * 1377 + r := by unfold dpIdx r; omega
  have hr_div153 : r / 153 = d01 := by unfold r; omega
  have hr_mod153_div17 : (r % 153) / 17 = d10 := by
    have : r % 153 = d10 * 17 + d11 := by
      have h1 : r = d01 * 153 + (d10 * 17 + d11) := by unfold r; omega
      rw [h1, Nat.mul_comm d01 153, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  have hr_mod17 : r % 17 = d11 := by
    have h1 : r = (d01 * 9 + d10) * 17 + d11 := by unfold r; omega
    rw [h1, Nat.mul_comm _ 17, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hidx]; unfold wireMaskRaw; dsimp only
  by_cases hq0 : q = 0
  · subst hq0; simp only [beq_self_eq_true, ↓reduceIte]
    change Nat.testBit ((Nat.shiftLeft 1 ((t + 1) * 1377)) - 1) (z00 * 1377 + r) = _
    rw [testBit_two_pow_sub_one]
    by_cases h : z00 ≤ t
    · have h2 : z00 * 1377 + r < (t + 1) * 1377 := by omega
      simp [h, h2]
    · have h2 : ¬ (z00 * 1377 + r < (t + 1) * 1377) := by omega
      simp [h, h2]
  · by_cases hq1 : q = 1
    · subst hq1; simp only [show (1 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      change Nat.testBit (Nat.lor ((Nat.shiftLeft 1 ((t + 1) * 1377)) - 1) (Nat.shiftLeft extraQ1 ((t + 1) * 1377))) (z00 * 1377 + r) = _
      rw [testBit_bor, testBit_two_pow_sub_one, testBit_shl]
      by_cases hle : z00 ≤ t
      · have hlt : z00 * 1377 + r < (t + 1) * 1377 := by omega
        have hsub : z00 - d01 ≤ t := by omega
        simp [hlt, hsub]
      · have hge : (t + 1) * 1377 ≤ z00 * 1377 + r := by omega
        have hlt : ¬ (z00 * 1377 + r < (t + 1) * 1377) := by omega
        have hdiff : z00 * 1377 + r - (t + 1) * 1377 = (z00 - (t + 1)) * 1377 + r := by omega
        simp only [hlt, decide_false, hge, decide_true, Bool.false_or, Bool.true_and, hdiff]
        unfold extraQ1
        rw [testBit_mkExtra q1Tbl 8 (fun d y hd hy => q1Tbl_hi (d + 1) y (by omega) hy) (z00 - (t + 1)) r hr]
        by_cases hk : z00 - (t + 1) < 8
        · simp only [hk, ↓reduceIte, testBit_q1Tbl (z00 - (t + 1) + 1) r (by omega) hr, hr_div153]
          by_cases hs : z00 - d01 ≤ t <;> simp [hs] <;> omega
        · have : ¬ (z00 - d01 ≤ t) := by omega
          simp [hk, this]
    · by_cases hq2 : q = 2
      · subst hq2
        simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        change Nat.testBit (Nat.lor ((Nat.shiftLeft 1 ((t + 1) * 1377)) - 1) (Nat.shiftLeft extraQ2 ((t + 1) * 1377))) (z00 * 1377 + r) = _
        rw [testBit_bor, testBit_two_pow_sub_one, testBit_shl]
        by_cases hle : z00 ≤ t
        · have hlt : z00 * 1377 + r < (t + 1) * 1377 := by omega
          have hsub : z00 - d10 ≤ t := by omega
          simp [hlt, hsub]
        · have hge : (t + 1) * 1377 ≤ z00 * 1377 + r := by omega
          have hlt : ¬ (z00 * 1377 + r < (t + 1) * 1377) := by omega
          have hdiff : z00 * 1377 + r - (t + 1) * 1377 = (z00 - (t + 1)) * 1377 + r := by omega
          simp only [hlt, decide_false, hge, decide_true, Bool.false_or, Bool.true_and, hdiff]
          unfold extraQ2
          rw [testBit_mkExtra q2Tbl 8 (fun d y hd hy => q2Tbl_hi (d + 1) y (by omega) hy) (z00 - (t + 1)) r hr]
          by_cases hk : z00 - (t + 1) < 8
          · simp only [hk, ↓reduceIte, testBit_q2Tbl (z00 - (t + 1) + 1) r (by omega) hr, hr_mod153_div17]
            by_cases hs : z00 - d10 ≤ t <;> simp [hs] <;> omega
          · have : ¬ (z00 - d10 ≤ t) := by omega
            simp [hk, this]
      · have hq3 : q = 3 := by omega
        subst hq3
        simp only [show (3 == 0) = false by rfl, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        change Nat.testBit (Nat.lor ((Nat.shiftLeft 1 ((t + 1) * 1377)) - 1) (Nat.shiftLeft extraQ3 ((t + 1) * 1377))) (z00 * 1377 + r) = _
        rw [testBit_bor, testBit_two_pow_sub_one, testBit_shl]
        by_cases hle : z00 ≤ t
        · have hlt : z00 * 1377 + r < (t + 1) * 1377 := by omega
          have hsub : z00 - d11 ≤ t := by omega
          simp [hlt, hsub]
        · have hge : (t + 1) * 1377 ≤ z00 * 1377 + r := by omega
          have hlt : ¬ (z00 * 1377 + r < (t + 1) * 1377) := by omega
          have hdiff : z00 * 1377 + r - (t + 1) * 1377 = (z00 - (t + 1)) * 1377 + r := by omega
          simp only [hlt, decide_false, hge, decide_true, Bool.false_or, Bool.true_and, hdiff]
          unfold extraQ3
          rw [testBit_mkExtra q3Tbl 16 (fun d y hd hy => q3Tbl_hi (d + 1) y (by omega) hy) (z00 - (t + 1)) r hr]
          by_cases hk : z00 - (t + 1) < 16
          · simp only [hk, ↓reduceIte, testBit_q3Tbl (z00 - (t + 1) + 1) r (by omega) hr, hr_mod17]
            by_cases hs : z00 - d11 ≤ t <;> simp [hs] <;> omega
          · have : ¬ (z00 - d11 ≤ t) := by omega
            simp [hk, this]

private theorem young4_sorts_young16 (M : Nat → Nat → Bool) (hY : PeriodicMerge.IsYoungDiagram 16 16 M)
    (v : Nat → Bool)
    (hv : ∀ w, w < 256 →
      let z00 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j))
      let z01 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j + 1))
      let z10 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j))
      let z11 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j + 1))
      v w = if w % 4 = 0 then decide (z00 ≤ w / 4)
            else if w % 4 = 1 then decide (z01 ≤ w / 4)
            else if w % 4 = 2 then decide (z10 ≤ w / 4)
            else decide (z11 ≤ w / 4)) :
    IsSorted 256 (applyCEs young4Gates v) := by
  have hreach := testBit_reachMask_of_young16 M hY
  dsimp only at hreach
  rcases hreach with ⟨h00, h01l, h01u, h10l, h10u, h11l, h11u, hrm⟩
  let z00 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j))
  let z01 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j + 1))
  let z10 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j))
  let z11 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j + 1))
  let idx := dpIdx z00 (z00 - z01) (z00 - z10) (z00 - z11)
  have ht0 : Tree.full 8 y4InitTree := buildTreeFn_full _ 8 0
  have hinit : ∀ w, w < 256 → Nat.testBit (Tree.get 8 y4InitTree w) idx = v w := by
    intro w hw
    unfold y4InitTree
    dsimp only
    rw [buildTreeFn_get _ 8 0 w hw, Nat.zero_add, y4InitMask_eq,
        eagerReduce_eq, eagerReduce_eq, eagerReduce_eq, eagerReduce_eq,
        testBit_band, hrm, Bool.true_and,
        testBit_wireMaskRaw z00 (z00 - z01) (z00 - z10) (z00 - z11) (w / 4) (w % 4)
          (by omega) (by omega) (by omega) (by omega),
        hv w hw]
    have hsub1 : z00 - (z00 - z01) = z01 := by omega
    have hsub2 : z00 - (z00 - z10) = z10 := by omega
    have hsub3 : z00 - (z00 - z11) = z11 := by omega
    rw [hsub1, hsub2, hsub3]
  have hev := testBit_applyGates 8 young4Gates young4Gates_valid_gates y4InitTree ht0 v idx hinit
  have hsort := isSorted_of_checkSortedTree 8 (applyGates 8 young4Gates y4InitTree) idx checkY4Full_eq_true
  intro i j hij hj hi
  rw [← hev j hj]
  rw [← hev i (Nat.lt_of_le_of_lt hij hj)] at hi
  exact hsort i j hij hj hi

/-! ### Section 6: `M_16(16) = 2,679` and `S(256) = 3,639` (Beating Van Voorhis 1974's `3,651`) -/

private def qsplit (r c : Nat) : Nat :=
  32 * (r / 2) + 4 * (c / 2) + 2 * (r % 2) + (c % 2)

private def colWire16 (c r : Nat) : Nat := qsplit r c

private theorem qsplit_lt (r c : Nat) (hr : r < 16) (hc : c < 16) : qsplit r c < 256 := by
  unfold qsplit; omega

private theorem qsplit_inj (r1 c1 r2 c2 : Nat) (hr1 : r1 < 16) (hc1 : c1 < 16)
    (hr2 : r2 < 16) (hc2 : c2 < 16) (h : qsplit r1 c1 = qsplit r2 c2) : r1 = r2 ∧ c1 = c2 := by
  unfold qsplit at h; omega

private theorem colWire16_bij : IsColBijection 16 colWire16 := by
  refine ⟨fun c r hc hr => qsplit_lt r c hr hc,
          fun c r1 r2 hc h12 hr2 => by unfold colWire16 qsplit; omega,
          fun c1 r1 c2 r2 hc1 hr1 hc2 hr2 h => by
            have := qsplit_inj r1 c1 r2 c2 hr1 hc1 hr2 hc2 h; exact ⟨this.2, this.1⟩,
          fun w hw => ?_⟩
  let q := w % 4
  let t := w / 4
  let pr := q / 2
  let pc := q % 2
  let rp := t / 8
  let cp := t % 8
  refine ⟨2 * cp + pc, 2 * rp + pr, by omega, by omega, ?_⟩
  unfold colWire16 qsplit; omega

private def quadWire (q t : Nat) : Nat := 4 * t + q

private def m16_16Gates : List (Nat × Nat) :=
  mapCopies 16 (fun r c => qsplit r c) sort16Gates ++
  mapCopies 4 quadWire m8YoungGates ++
  young4Gates

private theorem m16_16Gates_length : m16_16Gates.length = 2679 := by
  simp only [m16_16Gates, List.length_append, mapCopies_length, sort16Gates_length,
    m8YoungGates_length, young4Gates_length]

private theorem m16_16Gates_valid_gates : ∀ g ∈ m16_16Gates, g.1 < g.2 ∧ g.2 < 256 := by
  intro g hg
  simp only [m16_16Gates, List.mem_append] at hg
  rcases hg with (h1 | h2) | h3
  · rcases mapCopies_mem 16 _ sort16Gates g h1 with ⟨r, hr, p, hp, rfl⟩
    have hpv := sort16Gates_valid_gates p hp
    exact ⟨by unfold qsplit; omega, qsplit_lt r p.2 hr hpv.2⟩
  · rcases mapCopies_mem 4 quadWire m8YoungGates g h2 with ⟨q, hq, p, hp, rfl⟩
    have hpv := m8YoungGates_valid_gates p hp
    unfold quadWire; omega
  · exact young4Gates_valid_gates g h3

private theorem countZeros_eq_countZeros2D (M : Nat → Nat → Bool) :
    countZeros 64 (fun t => M (t / 8) (t % 8)) = PeriodicMerge.countZeros2D 8 8 M := by
  unfold countZeros PeriodicMerge.countZeros2D PeriodicMerge.countZeros1D
  have hgen : ∀ r, r ≤ 8 →
      PeriodicMerge.sumRange (fun t => if M (t / 8) (t % 8) = false then 1 else 0) (8 * r) =
      PeriodicMerge.sumRange (fun row => PeriodicMerge.sumRange (fun col => if M row col = false then 1 else 0) 8) r := by
    intro r hr; induction r with
    | zero => rfl
    | succ r' ihr =>
      rw [show 8 * (r' + 1) = 8 * r' + 8 by omega]
      have hsplit : ∀ (f : Nat → Nat) (a b : Nat),
          PeriodicMerge.sumRange f (a + b) = PeriodicMerge.sumRange f a + PeriodicMerge.sumRange (fun j => f (a + j)) b := by
        intro f a b; induction b with
        | zero => simp [PeriodicMerge.sumRange]
        | succ b' ihb => rw [← Nat.add_assoc]; simp only [PeriodicMerge.sumRange, ihb]; omega
      rw [hsplit, ihr (by omega)]
      have houter : PeriodicMerge.sumRange (fun row => PeriodicMerge.sumRange (fun col => if M row col = false then 1 else 0) 8) (r' + 1) =
          PeriodicMerge.sumRange (fun row => PeriodicMerge.sumRange (fun col => if M row col = false then 1 else 0) 8) r' +
          PeriodicMerge.sumRange (fun col => if M r' col = false then 1 else 0) 8 := rfl
      rw [houter]
      congr 1
      refine sumRange_congr_v fun col hcol => ?_
      have hd : (8 * r' + col) / 8 = r' := by omega
      have hm : (8 * r' + col) % 8 = col := by omega
      simp [hd, hm]
  exact hgen 8 (Nat.le_refl 8)

private theorem m16_16_isMerger16 : IsMerger16 16 colWire16 m16_16Gates := by
  refine ⟨colWire16_bij, m16_16Gates_valid_gates, fun v hcols => ?_⟩
  unfold m16_16Gates
  rw [applyCEs_append, applyCEs_append]
  let v1 := applyCEs (mapCopies 16 (fun r c => qsplit r c) sort16Gates) v
  let v2 := applyCEs (mapCopies 4 quadWire m8YoungGates) v1
  have hrow_inj : ∀ r1 c1 r2 c2, r1 < 16 → c1 < 16 → r2 < 16 → c2 < 16 →
      qsplit r1 c1 = qsplit r2 c2 → r1 = r2 ∧ c1 = c2 := qsplit_inj
  have hv1_row : ∀ r c, r < 16 → c < 16 → v1 (qsplit r c) = applyCEs sort16Gates (fun j => v (qsplit r j)) c :=
    (applyCEs_mapCopies 16 16 qsplit hrow_inj sort16Gates
      (fun g hg => ⟨Nat.lt_trans (sort16Gates_valid_gates g hg).1 (sort16Gates_valid_gates g hg).2,
                    (sort16Gates_valid_gates g hg).2⟩) v).1
  let M (r c : Nat) : Bool := v1 (qsplit r c)
  have hY : PeriodicMerge.IsYoungDiagram 16 16 M := by
    intro r1 r2 c1 c2 hr12 hr2 hc12 hc2 hm1
    have hmono_row : ∀ c, c < 16 → M r1 c = true → M r2 c = true := by
      intro c hc h1
      dsimp only [M] at h1 ⊢
      rw [hv1_row r1 c (Nat.lt_of_le_of_lt hr12 hr2) hc] at h1
      rw [hv1_row r2 c hr2 hc]
      have hcongr1 := applyCEs_congr 16 sort16Gates (fun j => v (qsplit r1 j))
        (fun j => if j < 16 then v (qsplit r1 j) else false)
        (fun g hg => ⟨Nat.lt_trans (sort16Gates_valid_gates g hg).1 (sort16Gates_valid_gates g hg).2,
                      (sort16Gates_valid_gates g hg).2⟩) (fun j hj => by simp [hj]) c hc
      have hcongr2 := applyCEs_congr 16 sort16Gates (fun j => v (qsplit r2 j))
        (fun j => if j < 16 then v (qsplit r2 j) else false)
        (fun g hg => ⟨Nat.lt_trans (sort16Gates_valid_gates g hg).1 (sort16Gates_valid_gates g hg).2,
                      (sort16Gates_valid_gates g hg).2⟩) (fun j hj => by simp [hj]) c hc
      rw [hcongr1] at h1; rw [hcongr2]
      exact applyCEs_monotone sort16Gates (fun j => by
        by_cases hj : j < 16
        · simp only [hj, ↓reduceIte]; exact hcols j r1 r2 hj hr12 hr2
        · simp [hj]) c h1
    have hrow2_sorted : IsSorted 16 (M r2) := by
      intro a b hab hb ha
      dsimp only [M] at ha ⊢
      rw [hv1_row r2 a hr2 (Nat.lt_of_le_of_lt hab hb)] at ha
      rw [hv1_row r2 b hr2 hb]
      exact sort16_isSortingNet.2 (fun j => v (qsplit r2 j)) a b hab hb ha
    exact hrow2_sorted c1 c2 hc12 hc2 (hmono_row c1 (Nat.lt_of_le_of_lt hc12 hc2) hm1)
  have hquad_inj : ∀ q1 t1 q2 t2, q1 < 4 → t1 < 64 → q2 < 4 → t2 < 64 →
      quadWire q1 t1 = quadWire q2 t2 → q1 = q2 ∧ t1 = t2 := by
    intro q1 t1 q2 t2 hq1 ht1 hq2 ht2 h; unfold quadWire at h; omega
  have hv2_quad : ∀ q t, q < 4 → t < 64 → v2 (quadWire q t) = applyCEs m8YoungGates (fun u => v1 (quadWire q u)) t :=
    (applyCEs_mapCopies 4 64 quadWire hquad_inj m8YoungGates
      (fun g hg => ⟨Nat.lt_trans (m8YoungGates_valid_gates g hg).1 (m8YoungGates_valid_gates g hg).2,
                    (m8YoungGates_valid_gates g hg).2⟩) v1).1
  have hsubY := PeriodicMerge.youngQuarterSplit_skew 8 8 M hY
  have hquad_eq : ∀ q u, q < 4 → u < 64 →
      v1 (quadWire q u) = M (2 * (u / 8) + q / 2) (2 * (u % 8) + q % 2) := by
    intro q u hq hu; dsimp only [M]; congr 1; unfold quadWire qsplit; omega
  have hv2_spec : ∀ w, w < 256 →
      let z00 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j))
      let z01 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i) (2 * j + 1))
      let z10 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j))
      let z11 := PeriodicMerge.countZeros2D 8 8 (fun i j => M (2 * i + 1) (2 * j + 1))
      v2 w = if w % 4 = 0 then decide (z00 ≤ w / 4)
            else if w % 4 = 1 then decide (z01 ≤ w / 4)
            else if w % 4 = 2 then decide (z10 ≤ w / 4)
            else decide (z11 ≤ w / 4) := by
    intro w hw
    let q := w % 4
    let t := w / 4
    have hq : q < 4 := by omega
    have ht : t < 64 := by omega
    have hw_eq : quadWire q t = w := by unfold quadWire q t; omega
    let Mq (i j : Nat) : Bool := M (2 * i + q / 2) (2 * j + q % 2)
    have hMq_Y : PeriodicMerge.IsYoungDiagram 8 8 Mq := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with h0 | h1 | h2 | h3
      · simpa [Mq, h0] using hsubY.1
      · simpa [Mq, h1] using hsubY.2.1
      · simpa [Mq, h2] using hsubY.2.2.1
      · simpa [Mq, h3] using hsubY.2.2.2.1
    have hcongr : ∀ u, u < 64 → applyCEs m8YoungGates (fun x => v1 (quadWire q x)) u =
        applyCEs m8YoungGates (fun x => Mq (x / 8) (x % 8)) u :=
      applyCEs_congr 64 m8YoungGates _ _
        (fun g hg => ⟨Nat.lt_trans (m8YoungGates_valid_gates g hg).1 (m8YoungGates_valid_gates g hg).2,
                      (m8YoungGates_valid_gates g hg).2⟩)
        (fun x hx => hquad_eq q x hq hx)
    have hsorted_q : IsSorted 64 (applyCEs m8YoungGates (fun x => Mq (x / 8) (x % 8))) :=
      m8Young_sorts_young8 Mq hMq_Y
    have hcz_q : countZeros 64 (applyCEs m8YoungGates (fun x => Mq (x / 8) (x % 8))) =
        PeriodicMerge.countZeros2D 8 8 Mq := by
      rw [countZeros_applyCEs 64 m8YoungGates
        (fun g hg => ⟨Nat.lt_trans (m8YoungGates_valid_gates g hg).1 (m8YoungGates_valid_gates g hg).2,
                      (m8YoungGates_valid_gates g hg).2⟩),
        countZeros_eq_countZeros2D Mq]
    have hval : v2 w = decide (PeriodicMerge.countZeros2D 8 8 Mq ≤ t) := by
      rw [← hw_eq, hv2_quad q t hq ht, hcongr t ht,
          isSorted_iff_decide_countZeros 64 _ hsorted_q t ht, hcz_q]
    rw [hval]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · simp [Mq, q, t, h0]
    · simp [Mq, q, t, h1]
    · simp [Mq, q, t, h2]
    · simp [Mq, q, t, h3]
  exact young4_sorts_young16 M hY v2 hv2_spec

private def sort256Gates : List (Nat × Nat) :=
  mapCopies 16 colWire16 sort16Gates ++ m16_16Gates

private theorem sort256Gates_length : sort256Gates.length = 3639 := by
  simp only [sort256Gates, List.length_append, mapCopies_length, sort16Gates_length, m16_16Gates_length]

private theorem sort256_isSortingNet : IsSortingNet 256 sort256Gates := by
  refine ⟨?_, fun v => ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases mapCopies_mem 16 colWire16 sort16Gates g h1 with ⟨c, hc, p, hp, rfl⟩
      have hpv := sort16Gates_valid_gates p hp
      exact ⟨colWire16_bij.2.1 c p.1 p.2 hc hpv.1 hpv.2, colWire16_bij.1 c p.2 hc hpv.2⟩
    · exact m16_16Gates_valid_gates g h2
  · unfold sort256Gates
    rw [applyCEs_append]
    apply m16_16_isMerger16.2.2
    intro c r1 r2 hc h12 hr2 hr1
    have hmc := (applyCEs_mapCopies 16 16 colWire16 colWire16_bij.2.2.1 sort16Gates
      (fun g hg => ⟨Nat.lt_trans (sort16Gates_valid_gates g hg).1 (sort16Gates_valid_gates g hg).2,
                    (sort16Gates_valid_gates g hg).2⟩) v).1
    rw [hmc c r1 hc (Nat.lt_of_le_of_lt h12 hr2)] at hr1
    rw [hmc c r2 hc hr2]
    exact sort16_isSortingNet.2 (fun k => v (colWire16 c k)) r1 r2 h12 hr2 hr1

/-! ### Section 7: Recursive 16-Way Merger `M_16(4^j)` and Infinite `S(16^k)` Family Beating Van Voorhis -/

private def liftColWire4 (colWire : Nat → Nat → Nat) (c row : Nat) : Nat :=
  4 * colWire c (row / 4) + row % 4

private theorem liftColWire4_bij {r : Nat} {colWire : Nat → Nat → Nat} (hb : IsColBijection r colWire) :
    IsColBijection (4 * r) (liftColWire4 colWire) := by
  refine ⟨fun c row hc hrow => ?_, fun c r1 r2 hc h12 hr2 => ?_, fun c1 r1 c2 r2 hc1 hr1 hc2 hr2 h => ?_, fun w hw => ?_⟩
  · unfold liftColWire4
    have := hb.1 c (row / 4) hc (by omega); omega
  · unfold liftColWire4
    by_cases hd : r1 / 4 = r2 / 4
    · rw [hd]; omega
    · have hlt : r1 / 4 < r2 / 4 := by omega
      have := hb.2.1 c (r1 / 4) (r2 / 4) hc hlt (by omega); omega
  · unfold liftColWire4 at h
    have hmod : r1 % 4 = r2 % 4 := by omega
    have hdiv : colWire c1 (r1 / 4) = colWire c2 (r2 / 4) := by omega
    have heq := hb.2.2.1 c1 (r1 / 4) c2 (r2 / 4) hc1 (by omega) hc2 (by omega) hdiv
    exact ⟨heq.1, by omega⟩
  · rcases hb.2.2.2 (w / 4) (by omega) with ⟨c, k, hc, hk, hcw⟩
    refine ⟨c, 4 * k + w % 4, hc, by omega, ?_⟩
    unfold liftColWire4
    have hd : (4 * k + w % 4) / 4 = k := by omega
    have hm : (4 * k + w % 4) % 4 = w % 4 := by omega
    rw [hd, hm, hcw]; omega

private def f4_16 : List PeriodicMerge.PGate := PeriodicMerge.promotedF4Pow4 2

private theorem f4_16_len : f4_16.length = 16 := rfl
private theorem f4_16_sigma : PeriodicMerge.sigma 4 f4_16 = 55 := rfl
private theorem f4_16_max_delta : ∀ gt ∈ f4_16, gt.delta 4 ≤ 16 := by decide
private theorem f4_16_wf : ∀ gt ∈ f4_16, gt.WellFormed 4 := by
  have hall : f4_16.all (fun gt => decide (gt.u < 4) && decide (0 < gt.s)) = true := rfl
  intro gt hgt
  have h := List.all_eq_true.mp hall gt hgt
  simpa [PeriodicMerge.PGate.WellFormed, Bool.and_eq_true, decide_eq_true_eq] using h

private theorem instantiate_f4_16_valid_gates (R : Nat) :
    ∀ g ∈ PeriodicMerge.instantiate 4 R f4_16, g.1 < g.2 ∧ g.2 < 4 * R := by
  intro g hg
  unfold PeriodicMerge.instantiate at hg
  rcases List.mem_flatMap.mp hg with ⟨gt, hgt, hmem⟩
  unfold PeriodicMerge.instantiateOne at hmem
  rcases List.mem_filterMap.mp hmem with ⟨k, _, hif⟩
  dsimp only at hif
  split at hif
  · rename_i hlt
    cases hif
    have hwf := f4_16_wf gt hgt
    unfold PeriodicMerge.PGate.WellFormed at hwf
    exact ⟨by omega, hlt⟩
  · cases hif

private theorem instantiate_f4_16_length (r : Nat) (hr : 1 ≤ r) :
    (PeriodicMerge.instantiate 4 (16 * r) f4_16).length = 256 * r - 55 := by
  have hdel : ∀ gt ∈ f4_16, gt.delta 4 ≤ 16 * r := fun gt hgt =>
    Nat.le_trans (f4_16_max_delta gt hgt) (by omega)
  have hlen := PeriodicMerge.instantiate_length 4 (16 * r) (by omega) f4_16 hdel
  rw [f4_16_len, f4_16_sigma] at hlen
  omega

private theorem countZeros_relabel_bij (m : Nat) (colWire : Nat → Nat → Nat)
    (hb : IsColBijection m colWire) (v : Nat → Bool) :
    countZeros (16 * m) v =
      PeriodicMerge.sumRange (fun c => countZeros m (fun r => v (colWire c r))) 16 := by
  let f (w : Nat) : Nat := if v w = false then 1 else 0
  have hzero : ∀ (g : Nat → Nat) (N : Nat),
      (∀ i, i < N → g i = 0) → PeriodicMerge.sumRange g N = 0 := by
    intro g N hg; induction N with
    | zero => rfl
    | succ k ih => simp [PeriodicMerge.sumRange, ih fun i hi => hg i (by omega), hg k (Nat.lt_succ_self k)]
  have hbij_sum : ∀ (A B W : Nat) (phi : Nat → Nat → Nat) (g : Nat → Nat),
      (∀ a b, a < A → b < B → phi a b < W) →
      (∀ a1 b1 a2 b2, a1 < A → b1 < B → a2 < A → b2 < B → phi a1 b1 = phi a2 b2 → a1 = a2 ∧ b1 = b2) →
      (∀ w, w < W → ∃ a b, a < A ∧ b < B ∧ phi a b = w) →
      PeriodicMerge.sumRange g W =
        PeriodicMerge.sumRange (fun a => PeriodicMerge.sumRange (fun b => g (phi a b)) B) A := by
    intro A B W phi g hlt hinj hsurj
    have hpt : ∀ w, w < W →
        g w = PeriodicMerge.sumRange (fun a => PeriodicMerge.sumRange (fun b => if phi a b = w then g (phi a b) else 0) B) A := by
      intro w hw
      rcases hsurj w hw with ⟨a0, b0, ha0, hb0, hphi0⟩
      have hinner : ∀ a, a < A →
          PeriodicMerge.sumRange (fun b => if phi a b = w then g (phi a b) else 0) B =
            if a = a0 then g w else 0 := by
        intro a ha
        by_cases haeq : a = a0
        · subst haeq
          rw [sumRange_eq_add_split _ B b0 hb0]
          have hrest0 : PeriodicMerge.sumRange (fun b => if b = b0 then 0 else if phi a b = w then g (phi a b) else 0) B = 0 := by
            apply hzero; intro b hb
            by_cases hbeq : b = b0
            · simp [hbeq]
            · have hne : phi a b ≠ w := fun heq => hbeq ((hinj a b a b0 ha hb ha0 hb0 (heq.trans hphi0.symm)).2)
              simp [hbeq, hne]
          simp [hrest0, hphi0]
        · simp only [haeq, ↓reduceIte]
          apply hzero; intro b hb
          have hne : phi a b ≠ w := fun heq => haeq ((hinj a b a0 b0 ha hb ha0 hb0 (heq.trans hphi0.symm)).1)
          simp [hne]
      rw [sumRange_congr_v hinner, sumRange_eq_add_split _ A a0 ha0]
      have hrest0 : PeriodicMerge.sumRange (fun a => if a = a0 then 0 else if a = a0 then g w else 0) A = 0 := by
        apply hzero; intro a _; by_cases h : a = a0 <;> simp [h]
      simp [hrest0]
    have hswap : ∀ (F : Nat → Nat → Nat) (M N : Nat),
        PeriodicMerge.sumRange (fun i => PeriodicMerge.sumRange (fun j => F i j) N) M =
        PeriodicMerge.sumRange (fun j => PeriodicMerge.sumRange (fun i => F i j) M) N := by
      intro F M N; induction M with
      | zero => simp [PeriodicMerge.sumRange]; exact (hzero _ N fun _ _ => rfl).symm
      | succ m ihm =>
        simp only [PeriodicMerge.sumRange, ihm]
        have hadd : ∀ (u v : Nat → Nat) (K : Nat),
            PeriodicMerge.sumRange u K + PeriodicMerge.sumRange v K = PeriodicMerge.sumRange (fun j => u j + v j) K := by
          intro u v K; induction K with
          | zero => rfl
          | succ k ihk => simp only [PeriodicMerge.sumRange]; omega
        rw [hadd]
    rw [sumRange_congr_v hpt, hswap]
    refine sumRange_congr_v fun a ha => ?_
    rw [hswap]
    refine sumRange_congr_v fun b hb => ?_
    rw [sumRange_eq_add_split _ W (phi a b) (hlt a b ha hb)]
    have hrest0 : PeriodicMerge.sumRange (fun w => if w = phi a b then 0 else if phi a b = w then g (phi a b) else 0) W = 0 := by
      apply hzero; intro w _; by_cases h : w = phi a b
      · simp [h]
      · have h2 : phi a b ≠ w := fun heq => h heq.symm
        simp [h, h2]
    simp [hrest0]
  exact hbij_sum 16 m (16 * m) colWire f hb.1 hb.2.2.1 hb.2.2.2

private theorem m16_pow4_step_aux {r : Nat} (hr : 1 ≤ r) {colWire : Nat → Nat → Nat}
    {net : List (Nat × Nat)} (hm : IsMerger16 r colWire net) :
    let net' := mapCopies 4 (fun t w => 4 * w + t) net ++ PeriodicMerge.instantiate 4 (16 * r) f4_16
    IsMerger16 (4 * r) (liftColWire4 colWire) net' ∧
    net'.length = 4 * net.length + 256 * r - 55 := by
  dsimp only
  have hlen : (mapCopies 4 (fun t w => 4 * w + t) net ++ PeriodicMerge.instantiate 4 (16 * r) f4_16).length =
      4 * net.length + 256 * r - 55 := by
    rw [List.length_append, mapCopies_length, instantiate_f4_16_length r hr]
    omega
  refine ⟨⟨liftColWire4_bij hm.1, ?_, fun v hcols => ?_⟩, hlen⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · rcases mapCopies_mem 4 (fun t w => 4 * w + t) net g h1 with ⟨t, ht, p, hp, rfl⟩
      have hpv := hm.2.1 p hp
      exact ⟨by omega, by omega⟩
    · have hgv := instantiate_f4_16_valid_gates (16 * r) g h2
      exact ⟨hgv.1, by omega⟩
  · rw [applyCEs_append]
    let v1 := applyCEs (mapCopies 4 (fun t w => 4 * w + t) net) v
    have h4_inj : ∀ t1 w1 t2 w2, t1 < 4 → w1 < 16 * r → t2 < 4 → w2 < 16 * r →
        4 * w1 + t1 = 4 * w2 + t2 → t1 = t2 ∧ w1 = w2 := by
      intro t1 w1 t2 w2 ht1 hw1 ht2 hw2 h; omega
    have hv1_t : ∀ t w, t < 4 → w < 16 * r → v1 (4 * w + t) = applyCEs net (fun u => v (4 * u + t)) w :=
      (applyCEs_mapCopies 4 (16 * r) (fun t w => 4 * w + t) h4_inj net
        (fun g hg => ⟨Nat.lt_trans (hm.2.1 g hg).1 (hm.2.1 g hg).2, (hm.2.1 g hg).2⟩) v).1
    let Z (t : Nat) : Nat := countZeros (16 * r) (fun u => v (4 * u + t))
    have hv1_eq : ∀ w, w < 4 * (16 * r) → v1 w = PeriodicMerge.ProfileInit 4 Z w := by
      intro w hw
      let t := w % 4
      let k := w / 4
      have ht : t < 4 := by omega
      have hk : k < 16 * r := by omega
      have hw_eq : 4 * k + t = w := by omega
      have hcol_t : ∀ c r1 r2, c < 16 → r1 ≤ r2 → r2 < r →
          v (4 * colWire c r1 + t) = true → v (4 * colWire c r2 + t) = true := by
        intro c r1 r2 hc h12 hr2 h1
        have heq1 : liftColWire4 colWire c (4 * r1 + t) = 4 * colWire c r1 + t := by
          unfold liftColWire4
          have hd : (4 * r1 + t) / 4 = r1 := by omega
          have hmod : (4 * r1 + t) % 4 = t := by omega
          rw [hd, hmod]
        have heq2 : liftColWire4 colWire c (4 * r2 + t) = 4 * colWire c r2 + t := by
          unfold liftColWire4
          have hd : (4 * r2 + t) / 4 = r2 := by omega
          have hmod : (4 * r2 + t) % 4 = t := by omega
          rw [hd, hmod]
        rw [← heq1] at h1; rw [← heq2]
        exact hcols c (4 * r1 + t) (4 * r2 + t) hc (by omega) (by omega) h1
      have hst : IsSorted (16 * r) (applyCEs net (fun u => v (4 * u + t))) := hm.2.2 (fun u => v (4 * u + t)) hcol_t
      have hcz : countZeros (16 * r) (applyCEs net (fun u => v (4 * u + t))) = Z t :=
        countZeros_applyCEs (16 * r) net
          (fun g hg => ⟨Nat.lt_trans (hm.2.1 g hg).1 (hm.2.1 g hg).2, (hm.2.1 g hg).2⟩) _
      rw [← hw_eq, hv1_t t k ht hk, isSorted_iff_decide_countZeros (16 * r) _ hst k hk, hcz]
      unfold PeriodicMerge.ProfileInit; rw [hw_eq]
    have hZ_col : ∀ t, t < 4 →
        Z t = PeriodicMerge.sumRange (fun c => (countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) + 3 - t) / 4) 16 := by
      intro t ht
      unfold Z
      rw [countZeros_relabel_bij r colWire hm.1 (fun u => v (4 * u + t))]
      refine sumRange_congr_v fun c hc => ?_
      have hcs : IsSorted (4 * r) (fun row => v (liftColWire4 colWire c row)) :=
        fun r1 r2 h12 hr2 h1 => hcols c r1 r2 hc h12 hr2 h1
      have hceq := isSorted_iff_decide_countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) hcs
      let zc := countZeros (4 * r) (fun row => v (liftColWire4 colWire c row))
      have hzc_le : zc ≤ 4 * r := countZeros_le (4 * r) _
      unfold countZeros
      have hpt : ∀ k, k < r →
          (if v (4 * colWire c k + t) = false then 1 else 0) = if 4 * k + t < zc then 1 else 0 := by
        intro k hk
        have heq : liftColWire4 colWire c (4 * k + t) = 4 * colWire c k + t := by
          unfold liftColWire4
          have hd : (4 * k + t) / 4 = k := by omega
          have hmod : (4 * k + t) % 4 = t := by omega
          rw [hd, hmod]
        rw [← heq, hceq (4 * k + t) (by omega)]
        change (if decide (zc ≤ 4 * k + t) = false then 1 else 0) = if 4 * k + t < zc then 1 else 0
        by_cases h : 4 * k + t < zc
        · have h2 : ¬ (zc ≤ 4 * k + t) := by omega
          simp [h, h2]
        · have h2 : zc ≤ 4 * k + t := by omega
          simp [h, h2]
      rw [sumRange_congr_v hpt]
      have hgen : ∀ n, n ≤ r →
          PeriodicMerge.sumRange (fun k => if 4 * k + t < zc then 1 else 0) n = min n ((zc + 3 - t) / 4) := by
        intro n hn; induction n with
        | zero => simp [PeriodicMerge.sumRange]
        | succ m ihm =>
          simp only [PeriodicMerge.sumRange, ihm (by omega)]
          by_cases h : 4 * m + t < zc <;> simp [h] <;> omega
      rw [hgen r (Nat.le_refl r)]
      change min r ((zc + 3 - t) / 4) = (zc + 3 - t) / 4
      omega
    have hprof : PeriodicMerge.IsMonotoneProfile 4 16 (16 * r) Z := by
      refine ⟨fun t1 t2 h12 ht2 => ?_, fun _ => countZeros_le (16 * r) _, fun _ => ?_⟩
      · rw [hZ_col t1 (Nat.lt_of_le_of_lt h12 ht2), hZ_col t2 ht2]
        have hgen : ∀ n, n ≤ 16 →
            PeriodicMerge.sumRange (fun c => (countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) + 3 - t2) / 4) n ≤
            PeriodicMerge.sumRange (fun c => (countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) + 3 - t1) / 4) n := by
          intro n hn; induction n with
          | zero => exact Nat.le_refl 0
          | succ k ihk =>
            simp only [PeriodicMerge.sumRange]
            exact Nat.add_le_add (ihk (by omega)) (Nat.div_le_div_right (by omega))
        exact hgen 16 (Nat.le_refl 16)
      · rw [hZ_col 0 (by omega), hZ_col 3 (by omega)]
        have hgen : ∀ n, n ≤ 16 →
            PeriodicMerge.sumRange (fun c => (countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) + 3 - 0) / 4) n ≤
            PeriodicMerge.sumRange (fun c => (countZeros (4 * r) (fun row => v (liftColWire4 colWire c row)) + 3 - 3) / 4) n + n := by
          intro n hn; induction n with
          | zero => simp [PeriodicMerge.sumRange]
          | succ k ihk =>
            simp only [PeriodicMerge.sumRange]
            have hk := ihk (by omega)
            have h1 : (countZeros (4 * r) (fun row => v (liftColWire4 colWire k row)) + 3 - 0) / 4 ≤
                (countZeros (4 * r) (fun row => v (liftColWire4 colWire k row)) + 3 - 3) / 4 + 1 := by omega
            omega
        exact hgen 16 (Nat.le_refl 16)
    have hpm_valid := PeriodicMerge.promotedF4Pow4_valid 2 (16 * r) Z hprof
    have hcongr_pm := applyCEs_congr (4 * (16 * r)) (PeriodicMerge.instantiate 4 (16 * r) f4_16) v1
      (PeriodicMerge.ProfileInit 4 Z)
      (fun g hg => ⟨Nat.lt_trans (instantiate_f4_16_valid_gates (16 * r) g hg).1 (instantiate_f4_16_valid_gates (16 * r) g hg).2,
                    (instantiate_f4_16_valid_gates (16 * r) g hg).2⟩) hv1_eq
    intro i j hij hj hi
    have hi' : i < 4 * (16 * r) := by omega
    have hj' : j < 4 * (16 * r) := by omega
    rw [hcongr_pm i hi', applyCEs_eq_pm] at hi
    rw [hcongr_pm j hj', applyCEs_eq_pm]
    have hpi := hpm_valid.2 i hi'
    have hpj := hpm_valid.2 j hj'
    change PeriodicMerge.applyPNet 4 (16 * r) f4_16 (PeriodicMerge.ProfileInit 4 Z) i = true at hi
    change PeriodicMerge.applyPNet 4 (16 * r) f4_16 (PeriodicMerge.ProfileInit 4 Z) j = true
    unfold f4_16 at hi ⊢
    rw [hpi] at hi; rw [hpj]
    simp only [decide_eq_true_eq] at hi ⊢
    omega

/-! ### Section 8: Public Headline Theorems -/

@[expose] public section

/-- Explicit 60-comparator sorting network on 16 wires (all `2^16 = 65,536` Boolean inputs). -/
theorem exists_sort16_60 : ∃ net, IsSortingNet 16 net ∧ net.length = 60 :=
  ⟨sort16Gates, sort16_isSortingNet, sort16Gates_length⟩

/-- Explicit 2,679-comparator 16-way merger `M_16(16)` via 2D Young-diagram quarter-split
    and coupled-corner compression (`16 * 60 + 4 * 221 + 835 = 2,679`). -/
theorem exists_m16_16_2679 : ∃ colWire net, IsMerger16 16 colWire net ∧ net.length = 2679 :=
  ⟨colWire16, m16_16Gates, m16_16_isMerger16, m16_16Gates_length⟩

/-- Machine-checked upper bound `S(256) ≤ 3,639` across all `2^256` Boolean inputs,
    strictly beating Van Voorhis's 1974 bound `3,651` by `12` comparators. -/
theorem exists_sort256_3639 : ∃ net, IsSortingNet 256 net ∧ net.length = 3639 :=
  ⟨sort256Gates, sort256_isSortingNet, sort256Gates_length⟩

/-- Recursive 16-way merger lifting step via the promoted periodic template `F(4, 16)`
    (`C = 16`, `sigma = 55`): `M_16(4 * r) ≤ 4 * M_16(r) + 256 * r - 55` for all `r ≥ 1`. -/
theorem exists_m16_pow4_step (r : Nat) (hr : 1 ≤ r) (colWire : Nat → Nat → Nat)
    (net : List (Nat × Nat)) (hm : IsMerger16 r colWire net) :
    ∃ colWire' net', IsMerger16 (4 * r) colWire' net' ∧ net'.length = 4 * net.length + 256 * r - 55 :=
  ⟨liftColWire4 colWire, _, m16_pow4_step_aux hr hm⟩

/-- Exact closed-form 16-way merger size on `m = 4^j` rows for every `j ≥ 2`:
    `24 * |net| = 1536 * j * 4^j + 919 * 4^j + 440`. -/
theorem exists_m16_pow4_exact (j : Nat) (hj : 2 ≤ j) :
    ∃ colWire net, IsMerger16 (4 ^ j) colWire net ∧
      24 * net.length = 1536 * j * 4 ^ j + 919 * 4 ^ j + 440 := by
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases h2 : j' < 2
    · have hj' : j' = 1 := by omega
      subst hj'
      refine ⟨colWire16, m16_16Gates, m16_16_isMerger16, ?_⟩
      rw [m16_16Gates_length]
    · rcases ih (by omega) with ⟨cw, net, hm, hsz⟩
      have hpos : 1 ≤ 4 ^ j' := Nat.one_le_pow j' 4 (by omega)
      rcases exists_m16_pow4_step (4 ^ j') hpos cw net hm with ⟨cw', net', hm', hlen'⟩
      have hpow : 4 ^ (j' + 1) = 4 * 4 ^ j' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      refine ⟨cw', net', hm', ?_⟩
      have hdist : 1536 * (j' + 1) * (4 * 4 ^ j') = 4 * (1536 * j' * 4 ^ j') + 6144 * 4 ^ j' := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h1 : 1536 * j' * (4 * 4 ^ j') = 4 * (1536 * j' * 4 ^ j') := by
          rw [← Nat.mul_assoc, Nat.mul_comm (1536 * j') 4, Nat.mul_assoc]
        have h2 : 1536 * (4 * 4 ^ j') = 6144 * 4 ^ j' := by rw [← Nat.mul_assoc]
        omega
      rw [hdist]
      omega

/-- Exact infinite sorting-network family on `N = 16^k` wires for every `k ≥ 2`, unconditionally
    sorting all `2^(16^k)` Boolean inputs with exact integer-cleared size identity
      `2304 * |net| + 3702 * k * 16^k + 2816 = 9216 * k^2 * 16^k + 3302 * 16^k`,
    i.e. `|net| = (1/4) N (log_2 N)^2 - (617/1536) N log_2 N + (1651/1152) N - 11/9`
    (`-617/1536 ≈ -0.401693`, strictly beating Van Voorhis's 1974 constant `-0.395367`). -/
theorem exists_sort_pow16_exact (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (16 ^ k) net ∧
      2304 * net.length + 3702 * k * 16 ^ k + 2816 = 9216 * k ^ 2 * 16 ^ k + 3302 * 16 ^ k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    by_cases h2 : k' < 2
    · have hk' : k' = 1 := by omega
      subst hk'
      refine ⟨sort256Gates, sort256_isSortingNet, ?_⟩
      rw [sort256Gates_length]
    · rcases ih (by omega) with ⟨sPrev, hsPrev, hsLen⟩
      have hj : 2 ≤ 2 * k' := by omega
      rcases exists_m16_pow4_exact (2 * k') hj with ⟨cw, mNet, hmNet, hmLen⟩
      have h4eq : 4 ^ (2 * k') = 16 ^ k' := by
        rw [Nat.pow_mul]
      rw [h4eq] at hmNet hmLen
      have h16eq : 16 ^ (k' + 1) = 16 * 16 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
      let net := mapCopies 16 cw sPrev ++ mNet
      refine ⟨net, ?_, ?_⟩
      · rw [h16eq]
        refine ⟨?_, fun v => ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · rcases mapCopies_mem 16 cw sPrev g h1 with ⟨c, hc, p, hp, rfl⟩
            have hpv := hsPrev.1 p hp
            exact ⟨hmNet.1.2.1 c p.1 p.2 hc hpv.1 hpv.2, hmNet.1.1 c p.2 hc hpv.2⟩
          · exact hmNet.2.1 g h2
        · unfold net
          rw [applyCEs_append]
          apply hmNet.2.2
          intro c r1 r2 hc h12 hr2 hr1
          have hmc := (applyCEs_mapCopies 16 (16 ^ k') cw hmNet.1.2.2.1 sPrev
            (fun g hg => ⟨Nat.lt_trans (hsPrev.1 g hg).1 (hsPrev.1 g hg).2, (hsPrev.1 g hg).2⟩) v).1
          rw [hmc c r1 hc (Nat.lt_of_le_of_lt h12 hr2)] at hr1
          rw [hmc c r2 hc hr2]
          exact hsPrev.2 (fun u => v (cw c u)) r1 r2 h12 hr2 hr1
      · have hnet_len : net.length = 16 * sPrev.length + mNet.length := by
          simp only [net, List.length_append, mapCopies_length]
        rw [hnet_len, h16eq]
        have hsq : (k' + 1) ^ 2 = k' ^ 2 + 2 * k' + 1 := by
          rw [Nat.pow_two, Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add]; omega
        rw [hsq]
        have hmul1 : 9216 * (k' ^ 2 + 2 * k' + 1) * (16 * 16 ^ k') =
            16 * (9216 * k' ^ 2 * 16 ^ k') + 294912 * k' * 16 ^ k' + 147456 * 16 ^ k' := by
          simp only [Nat.mul_add, Nat.add_mul]
          have h1 : 9216 * k' ^ 2 * (16 * 16 ^ k') = 16 * (9216 * k' ^ 2 * 16 ^ k') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (9216 * k' ^ 2) 16, Nat.mul_assoc]
          have h2 : 9216 * (2 * k') * (16 * 16 ^ k') = 294912 * k' * 16 ^ k' := by
            have : 9216 * (2 * k') = 18432 * k' := by omega
            rw [this, ← Nat.mul_assoc, Nat.mul_comm (18432 * k') 16, ← Nat.mul_assoc]
          have h3 : 9216 * 1 * (16 * 16 ^ k') = 147456 * 16 ^ k' := by
            rw [Nat.mul_one, ← Nat.mul_assoc]
          omega
        have hmul2 : 3702 * (k' + 1) * (16 * 16 ^ k') =
            16 * (3702 * k' * 16 ^ k') + 59232 * 16 ^ k' := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          have h1 : 3702 * k' * (16 * 16 ^ k') = 16 * (3702 * k' * 16 ^ k') := by
            rw [← Nat.mul_assoc, Nat.mul_comm (3702 * k') 16, Nat.mul_assoc]
          have h2 : 3702 * (16 * 16 ^ k') = 59232 * 16 ^ k' := by rw [← Nat.mul_assoc]
          omega
        have hm96 : 2304 * mNet.length = 96 * (24 * mNet.length) := by omega
        have hm_rhs : 96 * (1536 * (2 * k') * 16 ^ k' + 919 * 16 ^ k' + 440) =
            294912 * k' * 16 ^ k' + 88224 * 16 ^ k' + 42240 := by
          simp only [Nat.mul_add]
          have h1 : 96 * (1536 * (2 * k') * 16 ^ k') = 294912 * k' * 16 ^ k' := by
            have : 1536 * (2 * k') = 3072 * k' := by omega
            rw [this, ← Nat.mul_assoc, ← Nat.mul_assoc]
          have h2 : 96 * (919 * 16 ^ k') = 88224 * 16 ^ k' := by rw [← Nat.mul_assoc]
          omega
        rw [hmul1, hmul2, Nat.mul_add, hm96, hmLen, hm_rhs]
        have h16s : 2304 * (16 * sPrev.length) = 16 * (2304 * sPrev.length) := by omega
        have h16c : 3302 * (16 * 16 ^ k') = 16 * (3302 * 16 ^ k') := by omega
        rw [h16s, h16c]
        have hscale : 16 * (2304 * sPrev.length) + 16 * (3702 * k' * 16 ^ k') + 45056 =
            16 * (9216 * k' ^ 2 * 16 ^ k') + 16 * (3302 * 16 ^ k') := by
          have h16 := congrArg (16 * ·) hsLen
          simp only [Nat.mul_add] at h16
          exact h16
        generalize 16 * (2304 * sPrev.length) = tS at hscale ⊢
        generalize 16 * (3702 * k' * 16 ^ k') = tK at hscale ⊢
        generalize 16 * (9216 * k' ^ 2 * 16 ^ k') = tK2 at hscale ⊢
        generalize 16 * (3302 * 16 ^ k') = tC at hscale ⊢
        generalize 294912 * k' * 16 ^ k' = tM
        generalize 16 ^ k' = P
        have hP : 88224 * P + 59232 * P = 147456 * P := by rw [← Nat.add_mul]
        clear hsLen hmLen hmul1 hmul2 hm96 hm_rhs h16s h16c hnet_len h16eq h4eq hsq hsPrev hmNet ih
        omega

/-- Concrete `k = 3` instantiation: explicit `4,096`-input sorting network of size `133,581`. -/
theorem exists_sort4096_133581 : ∃ net, IsSortingNet 4096 net ∧ net.length = 133581 := by
  rcases exists_sort_pow16_exact 3 (by omega) with ⟨net, hnet, hlen⟩
  exact ⟨net, hnet, by omega⟩

end

#print axioms exists_sort16_60
#print axioms exists_m16_16_2679
#print axioms exists_sort256_3639
#print axioms exists_m16_pow4_step
#print axioms exists_m16_pow4_exact
#print axioms exists_sort_pow16_exact
#print axioms exists_sort4096_133581

end YoungCornerSort
