/-
  Machine-checked Lean 4 formalization of the Exact-Optimal ℤ_{L/4} × ℤ_4 Zero-Blend
  Cyclic Top-L Theorem (Soundness + Exact Round Lower Bound + Exact Cross-Lane Lower Bound):

    1. Complete Characterization (`schedule_topL_iff_covering`):
         A zero-blend 2-register SIMD schedule of `R` compare-exchange rounds (using arbitrary
         lane bijections `π_0, ..., π_{R-1}` on `Fin L`, with `0` blends) solves exact `Top-L`
         on ALL `2^(2L)` Boolean inputs IF AND ONLY IF its cumulative bijections
         `φ_t = π_0 ∘ π_1 ∘ ... ∘ π_t` cover every pair `(i, j) : Fin L × Fin L`!
    2. Universal Transitive-Cycle Soundness (`cyclic_schedule_topL_sound`):
         For EVERY `L ≥ 1` and EVERY transitive `L`-cycle `σ` on `Fin L`, `L` rounds
         (`L - 1` shuffles, `0` blends) extracts exact `Top-L` on ALL `2^(2L)` Boolean inputs.
    3. Exact Round-Count Lower Bound (`zero_blend_rounds_lower_bound`):
         For EVERY `L ≥ 1`, NO zero-blend 2-register schedule of `R < L` rounds — even with
         arbitrary permutations at every round — can extract exact `Top-L` (proven via an
         explicit fixed-point counterexample of weight `L`!).
    4. Exact Cross-Block Shuffle Lower Bound (`cross_block_lower_bound`):
         When `L = W * B` (`W ≥ 1, B ≥ 1`, e.g., `W = 4` for 128-bit SIMD lanes) is partitioned
         into `B` blocks of width `W`, ANY zero-blend 2-register `Top-L` schedule MUST contain
         at least `B - 1` cross-block permutations!
    5. Exact-Optimal ℤ_B × ℤ_4 Cayley Schedule (`cayley_ZBxZ4_topL_sound`,
         `cayley_ZBxZ4_exact_counts`):
         For EVERY `B ≥ 1` (`L = 4 * B`), the ℤ_B × ℤ_4 Cayley schedule (`3 * B` intra-128b
         rotations + `B - 1` cross-128b block rotations) extracts exact `Top-(4B)` in:
           - `4 * B` rounds (exact optimal)
           - `4 * B - 1` total shuffles (exact optimal)
           - `B - 1` cross-128b shuffles (exact optimal)
           - `0` blends!
         Specializing `B = 2` (AVX2 `2×8 → Top-8`: 7 shuffles, 1 cross-128b) and
         `B = 4` (AVX-512 `2×16 → Top-16`: 15 shuffles, 3 cross-128b) recovers both
         hardware-optimal schedules immediately.

  Zero external dependencies (pure core Lean 4), zero `sorry`.
-/

namespace CayleyTopL

/-! ### Part 1: Bijections on `Fin L`, Hamming Weight, and Finite Counting -/

/-- A lane permutation (bijection) on `Fin L`. -/
structure Bij (L : Nat) where
  toFun : Fin L → Fin L
  invFun : Fin L → Fin L
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def Bij.id (L : Nat) : Bij L :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def Bij.comp {L : Nat} (f g : Bij L) : Bij L where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun y => g.invFun (f.invFun y)
  left_inv := fun x => by simp [f.left_inv, g.left_inv]
  right_inv := fun y => by simp [f.right_inv, g.right_inv]

def Bij.symm {L : Nat} (f : Bij L) : Bij L where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

theorem Bij.injective {L : Nat} (f : Bij L) {x y : Fin L} (h : f.toFun x = f.toFun y) :
    x = y := by
  have := congrArg f.invFun h
  simpa [f.left_inv] using this

/-- Finite sum over `Fin L`. -/
def sumFin {L : Nat} (g : Fin L → Nat) : Nat :=
  (List.finRange L).foldl (fun acc i => acc + g i) 0

private theorem foldl_add_init {α : Type} (l : List α) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc i => acc + g i) init = init + l.foldl (fun acc i => acc + g i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

theorem sumFin_congr {L : Nat} (g1 g2 : Fin L → Nat) (h : ∀ i, g1 i = g2 i) :
    sumFin g1 = sumFin g2 := by
  unfold sumFin
  have : g1 = g2 := funext h
  rw [this]

theorem sumFin_zero {L : Nat} : sumFin (fun _ : Fin L => 0) = 0 := by
  unfold sumFin
  suffices ∀ (l : List (Fin L)), l.foldl (fun acc _ => acc + 0) 0 = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons _ xs ih => simpa using ih

theorem sumFin_const {L : Nat} (c : Nat) : sumFin (fun _ : Fin L => c) = L * c := by
  unfold sumFin
  suffices ∀ (l : List (Fin L)), l.foldl (fun acc _ => acc + c) 0 = l.length * c by
    simpa [List.length_finRange] using this (List.finRange L)
  intro l
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_add_init xs (fun _ => c) c, ih, Nat.succ_mul]
    omega

theorem sumFin_add {L : Nat} (g1 g2 : Fin L → Nat) :
    sumFin (fun i => g1 i + g2 i) = sumFin g1 + sumFin g2 := by
  unfold sumFin
  suffices ∀ (l : List (Fin L)),
      l.foldl (fun acc i => acc + (g1 i + g2 i)) 0 =
      l.foldl (fun acc i => acc + g1 i) 0 + l.foldl (fun acc i => acc + g2 i) 0 from this _
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs (fun i => g1 i + g2 i) (g1 x + g2 x)]
    rw [foldl_add_init xs g1 (g1 x)]
    rw [foldl_add_init xs g2 (g2 x)]
    rw [ih]
    omega

private theorem foldl_split_one {α : Type} [DecidableEq α] (l : List α) (a : α) (g : α → Nat)
    (hnodup : l.Nodup) (hmem : a ∈ l) :
    l.foldl (fun acc i => acc + g i) 0 =
      g a + l.foldl (fun acc i => acc + (if i = a then 0 else g i)) 0 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs g (g x)]
    rw [foldl_add_init xs (fun i => if i = a then 0 else g i) (if x = a then 0 else g x)]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, Nat.zero_add]
      have heq : xs.foldl (fun acc i => acc + (if i = x then 0 else g i)) 0 =
                 xs.foldl (fun acc i => acc + g i) 0 := by
        clear ih hmem hxs
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyx : y ≠ x := fun h => hxnot (h ▸ List.mem_cons_self ..)
          have hxnot' : x ∉ ys := fun h => hxnot (List.mem_cons_of_mem y h)
          simp only [List.foldl_cons, Nat.zero_add, hyx, ↓reduceIte]
          rw [foldl_add_init ys (fun i => if i = x then 0 else g i) (g y)]
          rw [foldl_add_init ys g (g y)]
          rw [ihy hxnot']
      rw [heq]
    · simp only [hxa, ↓reduceIte]
      have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [ih hxs hmem']
      omega

theorem sumFin_split_one {L : Nat} (a : Fin L) (g : Fin L → Nat) :
    sumFin g = g a + sumFin (fun i => if i = a then 0 else g i) := by
  unfold sumFin
  exact foldl_split_one (List.finRange L) a g (List.nodup_finRange L) (List.mem_finRange a)

/-- Bijection invariance of `sumFin`: reindexing a sum by any bijection preserves its value! -/
private theorem foldl_bij_eq {L : Nat} (π : Bij L) (g : Fin L → Nat) :
    ∀ (l : List (Fin L)),
      (l.map π.toFun).foldl (fun acc y => acc + g y) 0 =
      l.foldl (fun acc x => acc + g (π.toFun x)) 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init (xs.map π.toFun) g (g (π.toFun x))]
    rw [foldl_add_init xs (fun i => g (π.toFun i)) (g (π.toFun x))]
    rw [ih]

private theorem foldl_nodup_perm_eq {α : Type} [DecidableEq α] (l1 l2 : List α) (g : α → Nat)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.foldl (fun acc x => acc + g x) 0 = l2.foldl (fun acc x => acc + g x) 0 := by
  induction l1 generalizing l2 g with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List α) := (heq y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    rcases h1 with ⟨hxnot, hxs⟩
    have hx2 : x ∈ l2 := (heq x).mp (List.mem_cons_self ..)
    rw [foldl_split_one l2 x g h2 hx2]
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs g (g x)]
    -- Erase `x` from `l2`:
    let l2' := l2.erase x
    have hl2'_nodup : l2'.Nodup := List.Nodup.erase x h2
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l2' := by
      intro y
      constructor
      · intro hy
        have hyx : y ≠ x := fun h => hxnot (h ▸ hy)
        have hy2 : y ∈ l2 := (heq y).mp (List.mem_cons_of_mem x hy)
        exact (List.mem_erase_of_ne hyx).mpr hy2
      · intro hy
        have hyx : y ≠ x := by
          intro h; subst h
          exact List.Nodup.not_mem_erase h2 hy
        have hy2 : y ∈ l2 := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((heq y).mpr hy2) with rfl | h
        · exact absurd rfl hyx
        · exact h
    -- Also show `l2.foldl (if i = x then 0 else g i) = l2'.foldl g`
    have herase : ∀ (m : List α), m.Nodup →
        m.foldl (fun acc i => acc + (if i = x then 0 else g i)) 0 =
        (m.erase x).foldl (fun acc i => acc + g i) 0 := by
      intro m
      induction m with
      | nil => intro _; rfl
      | cons z zs ihz =>
        intro hm
        rw [List.nodup_cons] at hm
        rcases hm with ⟨hznot, hzs⟩
        simp only [List.foldl_cons, Nat.zero_add]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, List.erase_cons_head]
          clear ihz hzs
          induction zs with
          | nil => rfl
          | cons w ws ihw =>
            have hwx : w ≠ z := fun h => hznot (h ▸ List.mem_cons_self ..)
            have hznot' : z ∉ ws := fun h => hznot (List.mem_cons_of_mem w h)
            simp only [List.foldl_cons, Nat.zero_add, hwx, ↓reduceIte]
            rw [foldl_add_init ws (fun i => if i = z then 0 else g i) (g w)]
            rw [foldl_add_init ws g (g w)]
            rw [ihw hznot']
        · have hbeq : (z == x) = false := beq_false_of_ne hzx
          have herase_cons : (z :: zs).erase x = z :: zs.erase x := by
            simp [List.erase, hbeq]
          rw [herase_cons]
          simp only [hzx, ↓reduceIte, List.foldl_cons, Nat.zero_add]
          rw [foldl_add_init zs (fun i => if i = x then 0 else g i) (g z)]
          rw [foldl_add_init (zs.erase x) g (g z)]
          rw [ihz hzs]
    rw [herase l2 h2, ih l2' g hxs hl2'_nodup hmem']

private theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have := hf y x hfy
    subst this
    exact h.1 hy

theorem sumFin_reindex {L : Nat} (π : Bij L) (g : Fin L → Nat) :
    sumFin (fun i => g (π.toFun i)) = sumFin g := by
  unfold sumFin
  rw [← foldl_bij_eq π g (List.finRange L)]
  apply foldl_nodup_perm_eq
  · exact nodup_map_inj π.toFun (fun _ _ h => π.injective h) (List.finRange L) (List.nodup_finRange L)
  · exact List.nodup_finRange L
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _
      exact List.mem_map.mpr ⟨π.invFun y, List.mem_finRange _, π.right_inv y⟩

/-- Hamming weight (number of `true` lanes) of a Boolean register `r : Fin L → Bool`. -/
def weight {L : Nat} (r : Fin L → Bool) : Nat :=
  sumFin (fun i => if r i then 1 else 0)

theorem weight_reindex {L : Nat} (π : Bij L) (r : Fin L → Bool) :
    weight (fun i => r (π.toFun i)) = weight r :=
  sumFin_reindex π (fun i => if r i then 1 else 0)

theorem weight_le {L : Nat} (r : Fin L → Bool) : weight r ≤ L := by
  have hle : weight r ≤ sumFin (fun _ : Fin L => 1) := by
    unfold weight sumFin
    suffices ∀ (l : List (Fin L)) (a b : Nat), a ≤ b →
        l.foldl (fun acc i => acc + if r i then 1 else 0) a ≤
        l.foldl (fun acc _ => acc + 1) b by
      exact this (List.finRange L) 0 0 (Nat.le_refl 0)
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons x xs ih =>
      intro a b hab
      simp only [List.foldl_cons]
      apply ih
      cases r x <;> simp <;> omega
  rw [sumFin_const, Nat.mul_one] at hle
  exact hle

theorem weight_eq_zero_iff {L : Nat} (r : Fin L → Bool) :
    weight r = 0 ↔ ∀ i : Fin L, r i = false := by
  constructor
  · intro h i
    have hs := sumFin_split_one i (fun j => if r j then 1 else 0)
    unfold weight at h
    cases hr : r i
    · rfl
    · simp [hr] at hs; omega
  · intro h
    unfold weight
    rw [sumFin_congr _ (fun _ => 0)]
    · exact sumFin_zero
    · intro i; simp [h i]

theorem weight_eq_L_iff {L : Nat} (r : Fin L → Bool) :
    weight r = L ↔ ∀ i : Fin L, r i = true := by
  constructor
  · intro h i
    cases hr : r i
    · have hs := sumFin_split_one i (fun j => if r j then 1 else 0)
      have hrest : sumFin (fun j => if j = i then 0 else if r j then 1 else 0) ≤
          sumFin (fun j : Fin L => if j = i then 0 else 1) := by
        unfold sumFin
        suffices ∀ (l : List (Fin L)) (a b : Nat), a ≤ b →
            l.foldl (fun acc j => acc + if j = i then 0 else if r j then 1 else 0) a ≤
            l.foldl (fun acc j => acc + if j = i then 0 else 1) b by
          exact this (List.finRange L) 0 0 (Nat.le_refl 0)
        intro l
        induction l with
        | nil => intro a b hab; exact hab
        | cons x xs ih =>
          intro a b hab
          simp only [List.foldl_cons]
          apply ih
          by_cases hxi : x = i
          · simp [hxi]; omega
          · cases r x <;> simp [hxi] <;> omega
      have hconst := sumFin_split_one i (fun _ : Fin L => 1)
      rw [sumFin_const, Nat.mul_one] at hconst
      unfold weight at h
      simp [hr] at hs
      omega
    · rfl
  · intro h
    unfold weight
    rw [sumFin_congr _ (fun _ => 1)]
    · rw [sumFin_const, Nat.mul_one]
    · intro i; simp [h i]

/-! ### Part 2: Zero-Blend 2-Register SIMD Model & Unpermuted Coordinate Equivalence -/

/-- One zero-blend 2-register compare-exchange round with `r1`-permutation `π`:
    `lo(i) = r0(i) && r1(π(i))`, `hi(i) = r0(i) || r1(π(i))`. -/
def step2Reg {L : Nat} (π : Bij L) (st : (Fin L → Bool) × (Fin L → Bool)) :
    (Fin L → Bool) × (Fin L → Bool) :=
  (fun i => st.1 i && st.2 (π.toFun i),
   fun i => st.1 i || st.2 (π.toFun i))

/-- Execute a zero-blend schedule `sched : List (Bij L)` of `R = sched.length` rounds. -/
def runSchedule {L : Nat} : List (Bij L) → (Fin L → Bool) × (Fin L → Bool) →
    (Fin L → Bool) × (Fin L → Bool)
  | [], st => st
  | π :: rest, st => runSchedule rest (step2Reg π st)

/-- Exact `Top-L` predicate on a 2-register output `(out0, out1)` for input `(r0, r1)`:
    total weight is conserved AND `out1` holds `min L (weight r0 + weight r1)` ones! -/
def IsTopL {L : Nat} (r0 r1 out0 out1 : Fin L → Bool) : Prop :=
  weight out0 + weight out1 = weight r0 + weight r1 ∧
  weight out1 = min L (weight r0 + weight r1)

/-- A schedule solves exact `Top-L` if it achieves `IsTopL` on ALL `2^(2L)` Boolean inputs! -/
def SolvesTopL {L : Nat} (sched : List (Bij L)) : Prop :=
  ∀ r0 r1 : Fin L → Bool,
    let out := runSchedule sched (r0, r1)
    IsTopL r0 r1 out.1 out.2

/-- Weight conservation helper: `(a && b) + (a || b) = a + b` on Booleans. -/
private theorem bool_min_max_add (a b : Bool) :
    (if a && b then 1 else 0) + (if a || b then 1 else 0) =
    (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

theorem step2Reg_weight {L : Nat} (π : Bij L) (r0 r1 : Fin L → Bool) :
    weight (step2Reg π (r0, r1)).1 + weight (step2Reg π (r0, r1)).2 =
    weight r0 + weight r1 := by
  unfold step2Reg weight
  dsimp only
  rw [← sumFin_add]
  have hcongr : sumFin (fun i => (if (r0 i && r1 (π.toFun i)) then 1 else 0) +
      (if (r0 i || r1 (π.toFun i)) then 1 else 0)) =
      sumFin (fun i => (if r0 i then 1 else 0) + (if r1 (π.toFun i) then 1 else 0)) := by
    apply sumFin_congr
    intro i; exact bool_min_max_add (r0 i) (r1 (π.toFun i))
  rw [hcongr, sumFin_add]
  have hr1 : sumFin (fun i => if r1 (π.toFun i) then 1 else 0) = weight r1 :=
    weight_reindex π r1
  unfold weight at hr1
  rw [hr1]

theorem runSchedule_weight {L : Nat} (sched : List (Bij L)) (r0 r1 : Fin L → Bool) :
    weight (runSchedule sched (r0, r1)).1 + weight (runSchedule sched (r0, r1)).2 =
    weight r0 + weight r1 := by
  induction sched generalizing r0 r1 with
  | nil => rfl
  | cons π rest ih =>
    simp only [runSchedule]
    rw [ih (step2Reg π (r0, r1)).1 (step2Reg π (r0, r1)).2]
    exact step2Reg_weight π r0 r1

/-- Equivalent characterization of `IsTopL` when weight is conserved:
    `out1` holds exact `Top-L` iff NO lane of `out0` is `true` while some lane of `out1` is `false`! -/
theorem isTopL_iff_no_inversion {L : Nat} (r0 r1 out0 out1 : Fin L → Bool)
    (hwt : weight out0 + weight out1 = weight r0 + weight r1) :
    IsTopL r0 r1 out0 out1 ↔ ∀ i j : Fin L, out0 i = true → out1 j = true := by
  constructor
  · intro ⟨_, hmin⟩ i j hi
    have hle1 : weight out1 ≤ L := weight_le out1
    by_cases hsum : weight r0 + weight r1 ≤ L
    · have hw1 : weight out1 = weight r0 + weight r1 := by omega
      have hw0 : weight out0 = 0 := by omega
      have hfalse := (weight_eq_zero_iff out0).mp hw0 i
      rw [hi] at hfalse; cases hfalse
    · have hw1 : weight out1 = L := by omega
      exact (weight_eq_L_iff out1).mp hw1 j
  · intro hno
    refine ⟨hwt, ?_⟩
    by_cases hzero : ∀ i : Fin L, out0 i = false
    · have hw0 : weight out0 = 0 := (weight_eq_zero_iff out0).mpr hzero
      have hle1 : weight out1 ≤ L := weight_le out1
      omega
    · -- Some `i` has `out0 i = true`, hence EVERY `j` has `out1 j = true`!
      have hall : ∀ j : Fin L, out1 j = true := by
        intro j
        -- Since `¬ ∀ i, out0 i = false`, weight out0 ≠ 0, so some `i` has `out0 i = true`
        have hne : weight out0 ≠ 0 := fun h => hzero ((weight_eq_zero_iff out0).mp h)
        -- Extract witness constructively via Fin range!
        have hex : ∃ i : Fin L, out0 i = true := by
          suffices ∀ (l : List (Fin L)),
              l.foldl (fun acc i => acc + if out0 i then 1 else 0) 0 ≠ 0 →
              ∃ i ∈ l, out0 i = true by
            obtain ⟨i, _, hi⟩ := this (List.finRange L) hne
            exact ⟨i, hi⟩
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ih =>
            intro h
            simp only [List.foldl_cons, Nat.zero_add] at h
            rw [foldl_add_init xs (fun i => if out0 i then 1 else 0)] at h
            cases hx : out0 x
            · simp [hx] at h
              obtain ⟨y, hy, hy1⟩ := ih h
              exact ⟨y, List.mem_cons_of_mem x hy, hy1⟩
            · exact ⟨x, List.mem_cons_self .., hx⟩
        obtain ⟨i, hi⟩ := hex
        exact hno i j hi
      have hw1 : weight out1 = L := (weight_eq_L_iff out1).mpr hall
      omega

/-! ### Part 3: Unpermuted Coordinate View & Exact Covering `iff` Characterization -/

/-- Unpermuted step comparing `A(i)` with `B(φ(i))` for all `i : Fin L` simultaneously. -/
def stepUnperm {L : Nat} (φ : Bij L) (st : (Fin L → Bool) × (Fin L → Bool)) :
    (Fin L → Bool) × (Fin L → Bool) :=
  (fun i => st.1 i && st.2 (φ.toFun i),
   fun j => st.1 (φ.invFun j) || st.2 j)

/-- Cumulative bijections `φ_t` for a schedule starting from accumulated bijection `acc`:
    for `π :: rest`, the current round uses `acc ∘ π`, and the rest accumulates from `acc ∘ π`. -/
def cumBijs {L : Nat} (acc : Bij L) : List (Bij L) → List (Bij L)
  | [] => []
  | π :: rest =>
    let acc' := acc.comp π
    acc' :: cumBijs acc' rest

def finalBij {L : Nat} (acc : Bij L) : List (Bij L) → Bij L
  | [] => acc
  | π :: rest => finalBij (acc.comp π) rest

def runUnperm {L : Nat} : List (Bij L) → (Fin L → Bool) × (Fin L → Bool) →
    (Fin L → Bool) × (Fin L → Bool)
  | [], st => st
  | φ :: rest, st => runUnperm rest (stepUnperm φ st)

/-- **Exact Coordinate-Change Equivalence:**
    Running `sched` on `(r0, r1 ∘ acc)` produces the EXACT same `r0` as running `runUnperm (cumBijs acc sched)`
    on `(r0, r1)`, and `r1_out = B_out ∘ finalBij acc sched`! -/
theorem runSchedule_eq_runUnperm {L : Nat} (sched : List (Bij L)) (acc : Bij L)
    (r0 r1 : Fin L → Bool) :
    let out := runSchedule sched (r0, fun i => r1 (acc.toFun i))
    let uout := runUnperm (cumBijs acc sched) (r0, r1)
    out.1 = uout.1 ∧ out.2 = fun i => uout.2 ((finalBij acc sched).toFun i) := by
  induction sched generalizing acc r0 r1 with
  | nil =>
    exact ⟨rfl, rfl⟩
  | cons π rest ih =>
    simp only [runSchedule, cumBijs, finalBij, runUnperm, step2Reg, stepUnperm]
    let acc' := acc.comp π
    have hstep1 : (fun i => r0 i && r1 (acc.toFun (π.toFun i))) =
                  (fun i => r0 i && r1 (acc'.toFun i)) := rfl
    have hstep2 : (fun i => r0 i || r1 (acc.toFun (π.toFun i))) =
                  (fun i => (fun j => r0 (acc'.invFun j) || r1 j) (acc'.toFun i)) := by
      funext i
      simp [acc', Bij.comp, acc.left_inv, π.left_inv]
    rw [hstep1, hstep2]
    exact ih acc' (fun i => r0 i && r1 (acc'.toFun i)) (fun j => r0 (acc'.invFun j) || r1 j)

/-- Monotonicity of `runUnperm`: `A` can only turn from `true` to `false`, and `B` can only
    turn from `false` to `true`! -/
theorem runUnperm_mono_A {L : Nat} (φs : List (Bij L)) (A B : Fin L → Bool) (i : Fin L) :
    (runUnperm φs (A, B)).1 i = true → A i = true := by
  induction φs generalizing A B with
  | nil => intro h; exact h
  | cons φ rest ih =>
    intro h
    have h1 := ih _ _ h
    exact (Bool.and_eq_true _ _).mp h1 |>.1

theorem runUnperm_mono_B {L : Nat} (φs : List (Bij L)) (A B : Fin L → Bool) (j : Fin L) :
    B j = true → (runUnperm φs (A, B)).2 j = true := by
  induction φs generalizing A B with
  | nil => intro h; exact h
  | cons φ rest ih =>
    intro h
    apply ih
    exact (Bool.or_eq_true _ _).mpr (Or.inr h)

/-- **Soundness Direction:** If `φ ∈ φs` compares `i` with `j` (`φ.toFun i = j`), then
    in `runUnperm φs (A, B)`, we CANNOT have `A_out i = true ∧ B_out j = false`! -/
theorem runUnperm_pair_eliminated {L : Nat} (φs : List (Bij L)) (A B : Fin L → Bool)
    (i j : Fin L) (hcov : ∃ φ ∈ φs, φ.toFun i = j) :
    (runUnperm φs (A, B)).1 i = true → (runUnperm φs (A, B)).2 j = true := by
  induction φs generalizing A B with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hcov
    cases hmem
  | cons φ rest ih =>
    intro hA
    rcases hcov with ⟨ψ, hmem, hψ⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · -- `(i, j)` is compared RIGHT NOW at round `ψ`!
      have hA1 : (stepUnperm ψ (A, B)).1 i = true :=
        runUnperm_mono_A rest _ _ i hA
      simp only [stepUnperm] at hA1
      have ⟨hAi, _⟩ := (Bool.and_eq_true _ _).mp hA1
      have hB1 : (stepUnperm ψ (A, B)).2 j = true := by
        simp only [stepUnperm]
        rw [← hψ, ψ.left_inv]
        exact (Bool.or_eq_true _ _).mpr (Or.inl hAi)
      exact runUnperm_mono_B rest _ _ j hB1
    · exact ih _ _ ⟨ψ, hrest, hψ⟩ hA

/-- **Counterexample Fixed-Point Lemma (Converse Direction):**
    If NO `φ ∈ φs` maps `i0` to `j0`, then the weight-`L` input
      `A(i) = decide (i = i0)` (weight 1), `B(j) = decide (j ≠ j0)` (weight L - 1)
    is a COMPLETE FIXED POINT of `runUnperm φs`! -/
theorem runUnperm_uncovered_fixed {L : Nat} (φs : List (Bij L)) (i0 j0 : Fin L)
    (hmiss : ∀ φ ∈ φs, φ.toFun i0 ≠ j0) :
    let A : Fin L → Bool := fun i => decide (i = i0)
    let B : Fin L → Bool := fun j => decide (j ≠ j0)
    runUnperm φs (A, B) = (A, B) := by
  induction φs with
  | nil => rfl
  | cons φ rest ih =>
    dsimp only
    have hneq : φ.toFun i0 ≠ j0 := hmiss φ (List.mem_cons_self ..)
    have hstep : stepUnperm φ (fun i => decide (i = i0), fun j => decide (j ≠ j0)) =
        (fun i => decide (i = i0), fun j => decide (j ≠ j0)) := by
      apply Prod.ext
      · funext i
        simp only [stepUnperm]
        by_cases hi : i = i0
        · subst hi; simp [hneq]
        · simp [hi]
      · funext j
        simp only [stepUnperm]
        by_cases hj : j = j0
        · subst hj
          have hinv : φ.invFun j ≠ i0 := by
            intro heq; apply hneq
            have := congrArg φ.toFun heq
            simpa [φ.right_inv] using this.symm
          simp [hinv]
        · simp [hj]
    simp only [runUnperm, hstep]
    exact ih (fun ψ hψ => hmiss ψ (List.mem_cons_of_mem φ hψ))

/-- **MAIN THEOREM 1 (Complete `iff` Characterization of Zero-Blend 2-Register `Top-L`):**
    A zero-blend 2-register schedule `sched` solves exact `Top-L` on ALL `2^(2L)` Boolean inputs
    IF AND ONLY IF its cumulative bijections `cumBijs (Bij.id L) sched` cover `Fin L × Fin L`! -/
theorem schedule_topL_iff_covering {L : Nat} (sched : List (Bij L)) :
    SolvesTopL sched ↔ ∀ i j : Fin L, ∃ φ ∈ cumBijs (Bij.id L) sched, φ.toFun i = j := by
  constructor
  · intro hsol i0 j0
    -- Prove by contradiction using the explicit weight-`L` fixed-point input!
    by_cases hex : ∃ φ ∈ cumBijs (Bij.id L) sched, φ.toFun i0 = j0
    · exact hex
    · exfalso
      have hmiss : ∀ φ ∈ cumBijs (Bij.id L) sched, φ.toFun i0 ≠ j0 := by
        intro φ hφ heq; exact hex ⟨φ, hφ, heq⟩
      let A : Fin L → Bool := fun i => decide (i = i0)
      let B : Fin L → Bool := fun j => decide (j ≠ j0)
      have heq := runSchedule_eq_runUnperm sched (Bij.id L) A B
      have hfix := runUnperm_uncovered_fixed (cumBijs (Bij.id L) sched) i0 j0 hmiss
      have hsolAB := hsol A B
      have hno := (isTopL_iff_no_inversion A B _ _ (runSchedule_weight sched A B)).mp hsolAB
      have hAi0 : (runSchedule sched (A, B)).1 i0 = true := by
        have h1 : (runSchedule sched (A, B)).1 = (runUnperm (cumBijs (Bij.id L) sched) (A, B)).1 := heq.1
        rw [h1, hfix]; simp
      let k0 := (finalBij (Bij.id L) sched).invFun j0
      have hBk0 : (runSchedule sched (A, B)).2 k0 = true := hno i0 k0 hAi0
      have h2 : (runSchedule sched (A, B)).2 k0 =
          (runUnperm (cumBijs (Bij.id L) sched) (A, B)).2 ((finalBij (Bij.id L) sched).toFun k0) :=
        congrFun heq.2 k0
      rw [h2, hfix, (finalBij (Bij.id L) sched).right_inv] at hBk0
      simp at hBk0
  · intro hcov r0 r1
    have hwt := runSchedule_weight sched r0 r1
    rw [isTopL_iff_no_inversion r0 r1 _ _ hwt]
    intro i k hi
    have heq := runSchedule_eq_runUnperm sched (Bij.id L) r0 r1
    have hA : (runUnperm (cumBijs (Bij.id L) sched) (r0, r1)).1 i = true := by
      have h1 : (runSchedule sched (r0, r1)).1 = (runUnperm (cumBijs (Bij.id L) sched) (r0, r1)).1 := heq.1
      rw [← h1]; exact hi
    let j := (finalBij (Bij.id L) sched).toFun k
    have hB : (runUnperm (cumBijs (Bij.id L) sched) (r0, r1)).2 j = true :=
      runUnperm_pair_eliminated (cumBijs (Bij.id L) sched) r0 r1 i j (hcov i j) hA
    have h2 : (runSchedule sched (r0, r1)).2 k =
        (runUnperm (cumBijs (Bij.id L) sched) (r0, r1)).2 j := congrFun heq.2 k
    rw [h2]; exact hB

/-! ### Part 4: Exact Round-Count Lower Bound (`R < L` Is Impossible!) -/

/-- Pigeonhole Lemma for Lists on `Fin L`:
    Any list `l : List (Fin L)` with `l.length < L` omits at least one element of `Fin L`! -/
theorem exists_not_mem_of_length_lt {L : Nat} (l : List (Fin L)) (hlen : l.length < L) :
    ∃ y : Fin L, y ∉ l := by
  -- Proof by counting: sum of `1` over `Fin L` is `L`, while sum of `if y ∈ l then 1 else 0` ≤ `l.length`!
  have hle : sumFin (fun y : Fin L => if y ∈ l then 1 else 0) ≤ l.length := by
    clear hlen
    induction l with
    | nil =>
      simp only [List.not_mem_nil, ↓reduceIte, List.length_nil]
      rw [sumFin_zero]
      exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.length_cons]
      have hstep : sumFin (fun y : Fin L => if y ∈ x :: xs then 1 else 0) ≤
          1 + sumFin (fun y : Fin L => if y ∈ xs then 1 else 0) := by
        rw [sumFin_split_one x (fun y => if y ∈ x :: xs then 1 else 0)]
        rw [sumFin_split_one x (fun y => if y ∈ xs then 1 else 0)]
        have hrest :
            sumFin (fun y : Fin L => if y = x then 0 else if y ∈ x :: xs then 1 else 0) =
            sumFin (fun y : Fin L => if y = x then 0 else if y ∈ xs then 1 else 0) := by
          apply sumFin_congr
          intro y
          by_cases hyx : y = x
          · simp [hyx]
          · simp [hyx, List.mem_cons]
        rw [hrest]
        simp only [List.mem_cons_self, ↓reduceIte]
        omega
      omega
  have hlt : sumFin (fun y : Fin L => if y ∈ l then 1 else 0) < L := Nat.lt_of_le_of_lt hle hlen
  -- If every `y` were in `l`, the sum would equal `L`, contradiction!
  have hne : weight (fun y : Fin L => decide (y ∈ l)) ≠ L := by
    unfold weight
    have heq : sumFin (fun y : Fin L => if decide (y ∈ l) then 1 else 0) =
               sumFin (fun y : Fin L => if y ∈ l then 1 else 0) := by
      apply sumFin_congr; intro y; by_cases h : y ∈ l <;> simp [h]
    rw [heq]; omega
  -- Extract witness `y` with `decide (y ∈ l) = false`:
  have hnotall : ¬ ∀ y : Fin L, decide (y ∈ l) = true := fun h =>
    hne ((weight_eq_L_iff (fun y : Fin L => decide (y ∈ l))).mpr h)
  -- Constructively find `y` in `List.finRange L` with `y ∉ l`:
  suffices ∀ (m : List (Fin L)), (¬ ∀ y ∈ m, y ∈ l) → ∃ y, y ∉ l by
    apply this (List.finRange L)
    intro hall
    apply hnotall
    intro y
    exact decide_eq_true (hall y (List.mem_finRange y))
  intro m
  induction m with
  | nil => intro h; exfalso; apply h; intro _ hy; cases hy
  | cons a as ih =>
    intro h
    by_cases ha : a ∈ l
    · apply ih
      intro hall
      apply h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ha
      · exact hall y hy'
    · exact ⟨a, ha⟩

theorem cumBijs_length {L : Nat} (acc : Bij L) (sched : List (Bij L)) :
    (cumBijs acc sched).length = sched.length := by
  induction sched generalizing acc with
  | nil => rfl
  | cons π rest ih =>
    simp only [cumBijs, List.length_cons, ih]

/-- **MAIN THEOREM 2 (Exact Round-Count Lower Bound: `R < L` Is Impossible!):**
    For EVERY `L ≥ 1` and ANY zero-blend 2-register schedule `sched` with `sched.length < L`
    (even with arbitrary lane bijections at every round!), `sched` CANNOT solve `Top-L`! -/
theorem zero_blend_rounds_lower_bound {L : Nat} (hL : 1 ≤ L) (sched : List (Bij L))
    (hshort : sched.length < L) :
    ¬ SolvesTopL sched := by
  intro hsol
  have hcov := (schedule_topL_iff_covering sched).mp hsol
  let i0 : Fin L := ⟨0, by omega⟩
  let visited : List (Fin L) := (cumBijs (Bij.id L) sched).map (fun φ => φ.toFun i0)
  have hlen : visited.length < L := by
    simp [visited, List.length_map, cumBijs_length, hshort]
  obtain ⟨j0, hj0⟩ := exists_not_mem_of_length_lt visited hlen
  obtain ⟨φ, hφ, hmap⟩ := hcov i0 j0
  exact hj0 (List.mem_map.mpr ⟨φ, hφ, hmap⟩)

/-! ### Part 5: Universal Soundness for Any Transitive `L`-Cycle `σ` -/

/-- Iterate a bijection `σ` `t` times. -/
def Bij.pow {L : Nat} (σ : Bij L) : Nat → Bij L
  | 0 => Bij.id L
  | t + 1 => (σ.pow t).comp σ

/-- Cyclic schedule of `L` rounds: round 0 uses `id`, rounds `1 .. L - 1` each apply `σ`!
    (`L` rounds, `L - 1` shuffles, `0` blends!) -/
def cyclicSchedule {L : Nat} (σ : Bij L) : List (Bij L) :=
  match L with
  | 0 => []
  | m + 1 => Bij.id (m + 1) :: List.replicate m σ

private theorem cumBijs_replicate {L : Nat} (acc σ : Bij L) (k : Nat) :
    ∀ t, t < k → acc.comp (σ.pow (t + 1)) ∈ cumBijs acc (List.replicate k σ) := by
  induction k generalizing acc with
  | zero => intro _ ht; omega
  | succ m ih =>
    intro t ht
    simp only [List.replicate_succ, cumBijs, List.mem_cons]
    cases t with
    | zero =>
      left
      simp [Bij.pow, Bij.comp, Bij.id]
    | succ r =>
      right
      have h1 := ih (acc.comp σ) r (by omega)
      -- Show `(acc.comp σ).comp (σ.pow (r + 1)) = acc.comp (σ.pow (r + 2))`!
      have hpow_shift : ∀ (n : Nat), (acc.comp σ).comp (σ.pow n) = acc.comp (σ.pow (n + 1)) := by
        intro n
        induction n with
        | zero =>
          cases acc; cases σ; rfl
        | succ d ihd =>
          have hassoc : ∀ (a b c : Bij L), (a.comp b).comp c = a.comp (b.comp c) := by
            intro a b c; cases a; cases b; cases c; rfl
          simp only [Bij.pow]
          rw [← hassoc, ihd]
          rfl
      rw [hpow_shift (r + 1)] at h1
      exact h1

/-- **MAIN THEOREM 3 (Universal Transitive `L`-Cycle Soundness):**
    For EVERY `L ≥ 1` and EVERY transitive `L`-cycle `σ` on `Fin L`
    (`∀ i j, ∃ t < L, (σ.pow t).toFun i = j`), `cyclicSchedule σ` (`L` rounds,
    `L - 1` shuffles, `0` blends) solves exact `Top-L` on ALL `2^(2L)` Boolean inputs! -/
theorem cyclic_schedule_topL_sound {L : Nat} (hL : 1 ≤ L) (σ : Bij L)
    (htrans : ∀ i j : Fin L, ∃ t, t < L ∧ (σ.pow t).toFun i = j) :
    SolvesTopL (cyclicSchedule σ) := by
  rw [schedule_topL_iff_covering]
  cases L with
  | zero => omega
  | succ m =>
    intro i j
    obtain ⟨t, ht, hmap⟩ := htrans i j
    simp only [cyclicSchedule, cumBijs, List.mem_cons]
    have hid : (Bij.id (m + 1)).comp (Bij.id (m + 1)) = Bij.id (m + 1) := rfl
    rw [hid]
    cases t with
    | zero =>
      exact ⟨Bij.id (m + 1), Or.inl rfl, hmap⟩
    | succ r =>
      have hmem := cumBijs_replicate (Bij.id (m + 1)) σ m r (by omega)
      refine ⟨(Bij.id (m + 1)).comp (σ.pow (r + 1)), Or.inr hmem, ?_⟩
      simpa [Bij.comp, Bij.id] using hmap

/-! ### Part 6: Exact Cross-Block Shuffle Lower Bound & ℤ_B × ℤ_4 Cayley Optimality -/

/-- Block index `i / W : Fin B` when `L = W * B` (`W ≥ 1`). -/
def blockOf {W B : Nat} (_hW : 1 ≤ W) (x : Fin (W * B)) : Fin B :=
  ⟨x.val / W, Nat.div_lt_of_lt_mul x.isLt⟩

/-- A permutation `π` on `Fin (W * B)` is *intra-block* if it preserves every lane's block. -/
def IsIntraBlock {W B : Nat} (hW : 1 ≤ W) (π : Bij (W * B)) : Prop :=
  ∀ x : Fin (W * B), blockOf hW (π.toFun x) = blockOf hW x

theorem IsIntraBlock.inv {W B : Nat} {hW : 1 ≤ W} {π : Bij (W * B)} (h : IsIntraBlock hW π) :
    ∀ y : Fin (W * B), blockOf hW (π.invFun y) = blockOf hW y := by
  intro y
  have := h (π.invFun y)
  rw [π.right_inv] at this
  exact this.symm

/-- Number of cross-block permutations in a schedule (decidable via `∀ x : Fin (W*B)`). -/
def isCrossBlockBool {W B : Nat} (hW : 1 ≤ W) (π : Bij (W * B)) : Bool :=
  (List.finRange (W * B)).any (fun x => decide (blockOf hW (π.toFun x) ≠ blockOf hW x))

theorem isCrossBlockBool_false_iff {W B : Nat} (hW : 1 ≤ W) (π : Bij (W * B)) :
    isCrossBlockBool hW π = false ↔ IsIntraBlock hW π := by
  unfold isCrossBlockBool IsIntraBlock
  constructor
  · intro h x
    have hnot := (List.any_eq_false.mp h) x (List.mem_finRange x)
    simp only [decide_eq_true_eq] at hnot
    cases hdec : decide (blockOf hW (π.toFun x) = blockOf hW x)
    · exfalso
      have hne : blockOf hW (π.toFun x) ≠ blockOf hW x := of_decide_eq_false hdec
      exact hnot hne
    · exact of_decide_eq_true hdec
  · intro h
    apply List.any_eq_false.mpr
    intro x _
    simp [h x]

/-- Count of cross-block permutations in a schedule `sched`. -/
def crossBlockCount {W B : Nat} (hW : 1 ≤ W) : List (Bij (W * B)) → Nat
  | [] => 0
  | π :: rest => (if isCrossBlockBool hW π then 1 else 0) + crossBlockCount hW rest

/-- Key Block-Trajectory Lemma:
    Fix `j0 : Fin (W * B)`. Tracking `blockOf hW (φ.invFun j0)` across `φ ∈ cumBijs acc sched`
    produces a list of blocks whose distinct values are covered by a list of length
    `≤ 1 + crossBlockCount hW sched` (the initial block `blockOf hW (acc.invFun j0)` plus
    at most 1 new block per cross-block permutation!). -/
private theorem block_trajectory_covered {W B : Nat} (hW : 1 ≤ W)
    (acc : Bij (W * B)) (sched : List (Bij (W * B))) (j0 : Fin (W * B)) :
    ∃ bs : List (Fin B),
      bs.length ≤ 1 + crossBlockCount hW sched ∧
      blockOf hW (acc.invFun j0) ∈ bs ∧
      ∀ φ ∈ cumBijs acc sched, blockOf hW (φ.invFun j0) ∈ bs := by
  induction sched generalizing acc with
  | nil =>
    refine ⟨[blockOf hW (acc.invFun j0)], by simp [crossBlockCount], List.mem_cons_self .., ?_⟩
    intro _ h; cases h
  | cons π rest ih =>
    let acc' := acc.comp π
    obtain ⟨bs, hlen, hacc'_mem, hrest⟩ := ih acc'
    by_cases hcross : isCrossBlockBool hW π = true
    · -- Cross-block step: add `blockOf hW (acc.invFun j0)` to `bs`, increasing length by 1!
      refine ⟨blockOf hW (acc.invFun j0) :: bs, ?_, List.mem_cons_self .., ?_⟩
      · simp only [List.length_cons, crossBlockCount, hcross, ↓reduceIte]
        omega
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hmem
        · exact List.mem_cons_of_mem _ hacc'_mem
        · exact List.mem_cons_of_mem _ (hrest φ hmem)
    · -- Intra-block step: `blockOf hW (acc'.invFun j0) = blockOf hW (acc.invFun j0)`!
      have hfalse : isCrossBlockBool hW π = false := Bool.eq_false_iff.mpr hcross
      have hintra : IsIntraBlock hW π := (isCrossBlockBool_false_iff hW π).mp hfalse
      have hsame : blockOf hW (acc'.invFun j0) = blockOf hW (acc.invFun j0) := by
        simp only [acc', Bij.comp]
        exact hintra.inv (acc.invFun j0)
      refine ⟨bs, ?_, hsame ▸ hacc'_mem, ?_⟩
      · simp only [crossBlockCount, hfalse, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hlen
      · intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hmem
        · exact hacc'_mem
        · exact hrest φ hmem

/-- **MAIN THEOREM 4 (Exact Cross-Block Shuffle Lower Bound):**
    For EVERY `W ≥ 1, B ≥ 1` (`L = W * B`), ANY zero-blend 2-register schedule `sched`
    that solves `Top-(W * B)` MUST contain at least `B - 1` cross-block shuffles!
    In particular, for 128-bit SIMD lanes (`W = 4`), EVERY `Top-L` zero-blend schedule
    requires at least `L / 4 - 1` cross-128b shuffles! -/
theorem cross_block_lower_bound {W B : Nat} (hW : 1 ≤ W) (hB : 1 ≤ B)
    (sched : List (Bij (W * B))) (hsol : SolvesTopL sched) :
    B - 1 ≤ crossBlockCount hW sched := by
  have hcov := (schedule_topL_iff_covering sched).mp hsol
  let j0 : Fin (W * B) := ⟨0, by
    have : 1 * 1 ≤ W * B := Nat.mul_le_mul hW hB
    omega⟩
  obtain ⟨bs, hlen, _, hmem⟩ := block_trajectory_covered hW (Bij.id (W * B)) sched j0
  -- Every block `b : Fin B` must appear in `bs`!
  have hall : ∀ b : Fin B, b ∈ bs := by
    intro b
    let rep : Fin (W * B) := ⟨W * b.val, by
      have : b.val + 1 ≤ B := b.isLt
      have hmul := Nat.mul_le_mul_left W this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega⟩
    obtain ⟨φ, hφ, hmap⟩ := hcov rep j0
    have hinv : φ.invFun j0 = rep := by
      rw [← hmap, φ.left_inv]
    have hblk : blockOf hW (φ.invFun j0) = b := by
      rw [hinv]
      apply Fin.ext
      simp only [blockOf, rep]
      exact Nat.mul_div_right b.val (by omega)
    rw [← hblk]
    exact hmem φ hφ
  -- Therefore `bs.length ≥ B` (otherwise `exists_not_mem_of_length_lt` finds a missing block)!
  have hge : B ≤ bs.length := by
    by_cases hlt : bs.length < B
    · exfalso
      obtain ⟨b, hb⟩ := exists_not_mem_of_length_lt bs hlt
      exact hb (hall b)
    · omega
  omega

/-! ### Part 7: The Exact-Optimal ℤ_B × ℤ_4 Cayley Schedule (`L = 4 * B`) -/

/-- Intra-128b 4-lane cyclic rotation `(b, w) ↦ (b, (w + 1) % 4)` (`vpshufd`). -/
def intraRot4 (B : Nat) : Bij (4 * B) where
  toFun := fun x =>
    ⟨4 * (x.val / 4) + (x.val + 1) % 4, by
      have hdiv : x.val / 4 < B := Nat.div_lt_of_lt_mul x.isLt
      have hmod : (x.val + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      omega⟩
  invFun := fun y =>
    ⟨4 * (y.val / 4) + (y.val + 3) % 4, by
      have hdiv : y.val / 4 < B := Nat.div_lt_of_lt_mul y.isLt
      have hmod : (y.val + 3) % 4 < 4 := Nat.mod_lt _ (by omega)
      omega⟩
  left_inv := fun x => by
    apply Fin.ext
    dsimp only
    have h1 : (4 * (x.val / 4) + (x.val + 1) % 4) / 4 = x.val / 4 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
    rw [h1]
    have h2 : (4 * (x.val / 4) + (x.val + 1) % 4 + 3) % 4 = x.val % 4 := by
      have : 4 * (x.val / 4) + (x.val + 1) % 4 + 3 = 4 * (x.val / 4) + ((x.val + 1) % 4 + 3) := by omega
      rw [this, Nat.mul_add_mod]
      omega
    rw [h2]
    exact Nat.div_add_mod x.val 4
  right_inv := fun y => by
    apply Fin.ext
    dsimp only
    have h1 : (4 * (y.val / 4) + (y.val + 3) % 4) / 4 = y.val / 4 := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
    rw [h1]
    have h2 : (4 * (y.val / 4) + (y.val + 3) % 4 + 1) % 4 = y.val % 4 := by
      have : 4 * (y.val / 4) + (y.val + 3) % 4 + 1 = 4 * (y.val / 4) + ((y.val + 3) % 4 + 1) := by omega
      rw [this, Nat.mul_add_mod]
      omega
    rw [h2]
    exact Nat.div_add_mod y.val 4

/-- Cross-128b block rotation `(b, w) ↦ ((b + 1) % B, w)` (`vperm2i128` / `valignd`). -/
def crossRot4 (B : Nat) (hB : 1 ≤ B) : Bij (4 * B) where
  toFun := fun x =>
    ⟨(x.val + 4) % (4 * B), Nat.mod_lt _ (by omega)⟩
  invFun := fun y =>
    ⟨(y.val + 4 * B - 4) % (4 * B), Nat.mod_lt _ (by omega)⟩
  left_inv := fun x => by
    apply Fin.ext
    dsimp only
    have hx := x.isLt
    by_cases hlt : x.val + 4 < 4 * B
    · rw [Nat.mod_eq_of_lt hlt]
      have hrew : x.val + 4 + 4 * B - 4 = 4 * B * 1 + x.val := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    · have hsub : x.val + 4 = 4 * B * 1 + (x.val + 4 - 4 * B) := by omega
      have hrem : (x.val + 4 - 4 * B) % (4 * B) = x.val + 4 - 4 * B := Nat.mod_eq_of_lt (by omega)
      rw [hsub, Nat.mul_add_mod, hrem]
      have hrew : x.val + 4 - 4 * B + 4 * B - 4 = x.val := by omega
      rw [hrew, Nat.mod_eq_of_lt hx]
  right_inv := fun y => by
    apply Fin.ext
    dsimp only
    have hy := y.isLt
    by_cases hlt : y.val < 4
    · have hrew : y.val + 4 * B - 4 < 4 * B := by omega
      rw [Nat.mod_eq_of_lt hrew]
      have hrew2 : y.val + 4 * B - 4 + 4 = 4 * B * 1 + y.val := by omega
      rw [hrew2, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    · have hsub : y.val + 4 * B - 4 = 4 * B * 1 + (y.val - 4) := by omega
      have hrem : (y.val - 4) % (4 * B) = y.val - 4 := Nat.mod_eq_of_lt (by omega)
      rw [hsub, Nat.mul_add_mod, hrem]
      have hrew : y.val - 4 + 4 = y.val := by omega
      rw [hrew, Nat.mod_eq_of_lt hy]

theorem intraRot4_isIntra (B : Nat) : IsIntraBlock (W := 4) (B := B) (by omega) (intraRot4 B) := by
  intro x
  apply Fin.ext
  simp only [blockOf, intraRot4]
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]

/-- One 4-round intra-block burst: `[intraRot4, intraRot4, intraRot4]` (3 intra-128b shuffles). -/
def intraBurst (B : Nat) : List (Bij (4 * B)) :=
  [intraRot4 B, intraRot4 B, intraRot4 B]

/-- Recursive builder for the `B - 1` cross-block bursts + `B` intra-block bursts:
    `cayleyTail B 0 = intraBurst B` (3 intra shuffles),
    `cayleyTail B (k + 1) = intraBurst B ++ [crossRot4 B] ++ cayleyTail B k`. -/
def cayleyTail (B : Nat) (hB : 1 ≤ B) : Nat → List (Bij (4 * B))
  | 0 => intraBurst B
  | k + 1 => intraBurst B ++ [crossRot4 B hB] ++ cayleyTail B hB k

/-- **The Exact-Optimal ℤ_B × ℤ_4 Cayley Top-(4B) Schedule:**
    Round 0: `id`, followed by `B` bursts of 3 `intraRot4`s separated by `B - 1` `crossRot4`s!
    Matches `simd2_2x8_topk8_r8_1cross.json` (`B = 2`) and `simd2_2x16_topk16_r16_3cross.json`
    (`B = 4`) instruction-for-instruction! -/
def cayleySchedule (B : Nat) (hB : 1 ≤ B) : List (Bij (4 * B)) :=
  Bij.id (4 * B) :: cayleyTail B hB (B - 1)

theorem cayleyTail_length (B : Nat) (hB : 1 ≤ B) (k : Nat) :
    (cayleyTail B hB k).length = 4 * k + 3 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [cayleyTail, intraBurst, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem cayleySchedule_length (B : Nat) (hB : 1 ≤ B) :
    (cayleySchedule B hB).length = 4 * B := by
  simp only [cayleySchedule, List.length_cons, cayleyTail_length]
  omega

private theorem crossBlockCount_append {W B : Nat} (hW : 1 ≤ W) (l1 l2 : List (Bij (W * B))) :
    crossBlockCount hW (l1 ++ l2) = crossBlockCount hW l1 + crossBlockCount hW l2 := by
  induction l1 with
  | nil => simp [crossBlockCount]
  | cons x xs ih =>
    simp only [List.cons_append, crossBlockCount, ih]
    omega

theorem cayleySchedule_crossBlockCount (B : Nat) (hB : 1 ≤ B) :
    crossBlockCount (W := 4) (B := B) (by omega) (cayleySchedule B hB) ≤ B - 1 := by
  have hid_intra : isCrossBlockBool (W := 4) (B := B) (by omega) (Bij.id (4 * B)) = false :=
    (isCrossBlockBool_false_iff _ _).mpr (fun _ => rfl)
  have hintra_false : isCrossBlockBool (W := 4) (B := B) (by omega) (intraRot4 B) = false :=
    (isCrossBlockBool_false_iff _ _).mpr (intraRot4_isIntra B)
  have htail : ∀ k, crossBlockCount (W := 4) (B := B) (by omega) (cayleyTail B hB k) ≤ k := by
    intro k
    induction k with
    | zero =>
      simp [cayleyTail, intraBurst, crossBlockCount, hintra_false]
    | succ m ih =>
      simp only [cayleyTail, crossBlockCount_append]
      have h1 : crossBlockCount (W := 4) (B := B) (by omega) (intraBurst B) = 0 := by
        simp [intraBurst, crossBlockCount, hintra_false]
      have h2 : crossBlockCount (W := 4) (B := B) (by omega) [crossRot4 B hB] ≤ 1 := by
        simp only [crossBlockCount, Nat.add_zero]
        cases isCrossBlockBool (W := 4) (B := B) (by omega) (crossRot4 B hB) <;> simp
      omega
  simp only [cayleySchedule, crossBlockCount, hid_intra, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  exact htail (B - 1)

/-- Closed-form action of `cayleyBij B q r` (applying `q` cross-rotations and `r` intra-rotations):
    maps `(b, w)` to `((b + q) % B, (w + r) % 4)`. -/
def cayleyAction (B : Nat) (hB : 1 ≤ B) (q r : Nat) (x : Fin (4 * B)) : Fin (4 * B) :=
  ⟨4 * ((x.val / 4 + q) % B) + (x.val + r) % 4, by
    have h1 : (x.val / 4 + q) % B < B := Nat.mod_lt _ (by omega)
    have h2 : (x.val + r) % 4 < 4 := Nat.mod_lt _ (by omega)
    omega⟩

private theorem cayleyAction_intra (B : Nat) (hB : 1 ≤ B) (q r : Nat) (x : Fin (4 * B)) :
    cayleyAction B hB q r ((intraRot4 B).toFun x) = cayleyAction B hB q (r + 1) x := by
  apply Fin.ext
  simp only [cayleyAction, intraRot4]
  have hdiv : (4 * (x.val / 4) + (x.val + 1) % 4) / 4 = x.val / 4 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.add_zero]
  rw [hdiv]
  have hmod : (4 * (x.val / 4) + (x.val + 1) % 4 + r) % 4 = (x.val + (r + 1)) % 4 := by
    have : 4 * (x.val / 4) + (x.val + 1) % 4 + r = 4 * (x.val / 4) + ((x.val + 1) % 4 + r) := by omega
    rw [this, Nat.mul_add_mod]
    omega
  rw [hmod]

private theorem cayleyAction_cross (B : Nat) (hB : 1 ≤ B) (q r : Nat) (x : Fin (4 * B)) :
    cayleyAction B hB q r ((crossRot4 B hB).toFun x) = cayleyAction B hB (q + 1) r x := by
  apply Fin.ext
  simp only [cayleyAction, crossRot4]
  have hx := x.isLt
  have hdiv_lt : x.val / 4 < B := Nat.div_lt_of_lt_mul x.isLt
  have hdiv_mod : x.val = 4 * (x.val / 4) + x.val % 4 := (Nat.div_add_mod x.val 4).symm
  have hx4 : x.val % 4 < 4 := Nat.mod_lt _ (by omega)
  by_cases hwrap : x.val + 4 < 4 * B
  · rw [Nat.mod_eq_of_lt hwrap]
    have hd : (x.val + 4) / 4 = x.val / 4 + 1 := by
      have : x.val + 4 = 4 * (x.val / 4 + 1) + x.val % 4 := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx4, Nat.add_zero]
    have hm : (x.val + 4 + r) % 4 = (x.val + r) % 4 := by
      have : x.val + 4 + r = 4 * 1 + (x.val + r) := by omega
      rw [this, Nat.mul_add_mod]
    rw [hd, hm]
    have hadd : x.val / 4 + 1 + q = x.val / 4 + (q + 1) := by omega
    rw [hadd]
  · have hsub : x.val + 4 = 4 * B * 1 + (x.val % 4) := by
      have : x.val / 4 = B - 1 := by omega
      omega
    have hrem : (x.val % 4) % (4 * B) = x.val % 4 := Nat.mod_eq_of_lt (by omega)
    rw [hsub, Nat.mul_add_mod, hrem]
    have hd : (x.val % 4) / 4 = 0 := Nat.div_eq_of_lt hx4
    have hblk : x.val / 4 = B - 1 := by omega
    have hmod4 : (x.val % 4 + r) % 4 = (x.val + r) % 4 := by
      have : x.val + r = 4 * (x.val / 4) + (x.val % 4 + r) := by omega
      rw [this, Nat.mul_add_mod]
    rw [hd, hmod4, hblk]
    have hmodB : (0 + q) % B = (B - 1 + (q + 1)) % B := by
      have : B - 1 + (q + 1) = B * 1 + q := by omega
      rw [this, Nat.mul_add_mod, Nat.zero_add]
    rw [hmodB]

private theorem cumBijs_append {L : Nat} (acc : Bij L) (l1 l2 : List (Bij L)) :
    cumBijs acc (l1 ++ l2) = cumBijs acc l1 ++ cumBijs (finalBij acc l1) l2 := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons π rest ih =>
    simp only [List.cons_append, cumBijs, finalBij, ih]

/-- Every `(q, r)` with `q ≤ k` and `r < 4` is hit by `cumBijs acc (cayleyTail B hB k)`
    when `acc.toFun = cayleyAction B hB q0 r0`! -/
private theorem cayleyTail_hits (B : Nat) (hB : 1 ≤ B) (k : Nat) :
    ∀ (acc : Bij (4 * B)) (q0 r0 : Nat),
      (∀ x, acc.toFun x = cayleyAction B hB q0 r0 x) →
      ∀ dq dr, dq ≤ k → dr < 4 →
        ∃ φ ∈ acc :: cumBijs acc (cayleyTail B hB k),
          ∀ x, φ.toFun x = cayleyAction B hB (q0 + dq) (r0 + 3 * dq + dr) x := by
  induction k with
  | zero =>
    intro acc q0 r0 hacc dq dr hdq hdr
    have h0 : dq = 0 := by omega
    subst h0
    simp only [Nat.add_zero, Nat.mul_zero, cayleyTail, intraBurst, cumBijs, List.mem_cons]
    have h1 : ∀ x, (acc.comp (intraRot4 B)).toFun x = cayleyAction B hB q0 (r0 + 1) x := by
      intro x; change acc.toFun ((intraRot4 B).toFun x) = _; rw [hacc, cayleyAction_intra]
    have h2 : ∀ x, ((acc.comp (intraRot4 B)).comp (intraRot4 B)).toFun x =
        cayleyAction B hB q0 (r0 + 2) x := by
      intro x; change (acc.comp (intraRot4 B)).toFun ((intraRot4 B).toFun x) = _; rw [h1, cayleyAction_intra]
    have h3 : ∀ x, (((acc.comp (intraRot4 B)).comp (intraRot4 B)).comp (intraRot4 B)).toFun x =
        cayleyAction B hB q0 (r0 + 3) x := by
      intro x
      change ((acc.comp (intraRot4 B)).comp (intraRot4 B)).toFun ((intraRot4 B).toFun x) = _
      rw [h2, cayleyAction_intra]
    match dr with
    | 0 => exact ⟨acc, Or.inl rfl, hacc⟩
    | 1 => exact ⟨_, Or.inr (Or.inl rfl), h1⟩
    | 2 => exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h2⟩
    | 3 => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h3⟩
    | n + 4 => omega
  | succ m ih =>
    intro acc q0 r0 hacc dq dr hdq hdr
    have h1 : ∀ x, (acc.comp (intraRot4 B)).toFun x = cayleyAction B hB q0 (r0 + 1) x := by
      intro x; change acc.toFun ((intraRot4 B).toFun x) = _; rw [hacc, cayleyAction_intra]
    have h2 : ∀ x, ((acc.comp (intraRot4 B)).comp (intraRot4 B)).toFun x =
        cayleyAction B hB q0 (r0 + 2) x := by
      intro x; change (acc.comp (intraRot4 B)).toFun ((intraRot4 B).toFun x) = _; rw [h1, cayleyAction_intra]
    have h3 : ∀ x, (((acc.comp (intraRot4 B)).comp (intraRot4 B)).comp (intraRot4 B)).toFun x =
        cayleyAction B hB q0 (r0 + 3) x := by
      intro x
      change ((acc.comp (intraRot4 B)).comp (intraRot4 B)).toFun ((intraRot4 B).toFun x) = _
      rw [h2, cayleyAction_intra]
    let acc3 := ((acc.comp (intraRot4 B)).comp (intraRot4 B)).comp (intraRot4 B)
    let accNext := acc3.comp (crossRot4 B hB)
    have hnext : ∀ x, accNext.toFun x = cayleyAction B hB (q0 + 1) (r0 + 3) x := by
      intro x; change acc3.toFun ((crossRot4 B hB).toFun x) = _; rw [h3, cayleyAction_cross]
    have hexpand : cayleyTail B hB (m + 1) =
        intraRot4 B :: intraRot4 B :: intraRot4 B :: crossRot4 B hB :: cayleyTail B hB m := rfl
    rw [hexpand]
    simp only [cumBijs, List.mem_cons]
    cases dq with
    | zero =>
      simp only [Nat.add_zero, Nat.mul_zero]
      match dr with
      | 0 => exact ⟨acc, Or.inl rfl, hacc⟩
      | 1 => exact ⟨_, Or.inr (Or.inl rfl), h1⟩
      | 2 => exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h2⟩
      | 3 => exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h3⟩
      | n + 4 => omega
    | succ dq' =>
      obtain ⟨φ, hφ, hφ_act⟩ := ih accNext (q0 + 1) (r0 + 3) hnext dq' dr (by omega) hdr
      refine ⟨φ, ?_, ?_⟩
      · rcases List.mem_cons.mp hφ with rfl | hmem
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmem))))
      · intro x
        rw [hφ_act x]
        have ha1 : q0 + 1 + dq' = q0 + (dq' + 1) := by omega
        have ha2 : r0 + 3 + 3 * dq' + dr = r0 + 3 * (dq' + 1) + dr := by omega
        rw [ha1, ha2]

/-- **MAIN THEOREM 5 (Exact-Optimal ℤ_B × ℤ_4 Cayley Top-(4B) Soundness):**
    For EVERY `B ≥ 1`, `cayleySchedule B hB` solves exact `Top-(4B)` on ALL `2^(8B)`
    Boolean inputs! -/
theorem cayley_ZBxZ4_topL_sound (B : Nat) (hB : 1 ≤ B) :
    SolvesTopL (cayleySchedule B hB) := by
  rw [schedule_topL_iff_covering]
  intro i j
  have hid : ∀ x : Fin (4 * B), (Bij.id (4 * B)).toFun x = cayleyAction B hB 0 0 x := by
    intro x
    apply Fin.ext
    simp only [Bij.id, cayleyAction, Nat.add_zero]
    have hdiv : x.val / 4 < B := Nat.div_lt_of_lt_mul x.isLt
    rw [Nat.mod_eq_of_lt hdiv]
    exact (Nat.div_add_mod x.val 4).symm
  -- Choose `dq = (j/4 + B - i/4) % B < B` and `dr = (j%4 + 4 - (i + 3*dq)%4) % 4 < 4`!
  let dq := (j.val / 4 + B - i.val / 4) % B
  let dr := (j.val % 4 + 4 - (i.val + 3 * dq) % 4) % 4
  have hdq_le : dq ≤ B - 1 := by
    have : dq < B := Nat.mod_lt _ (by omega)
    omega
  have hdr_lt : dr < 4 := Nat.mod_lt _ (by omega)
  obtain ⟨φ, hφ, hact⟩ := cayleyTail_hits B hB (B - 1) (Bij.id (4 * B)) 0 0 hid dq dr hdq_le hdr_lt
  refine ⟨φ, ?_, ?_⟩
  · simpa [cayleySchedule, cumBijs, Bij.comp, Bij.id] using hφ
  · rw [hact i]
    apply Fin.ext
    simp only [cayleyAction, Nat.zero_add]
    have hi_blk : i.val / 4 < B := Nat.div_lt_of_lt_mul i.isLt
    have hj_blk : j.val / 4 < B := Nat.div_lt_of_lt_mul j.isLt
    have hblk_eq : (i.val / 4 + dq) % B = j.val / 4 := by
      dsimp only [dq]
      have h1 : (i.val / 4 + (j.val / 4 + B - i.val / 4) % B) % B =
          (i.val / 4 + (j.val / 4 + B - i.val / 4)) % B := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : i.val / 4 + (j.val / 4 + B - i.val / 4) = B * 1 + j.val / 4 := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_blk]
    have hlane_eq : (i.val + (3 * dq + dr)) % 4 = j.val % 4 := by
      dsimp only [dr]
      have hassoc : i.val + (3 * dq + (j.val % 4 + 4 - (i.val + 3 * dq) % 4) % 4) =
          (i.val + 3 * dq) + (j.val % 4 + 4 - (i.val + 3 * dq) % 4) % 4 := by omega
      rw [hassoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hm1 : (i.val + 3 * dq) % 4 < 4 := Nat.mod_lt _ (by omega)
      have hm2 : j.val % 4 < 4 := Nat.mod_lt _ (by omega)
      have hd := Nat.div_add_mod (i.val + 3 * dq) 4
      have hrew : (i.val + 3 * dq) + (j.val % 4 + 4 - (i.val + 3 * dq) % 4) =
          4 * ((i.val + 3 * dq) / 4 + 1) + j.val % 4 := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hm2]
    rw [hblk_eq, hlane_eq]
    exact Nat.div_add_mod j.val 4

/-- **MAIN THEOREM 6 (Exact Simultaneous Optimality of ℤ_B × ℤ_4 Cayley):**
    For EVERY `B ≥ 1` (`L = 4 * B`), `cayleySchedule B hB` simultaneously achieves:
      1. Exact `Top-(4B)` correctness on all `2^(8B)` Boolean inputs,
      2. Exact minimum round count `4 * B` (`4 * B - 1` shuffles, `0` blends),
      3. Exact minimum cross-128b shuffle count `B - 1`! -/
theorem cayley_ZBxZ4_exact_optimal (B : Nat) (hB : 1 ≤ B) :
    SolvesTopL (cayleySchedule B hB) ∧
    (cayleySchedule B hB).length = 4 * B ∧
    crossBlockCount (W := 4) (B := B) (by omega) (cayleySchedule B hB) = B - 1 := by
  have hsound := cayley_ZBxZ4_topL_sound B hB
  have hlen := cayleySchedule_length B hB
  have hle := cayleySchedule_crossBlockCount B hB
  have hge := cross_block_lower_bound (W := 4) (B := B) (by omega) hB (cayleySchedule B hB) hsound
  exact ⟨hsound, hlen, Nat.le_antisymm hle hge⟩

/-- Concrete hardware corollaries: AVX2 `2×8 → Top-8` (1 cross-128b) & AVX-512 `2×16 → Top-16` (3 cross-128b). -/
theorem avx2_2x8_exact_optimal :
    SolvesTopL (cayleySchedule 2 (by omega)) ∧
    (cayleySchedule 2 (by omega)).length = 8 ∧
    crossBlockCount (W := 4) (B := 2) (by omega) (cayleySchedule 2 (by omega)) = 1 :=
  cayley_ZBxZ4_exact_optimal 2 (by omega)

theorem avx512_2x16_exact_optimal :
    SolvesTopL (cayleySchedule 4 (by omega)) ∧
    (cayleySchedule 4 (by omega)).length = 16 ∧
    crossBlockCount (W := 4) (B := 4) (by omega) (cayleySchedule 4 (by omega)) = 3 :=
  cayley_ZBxZ4_exact_optimal 4 (by omega)

end CayleyTopL

#print axioms CayleyTopL.schedule_topL_iff_covering
#print axioms CayleyTopL.zero_blend_rounds_lower_bound
#print axioms CayleyTopL.cyclic_schedule_topL_sound
#print axioms CayleyTopL.cross_block_lower_bound
#print axioms CayleyTopL.cayley_ZBxZ4_topL_sound
#print axioms CayleyTopL.cayley_ZBxZ4_exact_optimal
