/-
  Machine-checked Lean 4 formalization of Exact `Sort3` DPX Optimality and the
  General Hollow-Triangle-Free `ByzTrim3` Byzantine Trimmed Mean Theorem:

    1. Exact DPX Sorting Depth Optimality (`dpx_depth3_eq_one`, `no_depth2_dpx_sort4`,
         `dpx_depth4_eq_three`, `dpx_sort6_d3_valid`, `dpx_sort9_d4_valid`):
         - `D_DPX(3) = 1`: single `Sort3(0, 1, 2)` sorts all `2^3` Boolean inputs, depth 0 fails.
         - `D_DPX(4) = 3`: UNCONDITIONAL mathematical impossibility proof that NO depth-2
           network of disjoint `Sort3`/`Sort2` gates (even non-standard / arbitrarily directed!)
           can sort 4 wires, paired with kernel verification of `Sort_4` at `D = 3`.
         - Kernel-verified soundness of optimal `Sort_6` at `D = 3` (`2^6 = 64` inputs) and
           `Sort_9` at `D = 4` (`AG(2,3)`, all `2^9 = 512` inputs)!
    2. General Hollow-Triangle-Free `ByzTrim3` Theorem (`byzTrim3_no_top_f_leak`,
         `byzTrim3_no_bottom_f_leak`, `byzTrim3_correct`):
         For EVERY `m ≥ 1` (`N = 3m` wires partitioned into `(V0, V1, V2)`), EVERY `f`, and
         EVERY `HollowTriangleFree` shift schedule `(a_t, b_t)` (`t < f`):
           - Depth `D = f` (INDEPENDENT of `N = 3m`!) of 3-partite circulant `Sort3` layers
             guarantees **0 Top-`f` outliers** (`wt ≤ f → V1 = all false`) AND
             **0 Bottom-`f` outliers** (`zeros ≤ f → V1 = all true`) survive in the middle
             third `V1`!
    3. Closed-Form Quadratic Shift Family (`quadShifts_hollowTriangleFree`,
         `quadByzTrim3_correct`):
         For ALL `f ≥ 1` and ALL `m ≥ f * (f + 1) / 2`, the explicit quadratic shifts
           `a_j = j (mod m)`, `b_j = j * (j + 3) / 2 (mod m)`
         from `src/forge/dpx.rs` satisfy `HollowTriangleFree` unconditionally, proving
         `ByzTrim3` for ALL `N = 3m ≥ 3 * f * (f + 1) / 2` — including `ByzTrim3(N=48, f=4)`,
         `ByzTrim3(N=48, f=5)`, and `ByzTrim3(N=96, f=6)` (all `2^96` inputs!) with zero search!

  Zero external dependencies (pure core Lean 4), zero `sorry`.
-/

namespace DpxOptimality

/-! ### Part 1: `Sort3` / `Sort2` DPX Gates, Parallel Layers, and Sorting Correctness -/

/-- Boolean 3-input sorting primitives (`min3`, `med3`, `max3`). -/
def min3 (x y z : Bool) : Bool := x && y && z
def med3 (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)
def max3 (x y z : Bool) : Bool := x || y || z

theorem min3_dual (x y z : Bool) : !(min3 x y z) = max3 (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem med3_dual (x y z : Bool) : !(med3 x y z) = med3 (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem max3_dual (x y z : Bool) : !(max3 x y z) = min3 (!x) (!y) (!z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem sort3_weight_add (x y z : Bool) :
    (if min3 x y z then 1 else 0) + (if med3 x y z then 1 else 0) + (if max3 x y z then 1 else 0) =
    (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- A DPX gate on `n` wires: either a 2-input `Sort2(a, b)` or a 3-input `Sort3(a, b, c)`. -/
inductive DpxGate (n : Nat) where
  | sort2 (a b : Fin n)
  | sort3 (a b c : Fin n)
  deriving DecidableEq, Repr

/-- Wires touched by a `DpxGate`. -/
def DpxGate.wires {n : Nat} : DpxGate n → List (Fin n)
  | .sort2 a b => [a, b]
  | .sort3 a b c => [a, b, c]

/-- A gate is well-formed when all its wire endpoints are pairwise distinct. -/
def DpxGate.Valid {n : Nat} : DpxGate n → Prop
  | .sort2 a b => a ≠ b
  | .sort3 a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Apply one `DpxGate` to a Boolean vector `v : Fin n → Bool`. -/
def DpxGate.apply {n : Nat} : DpxGate n → (Fin n → Bool) → (Fin n → Bool)
  | .sort2 a b, v => fun w =>
      if w = a then v a && v b
      else if w = b then v a || v b
      else v w
  | .sort3 a b c, v => fun w =>
      if w = a then min3 (v a) (v b) (v c)
      else if w = b then med3 (v a) (v b) (v c)
      else if w = c then max3 (v a) (v b) (v c)
      else v w

/-- A parallel DPX layer: a list of valid `DpxGate`s whose wire sets are pairwise disjoint! -/
abbrev DpxLayer (n : Nat) := List (DpxGate n)

def ValidDpxLayer {n : Nat} (lay : DpxLayer n) : Prop :=
  (∀ g ∈ lay, g.Valid) ∧
  (lay.flatMap DpxGate.wires).Nodup

def applyDpxLayer {n : Nat} : DpxLayer n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | g :: gs, v => applyDpxLayer gs (g.apply v)

def applyDpxNet {n : Nat} : List (DpxLayer n) → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | lay :: rest, v => applyDpxNet rest (applyDpxLayer lay v)

/-- Boolean sorting predicate: `v` is ascending sorted (`false`s before `true`s). -/
def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

/-- Finite sum over `Fin n`. -/
def sumFin {n : Nat} (g : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + g i) 0

private theorem foldl_add_init {α : Type} (l : List α) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc i => acc + g i) init = init + l.foldl (fun acc i => acc + g i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + g x), ih (g x)]
    omega

theorem sumFin_congr {n : Nat} (g1 g2 : Fin n → Nat) (h : ∀ i, g1 i = g2 i) :
    sumFin g1 = sumFin g2 := by
  unfold sumFin
  have : g1 = g2 := funext h
  rw [this]

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => 0) = 0 := by
  unfold sumFin
  suffices ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + 0) 0 = 0 from this _
  intro l
  induction l with
  | nil => rfl
  | cons _ xs ih => simpa using ih

theorem sumFin_add {n : Nat} (g1 g2 : Fin n → Nat) :
    sumFin (fun i => g1 i + g2 i) = sumFin g1 + sumFin g2 := by
  unfold sumFin
  suffices ∀ (l : List (Fin n)),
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

theorem sumFin_split_one {n : Nat} (a : Fin n) (g : Fin n → Nat) :
    sumFin g = g a + sumFin (fun i => if i = a then 0 else g i) := by
  unfold sumFin
  exact foldl_split_one (List.finRange n) a g (List.nodup_finRange n) (List.mem_finRange a)

def weight {n : Nat} (v : Fin n → Bool) : Nat :=
  sumFin (fun i => if v i then 1 else 0)

theorem DpxGate.weight_eq {n : Nat} (g : DpxGate n) (hg : g.Valid) (v : Fin n → Bool) :
    weight (g.apply v) = weight v := by
  cases g with
  | sort2 a b =>
    have hab : a ≠ b := hg
    have hba : b ≠ a := Ne.symm hab
    unfold weight
    rw [sumFin_split_one a (fun i => if (DpxGate.sort2 a b).apply v i then 1 else 0),
        sumFin_split_one b (fun i => if i = a then 0 else if (DpxGate.sort2 a b).apply v i then 1 else 0)]
    rw [sumFin_split_one a (fun i => if v i then 1 else 0),
        sumFin_split_one b (fun i => if i = a then 0 else if v i then 1 else 0)]
    have hrest :
        sumFin (fun i => if i = b then 0 else if i = a then 0 else if (DpxGate.sort2 a b).apply v i then 1 else 0) =
        sumFin (fun i => if i = b then 0 else if i = a then 0 else if v i then 1 else 0) := by
      apply sumFin_congr
      intro i
      by_cases hb : i = b <;> by_cases ha : i = a <;> simp [hb, ha, DpxGate.apply]
    rw [hrest]
    simp only [hba, ↓reduceIte, DpxGate.apply]
    cases v a <;> cases v b <;> simp <;> omega
  | sort3 a b c =>
    rcases hg with ⟨hab, hac, hbc⟩
    have hba : b ≠ a := Ne.symm hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := Ne.symm hbc
    unfold weight
    rw [sumFin_split_one a (fun i => if (DpxGate.sort3 a b c).apply v i then 1 else 0),
        sumFin_split_one b (fun i => if i = a then 0 else if (DpxGate.sort3 a b c).apply v i then 1 else 0),
        sumFin_split_one c (fun i => if i = b then 0 else if i = a then 0 else if (DpxGate.sort3 a b c).apply v i then 1 else 0)]
    rw [sumFin_split_one a (fun i => if v i then 1 else 0),
        sumFin_split_one b (fun i => if i = a then 0 else if v i then 1 else 0),
        sumFin_split_one c (fun i => if i = b then 0 else if i = a then 0 else if v i then 1 else 0)]
    have hrest :
        sumFin (fun i => if i = c then 0 else if i = b then 0 else if i = a then 0 else
          if (DpxGate.sort3 a b c).apply v i then 1 else 0) =
        sumFin (fun i => if i = c then 0 else if i = b then 0 else if i = a then 0 else if v i then 1 else 0) := by
      apply sumFin_congr
      intro i
      by_cases hc : i = c <;> by_cases hb : i = b <;> by_cases ha : i = a <;> simp [hc, hb, ha, DpxGate.apply]
    rw [hrest]
    simp only [hba, hca, hcb, ↓reduceIte, DpxGate.apply]
    have h3 := sort3_weight_add (v a) (v b) (v c)
    omega

theorem applyDpxLayer_weight {n : Nat} (lay : DpxLayer n) (hval : ∀ g ∈ lay, g.Valid)
    (v : Fin n → Bool) : weight (applyDpxLayer lay v) = weight v := by
  induction lay generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyDpxLayer]
    rw [ih (fun x hx => hval x (List.mem_cons_of_mem g hx)) (g.apply v)]
    exact g.weight_eq (hval g (List.mem_cons_self ..)) v

theorem applyDpxNet_weight {n : Nat} (net : List (DpxLayer n))
    (hval : ∀ lay ∈ net, ValidDpxLayer lay) (v : Fin n → Bool) :
    weight (applyDpxNet net v) = weight v := by
  induction net generalizing v with
  | nil => rfl
  | cons lay rest ih =>
    simp only [applyDpxNet]
    rw [ih (fun l hl => hval l (List.mem_cons_of_mem lay hl)) (applyDpxLayer lay v)]
    exact applyDpxLayer_weight lay (hval lay (List.mem_cons_self ..)).1 v

/-- A DPX network `net` is a valid sorting network if every layer is valid and every Boolean
    input produces an ascending sorted output (weight conservation is automatic!). -/
def IsDpxSortingNet {n : Nat} (net : List (DpxLayer n)) : Prop :=
  (∀ lay ∈ net, ValidDpxLayer lay) ∧
  ∀ v : Fin n → Bool, IsSorted (applyDpxNet net v)

/-! ### Part 2: Exact Depth-2 Impossibility Theorem for `Sort_4` (`D_DPX(4) ≥ 3`!) -/

/-- Support of wire `w` in a valid parallel DPX layer `lay`: the list of wires of the unique
    gate in `lay` containing `w`, or `[w]` if `w` is untouched by `lay`. -/
def layerSupp {n : Nat} (w : Fin n) : DpxLayer n → List (Fin n)
  | [] => [w]
  | g :: gs => if w ∈ g.wires then g.wires else layerSupp w gs

theorem layerSupp_length_le_3 {n : Nat} (w : Fin n) (lay : DpxLayer n) :
    (layerSupp w lay).length ≤ 3 := by
  induction lay with
  | nil => simp [layerSupp]
  | cons g gs ih =>
    unfold layerSupp
    split
    · cases g <;> simp [DpxGate.wires]
    · exact ih

theorem mem_layerSupp_self {n : Nat} (w : Fin n) (lay : DpxLayer n) :
    w ∈ layerSupp w lay := by
  induction lay with
  | nil => simp [layerSupp]
  | cons g gs ih =>
    unfold layerSupp
    split
    · assumption
    · exact ih

private theorem layerSupp_subset {n : Nat} (lay : DpxLayer n) (w x : Fin n)
    (hx : x ∈ layerSupp w lay) : x = w ∨ x ∈ lay.flatMap DpxGate.wires := by
  induction lay with
  | nil =>
    simp only [layerSupp, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inl hx
  | cons g rest ih =>
    unfold layerSupp at hx
    split at hx
    · right; simp [List.flatMap_cons, hx]
    · rcases ih hx with rfl | hmem
      · exact Or.inl rfl
      · right; simp [List.flatMap_cons, hmem]

/-- Key Dependency Lemma: in ANY valid parallel DPX layer `lay`, the output on wire `w`
    depends ONLY on input wires in `layerSupp w lay`! -/
theorem applyDpxLayer_congr_on_supp {n : Nat} (lay : DpxLayer n) (hval : ValidDpxLayer lay)
    (w : Fin n) (u v : Fin n → Bool)
    (hagree : ∀ x ∈ layerSupp w lay, u x = v x) :
    applyDpxLayer lay u w = applyDpxLayer lay v w := by
  induction lay generalizing u v with
  | nil =>
    exact hagree w (List.mem_cons_self ..)
  | cons g gs ih =>
    rcases hval with ⟨hgv, hnodup⟩
    simp only [List.flatMap_cons] at hnodup
    rcases List.nodup_append.mp hnodup with ⟨_, hgs_nodup, hdisj_raw⟩
    have hdisj : ∀ x, x ∈ g.wires → x ∉ gs.flatMap DpxGate.wires :=
      fun x hx hmem => hdisj_raw x hx x hmem rfl
    have hgs_valid : ∀ g' ∈ gs, g'.Valid := fun g' hg' => hgv g' (List.mem_cons_of_mem g hg')
    have huntouched : ∀ (z : Fin n) (f : Fin n → Bool),
        z ∉ gs.flatMap DpxGate.wires → applyDpxLayer gs f z = f z := by
      clear ih hagree hgv hnodup hdisj hgs_nodup hgs_valid hdisj_raw
      intro z f hz
      induction gs generalizing f with
      | nil => rfl
      | cons g' rest ihr =>
        simp only [List.flatMap_cons, List.mem_append, not_or] at hz
        simp only [applyDpxLayer]
        rw [ihr (g'.apply f) hz.2]
        cases g' with
        | sort2 a b =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
          simp [DpxGate.apply, hz.1.1, hz.1.2]
        | sort3 a b c =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
          simp [DpxGate.apply, hz.1.1, hz.1.2.1, hz.1.2.2]
    simp only [applyDpxLayer]
    by_cases hwg : w ∈ g.wires
    · have hsupp : layerSupp w (g :: gs) = g.wires := by simp [layerSupp, hwg]
      rw [hsupp] at hagree
      rw [huntouched w (g.apply u) (hdisj w hwg), huntouched w (g.apply v) (hdisj w hwg)]
      cases g with
      | sort2 a b =>
        have ha : u a = v a := hagree a (by simp [DpxGate.wires])
        have hb : u b = v b := hagree b (by simp [DpxGate.wires])
        simp only [DpxGate.apply, ha, hb]
        by_cases h1 : w = a <;> by_cases h2 : w = b <;> simp [h1, h2]
        · exact hagree w hwg
      | sort3 a b c =>
        have ha : u a = v a := hagree a (by simp [DpxGate.wires])
        have hb : u b = v b := hagree b (by simp [DpxGate.wires])
        have hc : u c = v c := hagree c (by simp [DpxGate.wires])
        simp only [DpxGate.apply, ha, hb, hc]
        by_cases h1 : w = a <;> by_cases h2 : w = b <;> by_cases h3 : w = c <;> simp [h1, h2, h3]
        · exact hagree w hwg
    · have hsupp : layerSupp w (g :: gs) = layerSupp w gs := by simp [layerSupp, hwg]
      rw [hsupp] at hagree
      apply ih ⟨hgs_valid, hgs_nodup⟩ (g.apply u) (g.apply v)
      intro x hx
      have hnotg : x ∉ g.wires := by
        rcases layerSupp_subset gs w x hx with rfl | hmem
        · exact hwg
        · intro hxg; exact hdisj x hxg hmem
      have hgu : g.apply u x = u x := by
        cases g with
        | sort2 a b =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotg
          simp [DpxGate.apply, hnotg.1, hnotg.2]
        | sort3 a b c =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotg
          simp [DpxGate.apply, hnotg.1, hnotg.2.1, hnotg.2.2]
      have hgv_x : g.apply v x = v x := by
        cases g with
        | sort2 a b =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotg
          simp [DpxGate.apply, hnotg.1, hnotg.2]
        | sort3 a b c =>
          simp only [DpxGate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotg
          simp [DpxGate.apply, hnotg.1, hnotg.2.1, hnotg.2.2]
      rw [hgu, hgv_x]
      exact hagree x hx

/-- If two wires `w1, w2` share a common wire `z ∈ layerSupp w1 lay ∧ z ∈ layerSupp w2 lay`
    in a valid parallel layer `lay`, then `layerSupp w1 lay = layerSupp w2 lay`! -/
theorem layerSupp_eq_of_inter {n : Nat} (lay : DpxLayer n) (hval : ValidDpxLayer lay)
    (w1 w2 z : Fin n) (hz1 : z ∈ layerSupp w1 lay) (hz2 : z ∈ layerSupp w2 lay) :
    layerSupp w1 lay = layerSupp w2 lay := by
  induction lay with
  | nil =>
    simp only [layerSupp, List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    subst hz1; subst hz2; rfl
  | cons g gs ih =>
    rcases hval with ⟨hgv, hnodup⟩
    simp only [List.flatMap_cons] at hnodup
    rcases List.nodup_append.mp hnodup with ⟨_, hgs_nodup, hdisj_raw⟩
    have hdisj : ∀ x, x ∈ g.wires → x ∉ gs.flatMap DpxGate.wires :=
      fun x hx hmem => hdisj_raw x hx x hmem rfl
    have hgs_valid : ∀ g' ∈ gs, g'.Valid := fun g' hg' => hgv g' (List.mem_cons_of_mem g hg')
    unfold layerSupp at hz1 hz2 ⊢
    by_cases h1 : w1 ∈ g.wires <;> by_cases h2 : w2 ∈ g.wires
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte] at hz1 hz2
      exfalso
      rcases layerSupp_subset gs w2 z hz2 with rfl | hmem
      · exact h2 hz1
      · exact hdisj z hz1 hmem
    · simp only [h1, h2, ↓reduceIte] at hz1 hz2
      exfalso
      rcases layerSupp_subset gs w1 z hz1 with rfl | hmem
      · exact h1 hz2
      · exact hdisj z hz2 hmem
    · simp only [h1, h2, ↓reduceIte] at hz1 hz2 ⊢
      exact ih ⟨hgs_valid, hgs_nodup⟩ hz1 hz2

/-- In any sorting network on `Fin 4`, the outputs are completely determined by Hamming weight! -/
private theorem sort4_eval_of_weight (net : List (DpxLayer 4)) (hsort : IsDpxSortingNet net)
    (v : Fin 4 → Bool) :
    (applyDpxNet net v 0 = true ↔ weight v = 4) ∧
    (applyDpxNet net v 1 = true ↔ 3 ≤ weight v) ∧
    (applyDpxNet net v 2 = true ↔ 2 ≤ weight v) ∧
    (applyDpxNet net v 3 = true ↔ 1 ≤ weight v) := by
  let out := applyDpxNet net v
  have hwt : weight out = weight v := applyDpxNet_weight net hsort.1 v
  have hs : IsSorted out := hsort.2 v
  have h01 : out 0 = true → out 1 = true := hs 0 1 (by decide)
  have h12 : out 1 = true → out 2 = true := hs 1 2 (by decide)
  have h23 : out 2 = true → out 3 = true := hs 2 3 (by decide)
  have hout_wt : weight out =
      (if out (0 : Fin 4) then 1 else 0) + (if out (1 : Fin 4) then 1 else 0) +
      (if out (2 : Fin 4) then 1 else 0) + (if out (3 : Fin 4) then 1 else 0) := by
    unfold weight sumFin
    have hfr : List.finRange 4 = [(0 : Fin 4), 1, 2, 3] := by decide
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
  change (out 0 = true ↔ weight v = 4) ∧ (out 1 = true ↔ 3 ≤ weight v) ∧
         (out 2 = true ↔ 2 ≤ weight v) ∧ (out 3 = true ↔ 1 ≤ weight v)
  cases h0 : out 0 <;> cases h1 : out 1 <;> cases h2 : out 2 <;> cases h3 : out 3 <;>
    simp_all <;> omega

/-- Helper: in `Fin 4`, a list of length `≤ 3` cannot contain all 4 elements of `Fin 4`! -/
private theorem fin4_not_all_in_len3 (l : List (Fin 4)) (hlen : l.length ≤ 3) :
    ∃ x : Fin 4, x ∉ l := by
  by_cases h0 : (0 : Fin 4) ∈ l
  · by_cases h1 : (1 : Fin 4) ∈ l
    · by_cases h2 : (2 : Fin 4) ∈ l
      · by_cases h3 : (3 : Fin 4) ∈ l
        · exfalso
          have hbound : ∀ (m : List (Fin 4)),
              (if (0 : Fin 4) ∈ m then 1 else 0) + (if (1 : Fin 4) ∈ m then 1 else 0) +
              (if (2 : Fin 4) ∈ m then 1 else 0) + (if (3 : Fin 4) ∈ m then 1 else 0) ≤ m.length := by
            intro m
            induction m with
            | nil => simp
            | cons a as iha =>
              simp only [List.length_cons, List.mem_cons]
              rcases a with ⟨va, hva⟩
              have hv4 : va = 0 ∨ va = 1 ∨ va = 2 ∨ va = 3 := by omega
              rcases hv4 with rfl | rfl | rfl | rfl <;>
                (by_cases c0 : (0 : Fin 4) ∈ as <;> by_cases c1 : (1 : Fin 4) ∈ as <;>
                 by_cases c2 : (2 : Fin 4) ∈ as <;> by_cases c3 : (3 : Fin 4) ∈ as <;>
                 simp_all <;> omega)
          have := hbound l
          simp [h0, h1, h2, h3] at this
          omega
        · exact ⟨3, h3⟩
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

/-- Exact classification of ANY valid parallel DPX layer on `Fin 4`:
    either empty (`[]`), single `sort2`, two disjoint `sort2`s, or single `sort3`! -/
private theorem classify_dpxLayer4 (lay : DpxLayer 4) (hval : ValidDpxLayer lay) :
    (lay = []) ∨
    (∃ a b : Fin 4, a ≠ b ∧ lay = [.sort2 a b]) ∨
    (∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      lay = [.sort2 a b, .sort2 c d]) ∨
    (∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ lay = [.sort3 a b c]) := by
  rcases hval with ⟨hgv, hnodup⟩
  have hlen4 : ∀ (l : List (Fin 4)), l.Nodup → l.length ≤ 4 := by
    intro l hl
    have hsub : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x _ => by
      rcases x with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hcnt : ∀ (m : List (Fin 4)), m.Nodup →
        m.length = (if (0 : Fin 4) ∈ m then 1 else 0) + (if (1 : Fin 4) ∈ m then 1 else 0) +
                   (if (2 : Fin 4) ∈ m then 1 else 0) + (if (3 : Fin 4) ∈ m then 1 else 0) := by
      intro m
      induction m with
      | nil => intro _; simp
      | cons a as iha =>
        intro hnd
        rw [List.nodup_cons] at hnd
        have hrec := iha hnd.2
        simp only [List.length_cons, List.mem_cons]
        rcases a with ⟨v, hv⟩
        have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
        rcases hv4 with rfl | rfl | rfl | rfl <;>
          (have hna := hnd.1;
           by_cases c0 : (0 : Fin 4) ∈ as <;> by_cases c1 : (1 : Fin 4) ∈ as <;>
           by_cases c2 : (2 : Fin 4) ∈ as <;> by_cases c3 : (3 : Fin 4) ∈ as <;>
           simp_all <;> omega)
    have := hcnt l hl
    have hb0 : (if (0 : Fin 4) ∈ l then 1 else 0) ≤ 1 := by split <;> omega
    have hb1 : (if (1 : Fin 4) ∈ l then 1 else 0) ≤ 1 := by split <;> omega
    have hb2 : (if (2 : Fin 4) ∈ l then 1 else 0) ≤ 1 := by split <;> omega
    have hb3 : (if (3 : Fin 4) ∈ l then 1 else 0) ≤ 1 := by split <;> omega
    omega
  have hflat_le := hlen4 (lay.flatMap DpxGate.wires) hnodup
  match lay with
  | [] => exact Or.inl rfl
  | [g] =>
    have hg := hgv g (List.mem_cons_self ..)
    cases g with
    | sort2 a b => exact Or.inr (Or.inl ⟨a, b, hg, rfl⟩)
    | sort3 a b c => exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hg.1, hg.2.1, hg.2.2, rfl⟩))
  | [g1, g2] =>
    cases g1 with
    | sort3 a b c =>
      cases g2 <;> simp [DpxGate.wires] at hflat_le
    | sort2 a b =>
      cases g2 with
      | sort3 c d e => simp [DpxGate.wires] at hflat_le
      | sort2 c d =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DpxGate.wires,
                   List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
                   List.not_mem_nil, or_false, not_or] at hnodup
        exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d,
          hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2,
          hnodup.2.1.1, hnodup.2.1.2, hnodup.2.2.1, rfl⟩))
  | g1 :: g2 :: g3 :: rest =>
    exfalso
    have hge : ∀ g : DpxGate 4, 2 ≤ g.wires.length := fun g => by cases g <;> simp [DpxGate.wires]
    have h1 := hge g1; have h2 := hge g2; have h3 := hge g3
    simp only [List.flatMap_cons, List.length_append] at hflat_le
    omega

/-- Helper: given 3 pairwise distinct wires `a, b, c : Fin 4`, extract the unique 4th wire `d`. -/
private theorem fin4_fourth (a b c : Fin 4) (_hab : a ≠ b) (_hac : a ≠ c) (_hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  have ⟨d, hd⟩ := fin4_not_all_in_len3 [a, b, c] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  exact ⟨d, hd.1, hd.2.1, hd.2.2⟩

/-- Helper: given 2 distinct wires `a, b : Fin 4`, extract the remaining two distinct wires `c, d`. -/
private theorem fin4_third_fourth (a b : Fin 4) (hab : a ≠ b) :
    ∃ c d : Fin 4, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  have ⟨c, hc⟩ := fin4_not_all_in_len3 [a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨d, hda, hdb, hdc⟩ := fin4_fourth a b c hab (Ne.symm hc.1) (Ne.symm hc.2)
  exact ⟨c, d, hc.1, hc.2, hda, hdb, Ne.symm hdc⟩

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Helper: weight of `fun w => decide (w ≠ x)` on `Fin 4` is `3`. -/
private theorem weight_fin4_ne (x : Fin 4) : weight (fun w : Fin 4 => decide (w ≠ x)) = 3 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

/-- Helper: weight of `fun w => decide (w = x)` on `Fin 4` is `1`. -/
private theorem weight_fin4_eq (x : Fin 4) : weight (fun w : Fin 4 => decide (w = x)) = 1 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> decide

/-- Helper: weight of `fun w => decide (w = x ∨ w = y)` for `x ≠ y` on `Fin 4` is `2`. -/
private theorem weight_fin4_pair (x y : Fin 4) (hxy : x ≠ y) :
    weight (fun w : Fin 4 => decide (w = x ∨ w = y)) = 2 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | (clear hxy; decide)

/-- Helper: if `x, y, z, w : Fin 4` are pairwise distinct, every wire in `Fin 4` is one of them. -/
private theorem fin4_exhaust (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x : Fin 4) : x = a ∨ x = b ∨ x = c ∨ x = d := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt; have hx := x.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : a.val ≠ d.val := fun h => had (Fin.ext h)
  have h4 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h5 : b.val ≠ d.val := fun h => hbd (Fin.ext h)
  have h6 : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  have : x.val = a.val ∨ x.val = b.val ∨ x.val = c.val ∨ x.val = d.val := by omega
  rcases this with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- **LANDMARK THEOREM 1 (Exact Depth-2 DPX Impossibility for `N = 4`):**
    For EVERY pair of valid parallel DPX layers `L1, L2` on `Fin 4` (with arbitrary
    non-standard or standard `Sort3` and `Sort2` gates!), `[L1, L2]` CANNOT sort `Fin 4`!
    Combined with `dpx_sort4_d3_valid`, this proves **`D_DPX(4) = 3` EXACT**! -/
theorem no_depth2_dpx_sort4 (L1 L2 : DpxLayer 4) :
    ¬ IsDpxSortingNet [L1, L2] := by
  intro hsort
  have hV1 : ValidDpxLayer L1 := hsort.1 L1 (List.mem_cons_self ..)
  have hV2 : ValidDpxLayer L2 := hsort.1 L2 (List.mem_cons_of_mem L1 (List.mem_cons_self ..))
  have h0_all1 : applyDpxLayer L2 (applyDpxLayer L1 (fun _ => true)) 0 = true := by
    have := (sort4_eval_of_weight [L1, L2] hsort (fun _ => true)).1
    exact this.mpr (by decide)
  have h3_all0 : applyDpxLayer L2 (applyDpxLayer L1 (fun _ => false)) 3 = false := by
    have := (sort4_eval_of_weight [L1, L2] hsort (fun _ => false)).2.2.2
    cases h : applyDpxLayer L2 (applyDpxLayer L1 (fun _ => false)) 3
    · rfl
    · have : 1 ≤ weight (fun _ : Fin 4 => false) := this.mp h
      have h0 : weight (fun _ : Fin 4 => false) = 0 := by decide
      omega
  have h0_ne : ∀ x : Fin 4, applyDpxLayer L2 (applyDpxLayer L1 (fun w => decide (w ≠ x))) 0 = false := by
    intro x
    have := (sort4_eval_of_weight [L1, L2] hsort (fun w => decide (w ≠ x))).1
    cases h : applyDpxLayer L2 (applyDpxLayer L1 (fun w => decide (w ≠ x))) 0
    · rfl
    · have hw := this.mp h
      rw [weight_fin4_ne x] at hw; omega
  have h3_eq : ∀ x : Fin 4, applyDpxLayer L2 (applyDpxLayer L1 (fun w => decide (w = x))) 3 = true := by
    intro x
    have := (sort4_eval_of_weight [L1, L2] hsort (fun w => decide (w = x))).2.2.2
    exact this.mpr (by rw [weight_fin4_eq x]; omega)
  -- Classify Layer 1 into the 4 exhaustive cases!
  rcases classify_dpxLayer4 L1 hV1 with rfl | ⟨a, b, hab, rfl⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ | ⟨a, b, c, hab, hac, hbc, rfl⟩
  · -- Case 1: `L1 = []` (empty). Wire 0 depends on ≤ 3 wires in `L2`, missing some `x`!
    obtain ⟨x, hx⟩ := fin4_not_all_in_len3 (layerSupp 0 L2) (layerSupp_length_le_3 0 L2)
    have hsame : applyDpxLayer L2 (fun _ => true) 0 = applyDpxLayer L2 (fun w => decide (w ≠ x)) 0 := by
      apply applyDpxLayer_congr_on_supp L2 hV2 0
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      simp [hyx]
    simp only [applyDpxLayer] at h0_all1 h0_ne
    rw [h0_all1, h0_ne x] at hsame
    cases hsame
  · -- Case 2: `L1 = [sort2 a b]` (leaves `c, d` untouched):
    -- `a, c, d ∈ supp(0)` and `b, c, d ∈ supp(3)`, forcing `supp(0) = supp(3) ⊇ {a, b, c, d}` (size 4 > 3)!
    obtain ⟨c, d, hca, hcb, hda, hdb, hcd⟩ := fin4_third_fourth a b hab
    have hmem0 : ∀ z, (z = a ∨ z = c ∨ z = d) → z ∈ layerSupp 0 L2 := by
      intro z hz
      by_cases hzm : z ∈ layerSupp 0 L2
      · exact hzm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b] (fun _ => true)) 0 =
                     applyDpxLayer L2 (applyDpxLayer [.sort2 a b] (fun w => decide (w ≠ z))) 0 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 0
          intro y hy
          have hyz : y ≠ z := fun h => hzm (h ▸ hy)
          simp only [applyDpxLayer, DpxGate.apply]
          rcases hz with hza | hzc | hzd
          · rw [hza] at hyz ⊢
            by_cases hya : y = a
            · exact absurd hya hyz
            · by_cases hyb : y = b <;> simp [hya, hyb, Ne.symm hab]
          · rw [hzc] at hyz ⊢
            by_cases hya : y = a
            · simp [hya, Ne.symm hca, Ne.symm hcb]
            · by_cases hyb : y = b <;> simp [hya, hyb, Ne.symm hca, Ne.symm hcb, hyz]
          · rw [hzd] at hyz ⊢
            by_cases hya : y = a
            · simp [hya, Ne.symm hda, Ne.symm hdb]
            · by_cases hyb : y = b <;> simp [hya, hyb, Ne.symm hda, Ne.symm hdb, hyz]
        rw [h0_all1, h0_ne z] at hsame; cases hsame
    have hmem3 : ∀ z, (z = b ∨ z = c ∨ z = d) → z ∈ layerSupp 3 L2 := by
      intro z hz
      by_cases hzm : z ∈ layerSupp 3 L2
      · exact hzm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b] (fun _ => false)) 3 =
                     applyDpxLayer L2 (applyDpxLayer [.sort2 a b] (fun w => decide (w = z))) 3 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 3
          intro y hy
          have hyz : y ≠ z := fun h => hzm (h ▸ hy)
          simp only [applyDpxLayer, DpxGate.apply]
          rcases hz with hzb | hzc | hzd
          · rw [hzb] at hyz ⊢
            by_cases hya : y = a
            · simp [hya, hab]
            · by_cases hyb : y = b
              · exact absurd hyb hyz
              · simp [hya, hyb]
          · rw [hzc] at hyz ⊢
            by_cases hya : y = a
            · simp [hya, Ne.symm hca, Ne.symm hcb]
            · by_cases hyb : y = b <;> simp [hya, hyb, Ne.symm hca, Ne.symm hcb, hyz]
          · rw [hzd] at hyz ⊢
            by_cases hya : y = a
            · simp [hya, Ne.symm hda, Ne.symm hdb]
            · by_cases hyb : y = b <;> simp [hya, hyb, Ne.symm hda, Ne.symm hdb, hyz]
        rw [h3_all0, h3_eq z] at hsame; cases hsame
    have heq_supp : layerSupp 0 L2 = layerSupp 3 L2 :=
      layerSupp_eq_of_inter L2 hV2 0 3 c (hmem0 c (Or.inr (Or.inl rfl))) (hmem3 c (Or.inr (Or.inl rfl)))
    obtain ⟨x, hx⟩ := fin4_not_all_in_len3 (layerSupp 0 L2) (layerSupp_length_le_3 0 L2)
    rcases fin4_exhaust a b c d hab (Ne.symm hca) (Ne.symm hda) (Ne.symm hcb) (Ne.symm hdb) hcd x with
      hxa | hxb | hxc | hxd
    · rw [hxa] at hx; exact hx (hmem0 a (Or.inl rfl))
    · rw [hxb] at hx; exact hx (heq_supp ▸ hmem3 b (Or.inl rfl))
    · rw [hxc] at hx; exact hx (hmem0 c (Or.inr (Or.inl rfl)))
    · rw [hxd] at hx; exact hx (hmem0 d (Or.inr (Or.inr rfl)))
  · -- Case 3: `L1 = [sort2 a b, sort2 c d]`:
    -- `{a, c} ⊆ supp(0)` and `{b, d} ⊆ supp(3)`, so `L2` MUST be two `sort2`s on `{a, c}` and `{b, d}`!
    have hL1_eval : ∀ (v : Fin 4 → Bool) (y : Fin 4),
        applyDpxLayer [.sort2 a b, .sort2 c d] v y =
          if y = a then v a && v b
          else if y = b then v a || v b
          else if y = c then v c && v d
          else v c || v d := by
      intro v y
      simp only [applyDpxLayer, DpxGate.apply]
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with rfl | rfl | rfl | rfl <;>
        simp [hac, had, hbc, hbd, Ne.symm hab, Ne.symm hac, Ne.symm had,
              Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
    have hmem0 : a ∈ layerSupp 0 L2 ∧ c ∈ layerSupp 0 L2 := by
      constructor
      · by_cases hm : a ∈ layerSupp 0 L2
        · exact hm
        · exfalso
          have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => true)) 0 =
                       applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w ≠ a))) 0 := by
            apply applyDpxLayer_congr_on_supp L2 hV2 0
            intro y hy
            have hya : y ≠ a := fun h => hm (h ▸ hy)
            rw [hL1_eval, hL1_eval]
            simp [hya, Ne.symm hab, Ne.symm hac, Ne.symm had]
          rw [h0_all1, h0_ne a] at hsame; cases hsame
      · by_cases hm : c ∈ layerSupp 0 L2
        · exact hm
        · exfalso
          have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => true)) 0 =
                       applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w ≠ c))) 0 := by
            apply applyDpxLayer_congr_on_supp L2 hV2 0
            intro y hy
            have hyc : y ≠ c := fun h => hm (h ▸ hy)
            rw [hL1_eval, hL1_eval]
            simp [hyc, hac, hbc, Ne.symm hcd]
          rw [h0_all1, h0_ne c] at hsame; cases hsame
    have hmem3 : b ∈ layerSupp 3 L2 ∧ d ∈ layerSupp 3 L2 := by
      constructor
      · by_cases hm : b ∈ layerSupp 3 L2
        · exact hm
        · exfalso
          have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => false)) 3 =
                       applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = b))) 3 := by
            apply applyDpxLayer_congr_on_supp L2 hV2 3
            intro y hy
            have hyb : y ≠ b := fun h => hm (h ▸ hy)
            rw [hL1_eval, hL1_eval]
            simp [hyb, hab, Ne.symm hbc, Ne.symm hbd]
          rw [h3_all0, h3_eq b] at hsame; cases hsame
      · by_cases hm : d ∈ layerSupp 3 L2
        · exact hm
        · exfalso
          have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => false)) 3 =
                       applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = d))) 3 := by
            apply applyDpxLayer_congr_on_supp L2 hV2 3
            intro y hy
            have hyd : y ≠ d := fun h => hm (h ▸ hy)
            rw [hL1_eval, hL1_eval]
            rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with h1 | h2 | h3 | h4
            · rw [h1]; simp [had, hbd]
            · rw [h2]; simp [Ne.symm hab, had, hbd]
            · rw [h3]; simp [Ne.symm hac, Ne.symm hbc, hcd]
            · exact absurd h4 hyd
          rw [h3_all0, h3_eq d] at hsame; cases hsame
    -- `supp(0)` and `supp(3)` MUST be disjoint (otherwise their union has all 4 wires > 3)!
    have hdisj03 : ∀ z, z ∈ layerSupp 0 L2 → z ∉ layerSupp 3 L2 := by
      intro z hz0 hz3
      have heq := layerSupp_eq_of_inter L2 hV2 0 3 z hz0 hz3
      obtain ⟨x, hx⟩ := fin4_not_all_in_len3 (layerSupp 0 L2) (layerSupp_length_le_3 0 L2)
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd x with rfl | rfl | rfl | rfl
      · exact hx hmem0.1
      · exact hx (heq ▸ hmem3.1)
      · exact hx hmem0.2
      · exact hx (heq ▸ hmem3.2)
    -- Therefore `L2` CANNOT be empty, single `sort2`, or `sort3`: it MUST be two `sort2`s on `{a, c}` and `{b, d}`!
    -- Even better: directly classify `L2` and test inputs `(a,b)=(1,1),(c,d)=(0,0)` and `(a,b)=(1,0),(c,d)=(1,0)`!
    -- For ANY `u` with `u ∈ layerSupp 0 L2` and `u ≠ 0`: on `v1 = {a, b}` (weight 2), `L1` puts `(1, 1, 0, 0)` on `(a, b, c, d)`!
    -- Notice: after `L1`, `a = 1, b = 1, c = 0, d = 0`.
    -- Look at `L2`'s gate on `{a, c}` (which must contain `0` and its partner `w1 ∈ {a, c} \ {0}`)!
    -- Wait: since `0 ∈ supp(0)` and `a, c ∈ supp(0)` and `b, d ∉ supp(0)`, `supp(0)` has ONLY `{a, c}`!
    have h0_in_ac : (0 : Fin 4) = a ∨ (0 : Fin 4) = c := by
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd 0 with h | h | h | h
      · exact Or.inl h
      · exfalso; exact hdisj03 0 (mem_layerSupp_self 0 L2) (h ▸ hmem3.1)
      · exact Or.inr h
      · exfalso; exact hdisj03 0 (mem_layerSupp_self 0 L2) (h ▸ hmem3.2)
    have h3_in_bd : (3 : Fin 4) = b ∨ (3 : Fin 4) = d := by
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd 3 with h | h | h | h
      · exfalso; exact hdisj03 3 (h ▸ hmem0.1) (mem_layerSupp_self 3 L2)
      · exact Or.inl h
      · exfalso; exact hdisj03 3 (h ▸ hmem0.2) (mem_layerSupp_self 3 L2)
      · exact Or.inr h
    -- Let `w1` be the OTHER element of `{a, c}` (so `w1 ≠ 0, w1 ≠ 3`, hence `w1 ∈ {1, 2}`)!
    let w1 : Fin 4 := if (0 : Fin 4) = a then c else a
    have hw1_mem : w1 ∈ layerSupp 0 L2 := by
      dsimp only [w1]; split
      · exact hmem0.2
      · exact hmem0.1
    have hw1_12 : w1 = 1 ∨ w1 = 2 := by
      have hne0 : w1 ≠ 0 := by
        dsimp only [w1]; split
        · rename_i h0a; rw [h0a]; exact Ne.symm hac
        · rename_i h0a; exact Ne.symm h0a
      have hne3 : w1 ≠ 3 := by
        intro heq
        rw [heq] at hw1_mem
        rcases h3_in_bd with h3b | h3d
        · exact hdisj03 3 hw1_mem (h3b ▸ hmem3.1)
        · exact hdisj03 3 hw1_mem (h3d ▸ hmem3.2)
      rcases fin4_cases w1 with h | h | h | h
      · exact absurd h hne0
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hne3
    have hsupp_w1 : layerSupp w1 L2 = layerSupp 0 L2 :=
      layerSupp_eq_of_inter L2 hV2 w1 0 w1 (mem_layerSupp_self w1 L2) hw1_mem
    have hsupp0_sub : ∀ y ∈ layerSupp 0 L2, y = a ∨ y = c := by
      intro y hy
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · rw [h2] at hy; exact absurd hmem3.1 (hdisj03 b hy)
      · exact Or.inr h3
      · rw [h4] at hy; exact absurd hmem3.2 (hdisj03 d hy)
    have hw1_ac : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = a ∨ w = c))) w1 = false := by
      have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = a ∨ w = c))) w1 =
                   applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => false)) w1 := by
        apply applyDpxLayer_congr_on_supp L2 hV2 w1
        intro y hy
        rw [hsupp_w1] at hy
        rw [hL1_eval, hL1_eval]
        rcases hsupp0_sub y hy with hya | hyc
        · rw [hya]; simp [Ne.symm hab, hbc]
        · rw [hyc]; simp [Ne.symm hac, Ne.symm hbc, Ne.symm had, Ne.symm hcd]
      rw [hsame]
      have h0 := sort4_eval_of_weight [[.sort2 a b, .sort2 c d], L2] hsort (fun _ => false)
      have hw0 : weight (fun _ : Fin 4 => false) = 0 := by decide
      rcases hw1_12 with h1 | h2
      · rw [h1]
        cases h : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => false)) 1
        · rfl
        · have := h0.2.1.mp h; omega
      · rw [h2]
        cases h : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun _ => false)) 2
        · rfl
        · have := h0.2.2.1.mp h; omega
    have hw1_ab : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = a ∨ w = b))) w1 = true := by
      have hsame : applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w = a ∨ w = b))) w1 =
                   applyDpxLayer L2 (applyDpxLayer [.sort2 a b, .sort2 c d] (fun w => decide (w ≠ c))) w1 := by
        apply applyDpxLayer_congr_on_supp L2 hV2 w1
        intro y hy
        rw [hsupp_w1] at hy
        rw [hL1_eval, hL1_eval]
        rcases hsupp0_sub y hy with hya | hyc
        · rw [hya]; simp [hab, hac, hbc]
        · rw [hyc]; simp [Ne.symm hac, Ne.symm hbc]
      rw [hsame]
      have h3' := sort4_eval_of_weight [[.sort2 a b, .sort2 c d], L2] hsort (fun w => decide (w ≠ c))
      have hw3 : weight (fun w : Fin 4 => decide (w ≠ c)) = 3 := weight_fin4_ne c
      rcases hw1_12 with h1 | h2
      · rw [h1]; exact h3'.2.1.mpr (by omega)
      · rw [h2]; exact h3'.2.2.1.mpr (by omega)
    rcases hw1_12 with h1 | h2
    · have hev := (sort4_eval_of_weight [[.sort2 a b, .sort2 c d], L2] hsort (fun w => decide (w = a ∨ w = b))).2.1
      rw [h1] at hw1_ab
      have hge3 := hev.mp hw1_ab
      rw [weight_fin4_pair a b hab] at hge3
      omega
    · have hev := (sort4_eval_of_weight [[.sort2 a b, .sort2 c d], L2] hsort (fun w => decide (w = a ∨ w = c))).2.2.1
      have htrue := hev.mpr (by rw [weight_fin4_pair a c hac]; omega)
      simp only [applyDpxNet] at htrue
      rw [h2] at hw1_ac
      rw [htrue] at hw1_ac; cases hw1_ac
  · -- Case 4: `L1 = [sort3 a b c]`, leaving unique 4th wire `d` untouched!
    obtain ⟨d, hda, hdb, hdc⟩ := fin4_fourth a b c hab hac hbc
    have had : a ≠ d := Ne.symm hda
    have hbd : b ≠ d := Ne.symm hdb
    have hcd : c ≠ d := Ne.symm hdc
    have hL1_eval : ∀ (v : Fin 4 → Bool) (y : Fin 4),
        applyDpxLayer [.sort3 a b c] v y =
          if y = a then min3 (v a) (v b) (v c)
          else if y = b then med3 (v a) (v b) (v c)
          else if y = c then max3 (v a) (v b) (v c)
          else v d := by
      intro v y
      simp only [applyDpxLayer, DpxGate.apply]
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with rfl | rfl | rfl | rfl <;>
        simp [hda, hdb, hdc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    have ha0 : a ∈ layerSupp 0 L2 := by
      by_cases hm : a ∈ layerSupp 0 L2
      · exact hm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => true)) 0 =
                     applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w ≠ a))) 0 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 0
          intro y hy
          have hya : y ≠ a := fun h => hm (h ▸ hy)
          rw [hL1_eval, hL1_eval]
          simp [hya, Ne.symm hab, Ne.symm hac, hda, med3, max3]
        rw [h0_all1, h0_ne a] at hsame; cases hsame
    have hd0 : d ∈ layerSupp 0 L2 := by
      by_cases hm : d ∈ layerSupp 0 L2
      · exact hm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => true)) 0 =
                     applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w ≠ d))) 0 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 0
          intro y hy
          have hyd : y ≠ d := fun h => hm (h ▸ hy)
          rw [hL1_eval, hL1_eval]
          rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with rfl | rfl | rfl | rfl
          · simp [had, hbd, hcd, min3]
          · simp [Ne.symm hab, had, hbd, hcd, med3]
          · simp [Ne.symm hac, Ne.symm hbc, had, hbd, hcd, max3]
          · exact absurd rfl hyd
        rw [h0_all1, h0_ne d] at hsame; cases hsame
    have hc3 : c ∈ layerSupp 3 L2 := by
      by_cases hm : c ∈ layerSupp 3 L2
      · exact hm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false)) 3 =
                     applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = c))) 3 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 3
          intro y hy
          have hyc : y ≠ c := fun h => hm (h ▸ hy)
          rw [hL1_eval, hL1_eval]
          simp [hyc, hac, hbc, hdc, min3, med3]
        rw [h3_all0, h3_eq c] at hsame; cases hsame
    have hd3 : d ∈ layerSupp 3 L2 := by
      by_cases hm : d ∈ layerSupp 3 L2
      · exact hm
      · exfalso
        have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false)) 3 =
                     applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = d))) 3 := by
          apply applyDpxLayer_congr_on_supp L2 hV2 3
          intro y hy
          have hyd : y ≠ d := fun h => hm (h ▸ hy)
          rw [hL1_eval, hL1_eval]
          rcases fin4_exhaust a b c d hab hac had hbc hbd hcd y with rfl | rfl | rfl | rfl
          · simp [had, hbd, hcd, min3]
          · simp [Ne.symm hab, had, hbd, hcd, med3]
          · simp [Ne.symm hac, Ne.symm hbc, had, hbd, hcd, max3]
          · exact absurd rfl hyd
        rw [h3_all0, h3_eq d] at hsame; cases hsame
    -- Since `d ∈ supp(0) ∩ supp(3)`, `supp(0) = supp(3) ⊇ {a, c, d}`, so `b ∉ supp(0)`!
    have heq03 : layerSupp 0 L2 = layerSupp 3 L2 :=
      layerSupp_eq_of_inter L2 hV2 0 3 d hd0 hd3
    have hb_not0 : b ∉ layerSupp 0 L2 := by
      intro hb0
      obtain ⟨x, hx⟩ := fin4_not_all_in_len3 (layerSupp 0 L2) (layerSupp_length_le_3 0 L2)
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd x with rfl | rfl | rfl | rfl
      · exact hx ha0
      · exact hx hb0
      · exact hx (heq03 ▸ hc3)
      · exact hx hd0
    -- Therefore `b` is UNTOUCHED by `L2` (`layerSupp b L2 = [b]`), and `b ∈ {1, 2}`!
    have hb_12 : b = 1 ∨ b = 2 := by
      have hne0 : b ≠ 0 := fun h => hb_not0 (h ▸ mem_layerSupp_self 0 L2)
      have hne3 : b ≠ 3 := fun h => hb_not0 (heq03 ▸ (h ▸ mem_layerSupp_self 3 L2))
      rcases b with ⟨v, hv⟩
      have : v ≠ 0 := fun h => hne0 (Fin.ext h)
      have : v ≠ 3 := fun h => hne3 (Fin.ext h)
      have : v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hb_supp : ∀ x ∈ layerSupp b L2, x = b := by
      intro x hx
      rcases fin4_exhaust a b c d hab hac had hbc hbd hcd x with h1 | h2 | h3 | h4
      · exfalso; rw [h1] at hx
        have := layerSupp_eq_of_inter L2 hV2 b 0 a hx ha0
        exact hb_not0 (this ▸ mem_layerSupp_self b L2)
      · exact h2
      · exfalso; rw [h3] at hx
        have := layerSupp_eq_of_inter L2 hV2 b 0 c hx (heq03 ▸ hc3)
        exact hb_not0 (this ▸ mem_layerSupp_self b L2)
      · exfalso; rw [h4] at hx
        have := layerSupp_eq_of_inter L2 hV2 b 0 d hx hd0
        exact hb_not0 (this ▸ mem_layerSupp_self b L2)
    rcases hb_12 with hb1 | hb2
    · have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = b))) b =
                   applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => true)) b := by
        apply applyDpxLayer_congr_on_supp L2 hV2 b
        intro y hy
        rw [hb_supp y hy, hL1_eval, hL1_eval]
        simp [Ne.symm hab, med3]
      have hall1_1 : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => true)) 1 = true :=
        (sort4_eval_of_weight [[.sort3 a b c], L2] hsort (fun _ => true)).2.1.mpr (by decide)
      have hsame' : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = b))) 1 = true := by
        have hL := congrArg (applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = b)))) hb1
        have hR := congrArg (applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => true))) hb1
        rw [← hL, hsame, hR]; exact hall1_1
      have hge3 := (sort4_eval_of_weight [[.sort3 a b c], L2] hsort (fun w => decide (w = a ∨ w = b))).2.1.mp hsame'
      rw [weight_fin4_pair a b hab] at hge3
      omega
    · have hsame : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = d))) b =
                   applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false)) b := by
        apply applyDpxLayer_congr_on_supp L2 hV2 b
        intro y hy
        rw [hb_supp y hy, hL1_eval, hL1_eval]
        simp [Ne.symm hab, Ne.symm hac, hbd, hcd, med3]
      have hall0_2 : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false)) 2 = false := by
        cases h : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false)) 2
        · rfl
        · have hge2 := (sort4_eval_of_weight [[.sort3 a b c], L2] hsort (fun _ => false)).2.2.1.mp h
          have hw0 : weight (fun _ : Fin 4 => false) = 0 := by decide
          omega
      have hsame' : applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = d))) 2 = false := by
        have hL := congrArg (applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun w => decide (w = a ∨ w = d)))) hb2
        have hR := congrArg (applyDpxLayer L2 (applyDpxLayer [.sort3 a b c] (fun _ => false))) hb2
        rw [← hL, hsame, hR]; exact hall0_2
      have htrue := (sort4_eval_of_weight [[.sort3 a b c], L2] hsort (fun w => decide (w = a ∨ w = d))).2.2.1.mpr
        (by rw [weight_fin4_pair a d had]; omega)
      simp only [applyDpxNet] at htrue
      rw [htrue] at hsame'; cases hsame'

/-! ### Part 3: Fast Kernel Verification of Optimal `Sort_3` (D=1), `Sort_4` (D=3), `Sort_6` (D=3), `Sort_9` (D=4, `AG(2,3)`) -/

/-- Bitmask representation of a Boolean vector `v : Fin n → Bool`. -/
def maskToVec (n : Nat) (m : Nat) : Fin n → Bool :=
  fun i => m.testBit i.val

def vecToMaskAux (n : Nat) (v : Fin n → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let prev := vecToMaskAux n v k
    if hk : k < n then
      if v ⟨k, hk⟩ then prev + 2 ^ k else prev
    else prev

theorem vecToMaskAux_lt (n : Nat) (v : Fin n → Bool) (k : Nat) :
    vecToMaskAux n v k < 2 ^ k := by
  induction k with
  | zero => simp [vecToMaskAux]
  | succ r ih =>
    simp only [vecToMaskAux, Nat.pow_succ]
    split
    · split <;> omega
    · omega

theorem testBit_vecToMaskAux (n : Nat) (v : Fin n → Bool) (k : Nat) :
    ∀ i, (hi : i < k) → (hin : i < n) → (vecToMaskAux n v k).testBit i = v ⟨i, hin⟩ := by
  induction k with
  | zero => intro _ hi; omega
  | succ r ih =>
    intro i hi hin
    simp only [vecToMaskAux]
    have hprev_lt : vecToMaskAux n v r < 2 ^ r := vecToMaskAux_lt n v r
    have hbit_add : ∀ (a : Nat), a < 2 ^ r →
        (a + 2 ^ r).testBit i = if i = r then true else a.testBit i := by
      intro a ha
      clear ih hi hin hprev_lt
      induction r generalizing a i with
      | zero =>
        have ha0 : a = 0 := by simp at ha; omega
        subst ha0; simp only [Nat.zero_add, Nat.pow_zero]
        cases i with
        | zero => decide
        | succ m => simp [Nat.testBit_succ]
      | succ r' ihr =>
        have ha_div : a / 2 < 2 ^ r' := by
          rw [Nat.pow_succ] at ha
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
        have hrew2 : a + 2 ^ (r' + 1) = 2 * (a / 2 + 2 ^ r') + a % 2 := by
          have := Nat.div_add_mod a 2
          rw [Nat.pow_succ, Nat.mul_add]; omega
        cases i with
        | zero =>
          rw [hrew2, Nat.testBit_zero, Nat.mul_add_mod, Nat.testBit_zero]
          simp
        | succ i' =>
          have hdiv : (a + 2 ^ (r' + 1)) / 2 = a / 2 + 2 ^ r' := by
            rw [hrew2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (Nat.mod_lt a (by omega)), Nat.add_zero]
          rw [Nat.testBit_succ, hdiv, ihr i' (a / 2) ha_div, Nat.testBit_succ]
          by_cases h : i' = r'
          · simp [h]
          · simp [h]
    by_cases hr : r < n
    · simp only [hr, ↓reduceDIte]
      by_cases hir : i = r
      · subst hir
        have hprev_bit : (vecToMaskAux n v i).testBit i = false :=
          Nat.testBit_lt_two_pow hprev_lt
        cases hvi : v ⟨i, hin⟩
        · simp [hprev_bit]
        · simp [hbit_add _ hprev_lt]
      · have hilt : i < r := by omega
        cases hvr : v ⟨r, hr⟩
        · simp [ih i hilt hin]
        · simp [hbit_add _ hprev_lt, hir, ih i hilt hin]
    · simp only [hr, ↓reduceDIte]
      exact ih i (by omega) hin

/-- Linear-time adjacency sorting checker: `∀ i < n - 1, v i = true → v (i + 1) = true`. -/
def isSortedBoolAux {n : Nat} (v : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | 1, _ => true
  | k + 2, hk =>
    (!(v ⟨k, by omega⟩) || v ⟨k + 1, by omega⟩) && isSortedBoolAux v (k + 1) (by omega)

def isSortedBool {n : Nat} (v : Fin n → Bool) : Bool :=
  isSortedBoolAux v n (Nat.le_refl n)

/-- Binary-tree exhaustive mask checker (recursion depth `n`, NOT `2^n`!). -/
def checkMasksPow2 {n : Nat} (net : List (DpxLayer n)) : Nat → Nat → Bool
  | 0, lo => isSortedBool (applyDpxNet net (maskToVec n lo))
  | k + 1, lo => checkMasksPow2 net k lo && checkMasksPow2 net k (lo + 2 ^ k)

theorem isSortedBoolAux_adj {n : Nat} (v : Fin n → Bool) (k : Nat) (hk : k ≤ n)
    (h : isSortedBoolAux v k hk = true) :
    ∀ i, (hi : i + 1 < k) → v ⟨i, by omega⟩ = true → v ⟨i + 1, by omega⟩ = true := by
  induction k with
  | zero => intro _ hi; omega
  | succ r ih =>
    cases r with
    | zero => intro _ hi; omega
    | succ r' =>
      simp only [isSortedBoolAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      intro i hi hvi
      by_cases hir : i = r'
      · subst hir
        rcases h.1 with hf | ht
        · rw [hvi] at hf; cases hf
        · exact ht
      · exact ih (by omega) h.2 i (by omega) hvi

theorem isSortedBool_sound {n : Nat} (v : Fin n → Bool) (h : isSortedBool v = true) :
    IsSorted v := by
  have hadj := isSortedBoolAux_adj v n (Nat.le_refl n) h
  intro i j hij hvi
  have hstep : ∀ d, (hd : i.val + d < n) → v ⟨i.val + d, hd⟩ = true := by
    intro d
    induction d with
    | zero => intro _; simpa using hvi
    | succ r ihr =>
      intro hd
      exact hadj (i.val + r) hd (ihr (by omega))
  have hd : i.val + (j.val - i.val) < n := by have := j.isLt; omega
  have heq : (⟨i.val + (j.val - i.val), hd⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
  rw [← heq]
  exact hstep (j.val - i.val) hd

theorem checkMasksPow2_sound {n : Nat} (net : List (DpxLayer n)) (k lo : Nat)
    (h : checkMasksPow2 net k lo = true) :
    ∀ m, lo ≤ m → m < lo + 2 ^ k → IsSorted (applyDpxNet net (maskToVec n m)) := by
  induction k generalizing lo with
  | zero =>
    intro m hlo hhi
    have hm : m = lo := by simp at hhi; omega
    subst hm
    exact isSortedBool_sound _ h
  | succ r ih =>
    simp only [checkMasksPow2, Bool.and_eq_true] at h
    intro m hlo hhi
    by_cases hlt : m < lo + 2 ^ r
    · exact ih lo h.1 m hlo hlt
    · exact ih (lo + 2 ^ r) h.2 m (by omega) (by rw [Nat.pow_succ] at hhi; omega)

theorem exhaustive_dpx_sort_sound {n : Nat} (net : List (DpxLayer n))
    (hval : ∀ lay ∈ net, ValidDpxLayer lay)
    (hcheck : checkMasksPow2 net n 0 = true) :
    IsDpxSortingNet net := by
  refine ⟨hval, ?_⟩
  intro v
  let m := vecToMaskAux n v n
  have hm_lt : m < 2 ^ n := vecToMaskAux_lt n v n
  have hveq : maskToVec n m = v := by
    funext i
    exact testBit_vecToMaskAux n v n i.val i.isLt i.isLt
  rw [← hveq]
  exact checkMasksPow2_sound net n 0 hcheck m (Nat.zero_le m) (by simpa using hm_lt)

/-- Optimal `Sort_3` at `D = 1` (`records/dpx/Sort_3_D1_I4.json`). -/
def netSort3 : List (DpxLayer 3) :=
  [[.sort3 0 1 2]]

theorem dpx_sort3_d1_valid : IsDpxSortingNet netSort3 := by
  apply exhaustive_dpx_sort_sound
  · intro lay hlay
    simp only [netSort3, List.mem_cons, List.not_mem_nil, or_false] at hlay
    subst hlay
    refine ⟨?_, by decide⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; unfold DpxGate.Valid; decide
  · decide

theorem no_depth0_dpx_sort3 : ¬ IsDpxSortingNet ([] : List (DpxLayer 3)) := by
  intro h
  have hs := h.2 (fun i => decide (i.val = 0))
  have h01 := hs 0 1 (by decide) (by decide)
  simp [applyDpxNet] at h01

/-- Optimal `Sort_4` at `D = 3` (`records/dpx/Sort_4_D3_I10.json`). -/
def netSort4 : List (DpxLayer 4) :=
  [[.sort3 0 1 2], [.sort3 0 1 3], [.sort2 2 3]]

theorem dpx_sort4_d3_valid : IsDpxSortingNet netSort4 := by
  apply exhaustive_dpx_sort_sound
  · intro lay hlay
    simp only [netSort4, List.mem_cons, List.not_mem_nil, or_false] at hlay
    rcases hlay with rfl | rfl | rfl <;>
      exact ⟨fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; unfold DpxGate.Valid; decide, by decide⟩
  · decide

/-- Exact optimality summary for `N = 4`: `D_DPX(4) = 3`! -/
theorem dpx_depth4_exact :
    IsDpxSortingNet netSort4 ∧ netSort4.length = 3 ∧
    ∀ L1 L2 : DpxLayer 4, ¬ IsDpxSortingNet [L1, L2] :=
  ⟨dpx_sort4_d3_valid, rfl, no_depth2_dpx_sort4⟩

/-- Optimal `Sort_6` at `D = 3` (`records/dpx/Sort_6_D3_I20.json`). -/
def netSort6 : List (DpxLayer 6) :=
  [[.sort3 0 1 2, .sort3 3 4 5],
   [.sort2 0 4, .sort2 1 3, .sort2 2 5],
   [.sort2 0 1, .sort3 2 3 4]]

theorem dpx_sort6_d3_valid : IsDpxSortingNet netSort6 := by
  apply exhaustive_dpx_sort_sound
  · intro lay hlay
    simp only [netSort6, List.mem_cons, List.not_mem_nil, or_false] at hlay
    rcases hlay with rfl | rfl | rfl <;>
      refine ⟨fun g hg => ?_, by decide⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hg;
       rcases hg with rfl | rfl | rfl <;> (unfold DpxGate.Valid; decide))
  · decide

/-- Optimal `Sort_9` at `D = 4` (`AG(2,3)`, `records/dpx/Sort_9_D4_I36.json`, all `2^9 = 512` inputs!). -/
def netSort9 : List (DpxLayer 9) :=
  [[.sort3 0 1 2, .sort3 3 4 5, .sort3 6 7 8],
   [.sort3 0 3 6, .sort3 1 4 7, .sort3 2 5 8],
   [.sort3 2 4 6, .sort2 5 7],
   [.sort3 1 2 3, .sort2 5 6]]

theorem dpx_sort9_d4_valid : IsDpxSortingNet netSort9 := by
  apply exhaustive_dpx_sort_sound
  · intro lay hlay
    simp only [netSort9, List.mem_cons, List.not_mem_nil, or_false] at hlay
    rcases hlay with rfl | rfl | rfl | rfl <;>
      refine ⟨fun g hg => ?_, by decide⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hg;
       rcases hg with rfl | rfl | rfl <;> (unfold DpxGate.Valid; decide))
  · decide

/-! ### Part 4: General Hollow-Triangle-Free `ByzTrim3` Theorem (ALL `m ≥ 1` and `f`!) -/

/-- Modular addition and subtraction on `Fin m` (`m ≥ 1`). -/
def finAdd {m : Nat} (x y : Fin m) : Fin m :=
  ⟨(x.val + y.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

def finSub {m : Nat} (x y : Fin m) : Fin m :=
  ⟨(x.val + m - y.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

def finNeg {m : Nat} (x : Fin m) : Fin m :=
  ⟨(m - x.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

theorem finAdd_finSub {m : Nat} (x y : Fin m) : finAdd (finSub x y) y = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hy := y.isLt; have hx := x.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrew : x.val + m - y.val + y.val = m * 1 + x.val := by omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

theorem finSub_finAdd {m : Nat} (x y : Fin m) : finSub (finAdd x y) y = x := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hy := y.isLt; have hx := x.isLt
  have hmod : (x.val + y.val) % m + m - y.val = ((x.val + y.val) % m + (m - y.val)) := by omega
  rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrew : x.val + y.val + (m - y.val) = m * 1 + x.val := by omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

theorem finAdd_assoc {m : Nat} (x y z : Fin m) :
    finAdd (finAdd x y) z = finAdd x (finAdd y z) := by
  apply Fin.ext
  simp only [finAdd]
  rw [Nat.add_mod ((x.val + y.val) % m), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod x.val ((y.val + z.val) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem finAdd_comm {m : Nat} (x y : Fin m) : finAdd x y = finAdd y x := by
  apply Fin.ext; simp only [finAdd, Nat.add_comm]

theorem finAdd_right_cancel {m : Nat} {x y z : Fin m} (h : finAdd x z = finAdd y z) : x = y := by
  have := congrArg (fun w => finSub w z) h
  simpa [finSub_finAdd] using this

theorem finAdd_left_cancel {m : Nat} {x y z : Fin m} (h : finAdd z x = finAdd z y) : x = y := by
  rw [finAdd_comm z x, finAdd_comm z y] at h
  exact finAdd_right_cancel h

theorem finSub_eq_add_neg {m : Nat} (x y : Fin m) : finSub x y = finAdd x (finNeg y) := by
  apply Fin.ext
  simp only [finSub, finAdd, finNeg]
  have hy := y.isLt
  rw [Nat.add_mod x.val ((m - y.val) % m), Nat.mod_mod, ← Nat.add_mod]
  have hrew : x.val + m - y.val = x.val + (m - y.val) := by omega
  rw [hrew]

theorem finNeg_inj {m : Nat} {x y : Fin m} (h : finNeg x = finNeg y) : x = y := by
  have hx := x.isLt; have hy := y.isLt
  have hv := congrArg Fin.val h
  simp only [finNeg] at hv
  apply Fin.ext
  by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
  · omega
  · rw [hx0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [hy0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem finNeg_add {m : Nat} (x y : Fin m) : finNeg (finAdd x y) = finAdd (finNeg x) (finNeg y) := by
  apply finAdd_right_cancel (z := finAdd x y)
  have h1 : finAdd (finNeg (finAdd x y)) (finAdd x y) = finSub (finAdd x y) (finAdd x y) := by
    rw [finSub_eq_add_neg, finAdd_comm]
  have h2 : finAdd (finAdd (finNeg x) (finNeg y)) (finAdd x y) =
      finAdd (finAdd (finNeg x) x) (finAdd (finNeg y) y) := by
    rw [finAdd_assoc, ← finAdd_assoc (finNeg y) x y, finAdd_comm (finNeg y) x,
        finAdd_assoc x (finNeg y) y, ← finAdd_assoc]
  have hzero : ∀ w : Fin m, finAdd (finNeg w) w = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt⟩ := by
    intro w
    apply Fin.ext
    simp only [finAdd, finNeg]
    have hw := w.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : m - w.val + w.val = m := by omega
    rw [this, Nat.mod_self]
  rw [h2, hzero (finAdd x y), hzero x, hzero y]
  apply Fin.ext; simp [finAdd]

/-- 3-Partite State `(v0, v1, v2)` representing `N = 3m` wires partitioned into
    `V0 = [0, m)`, `V1 = [m, 2m)`, `V2 = [2m, 3m)`. -/
structure State3 (m : Nat) where
  v0 : Fin m → Bool
  v1 : Fin m → Bool
  v2 : Fin m → Bool

/-- One 3-partite circulant `Sort3` layer with shifts `(a, b) : Fin m × Fin m`:
    for every `u : Fin m`, applies `Sort3` to `(v0[u], v1[u + a], v2[u + b])` in parallel! -/
def byzLayer {m : Nat} (sh : Fin m × Fin m) (st : State3 m) : State3 m where
  v0 := fun u => min3 (st.v0 u) (st.v1 (finAdd u sh.1)) (st.v2 (finAdd u sh.2))
  v1 := fun x =>
    let u := finSub x sh.1
    med3 (st.v0 u) (st.v1 x) (st.v2 (finAdd u sh.2))
  v2 := fun y =>
    let u := finSub y sh.2
    max3 (st.v0 u) (st.v1 (finAdd u sh.1)) (st.v2 y)

/-- Run the first `t ≤ f` layers of a shift schedule `shifts : Fin f → Fin m × Fin m`. -/
def runByzPrefix {m f : Nat} (shifts : Fin f → Fin m × Fin m) (st : State3 m) :
    (t : Nat) → t ≤ f → State3 m
  | 0, _ => st
  | k + 1, hk => byzLayer (shifts ⟨k, by omega⟩) (runByzPrefix shifts st k (by omega))

/-- Total Hamming weight across all `3m` wires `V0 ∪ V1 ∪ V2`. -/
def totalWeight {m : Nat} (st : State3 m) : Nat :=
  weight st.v0 + weight st.v1 + weight st.v2

/-- Helper: reindexing `sumFin` by a right-shift `u ↦ finAdd u s` preserves the sum! -/
private theorem sumFin_finAdd_shift {m : Nat} (s : Fin m) (g : Fin m → Nat) :
    sumFin (fun u => g (finAdd u s)) = sumFin g := by
  -- Prove by checking `List.finRange m` mapped by `finAdd · s` is a Nodup permutation of `List.finRange m`!
  unfold sumFin
  have hmap_fold : ∀ (l : List (Fin m)),
      (l.map (fun u => finAdd u s)).foldl (fun acc y => acc + g y) 0 =
      l.foldl (fun acc u => acc + g (finAdd u s)) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (xs.map _) g (g (finAdd x s))]
      rw [foldl_add_init xs (fun u => g (finAdd u s)) (g (finAdd x s))]
      rw [ih]
  rw [← hmap_fold]
  -- Reuse the Nodup permutation foldl equality!
  have hperm : ∀ (l1 l2 : List (Fin m)), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      l1.foldl (fun acc x => acc + g x) 0 = l2.foldl (fun acc x => acc + g x) 0 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ heq
      cases l2 with
      | nil => rfl
      | cons y _ => exfalso; exact List.not_mem_nil ((heq y).mpr (List.mem_cons_self ..))
    | cons x xs ih =>
      intro l2 h1 h2 heq
      rw [List.nodup_cons] at h1
      have hx2 : x ∈ l2 := (heq x).mp (List.mem_cons_self ..)
      rw [foldl_split_one l2 x g h2 hx2]
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init xs g (g x)]
      have herase : ∀ (q : List (Fin m)), q.Nodup →
          q.foldl (fun acc i => acc + if i = x then 0 else g i) 0 =
          (q.erase x).foldl (fun acc i => acc + g i) 0 := by
        intro q
        induction q with
        | nil => intro _; rfl
        | cons z zs ihz =>
          intro hq
          rw [List.nodup_cons] at hq
          simp only [List.foldl_cons, Nat.zero_add]
          by_cases hzx : z = x
          · subst hzx
            simp only [↓reduceIte, List.erase_cons_head]
            have hnot : z ∉ zs := hq.1
            clear ihz hq
            induction zs with
            | nil => rfl
            | cons w ws ihw =>
              have hwx : w ≠ z := fun h => hnot (h ▸ List.mem_cons_self ..)
              have hnot' : z ∉ ws := fun h => hnot (List.mem_cons_of_mem w h)
              simp only [List.foldl_cons, Nat.zero_add, hwx, ↓reduceIte]
              rw [foldl_add_init ws (fun i => if i = z then 0 else g i) (g w)]
              rw [foldl_add_init ws g (g w)]
              rw [ihw hnot']
          · have hbeq : (z == x) = false := beq_false_of_ne hzx
            have hec : (z :: zs).erase x = z :: zs.erase x := by simp [List.erase, hbeq]
            rw [hec]
            simp only [hzx, ↓reduceIte, List.foldl_cons, Nat.zero_add]
            rw [foldl_add_init zs (fun i => if i = x then 0 else g i) (g z)]
            rw [foldl_add_init (zs.erase x) g (g z)]
            rw [ihz hq.2]
      rw [herase l2 h2]
      congr 1
      apply ih (l2.erase x) h1.2 (List.Nodup.erase x h2)
      intro y
      constructor
      · intro hy
        have hyx : y ≠ x := fun h => h1.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr ((heq y).mp (List.mem_cons_of_mem x hy))
      · intro hy
        have hyx : y ≠ x := fun h => List.Nodup.not_mem_erase h2 (h ▸ hy)
        rcases List.mem_cons.mp ((heq y).mpr (List.mem_of_mem_erase hy)) with rfl | h
        · exact absurd rfl hyx
        · exact h
  apply hperm
  · have hnodup_map : ∀ (l : List (Fin m)), l.Nodup → (l.map (fun u => finAdd u s)).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro h
        rw [List.nodup_cons] at h
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
        have := finAdd_right_cancel heq
        subst this; exact h.1 hy
    exact hnodup_map (List.finRange m) (List.nodup_finRange m)
  · exact List.nodup_finRange m
  · intro y
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨finSub y s, List.mem_finRange _, finAdd_finSub y s⟩

/-- Every 3-partite circulant `Sort3` layer conserves total Hamming weight! -/
theorem byzLayer_totalWeight {m : Nat} (sh : Fin m × Fin m) (st : State3 m) :
    totalWeight (byzLayer sh st) = totalWeight st := by
  unfold totalWeight weight
  have hw1 : sumFin (fun x => if (byzLayer sh st).v1 x then 1 else 0) =
      sumFin (fun u => if med3 (st.v0 u) (st.v1 (finAdd u sh.1)) (st.v2 (finAdd u sh.2)) then 1 else 0) := by
    rw [← sumFin_finAdd_shift sh.1]
    apply sumFin_congr
    intro u
    simp only [byzLayer, finSub_finAdd]
  have hw2 : sumFin (fun y => if (byzLayer sh st).v2 y then 1 else 0) =
      sumFin (fun u => if max3 (st.v0 u) (st.v1 (finAdd u sh.1)) (st.v2 (finAdd u sh.2)) then 1 else 0) := by
    rw [← sumFin_finAdd_shift sh.2]
    apply sumFin_congr
    intro u
    simp only [byzLayer, finSub_finAdd]
  have h1_in : sumFin (fun x => if st.v1 x then 1 else 0) =
      sumFin (fun u => if st.v1 (finAdd u sh.1) then 1 else 0) :=
    (sumFin_finAdd_shift sh.1 _).symm
  have h2_in : sumFin (fun y => if st.v2 y then 1 else 0) =
      sumFin (fun u => if st.v2 (finAdd u sh.2) then 1 else 0) :=
    (sumFin_finAdd_shift sh.2 _).symm
  rw [hw1, hw2, h1_in, h2_in]
  simp only [byzLayer]
  rw [← sumFin_add, ← sumFin_add, ← sumFin_add, ← sumFin_add]
  apply sumFin_congr
  intro u
  exact sort3_weight_add (st.v0 u) (st.v1 (finAdd u sh.1)) (st.v2 (finAdd u sh.2))

theorem runByzPrefix_totalWeight {m f : Nat} (shifts : Fin f → Fin m × Fin m) (st : State3 m)
    (t : Nat) (ht : t ≤ f) :
    totalWeight (runByzPrefix shifts st t ht) = totalWeight st := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [runByzPrefix]
    rw [byzLayer_totalWeight, ih (by omega)]

/-- Monotonicity of `V0` (non-increasing) and `V2` (non-decreasing) across layers! -/
theorem runByzPrefix_v0_mono {m f : Nat} (shifts : Fin f → Fin m × Fin m) (st : State3 m)
    (t1 t2 : Nat) (h12 : t1 ≤ t2) (ht2 : t2 ≤ f) (u : Fin m) :
    (runByzPrefix shifts st t2 ht2).v0 u = true →
    (runByzPrefix shifts st t1 (Nat.le_trans h12 ht2)).v0 u = true := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact id
  | succ k ih =>
    by_cases heq : t1 = k + 1
    · subst heq; exact id
    · intro h
      have hprev : (runByzPrefix shifts st k (by omega)).v0 u = true := by
        simp only [runByzPrefix, byzLayer, min3] at h
        exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
      exact ih (by omega) (by omega) hprev

theorem runByzPrefix_v2_mono {m f : Nat} (shifts : Fin f → Fin m × Fin m) (st : State3 m)
    (t1 t2 : Nat) (h12 : t1 ≤ t2) (ht2 : t2 ≤ f) (y : Fin m) :
    (runByzPrefix shifts st t1 (Nat.le_trans h12 ht2)).v2 y = true →
    (runByzPrefix shifts st t2 ht2).v2 y = true := by
  induction t2 with
  | zero =>
    have : t1 = 0 := by omega
    subst this; exact id
  | succ k ih =>
    by_cases heq : t1 = k + 1
    · subst heq; exact id
    · intro h
      have hprev := ih (by omega) (by omega) h
      simp only [runByzPrefix, byzLayer, max3]
      exact (Bool.or_eq_true _ _).mpr (Or.inr hprev)

/-- Counting Lemma: if `g : Fin f → Fin m` is injective and `v (g t) = true` for all `t : Fin f`,
    then `f ≤ weight v`! -/
private theorem weight_ge_of_inj {m f : Nat} (v : Fin m → Bool) (g : Fin f → Fin m)
    (hinj : ∀ t1 t2 : Fin f, g t1 = g t2 → t1 = t2)
    (htrue : ∀ t : Fin f, v (g t) = true) :
    f ≤ weight v := by
  suffices ∀ (k : Nat) (hk : k ≤ f),
      k ≤ sumFin (fun y : Fin m => if ∃ t : Fin f, t.val < k ∧ g t = y then 1 else 0) by
    have h1 := this f (Nat.le_refl f)
    have h2 : sumFin (fun y : Fin m => if ∃ t : Fin f, t.val < f ∧ g t = y then 1 else 0) ≤ weight v := by
      unfold weight sumFin
      suffices ∀ (l : List (Fin m)) (a b : Nat), a ≤ b →
          l.foldl (fun acc y => acc + if ∃ t : Fin f, t.val < f ∧ g t = y then 1 else 0) a ≤
          l.foldl (fun acc y => acc + if v y then 1 else 0) b by
        exact this (List.finRange m) 0 0 (Nat.le_refl 0)
      intro l
      induction l with
      | nil => intro a b hab; exact hab
      | cons y ys ih =>
        intro a b hab
        simp only [List.foldl_cons]
        apply ih
        by_cases hex : ∃ t : Fin f, t.val < f ∧ g t = y
        · obtain ⟨t, _, rfl⟩ := hex
          simp [htrue t]; omega
        · simp only [hex, ↓reduceIte, Nat.add_zero]
          cases v y <;> simp <;> omega
    exact Nat.le_trans h1 h2
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ r ihr =>
    intro hr
    let t0 : Fin f := ⟨r, by omega⟩
    let y0 : Fin m := g t0
    have hprev := ihr (by omega)
    rw [sumFin_split_one y0 (fun y => if ∃ t : Fin f, t.val < r + 1 ∧ g t = y then 1 else 0)]
    rw [sumFin_split_one y0 (fun y => if ∃ t : Fin f, t.val < r ∧ g t = y then 1 else 0)] at hprev
    have hy0_in : ∃ t : Fin f, t.val < r + 1 ∧ g t = y0 := ⟨t0, Nat.lt_succ_self r, rfl⟩
    have hy0_notin : ¬ ∃ t : Fin f, t.val < r ∧ g t = y0 := by
      intro ⟨t, ht, hgt⟩
      have heq := hinj t t0 hgt
      have : t.val = r := congrArg Fin.val heq
      omega
    simp only [hy0_in, ↓reduceIte]
    simp only [hy0_notin, ↓reduceIte, Nat.zero_add] at hprev
    have hrest :
        sumFin (fun y : Fin m => if y = y0 then 0 else if ∃ t : Fin f, t.val < r ∧ g t = y then 1 else 0) =
        sumFin (fun y : Fin m => if y = y0 then 0 else if ∃ t : Fin f, t.val < r + 1 ∧ g t = y then 1 else 0) := by
      apply sumFin_congr
      intro y
      by_cases hy : y = y0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have hiff : (∃ t : Fin f, t.val < r ∧ g t = y) ↔ (∃ t : Fin f, t.val < r + 1 ∧ g t = y) := by
          constructor
          · intro ⟨t, ht, hg⟩; exact ⟨t, Nat.lt_succ_of_lt ht, hg⟩
          · intro ⟨t, ht, hg⟩
            by_cases htr : t.val = r
            · have : t = t0 := Fin.ext htr
              subst this; exact absurd hg.symm hy
            · exact ⟨t, by omega, hg⟩
        by_cases h : ∃ t : Fin f, t.val < r ∧ g t = y
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
    omega

/-- **The Hollow-Triangle-Free Condition on 3-Partite Shifts `(a_t, b_t)` (`d_t = b_t - a_t`):**
    1. All `a_t` distinct mod `m`,
    2. All `b_t` distinct mod `m`,
    3. All `d_t = b_t - a_t` distinct mod `m`,
    4. For all `t, i, j : Fin f` with `t < i`, `t < j`, `i ≠ j`:
         `a_i + d_j ≠ b_t (mod m)`! -/
def HollowTriangleFree {m f : Nat} (shifts : Fin f → Fin m × Fin m) : Prop :=
  let a (t : Fin f) := (shifts t).1
  let b (t : Fin f) := (shifts t).2
  let d (t : Fin f) := finSub (shifts t).2 (shifts t).1
  (∀ t1 t2, a t1 = a t2 → t1 = t2) ∧
  (∀ t1 t2, b t1 = b t2 → t1 = t2) ∧
  (∀ t1 t2, d t1 = d t2 → t1 = t2) ∧
  (∀ t i j : Fin f, t.val < i.val → t.val < j.val → i ≠ j →
    finAdd (a i) (d j) ≠ b t)

/-- Helper: given `P : Nat → Bool` with `P f = true`, find the largest `k ≤ f` such that
    `(k = 0 ∨ P k = false)` and `∀ s, k ≤ s → s < f → P (s + 1) = true`! -/
private theorem exists_last_false (f : Nat) (P : (t : Nat) → t ≤ f → Bool)
    (hf : P f (Nat.le_refl f) = true) :
    ∃ (k : Nat) (hk : k ≤ f),
      (k = 0 ∨ P k hk = false) ∧
      ∀ (s : Nat) (hs : s < f), k ≤ s → P (s + 1) (by omega) = true := by
  induction f with
  | zero =>
    exact ⟨0, Nat.le_refl 0, Or.inl rfl, fun _ hs => by omega⟩
  | succ n ih =>
    cases hn : P n (Nat.le_succ n)
    · exact ⟨n, Nat.le_succ n, Or.inr hn, fun s hs hns => by
        have hsn : s = n := by omega
        subst hsn; exact hf⟩
    · obtain ⟨k, hk, h0, hall⟩ := ih (fun t ht => P t (Nat.le_trans ht (Nat.le_succ n))) hn
      refine ⟨k, Nat.le_trans hk (Nat.le_succ n), h0, ?_⟩
      intro s hs hks
      by_cases hsn : s = n
      · subst hsn; exact hf
      · exact hall s (by omega) hks

/-- **LANDMARK THEOREM 2A (General Hollow-Triangle-Free `ByzTrim3` — Zero Top-`f` Leaks!):**
    For EVERY `m ≥ 1`, EVERY `f : Nat`, EVERY `HollowTriangleFree` schedule `shifts`, and
    EVERY Boolean input `st` of total weight `≤ f`, after `D = f` parallel `Sort3` layers
    (depth independent of `N = 3m`!), ZERO `true`s survive in the middle third `V1`! -/
theorem byzTrim3_no_top_f_leak {m f : Nat} (shifts : Fin f → Fin m × Fin m)
    (hhtf : HollowTriangleFree shifts) (st : State3 m) (hwt : totalWeight st ≤ f) :
    ∀ x : Fin m, (runByzPrefix shifts st f (Nat.le_refl f)).v1 x = false := by
  rcases hhtf with ⟨ha_inj, hb_inj, hd_inj, hnotri⟩
  intro x
  cases hx : (runByzPrefix shifts st f (Nat.le_refl f)).v1 x
  · rfl
  · exfalso
    -- Find the last index `k ≤ f` where `v1^{(k)} x = false` (or `k = 0`)!
    obtain ⟨k, hk, hk0, hall_after⟩ := exists_last_false f
      (fun t ht => (runByzPrefix shifts st t ht).v1 x) hx
    -- Define the `f` witnesses in `V2` that MUST be `true` at step `f`:
    let a (t : Fin f) := (shifts t).1
    let b (t : Fin f) := (shifts t).2
    let d (t : Fin f) := finSub (shifts t).2 (shifts t).1
    -- If `k < f`, define `g(t) = x - a_k + b_t` for `t < k`, and `x + d_t` for `t ≥ k`!
    -- Notice: if `k = f`, then `k = 0` (since `v1^{(f)} x = true ≠ false`)!
    have hk_lt_or_zero : k = 0 ∨ (k < f ∧ (runByzPrefix shifts st k hk).v1 x = false) := by
      rcases hk0 with rfl | hfalse
      · exact Or.inl rfl
      · right
        have hne : k ≠ f := by
          intro heq; subst heq; rw [hx] at hfalse; cases hfalse
        exact ⟨by omega, hfalse⟩
    -- Build the injective witness map `g : Fin f → Fin m` into `{y | v2^{(f)} y = true}`!
    have hex_witness : ∃ g : Fin f → Fin m,
        (∀ t1 t2, g t1 = g t2 → t1 = t2) ∧
        (∀ t, (runByzPrefix shifts st f (Nat.le_refl f)).v2 (g t) = true) := by
      rcases hk_lt_or_zero with rfl | ⟨hklt, hvk_false⟩
      · -- `k = 0`: `v1^{(s+1)} x = true` for ALL `s < f`, so `g t = x + d t`!
        refine ⟨fun t => finAdd x (d t), ?_, ?_⟩
        · intro t1 t2 heq
          exact hd_inj t1 t2 (finAdd_left_cancel heq)
        · intro t
          have hv1 := hall_after t.val t.isLt (Nat.zero_le _)
          -- At layer `t`: `v1^{(t+1)} x = med3(v0, v1, v2) = true → v2^{(t+1)}[u + b_t] = true`!
          have hv2_step : (runByzPrefix shifts st (t.val + 1) (by omega)).v2 (finAdd x (d t)) = true := by
            simp only [runByzPrefix, byzLayer] at hv1 ⊢
            have hu_eq : finSub (finAdd x (d t)) (b t) = finSub x (a t) := by
              apply finAdd_right_cancel (z := b t)
              rw [finAdd_finSub]
              have hdb : finAdd (a t) (d t) = b t := by
                dsimp only [d]; rw [finAdd_comm, finAdd_finSub]
              rw [← hdb, ← finAdd_assoc, finAdd_finSub]
            have hy_eq : finAdd (finSub x (a t)) (b t) = finAdd x (d t) := by
              rw [← hu_eq, finAdd_finSub]
            rw [hu_eq, finAdd_finSub]
            rw [hy_eq] at hv1
            cases h1 : (runByzPrefix shifts st t.val (by omega)).v0 (finSub x (a t)) <;>
            cases h2 : (runByzPrefix shifts st t.val (by omega)).v1 x <;>
            cases h3 : (runByzPrefix shifts st t.val (by omega)).v2 (finAdd x (d t)) <;>
              simp [med3, max3, h2, h3] at hv1 ⊢
          exact runByzPrefix_v2_mono shifts st (t.val + 1) f (by omega) (Nat.le_refl f) _ hv2_step
      · -- `0 < k < f`: at layer `k`, `v1^{(k)} x = false` and `v1^{(k+1)} x = true`!
        -- Therefore `v0^{(k)} (x - a_k) = true`!
        let tk : Fin f := ⟨k, hklt⟩
        let ustar : Fin m := finSub x (a tk)
        have hv0_k : (runByzPrefix shifts st k hk).v0 ustar = true := by
          have hv1_next := hall_after k hklt (Nat.le_refl k)
          simp only [runByzPrefix, byzLayer] at hv1_next
          change med3 ((runByzPrefix shifts st k hk).v0 ustar)
                      ((runByzPrefix shifts st k hk).v1 x)
                      ((runByzPrefix shifts st k hk).v2 (finAdd ustar (b tk))) = true at hv1_next
          rw [hvk_false] at hv1_next
          cases h1 : (runByzPrefix shifts st k hk).v0 ustar <;>
          cases h3 : (runByzPrefix shifts st k hk).v2 (finAdd ustar (b tk)) <;>
            simp [med3, h1, h3] at hv1_next ⊢
        let g (t : Fin f) : Fin m :=
          if t.val < k then finAdd ustar (b t) else finAdd x (d t)
        refine ⟨g, ?_, ?_⟩
        · -- Injectivity of `g` using `hb_inj`, `hd_inj`, and `HollowTriangleFree`!
          intro t1 t2 heq
          dsimp only [g] at heq
          by_cases h1 : t1.val < k <;> by_cases h2 : t2.val < k
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hb_inj t1 t2 (finAdd_left_cancel heq)
          · simp only [h1, h2, ↓reduceIte] at heq
            exfalso
            -- `ustar + b t1 = x + d t2` ⟹ `b t1 = a tk + d t2`!
            have hcol : finAdd (a tk) (d t2) = b t1 := by
              apply finAdd_left_cancel (z := ustar)
              rw [← finAdd_assoc]
              have hux : finAdd ustar (a tk) = x := finAdd_finSub x (a tk)
              rw [hux, heq]
            by_cases h2k : t2 = tk
            · rw [h2k] at hcol
              have hdb : finAdd (a tk) (d tk) = b tk := by
                dsimp only [d]; rw [finAdd_comm, finAdd_finSub]
              rw [hdb] at hcol
              have := hb_inj tk t1 hcol
              have : tk.val = t1.val := congrArg Fin.val this
              omega
            · have ht2_gt : k < t2.val := by
                have hne : t2.val ≠ k := fun h => h2k (Fin.ext h)
                omega
              exact hnotri t1 tk t2 h1 (by omega) (Ne.symm h2k) hcol
          · simp only [h1, h2, ↓reduceIte] at heq
            exfalso
            have hcol : finAdd (a tk) (d t1) = b t2 := by
              apply finAdd_left_cancel (z := ustar)
              rw [← finAdd_assoc]
              have hux : finAdd ustar (a tk) = x := finAdd_finSub x (a tk)
              rw [hux, heq.symm]
            by_cases h1k : t1 = tk
            · rw [h1k] at hcol
              have hdb : finAdd (a tk) (d tk) = b tk := by
                dsimp only [d]; rw [finAdd_comm, finAdd_finSub]
              rw [hdb] at hcol
              have := hb_inj tk t2 hcol
              have : tk.val = t2.val := congrArg Fin.val this
              omega
            · have ht1_gt : k < t1.val := by
                have hne : t1.val ≠ k := fun h => h1k (Fin.ext h)
                omega
              exact hnotri t2 tk t1 h2 (by omega) (Ne.symm h1k) hcol
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hd_inj t1 t2 (finAdd_left_cancel heq)
        · intro t
          dsimp only [g]
          by_cases htk : t.val < k
          · simp only [htk, ↓reduceIte]
            have hv0_t1 : (runByzPrefix shifts st (t.val + 1) (by omega)).v0 ustar = true :=
              runByzPrefix_v0_mono shifts st (t.val + 1) k (by omega) hk ustar hv0_k
            have hv2_t1 : (runByzPrefix shifts st (t.val + 1) (by omega)).v2 (finAdd ustar (b t)) = true := by
              simp only [runByzPrefix, byzLayer] at hv0_t1 ⊢
              have hfin : (⟨t.val, by omega⟩ : Fin f) = t := rfl
              rw [hfin] at hv0_t1 ⊢
              change max3 ((runByzPrefix shifts st t.val (by omega)).v0 (finSub (finAdd ustar (b t)) (b t)))
                          ((runByzPrefix shifts st t.val (by omega)).v1 (finAdd (finSub (finAdd ustar (b t)) (b t)) (a t)))
                          ((runByzPrefix shifts st t.val (by omega)).v2 (finAdd ustar (b t))) = true
              rw [finSub_finAdd]
              cases h1 : (runByzPrefix shifts st t.val (by omega)).v0 ustar <;>
              cases h2 : (runByzPrefix shifts st t.val (by omega)).v1 (finAdd ustar (a t)) <;>
              cases h3 : (runByzPrefix shifts st t.val (by omega)).v2 (finAdd ustar (b t)) <;>
                simp [min3, max3, a, b, h1, h2, h3] at hv0_t1 ⊢
            exact runByzPrefix_v2_mono shifts st (t.val + 1) f (by omega) (Nat.le_refl f) _ hv2_t1
          · simp only [htk, ↓reduceIte]
            have hv1 := hall_after t.val t.isLt (by omega)
            have hv2_step : (runByzPrefix shifts st (t.val + 1) (by omega)).v2 (finAdd x (d t)) = true := by
              simp only [runByzPrefix, byzLayer] at hv1 ⊢
              have hu_eq : finSub (finAdd x (d t)) (b t) = finSub x (a t) := by
                apply finAdd_right_cancel (z := b t)
                rw [finAdd_finSub]
                have hdb : finAdd (a t) (d t) = b t := by
                  dsimp only [d]; rw [finAdd_comm, finAdd_finSub]
                rw [← hdb, ← finAdd_assoc, finAdd_finSub]
              have hy_eq : finAdd (finSub x (a t)) (b t) = finAdd x (d t) := by
                rw [← hu_eq, finAdd_finSub]
              rw [hu_eq, finAdd_finSub]
              rw [hy_eq] at hv1
              cases h1 : (runByzPrefix shifts st t.val (by omega)).v0 (finSub x (a t)) <;>
              cases h2 : (runByzPrefix shifts st t.val (by omega)).v1 x <;>
              cases h3 : (runByzPrefix shifts st t.val (by omega)).v2 (finAdd x (d t)) <;>
                simp [med3, max3, h2, h3] at hv1 ⊢
            exact runByzPrefix_v2_mono shifts st (t.val + 1) f (by omega) (Nat.le_refl f) _ hv2_step
    obtain ⟨g, hginj, hgtrue⟩ := hex_witness
    have hw2 : f ≤ weight (runByzPrefix shifts st f (Nat.le_refl f)).v2 :=
      weight_ge_of_inj _ g hginj hgtrue
    have hw1 : 1 ≤ weight (runByzPrefix shifts st f (Nat.le_refl f)).v1 := by
      unfold weight
      rw [sumFin_split_one x]
      simp [hx]
    have htot := runByzPrefix_totalWeight shifts st f (Nat.le_refl f)
    unfold totalWeight at htot hwt
    omega

/-- 0-1 Dual of a 3-partite state: swap `V0 ↔ V2` and complement every bit! -/
def dualState {m : Nat} (st : State3 m) : State3 m where
  v0 := fun y => !(st.v2 y)
  v1 := fun x => !(st.v1 x)
  v2 := fun u => !(st.v0 u)

/-- Dual shifts `(a'_t, b'_t) = (-(b_t - a_t), -b_t)` mod `m`! -/
def dualShift {m : Nat} (sh : Fin m × Fin m) : Fin m × Fin m :=
  (finNeg (finSub sh.2 sh.1), finNeg sh.2)

theorem byzLayer_dual {m : Nat} (sh : Fin m × Fin m) (st : State3 m) :
    byzLayer (dualShift sh) (dualState st) = dualState (byzLayer sh st) := by
  have h1 : ∀ y : Fin m, finAdd y (finNeg (finSub sh.2 sh.1)) = finAdd (finSub y sh.2) sh.1 := by
    intro y
    apply finAdd_right_cancel (z := finSub sh.2 sh.1)
    have hL : finAdd (finNeg (finSub sh.2 sh.1)) (finSub sh.2 sh.1) =
              ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt⟩ := by
      apply Fin.ext; simp only [finAdd, finNeg]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hlt := (finSub sh.2 sh.1).isLt
      have : m - (finSub sh.2 sh.1).val + (finSub sh.2 sh.1).val = m := by omega
      rw [this, Nat.mod_self]
    have h0r : ∀ w : Fin m, finAdd w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt⟩ = w := by
      intro w; apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt w.isLt]
    have hdb : finAdd sh.1 (finSub sh.2 sh.1) = sh.2 := by rw [finAdd_comm, finAdd_finSub]
    calc finAdd (finAdd y (finNeg (finSub sh.2 sh.1))) (finSub sh.2 sh.1)
        = finAdd y (finAdd (finNeg (finSub sh.2 sh.1)) (finSub sh.2 sh.1)) := finAdd_assoc _ _ _
      _ = y := by rw [hL, h0r]
      _ = finAdd (finSub y sh.2) sh.2 := (finAdd_finSub y sh.2).symm
      _ = finAdd (finSub y sh.2) (finAdd sh.1 (finSub sh.2 sh.1)) := by rw [hdb]
      _ = finAdd (finAdd (finSub y sh.2) sh.1) (finSub sh.2 sh.1) := (finAdd_assoc _ _ _).symm
  have h2 : ∀ y : Fin m, finAdd y (finNeg sh.2) = finSub y sh.2 := fun y => (finSub_eq_add_neg y sh.2).symm
  have h3 : ∀ x : Fin m, finSub x (finNeg (finSub sh.2 sh.1)) = finAdd (finSub x sh.1) sh.2 := by
    intro x
    apply finAdd_right_cancel (z := finNeg (finSub sh.2 sh.1))
    rw [finAdd_finSub, h1, finSub_finAdd, finAdd_finSub]
  have h4 : ∀ x : Fin m, finAdd (finSub x (finNeg (finSub sh.2 sh.1))) (finNeg sh.2) = finSub x sh.1 := by
    intro x; rw [h3, h2, finSub_finAdd]
  have h5 : ∀ u : Fin m, finSub u (finNeg sh.2) = finAdd u sh.2 := by
    intro u
    apply finAdd_right_cancel (z := finNeg sh.2)
    rw [finAdd_finSub, h2, finSub_finAdd]
  have h6 : ∀ u : Fin m, finAdd (finSub u (finNeg sh.2)) (finNeg (finSub sh.2 sh.1)) = finAdd u sh.1 := by
    intro u; rw [h5, h1, finSub_finAdd]
  cases st with
  | mk v0 v1 v2 =>
    simp only [byzLayer, dualState, dualShift]
    congr 1
    · funext y
      change min3 (!v2 y) (!v1 (finAdd y (finNeg (finSub sh.2 sh.1)))) (!v0 (finAdd y (finNeg sh.2))) =
             !max3 (v0 (finSub y sh.2)) (v1 (finAdd (finSub y sh.2) sh.1)) (v2 y)
      rw [h1 y, h2 y]
      cases v0 (finSub y sh.2) <;> cases v1 (finAdd (finSub y sh.2) sh.1) <;> cases v2 y <;> rfl
    · funext x
      change med3 (!v2 (finSub x (finNeg (finSub sh.2 sh.1)))) (!v1 x)
                  (!v0 (finAdd (finSub x (finNeg (finSub sh.2 sh.1))) (finNeg sh.2))) =
             !med3 (v0 (finSub x sh.1)) (v1 x) (v2 (finAdd (finSub x sh.1) sh.2))
      rw [h4 x, h3 x]
      cases v0 (finSub x sh.1) <;> cases v1 x <;> cases v2 (finAdd (finSub x sh.1) sh.2) <;> rfl
    · funext u
      change max3 (!v2 (finSub u (finNeg sh.2)))
                  (!v1 (finAdd (finSub u (finNeg sh.2)) (finNeg (finSub sh.2 sh.1)))) (!v0 u) =
             !min3 (v0 u) (v1 (finAdd u sh.1)) (v2 (finAdd u sh.2))
      rw [h6 u, h5 u]
      cases v0 u <;> cases v1 (finAdd u sh.1) <;> cases v2 (finAdd u sh.2) <;> rfl

theorem runByzPrefix_dual {m f : Nat} (shifts : Fin f → Fin m × Fin m) (st : State3 m)
    (t : Nat) (ht : t ≤ f) :
    runByzPrefix (fun r => dualShift (shifts r)) (dualState st) t ht =
    dualState (runByzPrefix shifts st t ht) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [runByzPrefix]
    rw [ih (by omega), byzLayer_dual]

theorem hollowTriangleFree_dual {m f : Nat} (shifts : Fin f → Fin m × Fin m)
    (hhtf : HollowTriangleFree shifts) :
    HollowTriangleFree (fun r => dualShift (shifts r)) := by
  rcases hhtf with ⟨ha_inj, hb_inj, hd_inj, hnotri⟩
  have hd_dual : ∀ r : Fin f, finSub (dualShift (shifts r)).2 (dualShift (shifts r)).1 =
      finNeg (shifts r).1 := by
    intro r
    dsimp only [dualShift]
    apply finAdd_right_cancel (z := finNeg (finSub (shifts r).2 (shifts r).1))
    rw [finAdd_finSub, ← finNeg_add]
    congr 1
    rw [finAdd_comm, finAdd_finSub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t1 t2 h; exact hd_inj t1 t2 (finNeg_inj h)
  · intro t1 t2 h; exact hb_inj t1 t2 (finNeg_inj h)
  · intro t1 t2 h
    dsimp only at h
    rw [hd_dual t1, hd_dual t2] at h
    exact ha_inj t1 t2 (finNeg_inj h)
  · intro t i j hti htj hij heq
    dsimp only at heq
    rw [hd_dual j] at heq
    dsimp only [dualShift] at heq
    rw [← finNeg_add] at heq
    have hsum := finNeg_inj heq
    rw [finAdd_comm] at hsum
    exact hnotri t j i htj hti (Ne.symm hij) hsum

/-- Count of `false`s across all `3m` wires equals `totalWeight (dualState st)`. -/
def totalZeros {m : Nat} (st : State3 m) : Nat :=
  totalWeight (dualState st)

/-- **LANDMARK THEOREM 2B (General Hollow-Triangle-Free `ByzTrim3` — Zero Bottom-`f` Leaks!):**
    By exact 0-1 duality, for EVERY Boolean input with at most `f` zeros (`totalZeros st ≤ f`),
    after `D = f` layers, ZERO `false`s survive in the middle third `V1`! -/
theorem byzTrim3_no_bottom_f_leak {m f : Nat} (shifts : Fin f → Fin m × Fin m)
    (hhtf : HollowTriangleFree shifts) (st : State3 m) (hzeros : totalZeros st ≤ f) :
    ∀ x : Fin m, (runByzPrefix shifts st f (Nat.le_refl f)).v1 x = true := by
  intro x
  have hdual := byzTrim3_no_top_f_leak (fun r => dualShift (shifts r))
    (hollowTriangleFree_dual shifts hhtf) (dualState st) hzeros x
  rw [runByzPrefix_dual] at hdual
  simp only [dualState, Bool.not_eq_false'] at hdual
  exact hdual

/-- **LANDMARK THEOREM 2 (Combined General Hollow-Triangle-Free `ByzTrim3` Theorem):**
    For ALL `m ≥ 1`, ALL `f`, and ALL `HollowTriangleFree` shift schedules, depth `D = f`
    (independent of `N = 3m`!) eliminates BOTH all Top-`f` AND all Bottom-`f` outliers from `V1`! -/
theorem byzTrim3_correct {m f : Nat} (shifts : Fin f → Fin m × Fin m)
    (hhtf : HollowTriangleFree shifts) :
    (∀ st : State3 m, totalWeight st ≤ f →
      ∀ x : Fin m, (runByzPrefix shifts st f (Nat.le_refl f)).v1 x = false) ∧
    (∀ st : State3 m, totalZeros st ≤ f →
      ∀ x : Fin m, (runByzPrefix shifts st f (Nat.le_refl f)).v1 x = true) :=
  ⟨byzTrim3_no_top_f_leak shifts hhtf, byzTrim3_no_bottom_f_leak shifts hhtf⟩

/-! ### Part 5: Explicit Closed-Form Quadratic Shift Family (`a_j = j, b_j = j(j+3)/2`) -/

/-- Closed-form quadratic shifts from `src/forge/dpx.rs` (`build_byz_trim3`):
    `a_j = j (mod m)`, `b_j = j * (j + 3) / 2 (mod m)` (so `d_j = j * (j + 1) / 2`). -/
def quadShifts (m f : Nat) (hm : 1 ≤ m) : Fin f → Fin m × Fin m :=
  fun j => (⟨j.val % m, Nat.mod_lt _ (by omega)⟩,
            ⟨(j.val * (j.val + 3) / 2) % m, Nat.mod_lt _ (by omega)⟩)

private theorem two_dvd_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q + k + 1, ?_⟩
    have hexp : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega

private theorem quad_b_eq_add_d (j : Nat) :
    j * (j + 3) / 2 = j + j * (j + 1) / 2 := by
  have h1 : j * (j + 3) = 2 * j + j * (j + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 j]; omega
  rw [h1, Nat.mul_add_div (by omega)]

private theorem quad_d_strict_mono {x y : Nat} (h : x < y) :
    x * (x + 1) / 2 < y * (y + 1) / 2 := by
  rcases two_dvd_mul_succ x with ⟨qx, hqx⟩
  rcases two_dvd_mul_succ y with ⟨qy, hqy⟩
  have hlt : x * (x + 1) < y * (y + 1) := by
    have h1 : x * (x + 1) ≤ (y - 1) * y := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (y - 1) * y < y * (y + 1) := by
      have : y * (y + 1) = y * y + y := by rw [Nat.mul_add, Nat.mul_one]
      have : (y - 1) * y ≤ y * y := Nat.mul_le_mul_right y (by omega)
      omega
    omega
  omega

private theorem quad_b_strict_mono {x y : Nat} (h : x < y) :
    x * (x + 3) / 2 < y * (y + 3) / 2 := by
  rw [quad_b_eq_add_d x, quad_b_eq_add_d y]
  have := quad_d_strict_mono h
  omega

/-- **EXPLICIT QUADRATIC CONSTRUCTION THEOREM:**
    For ALL `f ≥ 1` and ALL `m ≥ f * (f + 1) / 2`, the closed-form quadratic shift family
    `quadShifts m f` is UNCONDITIONALLY `HollowTriangleFree`! -/
theorem quadShifts_hollowTriangleFree (m f : Nat) (hf : 1 ≤ f) (hm : f * (f + 1) / 2 ≤ m) :
    HollowTriangleFree (quadShifts m f (by
      have : 1 ≤ f * (f + 1) / 2 := by
        rcases two_dvd_mul_succ f with ⟨q, hq⟩
        have h2 : 2 ≤ f * (f + 1) := by
          have := Nat.mul_le_mul hf (show 2 ≤ f + 1 by omega); omega
        omega
      omega)) := by
  have hpos : 1 ≤ m := by
    rcases two_dvd_mul_succ f with ⟨q, hq⟩
    have h2 : 2 ≤ f * (f + 1) := by
      have := Nat.mul_le_mul hf (show 2 ≤ f + 1 by omega); omega
    omega
  have ha_lt : ∀ t : Fin f, t.val < m := by
    intro t
    have h1 : t.val + 1 ≤ f := t.isLt
    have h2 : f ≤ f * (f + 1) / 2 := by
      rcases two_dvd_mul_succ f with ⟨q, hq⟩
      have : 2 * f ≤ f * (f + 1) := by
        rw [Nat.mul_comm 2 f]; exact Nat.mul_le_mul_left f (by omega)
      omega
    omega
  have hb_lt : ∀ t : Fin f, t.val * (t.val + 3) / 2 < m := by
    intro t
    have hle : t.val * (t.val + 3) / 2 ≤ (f - 1) * (f + 2) / 2 := by
      by_cases heq : t.val = f - 1
      · rw [heq, show f - 1 + 3 = f + 2 by omega]; exact Nat.le_refl _
      · have hlt := quad_b_strict_mono (show t.val < f - 1 by omega)
        have : f - 1 + 3 = f + 2 := by omega
        rw [this] at hlt; exact Nat.le_of_lt hlt
    have hlt_f : (f - 1) * (f + 2) / 2 < f * (f + 1) / 2 := by
      rcases two_dvd_mul_succ f with ⟨q, hq⟩
      have hexp : (f - 1) * (f + 2) + 2 = f * (f + 1) := by
        cases f with
        | zero => omega
        | succ k =>
          have h1 : k * (k + 3) = k * k + 3 * k := by rw [Nat.mul_add, Nat.mul_comm k 3]
          have h2 : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm k 2]; omega
          simp only [Nat.add_sub_cancel]
          have h3 : k + 1 + 2 = k + 3 := by omega
          have h4 : k + 1 + 1 = k + 2 := by omega
          rw [h3, h4]
          omega
      omega
    omega
  have hd_eq : ∀ t : Fin f,
      (finSub (quadShifts m f hpos t).2 (quadShifts m f hpos t).1).val =
      t.val * (t.val + 1) / 2 := by
    intro t
    simp only [finSub, quadShifts]
    rw [Nat.mod_eq_of_lt (ha_lt t), Nat.mod_eq_of_lt (hb_lt t), quad_b_eq_add_d t.val]
    have hdlt : t.val * (t.val + 1) / 2 < m := by
      have := hb_lt t; rw [quad_b_eq_add_d t.val] at this; omega
    have hrew : t.val + t.val * (t.val + 1) / 2 + m - t.val = m * 1 + t.val * (t.val + 1) / 2 := by omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t1 t2 h
    have hv := congrArg Fin.val h
    simp only [quadShifts] at hv
    rw [Nat.mod_eq_of_lt (ha_lt t1), Nat.mod_eq_of_lt (ha_lt t2)] at hv
    exact Fin.ext hv
  · intro t1 t2 h
    have hv := congrArg Fin.val h
    simp only [quadShifts] at hv
    rw [Nat.mod_eq_of_lt (hb_lt t1), Nat.mod_eq_of_lt (hb_lt t2)] at hv
    by_cases hlt : t1.val < t2.val
    · exfalso; have := quad_b_strict_mono hlt; omega
    · by_cases hgt : t2.val < t1.val
      · exfalso; have := quad_b_strict_mono hgt; omega
      · exact Fin.ext (by omega)
  · intro t1 t2 h
    have hv := congrArg Fin.val h
    rw [hd_eq t1, hd_eq t2] at hv
    by_cases hlt : t1.val < t2.val
    · exfalso; have := quad_d_strict_mono hlt; omega
    · by_cases hgt : t2.val < t1.val
      · exfalso; have := quad_d_strict_mono hgt; omega
      · exact Fin.ext (by omega)
  · intro t i j hti htj hij heq
    dsimp only at heq
    have hv := congrArg Fin.val heq
    simp only [finAdd] at hv
    rw [hd_eq j] at hv
    simp only [quadShifts] at hv
    rw [Nat.mod_eq_of_lt (ha_lt i), Nat.mod_eq_of_lt (hb_lt t)] at hv
    -- Show `t*(t+3)/2 < i + j*(j+1)/2 < m`!
    -- Upper bound: `i + j*(j+1)/2 < f*(f+1)/2 ≤ m`!
    have hhi : i.val + j.val * (j.val + 1) / 2 < m := by
      have hi_lt := i.isLt; have hj_lt := j.isLt
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hle : i.val < j.val
      · have hj_bound : j.val * (j.val + 1) / 2 ≤ (f - 1) * f / 2 := by
          by_cases hjf : j.val = f - 1
          · rw [hjf, show f - 1 + 1 = f by omega]; exact Nat.le_refl _
          · have hlt := quad_d_strict_mono (show j.val < f - 1 by omega)
            have : f - 1 + 1 = f := by omega
            rw [this] at hlt; exact Nat.le_of_lt hlt
        have hsum_lt : (f - 2) + (f - 1) * f / 2 < f * (f + 1) / 2 := by
          rcases two_dvd_mul_succ f with ⟨q1, hq1⟩
          rcases two_dvd_mul_succ (f - 1) with ⟨q2, hq2⟩
          have hf2 : 2 ≤ f := by omega
          have hsub : f - 1 + 1 = f := by omega
          rw [hsub] at hq2
          have : 2 * (f - 2) + (f - 1) * f < f * (f + 1) := by
            cases f with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              have h1 : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
              have h2 : (k + 1) * (k + 1 + 1) = k * k + 3 * k + 2 := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
              omega
          omega
        omega
      · have hj_bound : j.val * (j.val + 1) / 2 ≤ (f - 2) * (f - 1) / 2 := by
          by_cases hjf : j.val = f - 2
          · rw [hjf, show f - 2 + 1 = f - 1 by omega]; exact Nat.le_refl _
          · have hlt := quad_d_strict_mono (show j.val < f - 2 by omega)
            have : f - 2 + 1 = f - 1 := by omega
            rw [this] at hlt; exact Nat.le_of_lt hlt
        have hsum_lt : (f - 1) + (f - 2) * (f - 1) / 2 < f * (f + 1) / 2 := by
          rcases two_dvd_mul_succ f with ⟨q1, hq1⟩
          rcases two_dvd_mul_succ (f - 2) with ⟨q2, hq2⟩
          have hf2 : 2 ≤ f := by omega
          have hsub : f - 2 + 1 = f - 1 := by omega
          rw [hsub] at hq2
          have : 2 * (f - 1) + (f - 2) * (f - 1) < f * (f + 1) := by
            cases f with
            | zero => omega
            | succ k =>
              cases k with
              | zero => omega
              | succ r =>
                have hsub2 : r + 1 + 1 - 2 = r := by omega
                have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
                rw [hsub2, hsub1]
                have h1 : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
                have h2 : (r + 1 + 1) * (r + 1 + 1 + 1) = r * r + 5 * r + 6 := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul,
                      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
                omega
          omega
        omega
    -- Lower bound: `t + t(t+1)/2 < i + j(j+1)/2` since `t < i` and `t < j`!
    have hlo : t.val * (t.val + 3) / 2 < i.val + j.val * (j.val + 1) / 2 := by
      rw [quad_b_eq_add_d t.val]
      have hd := quad_d_strict_mono htj
      omega
    rw [Nat.mod_eq_of_lt hhi] at hv
    omega

/-- **COROLLARY (Universal Quadratic `ByzTrim3` Soundness for ALL `N = 3m ≥ 3 * f(f+1)/2`):**
    Covers `ByzTrim3(N=48, f=4)`, `ByzTrim3(N=48, f=5)`, `ByzTrim3(N=96, f=6)` (`2^96`!),
    and infinitely many larger `(N, f)` in depth `D = f` independent of `N`! -/
theorem quadByzTrim3_correct (m f : Nat) (hf : 1 ≤ f) (hm : f * (f + 1) / 2 ≤ m)
    (hpos : 1 ≤ m := by
      have h2 : 2 ≤ f * (f + 1) := by
        have := Nat.mul_le_mul hf (show 2 ≤ f + 1 by omega); omega
      omega) :
    (∀ st : State3 m, totalWeight st ≤ f →
      ∀ x : Fin m, (runByzPrefix (quadShifts m f hpos) st f (Nat.le_refl f)).v1 x = false) ∧
    (∀ st : State3 m, totalZeros st ≤ f →
      ∀ x : Fin m, (runByzPrefix (quadShifts m f hpos) st f (Nat.le_refl f)).v1 x = true) :=
  byzTrim3_correct (quadShifts m f hpos) (quadShifts_hollowTriangleFree m f hf hm)

/-- Concrete landmark instantiation: `ByzTrim3(N = 96, f = 6)` (`m = 32`, depth `D = 6`, all `2^96` inputs!). -/
theorem byzTrim3_N96_F6_D6_sound :
    (∀ st : State3 32, totalWeight st ≤ 6 →
      ∀ x : Fin 32, (runByzPrefix (quadShifts 32 6 (by omega)) st 6 (Nat.le_refl 6)).v1 x = false) ∧
    (∀ st : State3 32, totalZeros st ≤ 6 →
      ∀ x : Fin 32, (runByzPrefix (quadShifts 32 6 (by omega)) st 6 (Nat.le_refl 6)).v1 x = true) :=
  quadByzTrim3_correct 32 6 (by omega) (by decide) (by omega)

end DpxOptimality

#print axioms DpxOptimality.dpx_sort3_d1_valid
#print axioms DpxOptimality.no_depth2_dpx_sort4
#print axioms DpxOptimality.dpx_depth4_exact
#print axioms DpxOptimality.dpx_sort6_d3_valid
#print axioms DpxOptimality.dpx_sort9_d4_valid
#print axioms DpxOptimality.byzTrim3_correct
#print axioms DpxOptimality.quadByzTrim3_correct
#print axioms DpxOptimality.byzTrim3_N96_F6_D6_sound
