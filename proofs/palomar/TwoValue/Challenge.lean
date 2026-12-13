module

/-!
# Palomar Challenge: `TwoValue`

Trusted statement surface for the 93-wire Van Voorhis two-value counterexample,
uniqueness through `n = 512`, and two-value pruning lower bounds for sorting networks
(`proofs/TwoValueExport.lean`, wrapping `proofs/TwoValue.lean`).
-/

@[expose] public section

namespace TwoValueExport

/-- A directed comparator putting `min` on `lo` and `max` on `hi`. -/
structure CE (n : Nat) where
  lo : Fin n
  hi : Fin n
  deriving DecidableEq, Repr

/-- A finite comparator network on `n` wires. -/
abbrev Net (n : Nat) := List (CE n)

/-- Action of a single comparator `c` on a Boolean wire vector `v : Fin n → Bool`. -/
def CE.applyBool {n : Nat} (c : CE n) (v : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if w = c.lo then (v c.lo && v c.hi)
    else if w = c.hi then (v c.lo || v c.hi)
    else v w

/-- Apply a comparator network sequentially to a Boolean vector. -/
def applyNet {n : Nat} : Net n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | c :: cs, v => applyNet cs (c.applyBool v)

/-- A Boolean wire vector `v` is sorted (non-decreasing). -/
def IsSorted {n : Nat} (v : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → v i = true → v j = true

/-- A comparator network `net` sorts all `2^n` Boolean input vectors on `n` wires. -/
def Sorts (n : Nat) (net : Net n) : Prop :=
  ∀ v : Fin n → Bool, IsSorted (applyNet net v)

/-- Action of a single comparator `c` on a `Nat`-valued wire vector. -/
def CE.applyNat {n : Nat} (c : CE n) (v : Fin n → Nat) : Fin n → Nat :=
  fun w =>
    if w = c.lo then min (v c.lo) (v c.hi)
    else if w = c.hi then max (v c.lo) (v c.hi)
    else v w

/-- Apply a comparator network sequentially to a `Nat`-valued vector. -/
def applyNetNat {n : Nat} : Net n → (Fin n → Nat) → (Fin n → Nat)
  | [], v => v
  | c :: cs, v => applyNetNat cs (c.applyNat v)

/-- 2-value probe placing `2` on `x`, `1` on `y`, and `0` elsewhere. -/
def probe2 {n : Nat} (x y : Fin n) : Fin n → Nat :=
  fun w => if w = x then 2 else if w = y then 1 else 0

/-- Whether comparator `c` touches at least one non-zero wire under `v`. -/
def CE.touched {n : Nat} (c : CE n) (v : Fin n → Nat) : Bool :=
  decide (v c.lo ≠ 0 ∨ v c.hi ≠ 0)

/-- Number of comparators touching a non-zero wire during execution on `v`. -/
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

/-- Exact minimax two-value touch count `P(2, n) = B`. -/
def P2Exact (n B : Nat) : Prop := P2AtLeast n B ∧ P2AtMost n B

def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

/-- Exact `⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n n

/-- Full binary trees for Van Voorhis's weight function `F(n)`. -/
inductive BTree where
  | leaf : BTree
  | node (l r : BTree) : BTree
  deriving Repr

def BTree.leaves : BTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

def BTree.height : BTree → Nat
  | .leaf => 0
  | .node l r => 1 + max l.height r.height

/-- Van Voorhis's sum `f(B) = ∑_v 2^{d_v + 1 + l_v + r_v}` over all internal nodes `v`. -/
def BTree.vvSum : BTree → Nat
  | .leaf => 0
  | .node l r => 2 * (l.vvSum + r.vvSum + 2 ^ (l.height + r.height))

/-- Exact Van Voorhis value `F(n) = min { B.vvSum | B.leaves = n }`. -/
def IsVVMin (n val : Nat) : Prop :=
  (∀ B : BTree, B.leaves = n → val ≤ B.vvSum) ∧
  (∃ B : BTree, B.leaves = n ∧ B.height = ceilLog2 n ∧ B.vvSum = val)

theorem two93_counterexample :
    ∃ net : Net 93,
      net.length = 183 ∧
      (∀ c ∈ net, c.lo.val < c.hi.val) ∧
      Top2Correct net ⟨92, by decide⟩ ⟨91, by decide⟩ ∧
      (∀ x y : Fin 93, x ≠ y → touchedCount net (probe2 x y) = 14 ∨ touchedCount net (probe2 x y) = 15) ∧
      P2Exact 93 15 ∧
      IsVVMin 93 32832 ∧
      ceilLog2 32832 = 16 := by
  sorry

theorem two_value_theorem1 :
    ∀ n, 2 ≤ n → n ≤ 512 →
      ∃ F : Nat, IsVVMin n F ∧
        (n = 93 → F = 32832 ∧ ceilLog2 F = 16 ∧ P2Exact 93 15) ∧
        (n ≠ 93 → P2Exact n (ceilLog2 F)) := by
  sorry

theorem sort_48_ge_sort_20_add_171 (net : Net 48) (hsort : Sorts 48 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 171 ≤ net.length := by
  sorry

theorem sort_63_ge_sort_19_add_282 (net : Net 63) (hsort : Sorts 63 net) :
    ∃ net19 : Net 19, Sorts 19 net19 ∧ net19.length + 282 ≤ net.length := by
  sorry

theorem sort_64_ge_sort_20_add_283 (net : Net 64) (hsort : Sorts 64 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 283 ≤ net.length := by
  sorry

theorem sort_48_ge_244_unconditional (net : Net 48) (hsort : Sorts 48 net) : 244 ≤ net.length := by
  sorry

theorem sort_63_ge_352_unconditional (net : Net 63) (hsort : Sorts 63 net) : 352 ≤ net.length := by
  sorry

theorem sort_64_ge_356_unconditional (net : Net 64) (hsort : Sorts 64 net) : 356 ≤ net.length := by
  sorry

theorem sort_48_ge_252 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 48) (hsort : Sorts 48 net) : 252 ≤ net.length := by
  sorry

theorem sort_63_ge_358 (hS19 : ∀ net19 : Net 19, Sorts 19 net19 → 76 ≤ net19.length)
    (net : Net 63) (hsort : Sorts 63 net) : 358 ≤ net.length := by
  sorry

theorem sort_64_ge_364 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 64) (hsort : Sorts 64 net) : 364 ≤ net.length := by
  sorry

end TwoValueExport

end
