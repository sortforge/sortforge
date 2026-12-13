module

import TwoValue

/-!
# Palomar Export Surface for `TwoValue`

Zero-import-interface wrapper around `TwoValue`, exposing the self-contained
two-value comparator-network and Van Voorhis tree definitions and headline theorems
verbatim against `proofs/palomar/TwoValue/Challenge.lean`.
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

/-! ### Private Bridges to `TwoValue` -/

private def toTVNet {n : Nat} (net : Net n) : TwoValue.Net n :=
  net.map fun c => ⟨c.lo, c.hi⟩

private def ofTVNet {n : Nat} (net : TwoValue.Net n) : Net n :=
  net.map fun c => ⟨c.lo, c.hi⟩

private theorem toTVNet_length {n : Nat} (net : Net n) : (toTVNet net).length = net.length := by
  simp [toTVNet]

private theorem ofTVNet_length {n : Nat} (net : TwoValue.Net n) : (ofTVNet net).length = net.length := by
  simp [ofTVNet]

private theorem applyNet_toTV {n : Nat} (net : Net n) (v : Fin n → Bool) :
    TwoValue.applyNet (toTVNet net) v = applyNet net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyBool v)

private theorem applyNet_ofTV {n : Nat} (net : TwoValue.Net n) (v : Fin n → Bool) :
    applyNet (ofTVNet net) v = TwoValue.applyNet net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyBool v)

private theorem applyNetNat_toTV {n : Nat} (net : Net n) (v : Fin n → Nat) :
    TwoValue.applyNetNat (toTVNet net) v = applyNetNat net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyNat v)

private theorem applyNetNat_ofTV {n : Nat} (net : TwoValue.Net n) (v : Fin n → Nat) :
    applyNetNat (ofTVNet net) v = TwoValue.applyNetNat net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih => exact ih (c.applyNat v)

private theorem touchedCount_toTV {n : Nat} (net : Net n) (v : Fin n → Nat) :
    TwoValue.touchedCount (toTVNet net) v = touchedCount net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [toTVNet, List.map_cons, TwoValue.touchedCount, touchedCount, TwoValue.CE.touched, CE.touched]
    exact congrArg _ (ih (c.applyNat v))

private theorem touchedCount_ofTV {n : Nat} (net : TwoValue.Net n) (v : Fin n → Nat) :
    touchedCount (ofTVNet net) v = TwoValue.touchedCount net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [ofTVNet, List.map_cons, TwoValue.touchedCount, touchedCount, TwoValue.CE.touched, CE.touched]
    exact congrArg _ (ih (c.applyNat v))

private theorem probe2_eq {n : Nat} (x y : Fin n) : probe2 x y = TwoValue.probe2 x y := rfl

private theorem sorts_toTV {n : Nat} {net : Net n} (h : Sorts n net) : TwoValue.Sorts n (toTVNet net) := by
  intro v i j hij hi
  rw [applyNet_toTV] at hi ⊢
  exact h v i j hij hi

private theorem sorts_ofTV {n : Nat} {net : TwoValue.Net n} (h : TwoValue.Sorts n net) : Sorts n (ofTVNet net) := by
  intro v i j hij hi
  rw [applyNet_ofTV] at hi ⊢
  exact h v i j hij hi

private theorem top2_toTV {n : Nat} {net : Net n} {o1 o2 : Fin n} (h : Top2Correct net o1 o2) :
    TwoValue.Top2Correct (toTVNet net) o1 o2 := by
  intro x y hxy
  simpa only [applyNetNat_toTV, ← probe2_eq] using h x y hxy

private theorem top2_ofTV {n : Nat} {net : TwoValue.Net n} {o1 o2 : Fin n} (h : TwoValue.Top2Correct net o1 o2) :
    Top2Correct (ofTVNet net) o1 o2 := by
  intro x y hxy
  simpa only [applyNetNat_ofTV, probe2_eq] using h x y hxy

private theorem p2Exact_ofTV {n B : Nat} (h : TwoValue.P2Exact n B) : P2Exact n B := by
  refine ⟨?_, ?_⟩
  · intro net o1 o2 hneq ho htop
    have hneq' : ∀ c ∈ toTVNet net, c.lo ≠ c.hi := by
      intro c hc; rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩; exact hneq c0 hc0
    obtain ⟨x, y, hxy, htc⟩ := h.1 (toTVNet net) o1 o2 hneq' ho (top2_toTV htop)
    exact ⟨x, y, hxy, by simpa only [touchedCount_toTV, ← probe2_eq] using htc⟩
  · obtain ⟨net, o1, o2, hneq, ho, htop, hbd⟩ := h.2
    refine ⟨ofTVNet net, o1, o2, ?_, ho, top2_ofTV htop, ?_⟩
    · intro c hc; rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩; exact hneq c0 hc0
    · intro x y hxy; simpa only [touchedCount_ofTV, probe2_eq] using hbd x y hxy

private theorem ceilLog2Aux_eq : ∀ f n, ceilLog2Aux f n = TwoValue.ceilLog2Aux f n
  | 0, _ => rfl
  | f + 1, n => by simp only [ceilLog2Aux, TwoValue.ceilLog2Aux, ceilLog2Aux_eq f]

private theorem ceilLog2_eq (n : Nat) : ceilLog2 n = TwoValue.ceilLog2 n := ceilLog2Aux_eq n n

private def toTVTree : BTree → TwoValue.BTree
  | .leaf => .leaf
  | .node l r => .node (toTVTree l) (toTVTree r)

private def ofTVTree : TwoValue.BTree → BTree
  | .leaf => .leaf
  | .node l r => .node (ofTVTree l) (ofTVTree r)

private theorem toTVTree_specs : ∀ B : BTree,
    (toTVTree B).leaves = B.leaves ∧ (toTVTree B).height = B.height ∧ (toTVTree B).vvSum = B.vvSum
  | .leaf => ⟨rfl, rfl, rfl⟩
  | .node l r => by
    obtain ⟨hl1, hl2, hl3⟩ := toTVTree_specs l
    obtain ⟨hr1, hr2, hr3⟩ := toTVTree_specs r
    simp [toTVTree, BTree.leaves, TwoValue.BTree.leaves, BTree.height, TwoValue.BTree.height,
          BTree.vvSum, TwoValue.BTree.vvSum, hl1, hl2, hl3, hr1, hr2, hr3]

private theorem ofTVTree_specs : ∀ B : TwoValue.BTree,
    (ofTVTree B).leaves = B.leaves ∧ (ofTVTree B).height = B.height ∧ (ofTVTree B).vvSum = B.vvSum
  | .leaf => ⟨rfl, rfl, rfl⟩
  | .node l r => by
    obtain ⟨hl1, hl2, hl3⟩ := ofTVTree_specs l
    obtain ⟨hr1, hr2, hr3⟩ := ofTVTree_specs r
    simp [ofTVTree, BTree.leaves, TwoValue.BTree.leaves, BTree.height, TwoValue.BTree.height,
          BTree.vvSum, TwoValue.BTree.vvSum, hl1, hl2, hl3, hr1, hr2, hr3]

private theorem isVVMin_ofTV {n val : Nat} (h : TwoValue.IsVVMin n val) : IsVVMin n val := by
  refine ⟨?_, ?_⟩
  · intro B hBl
    obtain ⟨hl, _, hs⟩ := toTVTree_specs B
    rw [← hs]; exact h.1 (toTVTree B) (hl.trans hBl)
  · obtain ⟨B, hBl, hBh, hBs⟩ := h.2
    obtain ⟨hl, hh, hs⟩ := ofTVTree_specs B
    exact ⟨ofTVTree B, hl.trans hBl, hh.trans (hBh.trans (ceilLog2_eq n).symm), hs.trans hBs⟩

/-! ### Headline Theorems -/

/-- **93-Wire Van Voorhis Counterexample:**
    There exists a 183-comparator standard 93-wire comparator network routing every ordered
    pair `(x, y)` (`x ≠ y`) to `(92, 91)` with every pair touching `14` or `15` comparators,
    proving `P(2, 93) = 15 < 16 = ⌈log₂ F(93)⌉` where `F(93) = 32832`. -/
theorem two93_counterexample :
    ∃ net : Net 93,
      net.length = 183 ∧
      (∀ c ∈ net, c.lo.val < c.hi.val) ∧
      Top2Correct net ⟨92, by decide⟩ ⟨91, by decide⟩ ∧
      (∀ x y : Fin 93, x ≠ y → touchedCount net (probe2 x y) = 14 ∨ touchedCount net (probe2 x y) = 15) ∧
      P2Exact 93 15 ∧
      IsVVMin 93 32832 ∧
      ceilLog2 32832 = 16 := by
  obtain ⟨hlen, hstd, htop, hvals, _, _, hp2, hvv, hcl⟩ := TwoValue.two93_counterexample
  refine ⟨ofTVNet TwoValue.two93Net, by rw [ofTVNet_length, hlen], ?_, top2_ofTV htop, ?_,
    p2Exact_ofTV hp2, isVVMin_ofTV hvv, by rw [ceilLog2_eq, hcl]⟩
  · intro c hc; rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩; exact hstd c0 hc0
  · intro x y hxy; simpa only [touchedCount_ofTV, probe2_eq] using hvals x y hxy

/-- **Uniqueness through `n = 512`:** For all `2 ≤ n ≤ 512`, `P(2, n) = ⌈log₂ F(n)⌉`
    except at the unique counterexample `n = 93`, where `F(93) = 32832`
    (`⌈log₂ F(93)⌉ = 16`) and `P(2, 93) = 15`. -/
theorem two_value_theorem1 :
    ∀ n, 2 ≤ n → n ≤ 512 →
      ∃ F : Nat, IsVVMin n F ∧
        (n = 93 → F = 32832 ∧ ceilLog2 F = 16 ∧ P2Exact 93 15) ∧
        (n ≠ 93 → P2Exact n (ceilLog2 F)) := by
  intro n h2 h512
  obtain ⟨hvv, h93, hne⟩ := TwoValue.two_value_theorem1 n h2 h512
  refine ⟨TwoValue.vvGetF TwoValue.vvFPacked n, isVVMin_ofTV hvv, ?_, ?_⟩
  · intro hn; subst hn; obtain ⟨hf, hcl, hp2⟩ := h93 rfl
    exact ⟨hf, by rw [ceilLog2_eq, hcl], p2Exact_ofTV hp2⟩
  · intro hn; rw [ceilLog2_eq]; exact p2Exact_ofTV (hne hn)

/-- **Unconditional Pruning Reduction `S(48) ≥ S(20) + 171`.** -/
theorem sort_48_ge_sort_20_add_171 (net : Net 48) (hsort : Sorts 48 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 171 ≤ net.length := by
  obtain ⟨n20, hs20, hlen⟩ := TwoValue.sort_48_ge_sort_20_add_171 (toTVNet net) (sorts_toTV hsort)
  exact ⟨ofTVNet n20, sorts_ofTV hs20, by simpa [ofTVNet_length, toTVNet_length] using hlen⟩

/-- **Unconditional Pruning Reduction `S(63) ≥ S(19) + 282`.** -/
theorem sort_63_ge_sort_19_add_282 (net : Net 63) (hsort : Sorts 63 net) :
    ∃ net19 : Net 19, Sorts 19 net19 ∧ net19.length + 282 ≤ net.length := by
  obtain ⟨n19, hs19, hlen⟩ := TwoValue.sort_63_ge_sort_19_add_282 (toTVNet net) (sorts_toTV hsort)
  exact ⟨ofTVNet n19, sorts_ofTV hs19, by simpa [ofTVNet_length, toTVNet_length] using hlen⟩

/-- **Unconditional Pruning Reduction `S(64) ≥ S(20) + 283`.** -/
theorem sort_64_ge_sort_20_add_283 (net : Net 64) (hsort : Sorts 64 net) :
    ∃ net20 : Net 20, Sorts 20 net20 ∧ net20.length + 283 ≤ net.length := by
  obtain ⟨n20, hs20, hlen⟩ := TwoValue.sort_64_ge_sort_20_add_283 (toTVNet net) (sorts_toTV hsort)
  exact ⟨ofTVNet n20, sorts_ofTV hs20, by simpa [ofTVNet_length, toTVNet_length] using hlen⟩

/-- **Zero-Hypothesis Unconditional Lower Bounds:** `S(48) ≥ 244`, `S(63) ≥ 352`, `S(64) ≥ 356`. -/
theorem sort_48_ge_244_unconditional (net : Net 48) (hsort : Sorts 48 net) : 244 ≤ net.length := by
  simpa [toTVNet_length] using TwoValue.sort_48_ge_244_unconditional (toTVNet net) (sorts_toTV hsort)

theorem sort_63_ge_352_unconditional (net : Net 63) (hsort : Sorts 63 net) : 352 ≤ net.length := by
  simpa [toTVNet_length] using TwoValue.sort_63_ge_352_unconditional (toTVNet net) (sorts_toTV hsort)

theorem sort_64_ge_356_unconditional (net : Net 64) (hsort : Sorts 64 net) : 356 ≤ net.length := by
  simpa [toTVNet_length] using TwoValue.sort_64_ge_356_unconditional (toTVNet net) (sorts_toTV hsort)

/-- **Conditional Lower Bounds** from `S(19) ≥ 76` and `S(20) ≥ 81`:
    `S(48) ≥ 252`, `S(63) ≥ 358`, `S(64) ≥ 364`. -/
theorem sort_48_ge_252 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 48) (hsort : Sorts 48 net) : 252 ≤ net.length := by
  obtain ⟨n20, hs20, hlen⟩ := sort_48_ge_sort_20_add_171 net hsort
  have := hS20 n20 hs20; omega

theorem sort_63_ge_358 (hS19 : ∀ net19 : Net 19, Sorts 19 net19 → 76 ≤ net19.length)
    (net : Net 63) (hsort : Sorts 63 net) : 358 ≤ net.length := by
  obtain ⟨n19, hs19, hlen⟩ := sort_63_ge_sort_19_add_282 net hsort
  have := hS19 n19 hs19; omega

theorem sort_64_ge_364 (hS20 : ∀ net20 : Net 20, Sorts 20 net20 → 81 ≤ net20.length)
    (net : Net 64) (hsort : Sorts 64 net) : 364 ≤ net.length := by
  obtain ⟨n20, hs20, hlen⟩ := sort_64_ge_sort_20_add_283 net hsort
  have := hS20 n20 hs20; omega

end TwoValueExport

end
