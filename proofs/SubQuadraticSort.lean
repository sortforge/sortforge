module

import SubQuadraticSortCore

/-!
# `SubQuadraticSort`: Positive All-`2^m` `O(N log2 N)` Sorting Networks in Pure Core Lean 4.35.0

Zero-external-dependency Palomar entry module matching
`proofs/palomar/SubQuadraticSort/Challenge.lean` verbatim, delegating all 3 headline theorems to
the internal proof module `SubQuadraticSortCore` (zero Mathlib, zero external dependencies,
zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. `exists_unconditional_nlogn_sort` (`CHmix5-R5-ZZ`, `≤ 64.65 N log2 N`):
   Unconditional sorting network on `2^m` wires for every `m : Nat` with
   `2000 * net.length ≤ 129300 * m * 2^m` (zero unproven halver hypotheses!).
2. `exists_unconditional_beats_quarter_nlog2sq`:
   For every `m ≥ 256`, an unconditional sorting network on `2^m` wires with strictly fewer than
   `(1/4) N (log2 N)^2` comparators (`4 * net.length < m * m * 2^m`).
3. `exists_ramanujan_nlogn_sort` (`RamEvS-R3-4SW`, `≤ 3499/21 ≈ 166.62 N log2 N`):
   Assuming `HasBalancedRamanujanHalvers`, for every `m : Nat` a sorting network on `2^m` wires
   with `21 * net.length ≤ 3499 * m * 2^m`.
-/

@[expose] public section

namespace SubQuadraticSort

/-! ### Core Comparator-Network & Halver Definitions -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w =>
    if w = a then (v a && v b)
    else if w = b then (v a || v b)
    else v w

/-- Apply a list of compare-exchange gates sequentially from left to right. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | (a, b) :: rest, v => applyCEs rest (applyCE a b v)

/-- A Boolean wire array `v` is sorted (non-decreasing) on `[0, N)`. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard sorting network on `N` wires: every gate satisfies `0 ≤ a < b < N`
    and the network sorts every Boolean input vector `v : Nat → Bool` on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
  ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- Sum of `f 0 + f 1 + ⋯ + f (n - 1)` in `Nat`. -/
def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Number of `true` wires of `v` in `[start, start + len)`. -/
def countOnesRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 1 else 0)

/-- Number of `false` wires of `v` in `[start, start + len)`. -/
def countZerosRange (start len : Nat) (v : Nat → Bool) : Nat :=
  sumFin len (fun i => if v (start + i) then 0 else 1)

/-- Bijection predicate on `{0, …, m - 1}`. -/
def IsPerm (m : Nat) (π : Nat → Nat) : Prop :=
  (∀ i, i < m → π i < m) ∧
  (∀ i j, i < m → j < m → π i = π j → i = j) ∧
  (∀ j, j < m → ∃ i, i < m ∧ π i = j)

/-- Parallel bipartite perfect-matching layer induced by `π` between `[0, m)` and `[m, 2 * m)`. -/
def matchingLayer (m : Nat) (π : Nat → Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, m + π i)

/-- Pure bipartite `A → B` comparator network between `A = [0, m)` and `B = [m, 2 * m)`. -/
def IsBipartiteNet (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m

/-- Pure bipartite `A → B` comparator network starting with a perfect matching layer. -/
def IsMatchingFirstBipartite (m : Nat) (net : List (Nat × Nat)) : Prop :=
  IsBipartiteNet m net ∧ ∃ π suff, IsPerm m π ∧ net = matchingLayer m π ++ suff

/-- Exact two-sided division-free Tanner stray bound for a halver on `2 * m` wires
    with spectral parameter `numL / denL` (for Ramanujan degree `d`, `numL = 4 * (d - 1)`, `denL = d * d`). -/
def IsTannerHalver (m numL denL : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ v : Nat → Bool,
    (let k := countOnesRange 0 (2 * m) v
     let s := countOnesRange 0 m (applyCEs net v)
     m * denL * s ≤ (k - s) * (m * numL + (denL - numL) * s)) ∧
    (let z := countZerosRange 0 (2 * m) v
     let t := countZerosRange m m (applyCEs net v)
     m * denL * t ≤ (z - t) * (m * numL + (denL - numL) * t))

/-- Balanced even-degree Ramanujan halver family (`d ≥ 2`, `2 ∣ d`, all `m > 0`). -/
def HasBalancedRamanujanHalvers : Prop :=
  ∀ m d, 0 < m → 2 ≤ d → 2 ∣ d →
    ∃ H, IsMatchingFirstBipartite m H ∧ H.length ≤ d * m ∧
      IsTannerHalver m (4 * (d - 1)) (d * d) H

end SubQuadraticSort

end

section

private theorem applyCE_eq_core (a b : Nat) (v : Nat → Bool) :
    SubQuadraticSort.applyCE a b v = HalverCore.applyCE a b v := rfl

private theorem applyCEs_eq_core (net : List (Nat × Nat)) (v : Nat → Bool) :
    SubQuadraticSort.applyCEs net v = HalverCore.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    simp only [SubQuadraticSort.applyCEs, HalverCore.applyCEs, applyCE_eq_core, ih]

private theorem sumFin_eq_core (n : Nat) (f : Nat → Nat) :
    SubQuadraticSort.sumFin n f = HalverCore.sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [SubQuadraticSort.sumFin, HalverCore.sumFin, ih]

private theorem countOnesRange_eq_core (start len : Nat) (v : Nat → Bool) :
    SubQuadraticSort.countOnesRange start len v = HalverCore.countOnesRange start len v :=
  sumFin_eq_core len _

private theorem countZerosRange_eq_core (start len : Nat) (v : Nat → Bool) :
    SubQuadraticSort.countZerosRange start len v = HalverCore.countZerosRange start len v :=
  sumFin_eq_core len _

private theorem isSortingNet_of_core {N : Nat} {net : List (Nat × Nat)}
    (h : HalverCore.IsSortingNet N net) : SubQuadraticSort.IsSortingNet N net :=
  ⟨h.1, fun v => by rw [applyCEs_eq_core]; exact h.2 v⟩

private theorem isMatchingFirst_to_core {m : Nat} {net : List (Nat × Nat)}
    (h : SubQuadraticSort.IsMatchingFirstBipartite m net) :
    HalverCore.IsMatchingFirstBipartite m net :=
  h

private theorem isTanner_to_core {m numL denL : Nat} {net : List (Nat × Nat)}
    (h : SubQuadraticSort.IsTannerHalver m numL denL net) :
    SubQuadraticSortBase.IsTannerHalver m numL denL net := by
  intro v
  have hv := h v
  rw [countOnesRange_eq_core, countOnesRange_eq_core, countZerosRange_eq_core, countZerosRange_eq_core,
      applyCEs_eq_core] at hv
  exact hv

private theorem hasRam_to_core (h : SubQuadraticSort.HasBalancedRamanujanHalvers) :
    SubQuadraticSortBase.HasBalancedRamanujanHalvers := by
  intro m d hm hd2 hdeven
  rcases h m d hm hd2 hdeven with ⟨H, hmf, hlen, htan⟩
  exact ⟨H, isMatchingFirst_to_core hmf, hlen, isTanner_to_core htan⟩

end

@[expose] public section

namespace SubQuadraticSort

/-! ### Headline Theorems -/

/-- **Unconditional All-`2^m` `O(N log2 N)` Sorting Network (`CHmix5-R5-ZZ`, `≤ 64.65 N log2 N`):**
    For every `m : Nat`, there exists a standard sorting network on `2^m` wires with at most
    `64.65 * m * 2^m` comparators (`2000 * net.length ≤ 129300 * m * 2^m`), proved unconditionally
    in pure core Lean 4 with zero unproven halver hypotheses. -/
theorem exists_unconditional_nlogn_sort (m : Nat) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      2000 * net.length ≤ 129300 * m * 2 ^ m := by
  rcases SubQuadraticSortCore.exists_unconditional_nlogn_sort m with ⟨net, hsort, hlen⟩
  exact ⟨net, isSortingNet_of_core hsort, hlen⟩

/-- **Unconditional Strict `< 0.25 N (log2 N)^2` Crossover (`m ≥ 256`):**
    For every `m ≥ 256`, there exists a standard sorting network on `N = 2^m` wires with
    strictly fewer than `(1/4) N (log2 N)^2` comparators (`4 * net.length < m * m * 2^m`). -/
theorem exists_unconditional_beats_quarter_nlog2sq (m : Nat) (hm : 256 ≤ m) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      4 * net.length < m * m * 2 ^ m := by
  rcases SubQuadraticSortCore.exists_unconditional_beats_quarter_nlog2sq m hm with ⟨net, hsort, hlen⟩
  exact ⟨net, isSortingNet_of_core hsort, hlen⟩

/-- **Balanced Even-Degree Ramanujan All-`2^m` `O(N log2 N)` Sorting Network (`RamEvS-R3-4SW`, `≤ 3499/21 ≈ 166.62 N log2 N`):**
    Assuming balanced even-degree Ramanujan matching-first bipartite halvers (`HasBalancedRamanujanHalvers`),
    for every `m : Nat` there exists a standard sorting network on `2^m` wires with
    `21 * net.length ≤ 3499 * m * 2^m`. -/
theorem exists_ramanujan_nlogn_sort (hRam : HasBalancedRamanujanHalvers) (m : Nat) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ m) net ∧
      21 * net.length ≤ 3499 * m * 2 ^ m := by
  rcases SubQuadraticSortCore.exists_ramanujan_nlogn_sort (hasRam_to_core hRam) m with ⟨net, hsort, hlen⟩
  exact ⟨net, isSortingNet_of_core hsort, hlen⟩

#print axioms exists_unconditional_nlogn_sort
#print axioms exists_unconditional_beats_quarter_nlog2sq
#print axioms exists_ramanujan_nlogn_sort

end SubQuadraticSort

end
