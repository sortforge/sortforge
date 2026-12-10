module

import HalverCore
import MergeAndSeamBarriersCore

/-!
# MergeAndSeamBarriers: Full-Constant Merge / Pre-Halving Lower Bounds & 1D Unordered Seam Barriers

Zero-external-dependency Palomar facade matching `proofs/palomar/MergeAndSeamBarriers/Challenge.lean`
verbatim, delegating all 22 headline theorems to the internal proof modules `HalverCore` and
`MergeAndSeamBarriersCore`.
-/

@[expose] public section

namespace MergeAndSeamBarriers

/-! ### Core Comparator Network Definitions (Definitional Match with `HalverCore`) -/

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

/-- Standard comparator sorting network on `N` wires. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧ ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- Sum `f 0 + f 1 + ⋯ + f (n - 1)` in `Nat`. -/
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

/-- Every gate lies strictly inside `[0, n)`. -/
def InRange (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < n ∧ g.2 < n

/-- Pure bipartite `A → B` comparator network between `A = [0, m)` and `B = [m, 2 * m)`. -/
def IsBipartiteNet (m : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ g ∈ net, g.1 < m ∧ m ≤ g.2 ∧ g.2 < 2 * m

/-- Translate every gate wire by `+off`. -/
def shiftNet (off : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (g.1 + off, g.2 + off)

/-! ### Part 1 Definitions: Merging & Bounded-Stray Merging -/

/-- Canonical `{0,1}` merge input `0^{zA} 1^{A - zA} ++ 0^{zB} 1^{B - zB}` on `[0, A + B)`. -/
def mergeInput (A _B zA zB : Nat) : Nat → Bool :=
  fun w => if w < A then decide (zA ≤ w) else decide (A + zB ≤ w)

/-- Standard output-ordered `{0,1}` merging comparator network for sorted runs of sizes `A, B`. -/
def IsMergeNet (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
    applyCEs net (mergeInput A B zA zB) r = decide (zA + zB ≤ r)

/-- Generalized `{0,1}` merging comparator network allowing arbitrary wire directions and any
    fixed output permutation `π` on `[0, A + B)`. -/
def IsMergeNetPerm (A B : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (A + B) net ∧
  ∃ π, IsPerm (A + B) π ∧
    ∀ zA zB, zA ≤ A → zB ≤ B → ∀ r, r < A + B →
      applyCEs net (mergeInput A B zA zB) (π r) = decide (zA + zB ≤ r)

/-- Bounded-stray merger on `2 * M` wires handling at most `s` ones in `[0, M)` and at most
    `s` zeros in `[M, 2 * M)`. -/
def IsBoundedStrayMerge (M s : Nat) (net : List (Nat × Nat)) : Prop :=
  InRange (2 * M) net ∧
  ∀ zA zB, M - s ≤ zA → zA ≤ M → zB ≤ s → ∀ r, r < 2 * M →
    applyCEs net (mergeInput M M zA zB) r = decide (zA + zB ≤ r)

/-- Filter a standard (`lo < hi`) network on `2 * M` wires down to the active middle `[M - s, M + s)`. -/
def pruneMidWindow (M s : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  (net.filter fun g => decide (M - s ≤ g.1 ∧ g.2 < M + s)).map fun g => (g.1 - (M - s), g.2 - (M - s))

/-! ### Part 2 Definitions: Unordered Block-Reset Seam Operator & Folded Layer -/

/-- Full-range universal pure-bipartite stray lower bound (`0 ≤ k ≤ 2 * m`). -/
def thm2LB (m d k : Nat) : Nat :=
  if k ≤ m then k / (d + 1)
  else if k ≤ 2 * m then (k - m) + (2 * m - k) / (d + 1)
  else m

/-- Product `∏ (d + 1)` over a list of halver degrees. -/
def prodSucc : List Nat → Nat
  | [] => 1
  | d :: ds => (d + 1) * prodSucc ds

/-- Sum `∑ d` over a list of halver degrees. -/
def sumDegs : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumDegs ds

/-- Sequential adversarial-reset contraction witness for degrees `ds`. -/
def UnorderedChain : List Nat → Nat → Nat → Prop
  | [], x0, xk => x0 ≤ xk
  | d :: ds, x0, xk => ∃ x1, x0 ≤ (d + 1) * x1 ∧ UnorderedChain ds x1 xk

/-- Pure-`Nat` Bassalygo–Pinsker entropy failure predicate matching `AlgebraicHalvers.PinskerEntropyCond`. -/
def bpEntropyFails (G d r s : Nat) : Bool :=
  if d ≤ 2 then decide (2 * s ≤ r)
  else
    let b := r - s
    decide (s = 0 ∨ (2 * s ≤ r ∧ r ≤ G ∧
      s ^ s * (b - s) ^ (d * (b - s)) * (G - b) ^ (G - b) * G ^ ((d - 2) * G) ≤
        b ^ ((d - 1) * b) * (G - s) ^ ((d - 1) * (G - s))))

/-- Horizon-3 prefix stray profile `(L0, L1, L2, R0, R1, R2)` scaled by `G = 60` around `z = 1/3`. -/
structure SeamState where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  r0 : Nat
  r1 : Nat
  r2 : Nat
  deriving DecidableEq, Repr

def SeamState.le (a b : SeamState) : Prop :=
  a.l0 ≤ b.l0 ∧ a.l1 ≤ b.l1 ∧ a.l2 ≤ b.l2 ∧ a.r0 ≤ b.r0 ∧ a.r1 ≤ b.r1 ∧ a.r2 ≤ b.r2

/-- Exact realizable ternary-cut dyadic zoom operator (`2/3 → 1/3`, swapping `L` and `R`). -/
def zoomH3 (st : SeamState) : SeamState :=
  ⟨min (60 + 2 * st.r0) (40 + 2 * st.l0),
   2 * st.r0,
   min (2 * st.r0) (60 + 2 * st.r1),
   2 * st.l0,
   min (2 * st.l0) (60 + 2 * st.l1),
   2 * st.l1⟩

/-- Single clamped adjacent-pair prefix update `min hi (lo + f (min 120 (hi - lo)))`. -/
def pairUpd (f : Nat → Nat) (lo hi : Nat) : Nat :=
  min hi (lo + f (min 120 (hi - lo)))

/-- Single Even (`par = false`) or Odd (`par = true`) half-layer update at degree `d` on `G = 60`. -/
def eoStepH3 (curve : Nat → Nat → Nat) (d : Nat) (par : Bool) (st : SeamState) : SeamState :=
  let f := curve d
  if !par then
    ⟨pairUpd f st.l1 (40 + st.r0),
     st.l1,
     pairUpd f 0 st.l1,
     st.r0,
     pairUpd f st.r2 st.r0,
     st.r2⟩
  else
    ⟨st.l0,
     pairUpd f st.l2 st.l0,
     st.l2,
     pairUpd f st.r1 (20 + st.l0),
     st.r1,
     pairUpd f 0 st.r1⟩

/-- Run an alternating half-layer degree schedule starting at parity `p0`. -/
def runAltH3 (curve : Nat → Nat → Nat) (p0 : Bool) : List Nat → SeamState → SeamState
  | [], st => st
  | d :: ds, st => runAltH3 curve (!p0) ds (eoStepH3 curve d p0 st)

/-- Phase-oblivious post-fixed-point predicate at horizon `H = 3` and boundary threshold `thresh`. -/
def IsSeamPostFP (curve : Nat → Nat → Nat) (degs : List Nat) (thresh : Nat) (st : SeamState) : Prop :=
  (runAltH3 curve false degs (zoomH3 st)).le st ∧
  (runAltH3 curve true degs (zoomH3 st)).le st ∧
  st.l2 ≤ thresh ∧ st.r2 ≤ thresh

/-- Admissibility (monotonicity and `1`-Lipschitzness on `[0, 120]`) for a scaled stray curve. -/
def IsAdmissibleCurve (curve : Nat → Nat → Nat) : Prop :=
  ∀ d r, r < 120 → curve d r ≤ curve d (r + 1) ∧ curve d (r + 1) ≤ curve d r + 1

/-- Six-point (`r ∈ {10, 20, 30, 40, 50, 60}` on `G = 60`) Bassalygo–Pinsker stray floor table. -/
def bpRow60 : Nat → List Nat
  | 1  => [5, 10, 15, 20, 25, 30]
  | 2  => [5, 10, 15, 20, 25, 30]
  | 3  => [4, 8, 13, 17, 22, 27]
  | 4  => [3, 7, 11, 15, 20, 25]
  | 5  => [2, 6, 9, 14, 18, 23]
  | 6  => [2, 5, 8, 12, 16, 21]
  | 7  => [2, 4, 7, 11, 15, 20]
  | 8  => [1, 4, 7, 10, 14, 19]
  | 9  => [1, 3, 6, 9, 13, 18]
  | 10 => [1, 3, 5, 9, 12, 17]
  | 11 => [1, 3, 5, 8, 11, 16]
  | 12 => [1, 2, 5, 7, 11, 15]
  | 13 => [1, 2, 4, 7, 10, 15]
  | 14 => [1, 2, 4, 6, 10, 14]
  | 15 => [1, 2, 4, 6, 9, 14]
  | 16 => [0, 2, 3, 6, 9, 13]
  | _  => [0, 0, 0, 0, 0, 0]

/-- Single `d = 1` folded bitonic matching layer `(i, 2 * m - 1 - i)` for `i < m`. -/
def foldedLayer (m : Nat) : List (Nat × Nat) :=
  (List.range m).map fun i => (i, 2 * m - 1 - i)

/-! ### Private Bridge Lemmas -/

private def toCoreState (st : SeamState) : MergeAndSeamBarriersCore.SeamState :=
  ⟨st.l0, st.l1, st.l2, st.r0, st.r1, st.r2⟩

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = HalverCore.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih _

private theorem sumFin_eq (n : Nat) (f : Nat → Nat) :
    sumFin n f = HalverCore.sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, HalverCore.sumFin, ih]

private theorem countOnesRange_eq (start len : Nat) (v : Nat → Bool) :
    countOnesRange start len v = HalverCore.countOnesRange start len v :=
  sumFin_eq len _

private theorem countZerosRange_eq (start len : Nat) (v : Nat → Bool) :
    countZerosRange start len v = HalverCore.countZerosRange start len v :=
  sumFin_eq len _

private theorem prodSucc_eq (ds : List Nat) :
    prodSucc ds = MergeAndSeamBarriersCore.prodSucc ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp [prodSucc, MergeAndSeamBarriersCore.prodSucc, ih]

private theorem sumDegs_eq (ds : List Nat) :
    sumDegs ds = MergeAndSeamBarriersCore.sumDegs ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih => simp [sumDegs, MergeAndSeamBarriersCore.sumDegs, ih]

private theorem unorderedChain_toCore : ∀ {ds : List Nat} {x0 xk : Nat},
    UnorderedChain ds x0 xk → MergeAndSeamBarriersCore.UnorderedChain ds x0 xk
  | [], _, _, h => h
  | _ :: _, _, _, ⟨x1, hx, hrest⟩ => ⟨x1, hx, unorderedChain_toCore hrest⟩

private theorem isMergeNet_iff (A B : Nat) (net : List (Nat × Nat)) :
    IsMergeNet A B net ↔ MergeAndSeamBarriersCore.IsMergeNet A B net := by
  simp only [IsMergeNet, MergeAndSeamBarriersCore.IsMergeNet, InRange, HalverCore.InRange, applyCEs_eq]
  exact Iff.rfl

private theorem isMergeNetPerm_iff (A B : Nat) (net : List (Nat × Nat)) :
    IsMergeNetPerm A B net ↔ MergeAndSeamBarriersCore.IsMergeNetPerm A B net := by
  simp only [IsMergeNetPerm, MergeAndSeamBarriersCore.IsMergeNetPerm, InRange, HalverCore.InRange,
    IsPerm, HalverCore.IsPerm, applyCEs_eq]
  exact Iff.rfl

private theorem isBoundedStrayMerge_iff (M s : Nat) (net : List (Nat × Nat)) :
    IsBoundedStrayMerge M s net ↔ MergeAndSeamBarriersCore.IsBoundedStrayMerge M s net := by
  simp only [IsBoundedStrayMerge, MergeAndSeamBarriersCore.IsBoundedStrayMerge, InRange,
    HalverCore.InRange, applyCEs_eq]
  exact Iff.rfl

private theorem isSorted_iff (N : Nat) (v : Nat → Bool) :
    IsSorted N v ↔ HalverCore.IsSorted N v := Iff.rfl

private theorem shiftNet_eq (off : Nat) (net : List (Nat × Nat)) :
    shiftNet off net = HalverCore.shiftNet off net := rfl

private theorem thm2LB_eq (m d k : Nat) :
    thm2LB m d k = MergeAndSeamBarriersCore.thm2LB m d k := rfl

private theorem foldedLayer_eq (m : Nat) :
    foldedLayer m = MergeAndSeamBarriersCore.foldedLayer m := rfl

private theorem isSortingNet_iff (N : Nat) (net : List (Nat × Nat)) :
    IsSortingNet N net ↔ HalverCore.IsSortingNet N net := by
  simp only [IsSortingNet, HalverCore.IsSortingNet, isSorted_iff, applyCEs_eq]

private theorem eoStepH3_toCore (curve : Nat → Nat → Nat) (d : Nat) (par : Bool) (st : SeamState) :
    toCoreState (eoStepH3 curve d par st) =
      MergeAndSeamBarriersCore.eoStepH3 curve d par (toCoreState st) := by
  cases par <;> rfl

private theorem runAltH3_toCore (curve : Nat → Nat → Nat) (p0 : Bool) (degs : List Nat) (st : SeamState) :
    toCoreState (runAltH3 curve p0 degs st) =
      MergeAndSeamBarriersCore.runAltH3 curve p0 degs (toCoreState st) := by
  induction degs generalizing p0 st with
  | nil => rfl
  | cons d ds ih =>
    simp only [runAltH3, MergeAndSeamBarriersCore.runAltH3]
    rw [ih, eoStepH3_toCore]

private theorem isSeamPostFP_toCore (curve : Nat → Nat → Nat) (degs : List Nat) (thresh : Nat) (st : SeamState)
    (h : IsSeamPostFP curve degs thresh st) :
    MergeAndSeamBarriersCore.IsSeamPostFP curve degs thresh (toCoreState st) := by
  rcases h with ⟨h0, h1, hl2, hr2⟩
  have h0' : (toCoreState (runAltH3 curve false degs (zoomH3 st))).le (toCoreState st) := h0
  have h1' : (toCoreState (runAltH3 curve true degs (zoomH3 st))).le (toCoreState st) := h1
  rw [runAltH3_toCore] at h0' h1'
  exact ⟨h0', h1', hl2, hr2⟩

/-! ### Headline Challenge Theorems -/

theorem merge_mask_split (a b c d : Nat) {net : List (Nat × Nat)}
    (h : IsMergeNetPerm (a + b) (c + d) net) :
    ∃ netL netH,
      netL.length + netH.length + min b c ≤ net.length ∧
      IsMergeNetPerm a c netL ∧ IsMergeNetPerm b d netH := by
  rcases MergeAndSeamBarriersCore.merge_mask_split a b c d ((isMergeNetPerm_iff _ _ _).mp h) with
    ⟨netL, netH, hlen, hL, hH⟩
  exact ⟨netL, netH, hlen, (isMergeNetPerm_iff _ _ _).mpr hL, (isMergeNetPerm_iff _ _ _).mpr hH⟩

theorem merge_floyd_dyadic_lower_bound (k : Nat) {net : List (Nat × Nat)}
    (h : IsMergeNetPerm (2 ^ k) (2 ^ k) net) :
    (k + 2) * 2 ^ k ≤ 2 * net.length :=
  MergeAndSeamBarriersCore.merge_floyd_dyadic_lower_bound k ((isMergeNetPerm_iff _ _ _).mp h)

theorem boundedStrayMerge_reduces_to_merge_perm (M s : Nat) (hs : s ≤ M)
    {net : List (Nat × Nat)} (h : IsBoundedStrayMerge M s net) :
    ∃ net', net'.length ≤ net.length ∧ IsMergeNetPerm s s net' := by
  rcases MergeAndSeamBarriersCore.boundedStrayMerge_reduces_to_merge_perm M s hs
      ((isBoundedStrayMerge_iff _ _ _).mp h) with ⟨net', hlen, hm⟩
  exact ⟨net', hlen, (isMergeNetPerm_iff _ _ _).mpr hm⟩

theorem boundedStrayMerge_reduces_to_merge (M s : Nat) (hs : s ≤ M)
    {net : List (Nat × Nat)} (hstd : ∀ g ∈ net, g.1 < g.2)
    (h : IsBoundedStrayMerge M s net) :
    (pruneMidWindow M s net).length ≤ net.length ∧ IsMergeNet s s (pruneMidWindow M s net) := by
  rcases MergeAndSeamBarriersCore.boundedStrayMerge_reduces_to_merge M s hs hstd
      ((isBoundedStrayMerge_iff _ _ _).mp h) with ⟨hlen, hm⟩
  exact ⟨hlen, (isMergeNet_iff _ _ _).mpr hm⟩

theorem asymmetric_merge_kraft_lower_bound (A B : Nat) (hA : 1 ≤ A)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm A B net) :
    (B + 1) ^ A * 2 ^ B ≤ 2 ^ (2 * net.length) :=
  MergeAndSeamBarriersCore.asymmetric_merge_kraft_lower_bound A B hA ((isMergeNetPerm_iff _ _ _).mp h)

theorem merge_floyd_mpt_lower_bound (M s : Nat) (hs1 : 1 ≤ s) (hsM : s < M)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm M M net) :
    (s + 1) ^ (M - s) * 2 ^ (2 * s) ≤ 2 ^ net.length :=
  MergeAndSeamBarriersCore.merge_floyd_mpt_lower_bound M s hs1 hsM ((isMergeNetPerm_iff _ _ _).mp h)

theorem merge_pow2_full_constant (k r : Nat) (hr1 : 1 ≤ r) (hrk : r < k)
    {net : List (Nat × Nat)} (h : IsMergeNetPerm (2 ^ k) (2 ^ k) net) :
    2 ^ (k - r) * (2 ^ r - 1) * (k - r) ≤ net.length :=
  MergeAndSeamBarriersCore.merge_pow2_full_constant k r hr1 hrk ((isMergeNetPerm_iff _ _ _).mp h)

theorem bipartiteHalver_forces_mid_merge (M D : Nat)
    {H S_L S_R U : List (Nat × Nat)}
    (hbip : IsBipartiteNet M H) (hHlen : H.length ≤ D * M)
    (hSL : IsSortingNet M S_L) (hSR : IsSortingNet M S_R)
    (hUrng : InRange (2 * M) U)
    (hsorts : ∀ v : Nat → Bool, IsSorted (2 * M) (applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v)) :
    IsBoundedStrayMerge M (M / (D + 1)) U ∧
    ∃ U', U'.length ≤ U.length ∧ IsMergeNetPerm (M / (D + 1)) (M / (D + 1)) U' := by
  have hsorts' : ∀ v : Nat → Bool,
      HalverCore.IsSorted (2 * M) (HalverCore.applyCEs (H ++ S_L ++ HalverCore.shiftNet M S_R ++ U) v) := by
    intro v; simpa only [isSorted_iff, shiftNet_eq, applyCEs_eq] using hsorts v
  rcases MergeAndSeamBarriersCore.bipartiteHalver_forces_mid_merge M D hbip hHlen
      ((isSortingNet_iff _ _).mp hSL) ((isSortingNet_iff _ _).mp hSR) hUrng hsorts' with
    ⟨hbm, U', hUlen, hUm⟩
  exact ⟨(isBoundedStrayMerge_iff _ _ _).mpr hbm, U', hUlen, (isMergeNetPerm_iff _ _ _).mpr hUm⟩

theorem bipartiteHalver_plus_prunedMerge_barrier (M D q : Nat) (hq : 3 ≤ q)
    {H S_L S_R U : List (Nat × Nat)}
    (hbip : IsBipartiteNet M H) (hHlen : H.length ≤ D * M)
    (hSL : IsSortingNet M S_L) (hSR : IsSortingNet M S_R)
    (hUrng : InRange (2 * M) U)
    (hsorts : ∀ v : Nat → Bool, IsSorted (2 * M) (applyCEs (H ++ S_L ++ shiftNet M S_R ++ U) v))
    (hs2 : 1 ≤ (M / q) / (2 * (D + 1))) :
    let s₂ := (M / q) / (2 * (D + 1))
    (s₂ + 1) ^ (M - 2 * (M / q)) * 2 ^ (2 * s₂) ≤ 2 ^ U.length := by
  have hsorts' : ∀ v : Nat → Bool,
      HalverCore.IsSorted (2 * M) (HalverCore.applyCEs (H ++ S_L ++ HalverCore.shiftNet M S_R ++ U) v) := by
    intro v; simpa only [isSorted_iff, shiftNet_eq, applyCEs_eq] using hsorts v
  exact MergeAndSeamBarriersCore.bipartiteHalver_plus_prunedMerge_barrier M D q hq hbip hHlen
    ((isSortingNet_iff _ _).mp hSL) ((isSortingNet_iff _ _).mp hSR) hUrng hsorts' hs2

theorem divide_sort_merge_quadratic_barrier (T : Nat → Nat)
    (hrec : ∀ k, ∃ net : List (Nat × Nat),
      IsMergeNetPerm (2 ^ k) (2 ^ k) net ∧ 2 * T k + net.length ≤ T (k + 1)) :
    (∀ m, 2 ^ m * (m * (m + 3)) ≤ 8 * T m) ∧
    (∀ r m, 1 ≤ r → r ≤ m → (2 ^ r - 1) * 2 ^ m * ((m - r) * (m - r - 1)) ≤ 4 * 2 ^ r * T m) :=
  MergeAndSeamBarriersCore.divide_sort_merge_quadratic_barrier T fun k => by
    rcases hrec k with ⟨net, hm, hT⟩
    exact ⟨net, (isMergeNetPerm_iff _ _ _).mp hm, hT⟩

theorem halver_plus_merge_quadratic_barrier (D r c : Nat) (hr : 2 ≤ r) (hc : 2 * (D + 1) ≤ 2 ^ c)
    (T : Nat → Nat)
    (hrec : ∀ k, ∃ H S_L S_R U : List (Nat × Nat),
      IsBipartiteNet (2 ^ k) H ∧ H.length ≤ D * 2 ^ k ∧
      IsSortingNet (2 ^ k) S_L ∧ IsSortingNet (2 ^ k) S_R ∧
      InRange (2 * 2 ^ k) U ∧
      (∀ v : Nat → Bool, IsSorted (2 * 2 ^ k) (applyCEs (H ++ S_L ++ shiftNet (2 ^ k) S_R ++ U) v)) ∧
      2 * T k + H.length + U.length ≤ T (k + 1)) :
    ∀ m, r + c ≤ m →
      (2 ^ r - 2) * 2 ^ m * ((m - (r + c)) * (m - (r + c) - 1)) ≤ 4 * 2 ^ r * T m :=
  MergeAndSeamBarriersCore.halver_plus_merge_quadratic_barrier D r c hr hc T fun k => by
    rcases hrec k with ⟨H, S_L, S_R, U, hbip, hHlen, hSL, hSR, hUrng, hsorts, hT⟩
    refine ⟨H, S_L, S_R, U, hbip, hHlen, (isSortingNet_iff _ _).mp hSL, (isSortingNet_iff _ _).mp hSR,
      hUrng, fun v => ?_, hT⟩
    simpa only [isSorted_iff, shiftNet_eq, applyCEs_eq] using hsorts v

theorem singleLevel_prehalve_net_loss :
    (1 + 1 = 2 ^ 1) ∧
    (∀ D, 2 ≤ D → D + 1 < 2 ^ D) ∧
    (∀ D, 3 ≤ D → D + 1 ≤ 2 ^ (D - 1)) ∧
    (∀ D M k save, 2 ≤ D → 1 ≤ M → save ≤ k → 2 ^ save ≤ D + 1 →
      k * M + M ≤ D * M + (k - save) * M) :=
  MergeAndSeamBarriersCore.singleLevel_prehalve_net_loss

theorem bipartite_universal_lower_bound_full (m d k : Nat) (hk : k ≤ 2 * m)
    (net : List (Nat × Nat)) (hbip : IsBipartiteNet m net) (hlen : net.length ≤ d * m) :
    ∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = k ∧
      thm2LB m d k ≤ countOnesRange 0 m (applyCEs net v) := by
  rcases MergeAndSeamBarriersCore.bipartite_universal_lower_bound_full m d k hk net hbip hlen with
    ⟨v, h1, h2⟩
  refine ⟨v, ?_, ?_⟩
  · simpa only [countOnesRange_eq] using h1
  · simpa only [countOnesRange_eq, applyCEs_eq, thm2LB_eq] using h2

theorem unordered_zoom_degree_lower_bound (ds : List Nat) (x0 xk : Nat)
    (h : UnorderedChain ds x0 xk) :
    x0 ≤ xk * prodSucc ds ∧ x0 ≤ xk * 2 ^ sumDegs ds := by
  rw [prodSucc_eq, sumDegs_eq]
  exact MergeAndSeamBarriersCore.unordered_zoom_degree_lower_bound ds x0 xk (unorderedChain_toCore h)

theorem unordered_chain_concrete_bound (m : Nat)
    (Hs : List (Nat × List (Nat × Nat))) (k0 : Nat) (hk0 : k0 ≤ m)
    (hvalid : ∀ p ∈ Hs, IsBipartiteNet m p.2 ∧ p.2.length ≤ p.1 * m) :
    ∃ kEnd : Nat, kEnd ≤ m ∧
      k0 < (kEnd + 1) * prodSucc (Hs.map Prod.fst) := by
  rw [prodSucc_eq]
  exact MergeAndSeamBarriersCore.unordered_chain_concrete_bound m Hs k0 hk0 hvalid

theorem unordered_blind_cut_2sweep_thm2_ge_8 (R d : Nat) (hR : 1 ≤ R)
    (hcontract : 2 * 2 ^ R < d + 1) :
    2 ^ (R + 1) ≤ d ∧ 8 * R ≤ 2 * d :=
  MergeAndSeamBarriersCore.unordered_blind_cut_2sweep_thm2_ge_8 R d hR hcontract

theorem pinsker_midpoint_entropy_fails_le_13 (d : Nat) (hd : d ≤ 13) :
    bpEntropyFails 4 d 4 1 = true :=
  MergeAndSeamBarriersCore.pinsker_midpoint_entropy_fails_le_13 d hd

theorem pinsker_midpoint_table_verified :
    (List.range 16).all (fun i =>
      let d := i + 1
      (List.range 6).all fun j => bpEntropyFails 60 d (10 * (j + 1)) ((bpRow60 d).getD j 0)) = true :=
  MergeAndSeamBarriersCore.pinsker_midpoint_table_verified

theorem unordered_blind_cut_2sweep_bp_ge_28 (d : Nat)
    (hpass : bpEntropyFails 4 d 4 1 = false) :
    14 ≤ d ∧ 28 ≤ 2 * d :=
  MergeAndSeamBarriersCore.unordered_blind_cut_2sweep_bp_ge_28 d hpass

theorem unordered_seam_thm2_hetero_ge_7 (curve : Nat → Nat → Nat)
    (hdom : ∀ d r, r ≤ 120 → thm2LB 60 d r ≤ curve d r)
    (degs : List Nat) (hpos : ∀ d ∈ degs, 1 ≤ d) (hcost : sumDegs degs ≤ 13)
    (post : SeamState) :
    ¬ IsSeamPostFP curve degs 3 post := by
  intro hfp
  rw [sumDegs_eq] at hcost
  exact MergeAndSeamBarriersCore.unordered_seam_thm2_hetero_ge_7 curve hdom degs hpos hcost
    (toCoreState post) (isSeamPostFP_toCore curve degs 3 post hfp)

theorem unordered_seam_bp_uniform_ge_24 (curve : Nat → Nat → Nat)
    (hadm : IsAdmissibleCurve curve)
    (hthm2 : ∀ d r, r ≤ 60 → r / (d + 1) ≤ curve d r)
    (hexcess : ∀ d r, r ≤ 60 → r + curve d (60 - r) ≤ curve d (60 + r))
    (hbp : ∀ d, 1 ≤ d → d ≤ 16 → ∀ j, j < 6 → (bpRow60 d).getD j 0 ≤ curve d (10 * (j + 1)))
    (h d : Nat) (hd1 : 1 ≤ d) (hd16 : d ≤ 16) (hcost : h * d ≤ 53)
    (post : SeamState) :
    ¬ IsSeamPostFP curve (List.replicate h d) 3 post := by
  intro hfp
  exact MergeAndSeamBarriersCore.unordered_seam_bp_uniform_ge_24 curve hadm hthm2 hexcess hbp
    h d hd1 hd16 hcost (toCoreState post) (isSeamPostFP_toCore curve _ 3 post hfp)

theorem ordered_fold_beats_all_unordered_bipartite (m D : Nat) (hDm : D < m) :
    (IsBipartiteNet m (foldedLayer m) ∧ (foldedLayer m).length = m ∧
      ∀ v : Nat → Bool, IsSorted m v → IsSorted m (fun j => v (m + j)) →
        (countOnesRange 0 (2 * m) v ≤ m → countOnesRange 0 m (applyCEs (foldedLayer m) v) = 0) ∧
        (countZerosRange 0 (2 * m) v ≤ m → countZerosRange m m (applyCEs (foldedLayer m) v) = 0)) ∧
    (∀ H : List (Nat × Nat), IsBipartiteNet m H → H.length ≤ D * m →
      (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = D + 1 ∧
        1 ≤ countOnesRange 0 m (applyCEs H v)) ∧
      (∃ v : Nat → Bool, countOnesRange 0 (2 * m) v = m ∧
        m / (D + 1) ≤ countOnesRange 0 m (applyCEs H v) ∧ 1 ≤ m / (D + 1))) := by
  rcases MergeAndSeamBarriersCore.ordered_fold_beats_all_unordered_bipartite m D hDm with
    ⟨⟨hfb, hfl, hfs⟩, hun⟩
  refine ⟨⟨hfb, hfl, fun v h1 h2 => ?_⟩, fun H hHb hHl => ?_⟩
  · simpa only [countOnesRange_eq, countZerosRange_eq, applyCEs_eq, foldedLayer_eq] using hfs v h1 h2
  · rcases hun H hHb hHl with ⟨⟨v1, hv1a, hv1b⟩, ⟨v2, hv2a, hv2b, hv2c⟩⟩
    exact ⟨⟨v1, by simpa only [countOnesRange_eq] using hv1a,
                by simpa only [countOnesRange_eq, applyCEs_eq] using hv1b⟩,
           ⟨v2, by simpa only [countOnesRange_eq] using hv2a,
                by simpa only [countOnesRange_eq, applyCEs_eq] using hv2b, hv2c⟩⟩

#print axioms merge_mask_split
#print axioms merge_floyd_dyadic_lower_bound
#print axioms boundedStrayMerge_reduces_to_merge
#print axioms boundedStrayMerge_reduces_to_merge_perm
#print axioms asymmetric_merge_kraft_lower_bound
#print axioms merge_floyd_mpt_lower_bound
#print axioms merge_pow2_full_constant
#print axioms bipartiteHalver_forces_mid_merge
#print axioms bipartiteHalver_plus_prunedMerge_barrier
#print axioms divide_sort_merge_quadratic_barrier
#print axioms halver_plus_merge_quadratic_barrier
#print axioms singleLevel_prehalve_net_loss
#print axioms bipartite_universal_lower_bound_full
#print axioms unordered_zoom_degree_lower_bound
#print axioms unordered_chain_concrete_bound
#print axioms unordered_blind_cut_2sweep_thm2_ge_8
#print axioms pinsker_midpoint_entropy_fails_le_13
#print axioms pinsker_midpoint_table_verified
#print axioms unordered_blind_cut_2sweep_bp_ge_28
#print axioms unordered_seam_thm2_hetero_ge_7
#print axioms unordered_seam_bp_uniform_ge_24
#print axioms ordered_fold_beats_all_unordered_bipartite

end MergeAndSeamBarriers

end
