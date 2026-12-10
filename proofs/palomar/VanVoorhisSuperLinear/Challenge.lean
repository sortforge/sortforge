module

/-!
# Palomar Challenge: `VanVoorhisSuperLinear`

Trusted statement surface for `VanVoorhisSuperLinear` (Anton Totomanov, *SortForge*, 2026),
matching `proofs/VanVoorhisSuperLinear.lean`.

Zero external imports (pure core Lean 4.35.0). Establishes the search-free all-`r`
parity-corner pruning theorem for Van Voorhis (1974)'s four-quadrant Young-diagram merger
(`Δ_Y4(r) = (4^(r - 1) + 20) / 3 - 2^(r - 1) - 2 * r` for every `r ≥ 4`), breaking the
52-year `0.25 N (log2 N)^2 - c N log2 N + O(N)` square-grid barrier with
`S(4^(2^m)) ≤ (1/4) N (log2 N)^2 - (1/24) N log2 N log2 log2 N` for all `m ≥ 2` and
concrete records through `S(65,536) ≤ 3,844,679`.
-/

@[expose] public section

namespace VanVoorhisSuperLinear

/-! ### Core Comparator Network & Van Voorhis (1974) Definitions -/

/-- Single standard compare-exchange gate `(a, b)` on a Boolean wire array. -/
def applyCE (a b : Nat) (v : Nat → Bool) : Nat → Bool :=
  fun w =>
    if w = a then (v a && v b)
    else if w = b then (v a || v b)
    else v w

/-- Apply a list of compare-exchange gates sequentially from left to right. -/
def applyCEs : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | g :: gs, v => applyCEs gs (applyCE g.1 g.2 v)

/-- A Boolean wire array `v` is sorted (non-decreasing) on `[0, N)`. -/
def IsSorted (N : Nat) (v : Nat → Bool) : Prop :=
  ∀ i j, i ≤ j → j < N → v i = true → v j = true

/-- A standard sorting network on `N` wires: every gate satisfies `0 ≤ a < b < N`
    and the network sorts every Boolean input vector `v : Nat → Bool` on `[0, N)`. -/
def IsSortingNet (N : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
  ∀ v : Nat → Bool, IsSorted N (applyCEs net v)

/-- A `rows × cols` Boolean matrix is a Young diagram (non-decreasing along both rows and columns). -/
def IsYoungDiagram (rows cols : Nat) (M : Nat → Nat → Bool) : Prop :=
  ∀ r1 r2 c1 c2, r1 ≤ r2 → r2 < rows → c1 ≤ c2 → c2 < cols →
    M r1 c1 = true → M r2 c2 = true

/-- A standard-form `[2^r, 2^r]` Young-diagram merger (`f`-network) on `4^r` row-major wires. -/
def IsYoungMerger (r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 ^ r) ∧
  ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 ^ r) (2 ^ r) M →
    IsSorted (4 ^ r) (applyCEs net (fun w => M (w / 2 ^ r) (w % 2 ^ r)))

/-- Wire index of element `t` of quadrant `Q_q(·, 2^r)` (`q ∈ {0,1,2,3}`) in row-major order. -/
def quadIdx (r q t : Nat) : Nat :=
  2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2) + (2 * (t % 2 ^ (r - 1)) + q % 2)

/-- Substitution operator `S(net, f)` (Van Voorhis 1974, p. 922). -/
def substNet (f : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (f g.1, f g.2)

/-- Van Voorhis Eq. (7): `γ1` applies `γ` to each of the four parity quadrants `Q_0..Q_3`. -/
def gamma1 (r : Nat) (γ : List (Nat × Nat)) : List (Nat × Nat) :=
  substNet (quadIdx r 0) γ ++ substNet (quadIdx r 1) γ ++
  substNet (quadIdx r 2) γ ++ substNet (quadIdx r 3) γ

/-- Van Voorhis Eq. (8): `γ2 = (1 : 2^r)(3 : 2^r + 2) ... (4^r - 2^r - 1 : 4^r - 2)`. -/
def gamma2 (r : Nat) : List (Nat × Nat) :=
  (List.range ((4 ^ r - 2 ^ r) / 2)).map fun m => (2 * m + 1, 2 * m + 2 ^ r)

/-- Van Voorhis Eq. (16): `i0 = ⟨k | ((k % 4) / 2) = 0⟩`. -/
def i0Map (w : Nat) : Nat := 4 * (w / 2) + w % 2

/-- Van Voorhis Eq. (17): `i1 = ⟨k | ((k % 4) / 2) = 1⟩`. -/
def i1Map (w : Nat) : Nat := 4 * (w / 2) + 2 + w % 2

/-- Van Voorhis Eq. (18): 6-comparator prefix `α` for `[2^n, 2^r]`. -/
def alphaNet (n r : Nat) : List (Nat × Nat) :=
  [ (2, 2 ^ r), (3, 2 ^ r + 1), (3, 2 ^ r),
    (2 ^ n - 2 ^ r - 2, 2 ^ n - 4),
    (2 ^ n - 2 ^ r - 1, 2 ^ n - 3),
    (2 ^ n - 2 ^ r - 1, 2 ^ n - 4) ]

/-- Exact Van Voorhis (1974) `f_VV(2^r, 2^r)` comparator count (`f_VV(1)=1, f_VV(2)=21, f_VV(3)=221, f_VV(4)=1731`). -/
def fVV : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 21
  | r + 1 => 4 * fVV r + (4 ^ (r + 1) - 2 ^ (r + 1)) / 2 +
      (r * 4 ^ (r + 1) - 5 * 2 ^ r - 2 * (r + 1) + 7)

/-- Exact Van Voorhis (1974) `S_VV(4^(2^k))` comparator count starting from `S(16) = 60` (`k ≥ 1`). -/
def sVV : Nat → Nat
  | 0 => 5
  | 1 => 60
  | k + 1 => 2 * 2 ^ (2 ^ (k + 1)) * sVV k + fVV (2 ^ (k + 1))

/-! ### Explicit Pruned Van Voorhis `F2B` Construction -/

/-- Even-stride band `(4m + 2, 4m + 4)` for `m ∈ [lo, hi)`. -/
def deltaS1Band (lo hi : Nat) : List (Nat × Nat) :=
  (List.range (hi - lo)).map fun m => (4 * (lo + m) + 2, 4 * (lo + m) + 4)

/-- Odd-stride band `(4m + 3, 4m + 5)` for `m ∈ [lo, hi)`. -/
def deltaS2Band (lo hi : Nat) : List (Nat × Nat) :=
  (List.range (hi - lo)).map fun m => (4 * (lo + m) + 3, 4 * (lo + m) + 5)

/-- Retain all odd adjacent ranks `b = 2j + 1` (gates `(4j + 3, 4j + 4)`), and drop the `nBot`
    lowest and `nTop` highest even ranks `b = 2J` (gates `(4J + 1, 4J + 2)`) inside `[1, M - 2]`. -/
def keepEvenRank (M nBot nTop b : Nat) : Bool :=
  decide (b % 2 = 1 ∨ (nBot < b / 2 ∧ b / 2 + nTop + 1 < M))

/-- Pruned adjacent band `(2b + 1, 2b + 2)` for `b ∈ [lo3, hi3)` satisfying `keepEvenRank`. -/
def deltaS3Pruned (lo3 hi3 M nBot nTop : Nat) : List (Nat × Nat) :=
  ((List.range (hi3 - lo3)).filter fun j => keepEvenRank M nBot nTop (lo3 + j)).map
    fun j => (2 * (lo3 + j) + 1, 2 * (lo3 + j) + 2)

/-- Sharp `(nBot, nTop)` even-rank deletion counts at recursion depth `depth` and branch parity `isLeft`. -/
def dropBounds : Nat → Bool → Nat × Nat
  | 0, _ => (0, 0)
  | 1, _ => (1, 1)
  | d + 2, isLeft =>
    if isLeft then (2 ^ (d + 1), 2 ^ (d + 1) - 1) else (2 ^ (d + 1) - 1, 2 ^ (d + 1))

/-- Pruned `δ` stage on `2^n` wires. -/
def prunedDelta (n lo1 hi1 lo3 hi3 nBot nTop : Nat) : List (Nat × Nat) :=
  deltaS1Band lo1 hi1 ++ deltaS2Band lo1 hi1 ++ deltaS3Pruned lo3 hi3 (2 ^ (n - 2)) nBot nTop

/-- Recursively pruned Van Voorhis `[2^n, 2^lv]` `F2B/F2L/F2H/F2N` merger at tree position `(depth, isLeft)`. -/
def prunedF2 (n : Nat) : Nat → Bool → Bool → Nat → Bool → List (Nat × Nat)
  | 2, useL, useH, depth, isLeft =>
    let M := 2 ^ (n - 2)
    let (nb, nt) := dropBounds depth isLeft
    alphaNet n 2 ++
      prunedDelta n 1 (M - 2) (if useL then 3 else 2) (2 * M - if useH then 4 else 3) nb nt
  | k + 3, false, false, depth, isLeft =>
    let M := 2 ^ (n - 2)
    let (nb, nt) := dropBounds depth isLeft
    substNet i0Map (prunedF2 (n - 1) (k + 2) false false (depth + 1) true) ++
      substNet i1Map (prunedF2 (n - 1) (k + 2) false false (depth + 1) false) ++
      prunedDelta n 0 (M - 1) 1 (2 * M - 2) nb nt
  | k + 3, useL, useH, depth, isLeft =>
    let M := 2 ^ (n - 2)
    let (nb, nt) := dropBounds depth isLeft
    alphaNet n (k + 3) ++
      substNet i0Map (prunedF2 (n - 1) (k + 2) useL false (depth + 1) true) ++
      substNet i1Map (prunedF2 (n - 1) (k + 2) false useH (depth + 1) false) ++
      prunedDelta n 1 (M - 2) (if useL then 3 else 2) (2 * M - if useH then 4 else 3) nb nt
  | _, _, _, _, _ => []

/-- Explicit pruned four-quadrant recombination network `γ2(r) ++ prunedF2(2r, r)` on `4^r` wires. -/
def prunedYoung4Step (r : Nat) : List (Nat × Nat) :=
  gamma2 r ++ prunedF2 (2 * r) r true true 0 false

/-- Baseline Van Voorhis (1974) comparator count of `γ2(r) ++ F2B(2r, r)`. -/
def vvYoung4StepLen (r : Nat) : Nat :=
  (4 ^ r - 2 ^ r) / 2 + ((r - 1) * 4 ^ r - 5 * 2 ^ (r - 1) - 2 * r + 7)

/-- Exact per-step comparator saving `Δ_Y4(r) = (4^(r - 1) + 20) / 3 - 2^(r - 1) - 2 * r`. -/
def deltaY4 (r : Nat) : Nat :=
  (4 ^ (r - 1) + 20) / 3 - 2 ^ (r - 1) - 2 * r

/-! ### Headline Theorems -/

/-- Exact comparator count of `prunedYoung4Step r` for every `r ≥ 4`. -/
theorem prunedYoung4Step_length (r : Nat) (hr : 4 ≤ r) :
    (prunedYoung4Step r).length = vvYoung4StepLen r - deltaY4 r ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  sorry

/-- All-`r` pruned four-quadrant Young-diagram recombination (`r ≥ 4`). -/
theorem exists_pruned_young4_pow2 (r : Nat) (hr : 4 ≤ r)
    (γ : List (Nat × Nat)) (hγ : IsYoungMerger (r - 1) γ) :
    IsYoungMerger r (gamma1 r γ ++ prunedYoung4Step r) ∧
    (gamma1 r γ ++ prunedYoung4Step r).length = 4 * γ.length + (vvYoung4StepLen r - deltaY4 r) ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  sorry

/-- All-`r` super-linear Young-diagram merger family (`r ≥ 4`). -/
theorem exists_young_merger_pow2_superlinear (r : Nat) (hr : 4 ≤ r) :
    ∃ net : List (Nat × Nat),
      IsYoungMerger r net ∧
      96 * net.length + (8 * r - 31) * 4 ^ r + 48 * 2 ^ r + 64 * r = 96 * fVV r + 128 := by
  sorry

/-- Headline 52-year Van Voorhis breakthrough theorem on `N = 4^(2^m)` (`m ≥ 2`). -/
theorem exists_sort_4pow2m_superlinear (m : Nat) (hm : 2 ≤ m) :
    let N := 4 ^ (2 ^ m)
    let lgN := 2 ^ (m + 1)
    ∃ net : List (Nat × Nat),
      IsSortingNet N net ∧
      24 * net.length + m * N * lgN ≤ 24 * sVV m + 3 * N * lgN ∧
      24 * net.length + (m + 1) * N * lgN ≤ 6 * N * lgN ^ 2 := by
  sorry

/-- Concrete exact four-quadrant step sizes `835, 4443, 22027, 104811, 485419` for `r = 4..8`. -/
theorem prunedYoung4Step_lengths_4_to_8 :
    (prunedYoung4Step 4).length = 835 ∧
    (prunedYoung4Step 5).length = 4443 ∧
    (prunedYoung4Step 6).length = 22027 ∧
    (prunedYoung4Step 7).length = 104811 ∧
    (prunedYoung4Step 8).length = 485419 := by
  sorry

/-- Concrete exact Young-merger records `f(32,32) ≤ 11,319`, `f(64,64) ≤ 67,303`,
    `f(128,128) ≤ 374,023`, and `f(256,256) ≤ 1,981,511`. -/
theorem exists_young_merger_concrete_records :
    (∃ net, IsYoungMerger 5 net ∧ net.length = 11319) ∧
    (∃ net, IsYoungMerger 6 net ∧ net.length = 67303) ∧
    (∃ net, IsYoungMerger 7 net ∧ net.length = 374023) ∧
    (∃ net, IsYoungMerger 8 net ∧ net.length = 1981511) := by
  sorry

/-- Concrete milestone (`m = 3`, `N = 65,536`): `S(65,536) ≤ 3,844,679`. -/
theorem exists_sort_65536_3844679 :
    ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3844679 := by
  sorry

end VanVoorhisSuperLinear

end
