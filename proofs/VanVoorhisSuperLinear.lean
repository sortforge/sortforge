module

import PeriodicMerge
import YoungCornerSort
import VanVoorhis1974
import VanVoorhisSuperLinearCore

/-!
# `VanVoorhisSuperLinear`: All-`r` Super-Linear Van Voorhis (1974) Parity-Corner Theorem

Zero-external-dependency Palomar entry module matching
`proofs/palomar/VanVoorhisSuperLinear/Challenge.lean` verbatim, delegating all 7 headline
theorems to the internal proof modules `VanVoorhis1974` and `VanVoorhisSuperLinearCore`.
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

end VanVoorhisSuperLinear

end

namespace VanVoorhisSuperLinear

private theorem applyCE_eq (a b : Nat) (v : Nat → Bool) :
    applyCE a b v = YoungCornerSort.applyCE a b v := rfl

private theorem applyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    applyCEs net v = YoungCornerSort.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih (applyCE g.1 g.2 v)

private theorem isSortingNet_of (N : Nat) (net : List (Nat × Nat))
    (h : YoungCornerSort.IsSortingNet N net) : IsSortingNet N net :=
  ⟨h.1, fun v => by rw [applyCEs_eq]; exact h.2 v⟩

private theorem isYoungMerger_of (r : Nat) (net : List (Nat × Nat))
    (h : VanVoorhis1974.IsYoungMerger r net) : IsYoungMerger r net :=
  ⟨h.1, fun M hY => by rw [applyCEs_eq]; exact h.2 M hY⟩

private theorem isYoungMerger_to (r : Nat) (net : List (Nat × Nat))
    (h : IsYoungMerger r net) : VanVoorhis1974.IsYoungMerger r net :=
  ⟨h.1, fun M hY => by rw [← applyCEs_eq]; exact h.2 M hY⟩

private theorem fVV_eq : ∀ r, fVV r = VanVoorhis1974.fVV r
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | r + 3 => by simp only [fVV, VanVoorhis1974.fVV, fVV_eq (r + 2)]

private theorem sVV_eq : ∀ k, sVV k = VanVoorhis1974.sVV k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    change 2 * 2 ^ (2 ^ (k + 2)) * sVV (k + 1) + fVV (2 ^ (k + 2)) =
      2 * 2 ^ (2 ^ (k + 2)) * VanVoorhis1974.sVV (k + 1) + VanVoorhis1974.fVV (2 ^ (k + 2))
    rw [sVV_eq (k + 1), fVV_eq]

private theorem dropBounds_eq : ∀ d b, dropBounds d b = VanVoorhisSuperLinearCore.dropBounds d b
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

private theorem prunedDelta_eq (n lo1 hi1 lo3 hi3 nb nt : Nat) :
    prunedDelta n lo1 hi1 lo3 hi3 nb nt =
      VanVoorhisSuperLinearCore.prunedDelta n lo1 hi1 lo3 hi3 nb nt := rfl

private theorem gamma1_eq (r : Nat) (γ : List (Nat × Nat)) :
    gamma1 r γ = VanVoorhis1974.gamma1 r γ := rfl

private theorem gamma2_eq (r : Nat) :
    gamma2 r = VanVoorhis1974.gamma2 r := rfl

private theorem prunedF2_eq : ∀ lv n useL useH depth isLeft,
    prunedF2 n lv useL useH depth isLeft =
      VanVoorhisSuperLinearCore.prunedF2 n lv useL useH depth isLeft
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | 2, n, useL, useH, depth, isLeft => by
    simp only [prunedF2, VanVoorhisSuperLinearCore.prunedF2, dropBounds_eq]
    rfl
  | k + 3, n, false, false, depth, isLeft => by
    simp only [prunedF2, VanVoorhisSuperLinearCore.prunedF2, dropBounds_eq,
      prunedF2_eq (k + 2)]
    rfl
  | k + 3, n, true, false, depth, isLeft => by
    simp only [prunedF2, VanVoorhisSuperLinearCore.prunedF2, dropBounds_eq,
      prunedF2_eq (k + 2)]
    rfl
  | k + 3, n, false, true, depth, isLeft => by
    simp only [prunedF2, VanVoorhisSuperLinearCore.prunedF2, dropBounds_eq,
      prunedF2_eq (k + 2)]
    rfl
  | k + 3, n, true, true, depth, isLeft => by
    simp only [prunedF2, VanVoorhisSuperLinearCore.prunedF2, dropBounds_eq,
      prunedF2_eq (k + 2)]
    rfl

private theorem prunedYoung4Step_eq (r : Nat) :
    prunedYoung4Step r = VanVoorhisSuperLinearCore.prunedYoung4Step r := by
  unfold prunedYoung4Step VanVoorhisSuperLinearCore.prunedYoung4Step
  rw [gamma2_eq, prunedF2_eq]

private theorem vvYoung4StepLen_eq (r : Nat) :
    vvYoung4StepLen r = VanVoorhisSuperLinearCore.vvYoung4StepLen r := rfl

private theorem deltaY4_eq (r : Nat) :
    deltaY4 r = VanVoorhisSuperLinearCore.deltaY4 r := rfl

@[expose] public section

/-- Exact comparator count of `prunedYoung4Step r` for every `r ≥ 4`. -/
theorem prunedYoung4Step_length (r : Nat) (hr : 4 ≤ r) :
    (prunedYoung4Step r).length = vvYoung4StepLen r - deltaY4 r ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  rw [prunedYoung4Step_eq, vvYoung4StepLen_eq, deltaY4_eq]
  exact VanVoorhisSuperLinearCore.prunedYoung4Step_length r hr

/-- All-`r` pruned four-quadrant Young-diagram recombination (`r ≥ 4`). -/
theorem exists_pruned_young4_pow2 (r : Nat) (hr : 4 ≤ r)
    (γ : List (Nat × Nat)) (hγ : IsYoungMerger (r - 1) γ) :
    IsYoungMerger r (gamma1 r γ ++ prunedYoung4Step r) ∧
    (gamma1 r γ ++ prunedYoung4Step r).length = 4 * γ.length + (vvYoung4StepLen r - deltaY4 r) ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  rcases VanVoorhisSuperLinearCore.exists_pruned_young4_pow2 r hr γ (isYoungMerger_to (r - 1) γ hγ)
    with ⟨hm, hlen, hdel⟩
  rw [gamma1_eq, prunedYoung4Step_eq, vvYoung4StepLen_eq, deltaY4_eq]
  exact ⟨isYoungMerger_of r _ hm, hlen, hdel⟩

/-- All-`r` super-linear Young-diagram merger family (`r ≥ 4`). -/
theorem exists_young_merger_pow2_superlinear (r : Nat) (hr : 4 ≤ r) :
    ∃ net : List (Nat × Nat),
      IsYoungMerger r net ∧
      96 * net.length + (8 * r - 31) * 4 ^ r + 48 * 2 ^ r + 64 * r = 96 * fVV r + 128 := by
  rcases VanVoorhisSuperLinearCore.exists_young_merger_pow2_superlinear r hr with ⟨net, h, hl⟩
  exact ⟨net, isYoungMerger_of r net h, by rw [fVV_eq]; exact hl⟩

/-- Headline 52-year Van Voorhis breakthrough theorem on `N = 4^(2^m)` (`m ≥ 2`). -/
theorem exists_sort_4pow2m_superlinear (m : Nat) (hm : 2 ≤ m) :
    let N := 4 ^ (2 ^ m)
    let lgN := 2 ^ (m + 1)
    ∃ net : List (Nat × Nat),
      IsSortingNet N net ∧
      24 * net.length + m * N * lgN ≤ 24 * sVV m + 3 * N * lgN ∧
      24 * net.length + (m + 1) * N * lgN ≤ 6 * N * lgN ^ 2 := by
  rcases VanVoorhisSuperLinearCore.exists_sort_4pow2m_superlinear m hm with ⟨net, h, hl1, hl2⟩
  exact ⟨net, isSortingNet_of _ net h, by rw [sVV_eq]; exact hl1, hl2⟩

/-- Concrete exact four-quadrant step sizes `835, 4443, 22027, 104811, 485419` for `r = 4..8`. -/
theorem prunedYoung4Step_lengths_4_to_8 :
    (prunedYoung4Step 4).length = 835 ∧
    (prunedYoung4Step 5).length = 4443 ∧
    (prunedYoung4Step 6).length = 22027 ∧
    (prunedYoung4Step 7).length = 104811 ∧
    (prunedYoung4Step 8).length = 485419 := by
  repeat rw [prunedYoung4Step_eq]
  exact VanVoorhisSuperLinearCore.prunedYoung4Step_lengths_4_to_8

/-- Concrete exact Young-merger records `f(32,32) ≤ 11,319`, `f(64,64) ≤ 67,303`,
    `f(128,128) ≤ 374,023`, and `f(256,256) ≤ 1,981,511`. -/
theorem exists_young_merger_concrete_records :
    (∃ net, IsYoungMerger 5 net ∧ net.length = 11319) ∧
    (∃ net, IsYoungMerger 6 net ∧ net.length = 67303) ∧
    (∃ net, IsYoungMerger 7 net ∧ net.length = 374023) ∧
    (∃ net, IsYoungMerger 8 net ∧ net.length = 1981511) := by
  rcases VanVoorhisSuperLinearCore.exists_young_merger_concrete_records with
    ⟨⟨n5, h5, l5⟩, ⟨n6, h6, l6⟩, ⟨n7, h7, l7⟩, ⟨n8, h8, l8⟩⟩
  exact ⟨⟨n5, isYoungMerger_of 5 n5 h5, l5⟩,
         ⟨n6, isYoungMerger_of 6 n6 h6, l6⟩,
         ⟨n7, isYoungMerger_of 7 n7 h7, l7⟩,
         ⟨n8, isYoungMerger_of 8 n8 h8, l8⟩⟩

/-- Concrete milestone (`m = 3`, `N = 65,536`): `S(65,536) ≤ 3,844,679`. -/
theorem exists_sort_65536_3844679 :
    ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3844679 := by
  rcases VanVoorhisSuperLinearCore.exists_sort_65536_3844679 with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of 65536 net h, hl⟩

end

end VanVoorhisSuperLinear
