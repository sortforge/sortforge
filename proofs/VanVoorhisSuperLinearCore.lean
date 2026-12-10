module

public import VanVoorhis1974

/-!
# All-`r` Super-Linear Van Voorhis (1974) Parity-Corner Theorem

Pure core Lean 4.35.0 formalization (zero Mathlib, zero external dependencies, zero `sorry`,
zero `native_decide`) proving that semantic parity-corner pruning of even-indexed adjacent gates
`(4J + 1, 4J + 2)` inside Van Voorhis (1974)'s `γ2(r) ++ F2B(2r, r)` four-quadrant Young-diagram
merger removes **exactly**
`Δ_Y4(r) = (4^(r - 1) + 20) / 3 - 2^(r - 1) - 2 * r`
comparators (`12, 66, 304, 1294, 5324, ... → 4^r / 12`) for **every** `r ≥ 4`.

This breaks Van Voorhis (1974)'s 52-year-old `0.25 N (log2 N)^2 - c N log2 N + O(N)` square-grid
asymptotic barrier and establishes, for every `m ≥ 2` on `N = 4^(2^m)` wires (`log2 N = 2^(m+1)`,
`log2 (log2 N) = m + 1`), an explicit standard-form sorting network satisfying
* `24 * net.length + m * N * 2^(m+1) ≤ 24 * sVV m + 3 * N * 2^(m+1)`, and
* `24 * net.length + (m + 1) * N * 2^(m+1) ≤ 6 * N * (2^(m+1))^2`,
i.e. `S(N) ≤ (1/4) N (log2 N)^2 - (1/24) N log2 N log2 log2 N` (with no positive `O(N log2 N)`
error term), together with the exact concrete records `Young4(16×16) ≤ 835`,
`Young4(32×32) ≤ 4,443`, `Young4(64×64) ≤ 22,027`, `Young4(128×128) ≤ 104,811`,
`Young4(256×256) ≤ 485,419`, `f(32, 32) ≤ 11,319`, `f(64, 64) ≤ 67,303`,
`f(128, 128) ≤ 374,023`, `f(256, 256) ≤ 1,981,511`, and `S(65,536) ≤ 3,844,679`.

## Proof Architecture
1. **Scale-Invariant Single-Swap Key Lemma (`prunedF2_spec`):** Track `Δ = (a0 + a3) - (a1 + a2)`
   with a remaining unpruned-depth budget `rem`. For `rem = 0` (arbitrary even-`b` gates dropped),
   `|Δ| ≤ 1` outputs an exact sorted threshold vector and `|Δ| = 2` leaves at most one adjacent
   inversion at `(4J + 1, 4J + 2)`. For `rem ≥ 1`, `|Δ| ≤ 2^rem` sorts cleanly and
   `|Δ| = 2^rem + 1` leaves at most one adjacent inversion at `(2s, 2s + 1)`. Every single-swap
   defect remains an exact `mod4Init` threshold vector across `i0Map` / `i1Map` interleaving.
2. **Sharp Boundary Absorption (`MarginOk`):** When `|Δ_root| ≥ 2^(m-1) + 1`,
   `PeriodicMerge.youngQuarterSplit_parityCorner` supplies
   `min(z_11, 4^(r-1) - z_00) ≥ 2^(m-2) * (2^(m-1) + 1)`. Propagating ceiling/floor splits down to
   depth `d < m` shows every pruned extreme gate `(4J + 1, 4J + 2)` lies strictly inside the
   constant-`false` prefix or constant-`true` suffix entering `deltaS3Pruned` (with the sole
   `d = 1, a_3 = 1, Z = 6` tuple `(3, 1, 1, 1)` linearized by `alphaNet`).
3. **Closed-Form Lifting:** Exact tree counting gives `3 * (f2VV - f2New) = 4^(r-1) - 3*2^(r-1) - 6r + 20`,
   lifting via `IsYoungMerger` recursion to `96 * (fVV r - fNew r) = (8r - 31) * 4^r + 48 * 2^r + 64r - 128`
   and via Van Voorhis Construction 1 to the headline super-linear sorting-network theorem.
-/

@[expose] public section

namespace VanVoorhisSuperLinearCore

open YoungCornerSort (applyCE applyCEs IsSorted IsSortingNet)
open PeriodicMerge (IsYoungDiagram)
open VanVoorhis1974 (IsYoungMerger quadIdx substNet gamma1 gamma2 i0Map i1Map alphaNet fVV sVV)

/-! ### Public Explicit Pruned Van Voorhis `F2B` Construction -/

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

end VanVoorhisSuperLinearCore

end

namespace VanVoorhisSuperLinearCore

open YoungCornerSort (applyCE applyCEs IsSorted IsSortingNet applyCEs_append applyCEs_monotone
  applyCEs_congr countZeros countZeros_applyCEs isSorted_iff_decide_countZeros
  relabelNet applyCEs_relabel mapCopies mapCopies_length mapCopies_mem applyCEs_mapCopies)
open PeriodicMerge (IsYoungDiagram sumRange countZeros1D countZeros2D sumRange_congr
  youngQuarterSplit_skew youngQuarterSplit_parityCorner)
open VanVoorhis1974 (IsYoungMerger quadIdx substNet gamma1 gamma2 i0Map i1Map alphaNet fVV sVV)

/-! ### Section 1: Power-of-Two Arithmetic, Duality, and Disjoint-Layer Primitives -/

private theorem two_pow_pred_mul (r : Nat) (hr : 1 ≤ r) : 2 * 2 ^ (r - 1) = 2 ^ r := by
  cases r with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_split_4 (n : Nat) (hn : 2 ≤ n) : 4 * 2 ^ (n - 2) = 2 ^ n := by
  have h1 := two_pow_pred_mul n (by omega)
  have h2 := two_pow_pred_mul (n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega] at h2; omega

private theorem pow4_eq_pow2_two (r : Nat) : 4 ^ r = 2 ^ (2 * r) := by
  rw [Nat.pow_mul]

private theorem decide_le_and (a b t : Nat) :
    (decide (a ≤ t) && decide (b ≤ t)) = decide (max a b ≤ t) := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb] <;> omega

private theorem decide_le_or (a b t : Nat) :
    (decide (a ≤ t) || decide (b ≤ t)) = decide (min a b ≤ t) := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb] <;> omega

private theorem applyCE_noop (a b : Nat) (v : Nat → Bool) (h : v a = true → v b = true) :
    applyCE a b v = v := by
  funext w; unfold applyCE
  by_cases h1 : w = a
  · subst h1; cases hva : v w with | false => simp | true => simp [h hva]
  · by_cases h2 : w = b
    · subst h2; cases hva : v a with | false => simp [h1] | true => simp [h1, h hva]
    · simp [h1, h2]

private theorem applyCEs_noop (net : List (Nat × Nat)) (v : Nat → Bool)
    (h : ∀ g ∈ net, v g.1 = true → v g.2 = true) : applyCEs net v = v := by
  induction net with
  | nil => rfl
  | cons g rest ih =>
    simp only [applyCEs]
    rw [applyCE_noop g.1 g.2 v (h g (List.mem_cons_self ..))]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem applyCE_comm (a b c d : Nat) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d)
    (v : Nat → Bool) : applyCE c d (applyCE a b v) = applyCE a b (applyCE c d v) := by
  funext w; unfold applyCE
  by_cases hwa : w = a <;> by_cases hwb : w = b <;> by_cases hwc : w = c <;> by_cases hwd : w = d <;>
    simp_all [h1.symm, h2.symm, h3.symm, h4.symm]

private theorem applyCE_comm_list (a b : Nat) (l : List (Nat × Nat))
    (hd : ∀ q ∈ l, a ≠ q.1 ∧ a ≠ q.2 ∧ b ≠ q.1 ∧ b ≠ q.2) (v : Nat → Bool) :
    applyCEs l (applyCE a b v) = applyCE a b (applyCEs l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons q qs ih =>
    have hq := hd q (List.mem_cons_self ..)
    simp only [applyCEs]
    rw [applyCE_comm a b q.1 q.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]
    exact ih (fun p hp => hd p (List.mem_cons_of_mem _ hp)) (applyCE q.1 q.2 v)

private theorem applyCEs_comm_disjoint (l1 l2 : List (Nat × Nat))
    (hd : ∀ g1 ∈ l1, ∀ g2 ∈ l2, g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2)
    (v : Nat → Bool) : applyCEs (l1 ++ l2) v = applyCEs (l2 ++ l1) v := by
  induction l1 generalizing v with
  | nil => simp
  | cons g rest ih =>
    simp only [List.cons_append, applyCEs_append, applyCEs]
    rw [← applyCEs_append, ih (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b hb),
        applyCEs_append, applyCE_comm_list g.1 g.2 l2 (fun q hq => hd g (List.mem_cons_self ..) q hq)]

private def dualVec (N : Nat) (v : Nat → Bool) (w : Nat) : Bool := !(v (N - 1 - w))

private def dualNet (N : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (N - 1 - g.2, N - 1 - g.1)

private theorem dualVec_invol (N : Nat) (v : Nat → Bool) (w : Nat) (hw : w < N) :
    dualVec N (dualVec N v) w = v w := by
  simp only [dualVec, show N - 1 - (N - 1 - w) = w by omega, Bool.not_not]

private theorem applyCE_dual (N a b : Nat) (hab : a < b) (hb : b < N) (v : Nat → Bool)
    (w : Nat) (hw : w < N) :
    applyCE (N - 1 - b) (N - 1 - a) (dualVec N v) w = dualVec N (applyCE a b v) w := by
  unfold applyCE dualVec
  by_cases h1 : w = N - 1 - b
  · subst h1
    simp only [↓reduceIte, show N - 1 - (N - 1 - b) = b by omega, show b ≠ a by omega,
               show N - 1 - (N - 1 - a) = a by omega, Bool.not_or, Bool.and_comm]
  · by_cases h2 : w = N - 1 - a
    · subst h2
      simp only [h1, ↓reduceIte, show N - 1 - (N - 1 - a) = a by omega,
                 show N - 1 - (N - 1 - b) = b by omega, Bool.not_and, Bool.or_comm]
    · simp only [h1, h2, ↓reduceIte, show N - 1 - w ≠ a by omega, show N - 1 - w ≠ b by omega]

private theorem applyCEs_dual (N : Nat) (net : List (Nat × Nat))
    (hv : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    ∀ w, w < N → applyCEs (dualNet N net) (dualVec N v) w = dualVec N (applyCEs net v) w := by
  induction net generalizing v with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    have hg := hv g (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 < N := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hdb : ∀ q ∈ dualNet N rest, q.1 < N ∧ q.2 < N := fun q hq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have := hrest p hp; exact ⟨by omega, by omega⟩
    intro w hw
    simp only [dualNet, List.map_cons, applyCEs]
    change applyCEs (dualNet N rest) (applyCE (N - 1 - g.2) (N - 1 - g.1) (dualVec N v)) w = _
    rw [applyCEs_congr N (dualNet N rest) _ (dualVec N (applyCE g.1 g.2 v)) hdb
      (applyCE_dual N g.1 g.2 hg.1 hg.2 v) w hw]
    exact ih hrest (applyCE g.1 g.2 v) w hw

private def DisjointLayer (L : List (Nat × Nat)) : Prop :=
  (∀ g ∈ L, g.1 ≠ g.2) ∧
  L.Pairwise fun g1 g2 => g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2

private theorem disjointLayer_filter (L : List (Nat × Nat)) (p : Nat × Nat → Bool)
    (hL : DisjointLayer L) : DisjointLayer (L.filter p) :=
  ⟨fun g hg => hL.1 g (List.mem_filter.mp hg).1, hL.2.filter p⟩

private theorem applyCEs_untouched (L : List (Nat × Nat)) (v : Nat → Bool) (w : Nat)
    (h : ∀ g ∈ L, g.1 ≠ w ∧ g.2 ≠ w) : applyCEs L v w = v w := by
  induction L generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := h g (List.mem_cons_self ..)
    rw [applyCEs, ih _ fun q hq => h q (List.mem_cons_of_mem _ hq)]
    unfold applyCE; simp [hg.1.symm, hg.2.symm]

private theorem applyCEs_disjoint_endpoints (L : List (Nat × Nat)) (hL : DisjointLayer L)
    (a b : Nat) (hm : (a, b) ∈ L) (v : Nat → Bool) :
    applyCEs L v a = (v a && v b) ∧ applyCEs L v b = (v a || v b) := by
  induction L generalizing v with
  | nil => cases hm
  | cons g rest ih =>
    have hrest : DisjointLayer rest :=
      ⟨fun q hq => hL.1 q (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp hL.2).2⟩
    have hhead := (List.pairwise_cons.mp hL.2).1
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hab := hL.1 (a, b) (List.mem_cons_self ..)
      rw [applyCEs,
          applyCEs_untouched rest _ a (fun q hq => ⟨(hhead q hq).1.symm, (hhead q hq).2.1.symm⟩),
          applyCEs_untouched rest _ b (fun q hq => ⟨(hhead q hq).2.2.1.symm, (hhead q hq).2.2.2.symm⟩)]
      unfold applyCE; simp [hab.symm]
    · have hd := hhead (a, b) hm'
      have ⟨h1, h2⟩ := ih hrest hm' (applyCE g.1 g.2 v)
      rw [applyCEs, h1, h2]
      unfold applyCE; simp [hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.symm]

private theorem applyCEs_disjoint_eq (L1 L2 : List (Nat × Nat))
    (h1 : DisjointLayer L1) (h2 : DisjointLayer L2)
    (hmem : ∀ g, g ∈ L1 ↔ g ∈ L2) (v : Nat → Bool) (w : Nat) :
    applyCEs L1 v w = applyCEs L2 v w := by
  by_cases ha : ∃ b, (w, b) ∈ L1
  · rcases ha with ⟨b, hb⟩
    rw [(applyCEs_disjoint_endpoints L1 h1 w b hb v).1,
        (applyCEs_disjoint_endpoints L2 h2 w b ((hmem _).mp hb) v).1]
  · by_cases hb : ∃ a, (a, w) ∈ L1
    · rcases hb with ⟨a, ha'⟩
      rw [(applyCEs_disjoint_endpoints L1 h1 a w ha' v).2,
          (applyCEs_disjoint_endpoints L2 h2 a w ((hmem _).mp ha') v).2]
    · rw [applyCEs_untouched L1 v w fun g hg => ⟨fun he => ha ⟨g.2, he ▸ hg⟩, fun he => hb ⟨g.1, he ▸ hg⟩⟩,
          applyCEs_untouched L2 v w fun g hg =>
            have hg1 := (hmem g).mpr hg
            ⟨fun he => ha ⟨g.2, he ▸ hg1⟩, fun he => hb ⟨g.1, he ▸ hg1⟩⟩]

private theorem disjointLayer_range_map (K : Nat) (f : Nat → Nat × Nat)
    (hne : ∀ m, m < K → (f m).1 ≠ (f m).2)
    (hdisj : ∀ i j, i < j → j < K →
      (f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧ (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2) :
    DisjointLayer ((List.range K).map f) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; exact hne m (List.mem_range.mp hm)
  · rw [List.pairwise_map]
    have hr : ∀ n, (List.range n).Pairwise fun i j => i < j ∧ j < n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.pairwise_append]
        refine ⟨ih.imp fun h => ⟨h.1, by omega⟩, by simp, fun a ha b hb => ?_⟩
        simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; subst hb; exact ⟨ha, by omega⟩
    exact (hr K).imp fun h => hdisj _ _ h.1 h.2

/-! ### Section 2: Quadrant Representation, `gamma2`, `i0Map`/`i1Map`, and `alphaNet` -/

private def quadOf (r w : Nat) : Nat := 2 * ((w / 2 ^ r) % 2) + w % 2
private def posOf (r w : Nat) : Nat := (w / (2 * 2 ^ r)) * 2 ^ (r - 1) + (w % 2 ^ r) / 2

private def quadInit (r z0 z1 z2 z3 w : Nat) : Bool :=
  let q := quadOf r w; let t := posOf r w
  if q = 0 then decide (z0 ≤ t)
  else if q = 1 then decide (z1 ≤ t)
  else if q = 2 then decide (z2 ≤ t)
  else decide (z3 ≤ t)

private theorem quadIdx_div_mod (r q t : Nat) (hr : 1 ≤ r) (_hq : q < 4) :
    quadIdx r q t / 2 ^ r = 2 * (t / 2 ^ (r - 1)) + q / 2 ∧
    quadIdx r q t % 2 ^ r = 2 * (t % 2 ^ (r - 1)) + q % 2 := by
  have hRpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2 := two_pow_pred_mul r hr
  have hlt : 2 * (t % 2 ^ (r - 1)) + q % 2 < 2 ^ r := by
    have := Nat.mod_lt t (Nat.two_pow_pos (r - 1)); omega
  unfold quadIdx
  exact ⟨by rw [Nat.mul_add_div hRpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩

private theorem quadIdx_inj (r q1 t1 q2 t2 : Nat) (hr : 1 ≤ r) (hq1 : q1 < 4) (hq2 : q2 < 4)
    (heq : quadIdx r q1 t1 = quadIdx r q2 t2) : q1 = q2 ∧ t1 = t2 := by
  have h1 := quadIdx_div_mod r q1 t1 hr hq1; have h2 := quadIdx_div_mod r q2 t2 hr hq2
  rw [heq] at h1
  have hd : t1 / 2 ^ (r - 1) = t2 / 2 ^ (r - 1) := by omega
  have hm : t1 % 2 ^ (r - 1) = t2 % 2 ^ (r - 1) := by omega
  have ht1 := Nat.div_add_mod t1 (2 ^ (r - 1)); have ht2 := Nat.div_add_mod t2 (2 ^ (r - 1))
  rw [hd, hm] at ht1; exact ⟨by omega, by omega⟩

private theorem quadIdx_of_wire (n r w : Nat) (hr : 1 ≤ r) (hrn : r < n) (hw : w < 2 ^ n) :
    quadOf r w < 4 ∧ posOf r w < 2 ^ (n - 2) ∧ quadIdx r (quadOf r w) (posOf r w) = w := by
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have hRpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2 := two_pow_pred_mul r hr
  have hmod_lt : (w % 2 ^ r) / 2 < 2 ^ (r - 1) := by have := Nat.mod_lt w hRpos; omega
  have hdiv_lt : w / (2 * 2 ^ r) < 2 ^ (n - r - 1) := by
    have hmul : 2 ^ (n - r - 1) * (2 * 2 ^ r) = 2 ^ n := by
      have : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this, ← Nat.pow_add, show n - r - 1 + (r + 1) = n by omega]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [hmul]; exact hw)
  have hp_lt : posOf r w < 2 ^ (n - 2) := by
    have hmul : 2 ^ (n - r - 1) * 2 ^ (r - 1) = 2 ^ (n - 2) := by
      rw [← Nat.pow_add, show n - r - 1 + (r - 1) = n - 2 by omega]
    have hb : (w / (2 * 2 ^ r) + 1) * 2 ^ (r - 1) ≤ 2 ^ (n - 2) := by
      rw [← hmul]; exact Nat.mul_le_mul_right _ hdiv_lt
    unfold posOf; rw [Nat.add_mul, Nat.one_mul] at hb; omega
  have hp_div : posOf r w / 2 ^ (r - 1) = w / (2 * 2 ^ r) := by
    unfold posOf; rw [Nat.mul_comm, Nat.mul_add_div hHpos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  have hp_mod : posOf r w % 2 ^ (r - 1) = (w % 2 ^ r) / 2 := by
    unfold posOf; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  refine ⟨by unfold quadOf; omega, hp_lt, ?_⟩
  unfold quadIdx; rw [hp_div, hp_mod]
  rw [show quadOf r w / 2 = (w / 2 ^ r) % 2 by unfold quadOf; omega,
      show quadOf r w % 2 = w % 2 by unfold quadOf; omega]
  have h1 : 2 * (w / (2 * 2 ^ r)) + (w / 2 ^ r) % 2 = w / 2 ^ r := by
    rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul]; exact Nat.div_add_mod (w / 2 ^ r) 2
  have h2' : 2 * ((w % 2 ^ r) / 2) + w % 2 = w % 2 ^ r := by
    rw [← Nat.mod_mod_of_dvd w ⟨2 ^ (r - 1), h2.symm⟩]; exact Nat.div_add_mod (w % 2 ^ r) 2
  rw [h1, h2']; exact Nat.div_add_mod w (2 ^ r)

private theorem quadInit_quadIdx (r z0 z1 z2 z3 q t : Nat) (hr : 1 ≤ r) (hq : q < 4) :
    quadInit r z0 z1 z2 z3 (quadIdx r q t) =
      if q = 0 then decide (z0 ≤ t) else if q = 1 then decide (z1 ≤ t)
      else if q = 2 then decide (z2 ≤ t) else decide (z3 ≤ t) := by
  have ⟨hd, hm⟩ := quadIdx_div_mod r q t hr hq
  have hq' : quadOf r (quadIdx r q t) = q := by
    unfold quadOf; rw [hd]
    have : quadIdx r q t % 2 = q % 2 := by
      rw [← Nat.mod_mod_of_dvd (quadIdx r q t) ⟨2 ^ (r - 1), (two_pow_pred_mul r hr).symm⟩, hm]; omega
    omega
  have hp' : posOf r (quadIdx r q t) = t := by
    unfold posOf; rw [hm]
    have : quadIdx r q t / (2 * 2 ^ r) = t / 2 ^ (r - 1) := by
      rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul, hd]; omega
    rw [this, show (2 * (t % 2 ^ (r - 1)) + q % 2) / 2 = t % 2 ^ (r - 1) by omega, Nat.mul_comm]
    exact Nat.div_add_mod t (2 ^ (r - 1))
  unfold quadInit; rw [hq', hp']

private theorem dualVec_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 1 ≤ r) (hrn : r < n)
    (_h0 : z0 ≤ 2 ^ (n - 2)) (_h1 : z1 ≤ 2 ^ (n - 2)) (_h2 : z2 ≤ 2 ^ (n - 2)) (_h3 : z3 ≤ 2 ^ (n - 2))
    (w : Nat) (hw : w < 2 ^ n) :
    dualVec (2 ^ n) (quadInit r z0 z1 z2 z3) w =
      quadInit r (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) w := by
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have hRpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have h2r := two_pow_pred_mul r hr
  have hmul : 2 ^ (n - r - 1) * 2 ^ (r - 1) = 2 ^ (n - 2) := by
    rw [← Nat.pow_add, show n - r - 1 + (r - 1) = n - 2 by omega]
  have hmulN : 2 ^ r * 2 ^ (n - r) = 2 ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have h2nr := two_pow_pred_mul (n - r) (by omega)
  have hqdual : ∀ q t, q < 4 → t < 2 ^ (n - 2) →
      2 ^ n - 1 - quadIdx r q t = quadIdx r (3 - q) (2 ^ (n - 2) - 1 - t) := fun q t hq ht => by
    have ht_eq := Nat.div_add_mod t (2 ^ (r - 1))
    have hm_lt : t % 2 ^ (r - 1) < 2 ^ (r - 1) := Nat.mod_lt t hHpos
    have hd_lt : t / 2 ^ (r - 1) < 2 ^ (n - r - 1) := (Nat.div_lt_iff_lt_mul hHpos).mpr (by rw [hmul]; exact ht)
    have hteq' : 2 ^ (n - 2) - 1 - t =
        (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) * 2 ^ (r - 1) + (2 ^ (r - 1) - 1 - t % 2 ^ (r - 1)) := by
      have ha : (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) * 2 ^ (r - 1) + (t / 2 ^ (r - 1)) * 2 ^ (r - 1) =
          (2 ^ (n - r - 1) - 1) * 2 ^ (r - 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hb : (2 ^ (n - r - 1) - 1) * 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ (n - 2) := by
        rw [← hmul, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))]
      rw [Nat.mul_comm] at ht_eq; omega
    have hrem_lt : 2 ^ (r - 1) - 1 - t % 2 ^ (r - 1) < 2 ^ (r - 1) := by omega
    have htd : (2 ^ (n - 2) - 1 - t) / 2 ^ (r - 1) = 2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1) := by
      rw [hteq', Nat.mul_comm _ (2 ^ (r - 1)), Nat.mul_add_div hHpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have htm : (2 ^ (n - 2) - 1 - t) % 2 ^ (r - 1) = 2 ^ (r - 1) - 1 - t % 2 ^ (r - 1) := by
      rw [hteq', Nat.mul_comm _ (2 ^ (r - 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    unfold quadIdx; rw [htd, htm]
    have hrow : (2 * (t / 2 ^ (r - 1)) + q / 2) + (2 * (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) + (3 - q) / 2) =
        2 ^ (n - r) - 1 := by omega
    have hdist : 2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2) +
        2 ^ r * (2 * (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) + (3 - q) / 2) = 2 ^ r * (2 ^ (n - r) - 1) := by
      rw [← Nat.mul_add, hrow]
    have hmul_sub : 2 ^ r * (2 ^ (n - r) - 1) = 2 ^ n - 2 ^ r := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hmulN]
    rw [hmul_sub] at hdist
    have : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ⟨hq, ht, hidx⟩ := quadIdx_of_wire n r w hr hrn hw
  rw [← hidx]; unfold dualVec
  rw [hqdual _ _ hq ht,
      quadInit_quadIdx r z0 z1 z2 z3 (3 - quadOf r w) _ hr (by omega),
      quadInit_quadIdx r _ _ _ _ (quadOf r w) _ hr hq]
  have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by omega
  rcases hq4 with h | h | h | h <;> (simp only [h, ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp; omega))

private theorem gamma2_quadInit (r z0 z1 z2 z3 : Nat) (hr : 2 ≤ r) (h0 : z0 ≤ 4 ^ (r - 1)) :
    ∀ w, w < 4 ^ r → applyCEs (gamma2 r) (quadInit r z0 z1 z2 z3) w =
      quadInit r (min z0 (z3 + 2 ^ (r - 1))) (max z1 z2) (min z1 z2) (max z3 (z0 - 2 ^ (r - 1))) w := by
  let h := 2 ^ (r - 1)
  have hh : 2 * h = 2 ^ r := two_pow_pred_mul r (by omega)
  have hhpos : 0 < h := Nat.two_pow_pos (r - 1)
  have h4sub : 4 ^ (r - 1) = h * h := by dsimp only [h]; rw [← Nat.mul_pow]
  have h4r : 4 ^ r = 4 * (h * h) := by
    rw [pow4_eq_pow2_two r, ← pow2_split_4 (2 * r) (by omega),
        show 2 * r - 2 = 2 * (r - 1) by omega, ← pow4_eq_pow2_two (r - 1), h4sub]
  have hlen : (4 ^ r - 2 ^ r) / 2 = 2 * (h * h) - h := by omega
  have hdisj : DisjointLayer (gamma2 r) :=
    disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)
  have hmem12 : ∀ t, t < h * h → (quadIdx r 1 t, quadIdx r 2 t) ∈ gamma2 r := fun t ht => by
    have hd : t / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr ht
    have hm : t % h < h := Nat.mod_lt t hhpos
    have hmul : (2 * (t / h) + 2) * h ≤ 2 * (h * h) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right h (by omega)
    rw [Nat.add_mul] at hmul
    refine List.mem_map.mpr ⟨2 * (t / h) * h + t % h, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
    unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, ← hh]
    have hx : 2 * h * (2 * (t / h)) = 2 * (2 * (t / h) * h) := by
      rw [Nat.mul_assoc, Nat.mul_comm h (2 * (t / h)), ← Nat.mul_assoc]
    have hy : 2 * h * (2 * (t / h) + 1) = 2 * (2 * (t / h) * h) + 2 * h := by rw [Nat.mul_add, Nat.mul_one, hx]
    ext
    · change 2 * (2 * (t / h) * h + t % h) + 1 = 2 * h * (2 * (t / h) + 0) + (2 * (t % h) + 1); simp only [Nat.add_zero]; rw [hx]; omega
    · change 2 * (2 * (t / h) * h + t % h) + 2 * h = 2 * h * (2 * (t / h) + 1) + (2 * (t % h) + 0); simp only [Nat.add_zero]; rw [hy]; omega
  have hmem30 : ∀ t, t + h < h * h → (quadIdx r 3 t, quadIdx r 0 (t + h)) ∈ gamma2 r := fun t ht => by
    have hd : t / h + 1 < h := by
      have := (Nat.div_lt_iff_lt_mul hhpos).mpr ht; rwa [Nat.add_div_right t hhpos] at this
    have hm : t % h < h := Nat.mod_lt t hhpos
    have hmul : ((2 * (t / h) + 1) + 2) * h ≤ 2 * (h * h) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right h (by omega)
    rw [Nat.add_mul] at hmul
    refine List.mem_map.mpr ⟨(2 * (t / h) + 1) * h + t % h, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
    unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, Nat.add_div_right t hhpos, Nat.add_mod_right, ← hh]
    have hx : 2 * h * (2 * (t / h) + 1) = 2 * ((2 * (t / h) + 1) * h) := by
      rw [Nat.mul_assoc, Nat.mul_comm h (2 * (t / h) + 1), ← Nat.mul_assoc]
    have hy : 2 * h * (2 * (t / h + 1)) = 2 * ((2 * (t / h) + 1) * h) + 2 * h := by
      rw [show 2 * (t / h + 1) = (2 * (t / h) + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, hx]
    ext
    · change 2 * ((2 * (t / h) + 1) * h + t % h) + 1 = 2 * h * (2 * (t / h) + 1) + (2 * (t % h) + 1); rw [hx]; omega
    · change 2 * ((2 * (t / h) + 1) * h + t % h) + 2 * h = 2 * h * (2 * (t / h + 1) + 0) + (2 * (t % h) + 0); simp only [Nat.add_zero]; rw [hy]; omega
  intro w hw
  have ⟨hq, ht', hidx⟩ := quadIdx_of_wire (2 * r) r w (by omega) (by omega) (by rwa [← pow4_eq_pow2_two])
  have ht : posOf r w < h * h := by
    rwa [show 2 * r - 2 = 2 * (r - 1) by omega, ← pow4_eq_pow2_two (r - 1), h4sub] at ht'
  rw [← hidx]
  let t := posOf r w
  have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by omega
  rcases hq4 with hq0 | hq1 | hq2 | hq3
  · rw [hq0, quadInit_quadIdx r _ _ _ _ 0 _ (by omega) (by omega)]; simp only [↓reduceIte]
    by_cases hth : h ≤ t
    · have hm := hmem30 (t - h) (by omega); rw [Nat.sub_add_cancel hth] at hm
      rw [(applyCEs_disjoint_endpoints _ hdisj _ _ hm _).2,
          quadInit_quadIdx r z0 z1 z2 z3 3 (t - h) (by omega) (by omega),
          quadInit_quadIdx r z0 z1 z2 z3 0 t (by omega) (by omega)]
      simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
      rw [show decide (z3 ≤ t - h) = decide (z3 + h ≤ t) from decide_eq_decide.mpr (by omega), decide_le_or, Nat.min_comm]
    · rw [applyCEs_untouched _ _ _ fun g hg => by
            rcases List.mem_map.mp hg with ⟨m, _, rfl⟩
            have : quadIdx r 0 t = 2 * t := by
              unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            dsimp only [t] at this; omega,
          quadInit_quadIdx r z0 z1 z2 z3 0 t (by omega) (by omega)]
      simp only [↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  · rw [hq1, quadInit_quadIdx r _ _ _ _ 1 _ (by omega) (by omega),
        (applyCEs_disjoint_endpoints _ hdisj _ _ (hmem12 t ht) _).1,
        quadInit_quadIdx r z0 z1 z2 z3 1 t (by omega) (by omega),
        quadInit_quadIdx r z0 z1 z2 z3 2 t (by omega) (by omega)]
    simp [decide_le_and]; rfl
  · rw [hq2, quadInit_quadIdx r _ _ _ _ 2 _ (by omega) (by omega),
        (applyCEs_disjoint_endpoints _ hdisj _ _ (hmem12 t ht) _).2,
        quadInit_quadIdx r z0 z1 z2 z3 1 t (by omega) (by omega),
        quadInit_quadIdx r z0 z1 z2 z3 2 t (by omega) (by omega)]
    simp [decide_le_or]; rfl
  · rw [hq3, quadInit_quadIdx r _ _ _ _ 3 _ (by omega) (by omega)]
    simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    by_cases hth : t + h < h * h
    · rw [(applyCEs_disjoint_endpoints _ hdisj _ _ (hmem30 t hth) _).1,
          quadInit_quadIdx r z0 z1 z2 z3 3 t (by omega) (by omega),
          quadInit_quadIdx r z0 z1 z2 z3 0 (t + h) (by omega) (by omega)]
      simp only [↓reduceIte, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide]
      rw [show decide (z0 ≤ t + h) = decide (z0 - h ≤ t) from decide_eq_decide.mpr (by omega), decide_le_and]
    · rw [applyCEs_untouched _ _ _ fun g hg => by
            rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
            have hm' := List.mem_range.mp hm
            have hd : t / h = h - 1 := by
              have h1 : t / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr ht
              have h2 : (h - 1) * h ≤ t := by rw [Nat.sub_mul, Nat.one_mul]; omega
              have h3 : h - 1 ≤ t / h := (Nat.le_div_iff_mul_le hhpos).mpr h2
              omega
            have hge : 4 ^ r - 2 ^ r ≤ quadIdx r 3 t := by
              unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, hd, ← hh, show (3 : Nat) / 2 = 1 by rfl, show (3 : Nat) % 2 = 1 by rfl]
              have hprod : 2 * h * (2 * (h - 1) + 1) = 4 * (h * h) - 2 * h := by
                rw [show 2 * (h - 1) + 1 = 2 * h - 1 by omega, Nat.mul_sub_left_distrib, Nat.mul_one,
                    Nat.mul_assoc 2 h (2 * h), Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
              have : h ≤ h * h := Nat.le_mul_of_pos_right h hhpos
              omega
            have hodd : quadIdx r 3 t % 2 = 1 := by
              unfold quadIdx; rw [← hh, Nat.mul_assoc, show (3 : Nat) % 2 = 1 by rfl]; omega
            dsimp only [t] at hge hodd; omega,
          quadInit_quadIdx r z0 z1 z2 z3 3 t (by omega) (by omega)]
      simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
      exact decide_eq_decide.mpr (by omega)

private theorem quadInit_interleaveMap (c r a0 a1 a2 a3 x : Nat) (hr : 3 ≤ r) (hc : c = 0 ∨ c = 1) :
    quadInit r a0 a1 a2 a3 (4 * (x / 2) + 2 * c + x % 2) =
      quadInit (r - 1) ((a0 + 1 - c) / 2) ((a1 + 1 - c) / 2) ((a2 + 1 - c) / 2) ((a3 + 1 - c) / 2) x := by
  have h4r := pow2_split_4 r (by omega)
  have h2r1 : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
    have := two_pow_pred_mul (r - 1) (by omega); rwa [show r - 1 - 1 = r - 2 by omega] at this
  have hdiv : (4 * (x / 2) + 2 * c + x % 2) / 2 ^ r = x / 2 ^ (r - 1) := by
    rw [← h4r, ← h2r1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have hq : quadOf r (4 * (x / 2) + 2 * c + x % 2) = quadOf (r - 1) x := by unfold quadOf; rw [hdiv]; omega
  have hp : posOf r (4 * (x / 2) + 2 * c + x % 2) = 2 * posOf (r - 1) x + c := by
    unfold posOf
    have hdiv2 : (4 * (x / 2) + 2 * c + x % 2) / (2 * 2 ^ r) = x / (2 * 2 ^ (r - 1)) := by
      rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm 2 (2 ^ (r - 1)), ← Nat.div_div_eq_div_mul]
    have hmod : ((4 * (x / 2) + 2 * c + x % 2) % 2 ^ r) / 2 = 2 * ((x % 2 ^ (r - 1)) / 2) + c := by
      have hsub := Nat.div_add_mod (4 * (x / 2) + 2 * c + x % 2) (2 ^ r)
      have hx_eq := Nat.div_add_mod x (2 ^ (r - 1))
      rw [hdiv, show 2 ^ r * (x / 2 ^ (r - 1)) = 4 * (2 ^ (r - 2) * (x / 2 ^ (r - 1))) by rw [← h4r, Nat.mul_assoc]] at hsub
      rw [show 2 ^ (r - 1) * (x / 2 ^ (r - 1)) = 2 * (2 ^ (r - 2) * (x / 2 ^ (r - 1))) by rw [← h2r1, Nat.mul_assoc]] at hx_eq
      rcases hc with rfl | rfl <;> omega
    rw [hdiv2, hmod, show r - 1 - 1 = r - 2 by omega, ← h2r1, Nat.mul_add, Nat.mul_left_comm]; omega
  unfold quadInit; dsimp only; rw [hq, hp]
  have hq4 : quadOf (r - 1) x = 0 ∨ quadOf (r - 1) x = 1 ∨ quadOf (r - 1) x = 2 ∨ quadOf (r - 1) x = 3 := by unfold quadOf; omega
  rcases hq4 with h | h | h | h <;> (simp only [h, ↓reduceIte]; exact decide_eq_decide.mpr (by omega))

private theorem applyCEs_i0_i1_quadInit (n r a0 a1 a2 a3 : Nat) (hr : 3 ≤ r)
    (ε0 ε1 : List (Nat × Nat))
    (h0g : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1))
    (h1g : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1)) :
    let v := applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit r a0 a1 a2 a3)
    (∀ x, x < 2 ^ (n - 1) → v (i0Map x) = applyCEs ε0 (quadInit (r - 1) ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2)) x) ∧
    (∀ x, x < 2 ^ (n - 1) → v (i1Map x) = applyCEs ε1 (quadInit (r - 1) (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)) x) := by
  have hi0 : ∀ x y, x < 2 ^ (n - 1) → y < 2 ^ (n - 1) → i0Map x = i0Map y → x = y := fun _ _ _ _ h => by unfold i0Map at h; omega
  have hi1 : ∀ x y, x < 2 ^ (n - 1) → y < 2 ^ (n - 1) → i1Map x = i1Map y → x = y := fun _ _ _ _ h => by unfold i1Map at h; omega
  have hne : ∀ a b, i0Map a ≠ i1Map b := fun _ _ => by unfold i0Map i1Map; omega
  have hsub0 := applyCEs_relabel (2 ^ (n - 1)) i0Map hi0 ε0 h0g (quadInit r a0 a1 a2 a3)
  have hsub1 := applyCEs_relabel (2 ^ (n - 1)) i1Map hi1 ε1 h1g (applyCEs (relabelNet i0Map ε0) (quadInit r a0 a1 a2 a3))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change applyCEs (relabelNet i0Map ε0 ++ relabelNet i1Map ε1) _ (i0Map x) = _
    rw [applyCEs_append, hsub1.2 (i0Map x) (fun j _ => (hne x j).symm), hsub0.1 x hx]
    exact applyCEs_congr (2 ^ (n - 1)) ε0 _ _ h0g (fun t _ => by simpa [i0Map] using quadInit_interleaveMap 0 r a0 a1 a2 a3 t hr (Or.inl rfl)) x hx
  · change applyCEs (relabelNet i0Map ε0 ++ relabelNet i1Map ε1) _ (i1Map x) = _
    rw [applyCEs_append, hsub1.1 x hx]
    exact applyCEs_congr (2 ^ (n - 1)) ε1 _ _ h1g (fun t _ => by
      rw [hsub0.2 (i1Map t) (fun j _ => hne j t)]
      simpa [i1Map] using quadInit_interleaveMap 1 r a0 a1 a2 a3 t hr (Or.inr rfl)) x hx

private def alphaL (r : Nat) : List (Nat × Nat) := [(2, 2 ^ r), (3, 2 ^ r + 1), (3, 2 ^ r)]
private def alphaR (n r : Nat) : List (Nat × Nat) :=
  [(2 ^ n - 2 ^ r - 2, 2 ^ n - 4), (2 ^ n - 2 ^ r - 1, 2 ^ n - 3), (2 ^ n - 2 ^ r - 1, 2 ^ n - 4)]

private def alphaStepL (z0 z1 z2 z3 : Nat) : Nat × Nat × Nat × Nat :=
  if z1 = 1 ∧ z2 = 1 then
    if z0 = 1 then (2, 1 + z3, 0, 0) else (z0, 2, z3, 0)
  else (z0, z1, z2, z3)

private def alphaStepR (M z0 z1 z2 z3 : Nat) : Nat × Nat × Nat × Nat :=
  let (d0, d1, d2, d3) := alphaStepL (M - z3) (M - z2) (M - z1) (M - z0)
  (M - d3, M - d2, M - d1, M - d0)

private theorem alphaL_quadInit (r z0 z1 z2 z3 : Nat) (hr : 3 ≤ r)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) :
    let (a0, a1, a2, a3) := alphaStepL z0 z1 z2 z3
    ∀ w, applyCEs (alphaL r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w := by
  have h2r1 : 4 ≤ 2 ^ (r - 1) := by calc 4 = 2 ^ 2 := by decide
                                       _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2r := two_pow_pred_mul r (by omega)
  have hq2 : quadIdx r 0 1 = 2 := by unfold quadIdx; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hq3 : quadIdx r 1 1 = 3 := by unfold quadIdx; rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hqR : quadIdx r 2 0 = 2 ^ r := by unfold quadIdx; simp
  have hqR1 : quadIdx r 3 0 = 2 ^ r + 1 := by unfold quadIdx; simp
  have hv2 : ∀ y0 y1 y2 y3, quadInit r y0 y1 y2 y3 2 = decide (y0 ≤ 1) := fun y0 y1 y2 y3 => by
    rw [← hq2, quadInit_quadIdx r y0 y1 y2 y3 0 1 (by omega) (by omega)]; rfl
  have hv3 : ∀ y0 y1 y2 y3, quadInit r y0 y1 y2 y3 3 = decide (y1 ≤ 1) := fun y0 y1 y2 y3 => by
    rw [← hq3, quadInit_quadIdx r y0 y1 y2 y3 1 1 (by omega) (by omega)]; rfl
  have hvR : ∀ y0 y1 y2 y3, quadInit r y0 y1 y2 y3 (2 ^ r) = decide (y2 ≤ 0) := fun y0 y1 y2 y3 => by
    rw [← hqR, quadInit_quadIdx r y0 y1 y2 y3 2 0 (by omega) (by omega)]; rfl
  have hvR1 : ∀ y0 y1 y2 y3, quadInit r y0 y1 y2 y3 (2 ^ r + 1) = decide (y3 ≤ 0) := fun y0 y1 y2 y3 => by
    rw [← hqR1, quadInit_quadIdx r y0 y1 y2 y3 3 0 (by omega) (by omega)]; rfl
  have hw_idx : ∀ w, quadIdx r (quadOf r w) (posOf r w) = w := fun w => by
    have ⟨_, _, h⟩ := quadIdx_of_wire (w + r + 2) r w (by omega) (by omega)
      (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)))
    exact h
  have hout : ∀ w a0 a1 a2 a3, ¬ (w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1) →
      (a0 = z0 ∨ (z0 = 1 ∧ a0 = 2)) → (a1 = z1 ∨ (z1 = 1 ∧ a1 = 2)) →
      (a2 = z2 ∨ (z2 = 1 ∧ a2 = 0)) → (a3 = z3 ∨ (z3 = 1 ∧ a3 = 0)) →
      applyCEs (alphaL r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w := fun w a0 a1 a2 a3 hw h0 h1 h2 h3 => by
    rw [applyCEs_untouched (alphaL r) _ w (fun g hg => by
      simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨fun h => hw (by omega), fun h => hw (by omega)⟩)]
    unfold quadInit
    have : (quadOf r w = 0 → posOf r w ≠ 1) ∧ (quadOf r w = 1 → posOf r w ≠ 1) ∧
        (quadOf r w = 2 → posOf r w ≠ 0) ∧ (quadOf r w = 3 → posOf r w ≠ 0) :=
      ⟨fun hq hp => hw (Or.inl (by rw [← hw_idx w, hq, hp, hq2])),
       fun hq hp => hw (Or.inr (Or.inl (by rw [← hw_idx w, hq, hp, hq3]))),
       fun hq hp => hw (Or.inr (Or.inr (Or.inl (by rw [← hw_idx w, hq, hp, hqR])))),
       fun hq hp => hw (Or.inr (Or.inr (Or.inr (by rw [← hw_idx w, hq, hp, hqR1]))))⟩
    have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by unfold quadOf; omega
    rcases hq4 with hq | hq | hq | hq <;> (simp only [hq, ↓reduceIte]; exact decide_eq_decide.mpr (by omega))
  by_cases h11 : z1 = 1 ∧ z2 = 1
  · rcases h11 with ⟨rfl, rfl⟩
    have hz3 : z3 = 0 ∨ z3 = 1 := by omega
    by_cases hz0 : z0 = 1
    · subst hz0; simp only [alphaStepL, and_self, ↓reduceIte]; intro w
      by_cases hw : w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1
      · rcases hz3 with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          simp only [alphaL, applyCEs, applyCE, hv2, hv3, hvR, hvR1, show 2 ≠ 2 ^ r by omega,
                show 2 ^ r ≠ 2 by omega, show 2 ≠ 2 ^ r + 1 by omega, show 2 ^ r + 1 ≠ 2 by omega,
                show 3 ≠ 2 ^ r by omega, show 2 ^ r ≠ 3 by omega, show 2 ^ r + 1 ≠ 3 by omega,
                show 2 ^ r + 1 ≠ 2 ^ r by omega, show 2 ^ r ≠ 2 ^ r + 1 by omega,
                show (2 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte] <;> decide
      · exact hout w 2 (1 + z3) 0 0 hw (Or.inr ⟨rfl, rfl⟩) (by rcases hz3 with rfl | rfl <;> simp)
          (Or.inr ⟨rfl, rfl⟩) (by rcases hz3 with rfl | rfl <;> simp)
    · simp only [alphaStepL, and_self, ↓reduceIte, hz0]; intro w
      by_cases hw : w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1
      · rcases hz3 with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          simp only [alphaL, applyCEs, applyCE, hv2, hv3, hvR, hvR1, show ¬ (z0 ≤ 1) by omega,
                show 2 ≠ 2 ^ r by omega, show 2 ^ r ≠ 2 by omega, show 2 ≠ 2 ^ r + 1 by omega,
                show 2 ^ r + 1 ≠ 2 by omega, show 3 ≠ 2 ^ r by omega, show 2 ^ r ≠ 3 by omega,
                show 2 ^ r + 1 ≠ 3 by omega, show 2 ^ r + 1 ≠ 2 ^ r by omega,
                show 2 ^ r ≠ 2 ^ r + 1 by omega, show (2 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, decide_false] <;> rfl
      · exact hout w z0 2 z3 0 hw (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
          (by rcases hz3 with rfl | rfl <;> simp) (by rcases hz3 with rfl | rfl <;> simp)
  · simp only [alphaStepL, h11, ↓reduceIte]; intro w
    rw [applyCEs_noop (alphaL r) _ fun g hg h => by
      simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> (simp only [hv2, hv3, hvR, hvR1, decide_eq_true_eq] at h ⊢; omega)]

private theorem alphaR_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 3 ≤ r) (hrn : r + 2 ≤ n)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ 2 ^ (n - 2)) :
    let (a0, a1, a2, a3) := alphaStepR (2 ^ (n - 2)) z0 z1 z2 z3
    ∀ w, w < 2 ^ n → applyCEs (alphaR n r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w := by
  have h2r : 8 ≤ 2 ^ r := by calc 8 = 2 ^ 3 := by decide
                                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h4r : 4 * 2 ^ r ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hrn; rwa [Nat.pow_add, Nat.mul_comm] at this
  have hM4 : 4 ≤ 2 ^ (n - 2) := by have := pow2_split_4 n (by omega); omega
  have halphaR_eq : ∀ v, applyCEs (alphaR n r) v = applyCEs (dualNet (2 ^ n) (alphaL r)) v := fun v => by
    unfold alphaR dualNet alphaL; simp only [List.map_cons, List.map_nil, applyCEs]
    rw [show 2 ^ n - 1 - 2 ^ r = 2 ^ n - 2 ^ r - 1 by omega, show 2 ^ n - 1 - 2 = 2 ^ n - 3 by omega,
        show 2 ^ n - 1 - (2 ^ r + 1) = 2 ^ n - 2 ^ r - 2 by omega, show 2 ^ n - 1 - 3 = 2 ^ n - 4 by omega,
        applyCE_comm (2 ^ n - 2 ^ r - 2) (2 ^ n - 4) (2 ^ n - 2 ^ r - 1) (2 ^ n - 3) (by omega) (by omega) (by omega) (by omega)]
  have hvalL : ∀ g ∈ alphaL r, g.1 < g.2 ∧ g.2 < 2 ^ n := fun g hg => by
    simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> omega
  have hdb : ∀ g ∈ dualNet (2 ^ n) (alphaL r), g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => by
    rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hvalL p hp; exact ⟨by omega, by omega⟩
  have hL := alphaL_quadInit r (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) hr (by omega) (by omega) (by omega)
  dsimp only [alphaStepR]
  rcases hst : alphaStepL (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) with ⟨d0, d1, d2, d3⟩
  rw [hst] at hL; dsimp only at hL ⊢
  have hd_le : d0 ≤ 2 ^ (n - 2) ∧ d1 ≤ 2 ^ (n - 2) ∧ d2 ≤ 2 ^ (n - 2) ∧ d3 ≤ 2 ^ (n - 2) := by
    unfold alphaStepL at hst
    split at hst
    · split at hst <;> (simp only [Prod.mk.injEq] at hst; omega)
    · simp only [Prod.mk.injEq] at hst; omega
  intro w hw
  have hcongr1 := applyCEs_congr (2 ^ n) _ (dualVec (2 ^ n) (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3)))
    (quadInit r z0 z1 z2 z3) hdb (dualVec_invol (2 ^ n) _) w hw
  have hcongr2 := applyCEs_congr (2 ^ n) (alphaL r) (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3)) _
    (fun g hg => ⟨Nat.lt_trans (hvalL g hg).1 (hvalL g hg).2, (hvalL g hg).2⟩)
    (dualVec_quadInit n r z0 z1 z2 z3 (by omega) (by omega) h0M (by omega) (by omega) (by omega))
    (2 ^ n - 1 - w) (by omega)
  rw [halphaR_eq, ← hcongr1, applyCEs_dual (2 ^ n) (alphaL r) hvalL _ w hw]
  change (!applyCEs (alphaL r) _ (2 ^ n - 1 - w)) = _
  rw [hcongr2, hL (2 ^ n - 1 - w)]
  exact dualVec_quadInit n r d0 d1 d2 d3 (by omega) (by omega) hd_le.1 hd_le.2.1 hd_le.2.2.1 hd_le.2.2.2 w hw

/-! ### Section 3: Band Specifications & Single-Swap `mod4Init` Algebra -/

private def swapAt (Z w : Nat) : Bool :=
  if w = Z - 1 then true else if w = Z then false else decide (Z ≤ w)

private def mod4Init (y0 y1 y2 y3 w : Nat) : Bool :=
  if w % 4 = 0 then decide (y0 ≤ w / 4)
  else if w % 4 = 1 then decide (y1 ≤ w / 4)
  else if w % 4 = 2 then decide (y2 ≤ w / 4)
  else decide (y3 ≤ w / 4)

private theorem deltaS1Band_disjoint (lo hi : Nat) : DisjointLayer (deltaS1Band lo hi) :=
  disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)

private theorem deltaS2Band_disjoint (lo hi : Nat) : DisjointLayer (deltaS2Band lo hi) :=
  disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)

private theorem deltaS3Pruned_disjoint (lo3 hi3 M nBot nTop : Nat) :
    DisjointLayer (deltaS3Pruned lo3 hi3 M nBot nTop) := by
  have heq : deltaS3Pruned lo3 hi3 M nBot nTop =
      ((List.range (hi3 - lo3)).map fun j => (2 * (lo3 + j) + 1, 2 * (lo3 + j) + 2)).filter
        fun g => keepEvenRank M nBot nTop ((g.1 - 1) / 2) := by
    unfold deltaS3Pruned; rw [List.filter_map]; congr 1
    refine List.filter_congr fun j _ => by dsimp only [Function.comp_def]; rw [show (2 * (lo3 + j) + 1 - 1) / 2 = lo3 + j by omega]
  rw [heq]
  exact disjointLayer_filter _ _ (disjointLayer_range_map _ _ (fun _ _ => by omega)
    (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩))

private theorem deltaS1Band_spec (M lo hi y0 y2 : Nat) (hle : lo ≤ hi) (hhi : hi ≤ M - 1)
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h0M : y0 ≤ M) (v : Nat → Bool)
    (hv0 : ∀ m, m < M → v (4 * m) = decide (y0 ≤ m))
    (hv2 : ∀ m, m < M → v (4 * m + 2) = decide (y2 ≤ m)) :
    (∀ w, w % 2 = 1 → applyCEs (deltaS1Band lo hi) v w = v w) ∧
    ((y0 = y2 + 2 → lo ≤ y2 ∧ y2 < hi) →
      ∀ t, t < 2 * M → applyCEs (deltaS1Band lo hi) v (2 * t) = decide (y0 + y2 ≤ t)) := by
  have hdisj := deltaS1Band_disjoint lo hi
  refine ⟨fun w hw => applyCEs_untouched _ _ w fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩, fun hcov t ht => ?_⟩
  by_cases hgap : y0 = y2 + 2
  · have ⟨hlo, hlt⟩ := hcov hgap
    have hmem : (4 * y2 + 2, 4 * y2 + 4) ∈ deltaS1Band lo hi :=
      List.mem_map.mpr ⟨y2 - lo, List.mem_range.mpr (by omega), by ext <;> omega⟩
    by_cases ht1 : 2 * t = 4 * y2 + 2
    · rw [ht1, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).1, hv2 y2 (by omega),
          show 4 * y2 + 4 = 4 * (y2 + 1) by omega, hv0 (y2 + 1) (by omega)]
      simp [show ¬ (y0 ≤ y2 + 1) by omega, show ¬ (y0 + y2 ≤ t) by omega]
    · by_cases ht2 : 2 * t = 4 * y2 + 4
      · rw [ht2, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).2, hv2 y2 (by omega),
            show 4 * y2 + 4 = 4 * (y2 + 1) by omega, hv0 (y2 + 1) (by omega)]
        simp [show y0 + y2 ≤ t by omega]
      · have hfix : applyCEs (deltaS1Band lo hi) v (2 * t) = v (2 * t) := by
          by_cases hin : ∃ m, m < hi - lo ∧ (2 * t = 4 * (lo + m) + 2 ∨ 2 * t = 4 * (lo + m) + 4)
          · rcases hin with ⟨m, hm, h1 | h2⟩
            · have hgm : (4 * (lo + m) + 2, 4 * (lo + m) + 4) ∈ deltaS1Band lo hi := List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
              rw [h1, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).1, hv2 (lo + m) (by omega),
                  show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hv0 (lo + m + 1) (by omega)]
              by_cases ha : y2 ≤ lo + m <;> by_cases hb : y0 ≤ lo + m + 1 <;> simp [ha, hb] <;> omega
            · have hgm : (4 * (lo + m) + 2, 4 * (lo + m) + 4) ∈ deltaS1Band lo hi := List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
              rw [h2, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).2, hv2 (lo + m) (by omega),
                  show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hv0 (lo + m + 1) (by omega)]
              by_cases ha : y2 ≤ lo + m <;> by_cases hb : y0 ≤ lo + m + 1 <;> simp [ha, hb] <;> omega
          · exact applyCEs_untouched _ _ _ fun g hg => by
              rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
              exact ⟨fun h => hin ⟨m, List.mem_range.mp hm, Or.inl h.symm⟩, fun h => hin ⟨m, List.mem_range.mp hm, Or.inr h.symm⟩⟩
        rw [hfix]
        by_cases hte : t % 2 = 0
        · rw [show 2 * t = 4 * (t / 2) by omega, hv0 (t / 2) (by omega)]; exact decide_eq_decide.mpr (by omega)
        · rw [show 2 * t = 4 * (t / 2) + 2 by omega, hv2 (t / 2) (by omega)]; exact decide_eq_decide.mpr (by omega)
  · rw [applyCEs_noop _ _ fun g hg h => by
      rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rw [hv2 (lo + m) (by omega)] at h
      rw [show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hv0 (lo + m + 1) (by omega)]
      simp only [decide_eq_true_eq] at h ⊢; omega]
    by_cases hte : t % 2 = 0
    · rw [show 2 * t = 4 * (t / 2) by omega, hv0 (t / 2) (by omega)]; exact decide_eq_decide.mpr (by omega)
    · rw [show 2 * t = 4 * (t / 2) + 2 by omega, hv2 (t / 2) (by omega)]; exact decide_eq_decide.mpr (by omega)

private theorem deltaS2Band_spec (M lo hi y1 y3 : Nat) (hM1 : 1 ≤ M) (hle : lo ≤ hi) (hhi : hi ≤ M - 1)
    (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2) (h1M : y1 ≤ M) (v : Nat → Bool)
    (hv1 : ∀ m, m < M → v (4 * m + 1) = decide (y1 ≤ m))
    (hv3 : ∀ m, m < M → v (4 * m + 3) = decide (y3 ≤ m)) :
    (∀ w, w % 2 = 0 → applyCEs (deltaS2Band lo hi) v w = v w) ∧
    ((y1 = y3 + 2 → lo ≤ y3 ∧ y3 < hi) →
      ∀ t, t < 2 * M → applyCEs (deltaS2Band lo hi) v (2 * t + 1) = decide (y1 + y3 ≤ t)) := by
  let Ldual := dualNet (4 * M) (deltaS1Band (M - 1 - hi) (M - 1 - lo))
  have hdual_mem : ∀ g, g ∈ deltaS2Band lo hi ↔ g ∈ Ldual := fun g => ⟨fun hg => by
    rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
    exact List.mem_map.mpr ⟨(4 * (M - 2 - (lo + m)) + 2, 4 * (M - 2 - (lo + m)) + 4),
      List.mem_map.mpr ⟨hi - lo - 1 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩, by ext <;> omega⟩,
    fun hg => by
      rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      exact List.mem_map.mpr ⟨hi - lo - 1 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩⟩
  have hd_disj : DisjointLayer Ldual := by
    unfold Ldual dualNet deltaS1Band; rw [List.map_map]
    exact disjointLayer_range_map (M - 1 - lo - (M - 1 - hi))
      (fun m => (4 * M - 1 - (4 * (M - 1 - hi + m) + 4), 4 * M - 1 - (4 * (M - 1 - hi + m) + 2)))
      (fun _ hm => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)
  have hs1_v : ∀ g ∈ deltaS1Band (M - 1 - hi) (M - 1 - lo), g.1 < g.2 ∧ g.2 < 4 * M := fun g hg => by
    rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
  refine ⟨fun w hw => applyCEs_untouched _ _ w fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩, fun hcov t ht => ?_⟩
  have hdv := deltaS1Band_spec M (M - 1 - hi) (M - 1 - lo) (M - y3) (M - y1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (dualVec (4 * M) v)
    (fun m hm => by unfold dualVec; rw [show 4 * M - 1 - 4 * m = 4 * (M - 1 - m) + 3 by omega, hv3 (M - 1 - m) (by omega)]; exact Bool.eq_iff_iff.mpr (by simp; omega))
    (fun m hm => by unfold dualVec; rw [show 4 * M - 1 - (4 * m + 2) = 4 * (M - 1 - m) + 1 by omega, hv1 (M - 1 - m) (by omega)]; exact Bool.eq_iff_iff.mpr (by simp; omega))
  rw [applyCEs_disjoint_eq _ _ (deltaS2Band_disjoint lo hi) hd_disj hdual_mem v (2 * t + 1),
      ← applyCEs_congr (4 * M) Ldual (dualVec (4 * M) (dualVec (4 * M) v)) v
          (fun g hg => by rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hs1_v p hp; exact ⟨by omega, by omega⟩)
          (dualVec_invol (4 * M) v) (2 * t + 1) (by omega),
      applyCEs_dual (4 * M) _ hs1_v (dualVec (4 * M) v) (2 * t + 1) (by omega)]
  change (!applyCEs _ (dualVec (4 * M) v) (4 * M - 1 - (2 * t + 1))) = _
  rw [show 4 * M - 1 - (2 * t + 1) = 2 * (2 * M - 1 - t) by omega,
      hdv.2 (fun h => by have := hcov (by omega); omega) (2 * M - 1 - t) (by omega)]
  exact Bool.eq_iff_iff.mpr (by simp; omega)

private theorem mem_deltaS3Pruned (lo3 hi3 M nBot nTop b : Nat) :
    (2 * b + 1, 2 * b + 2) ∈ deltaS3Pruned lo3 hi3 M nBot nTop ↔
      lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true := by
  unfold deltaS3Pruned; constructor
  · intro h; rcases List.mem_map.mp h with ⟨j, hj, hp⟩
    have ⟨hr, hk⟩ := List.mem_filter.mp hj; have := List.mem_range.mp hr
    have hb : lo3 + j = b := by injection hp; omega
    subst hb; exact ⟨by omega, by omega, hk⟩
  · rintro ⟨h1, h2, h3⟩
    exact List.mem_map.mpr ⟨b - lo3, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rwa [Nat.add_sub_cancel' h1]⟩, by ext <;> omega⟩

/-- Pointwise evaluation of a disjoint layer of adjacent pairs `(2b + 1, 2b + 2)` filtered by `keepEvenRank`. -/
private theorem applyCEs_deltaS3Pruned_at (lo3 hi3 M nBot nTop : Nat) (u : Nat → Bool) (w : Nat) :
    applyCEs (deltaS3Pruned lo3 hi3 M nBot nTop) u w =
      let b := (w - 1) / 2
      if 1 ≤ w ∧ lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true then
        if w = 2 * b + 1 then (u (2 * b + 1) && u (2 * b + 2)) else (u (2 * b + 1) || u (2 * b + 2))
      else u w := by
  have hdisj := deltaS3Pruned_disjoint lo3 hi3 M nBot nTop
  dsimp only; generalize hb : (w - 1) / 2 = b
  by_cases hc : 1 ≤ w ∧ lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true
  · simp only [eq_true hc, ↓reduceIte]
    have hm := (mem_deltaS3Pruned lo3 hi3 M nBot nTop b).mpr hc.2
    have he := applyCEs_disjoint_endpoints _ hdisj _ _ hm u
    by_cases hw : w = 2 * b + 1
    · simp only [eq_true hw, ↓reduceIte]; rw [hw]; exact he.1
    · simp only [eq_false hw, ↓reduceIte]; rw [show w = 2 * b + 2 by omega]; exact he.2
  · simp only [eq_false hc, ↓reduceIte]
    exact applyCEs_untouched _ u w fun g hg => by
      rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
      have ⟨hr, hk⟩ := List.mem_filter.mp hj; have := List.mem_range.mp hr
      exact ⟨fun h => hc ⟨by omega, by omega, by omega, by rwa [show b = lo3 + j by omega]⟩,
             fun h => hc ⟨by omega, by omega, by omega, by rwa [show b = lo3 + j by omega]⟩⟩

private theorem deltaS3Pruned_spec_le2 (N lo3 hi3 M nBot nTop A B : Nat) (hhi : 2 * hi3 + 1 ≤ N)
    (hBA : B ≤ A) (hAB2 : A ≤ B + 2) (u : Nat → Bool)
    (hu_ev : ∀ t, 2 * t < N → u (2 * t) = decide (A ≤ t))
    (hu_od : ∀ t, 2 * t + 1 < N → u (2 * t + 1) = decide (B ≤ t)) (w : Nat) (hw : w < N) :
    applyCEs (deltaS3Pruned lo3 hi3 M nBot nTop) u w =
      if A = B + 2 ∧ ¬ (lo3 ≤ B ∧ B < hi3 ∧ keepEvenRank M nBot nTop B = true) then swapAt (A + B) w
      else decide (A + B ≤ w) := by
  rw [applyCEs_deltaS3Pruned_at]; dsimp only
  generalize hb : (w - 1) / 2 = b
  by_cases hc : 1 ≤ w ∧ lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true
  · have h1 := hu_od b (by omega); have h2 := hu_ev (b + 1) (by omega)
    rw [show 2 * (b + 1) = 2 * b + 2 by omega] at h2
    simp only [eq_true hc, ↓reduceIte, h1, h2]
    by_cases hcond : A = B + 2 ∧ ¬ (lo3 ≤ B ∧ B < hi3 ∧ keepEvenRank M nBot nTop B = true)
    · have hne : b ≠ B := fun he => hcond.2 (he ▸ hc.2)
      simp only [eq_true hcond, ↓reduceIte, swapAt]
      by_cases hw1 : w = 2 * b + 1
      · simp only [eq_true hw1, ↓reduceIte, show w ≠ A + B - 1 by omega, show w ≠ A + B by omega]
        exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      · simp only [eq_false hw1, ↓reduceIte, show w ≠ A + B - 1 by omega, show w ≠ A + B by omega]
        exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    · simp only [eq_false hcond, ↓reduceIte]
      by_cases hw1 : w = 2 * b + 1
      · simp only [eq_true hw1, ↓reduceIte]
        exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
      · simp only [eq_false hw1, ↓reduceIte]
        exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  · simp only [eq_false hc, ↓reduceIte]
    by_cases hev : w % 2 = 0
    · rw [show w = 2 * (w / 2) by omega, hu_ev (w / 2) (by omega), show 2 * (w / 2) = w by omega]
      by_cases hcond : A = B + 2 ∧ ¬ (lo3 ≤ B ∧ B < hi3 ∧ keepEvenRank M nBot nTop B = true)
      · simp only [eq_true hcond, ↓reduceIte, swapAt, show w ≠ A + B - 1 by omega]
        by_cases h2 : w = A + B
        · simp only [eq_true h2, ↓reduceIte]; exact decide_eq_false (by omega)
        · simp only [eq_false h2, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
      · simp only [eq_false hcond, ↓reduceIte]
        have : ¬ (A = B + 2 ∧ w = 2 * B + 2) := fun ⟨ha, hw2⟩ => hcond ⟨ha, by
          have : b = B := by omega
          exact fun hk => hc ⟨by omega, this ▸ hk.1, this ▸ hk.2.1, this ▸ hk.2.2⟩⟩
        exact decide_eq_decide.mpr (by omega)
    · rw [show w = 2 * (w / 2) + 1 by omega, hu_od (w / 2) (by omega), show 2 * (w / 2) + 1 = w by omega]
      by_cases hcond : A = B + 2 ∧ ¬ (lo3 ≤ B ∧ B < hi3 ∧ keepEvenRank M nBot nTop B = true)
      · simp only [eq_true hcond, ↓reduceIte, swapAt, show w ≠ A + B by omega]
        by_cases h1 : w = A + B - 1
        · simp only [eq_true h1, ↓reduceIte]; exact decide_eq_true (by omega)
        · simp only [eq_false h1, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
      · simp only [eq_false hcond, ↓reduceIte]
        have : ¬ (A = B + 2 ∧ w = 2 * B + 1) := fun ⟨ha, hw1⟩ => hcond ⟨ha, by
          have : b = B := by omega
          exact fun hk => hc ⟨by omega, this ▸ hk.1, this ▸ hk.2.1, this ▸ hk.2.2⟩⟩
        exact decide_eq_decide.mpr (by omega)

private theorem deltaS3Pruned_spec_gap3 (N lo3 hi3 M nBot nTop B : Nat) (hhi : 2 * hi3 + 1 ≤ N)
    (hlo : lo3 ≤ B) (hlt : B + 1 < hi3)
    (hk0 : keepEvenRank M nBot nTop B = true) (hk1 : keepEvenRank M nBot nTop (B + 1) = true)
    (u : Nat → Bool)
    (hu_ev : ∀ t, 2 * t < N → u (2 * t) = decide (B + 3 ≤ t))
    (hu_od : ∀ t, 2 * t + 1 < N → u (2 * t + 1) = decide (B ≤ t)) (w : Nat) (hw : w < N) :
    applyCEs (deltaS3Pruned lo3 hi3 M nBot nTop) u w = swapAt (2 * B + 3) w := by
  rw [applyCEs_deltaS3Pruned_at]; dsimp only [swapAt]
  generalize hb : (w - 1) / 2 = b
  by_cases hc : 1 ≤ w ∧ lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true
  · have h1 := hu_od b (by omega); have h2 := hu_ev (b + 1) (by omega)
    rw [show 2 * (b + 1) = 2 * b + 2 by omega] at h2
    simp only [eq_true hc, ↓reduceIte, h1, h2]
    by_cases hw1 : w = 2 * b + 1
    · simp only [eq_true hw1, ↓reduceIte, show w ≠ 2 * B + 3 - 1 by omega]
      by_cases h2' : w = 2 * B + 3
      · simp only [eq_true h2', ↓reduceIte]; exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (by omega)))
      · simp only [eq_false h2', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
    · simp only [eq_false hw1, ↓reduceIte, show w ≠ 2 * B + 3 by omega]
      by_cases h1' : w = 2 * B + 3 - 1
      · simp only [eq_true h1', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq, iff_true]; omega)
      · simp only [eq_false h1', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  · simp only [eq_false hc, ↓reduceIte]
    have hne0 : 1 ≤ w → b ≠ B := fun hw1 he => hc ⟨hw1, he ▸ hlo, by omega, he ▸ hk0⟩
    have hne1 : 1 ≤ w → b ≠ B + 1 := fun hw1 he => hc ⟨hw1, by omega, he ▸ hlt, he ▸ hk1⟩
    by_cases hev : w % 2 = 0
    · rw [show w = 2 * (w / 2) by omega, hu_ev (w / 2) (by omega), show 2 * (w / 2) = w by omega]
      have hne' : w ≠ 2 * B + 3 - 1 := fun h => hne0 (by omega) (by omega)
      simp only [hne', show w ≠ 2 * B + 3 by omega, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
    · rw [show w = 2 * (w / 2) + 1 by omega, hu_od (w / 2) (by omega), show 2 * (w / 2) + 1 = w by omega]
      have hne' : w ≠ 2 * B + 3 := fun h => hne1 (by omega) (by omega)
      simp only [show w ≠ 2 * B + 3 - 1 by omega, hne', ↓reduceIte]; exact decide_eq_decide.mpr (by omega)

private theorem deltaS3Pruned_spec_rev1 (N lo3 hi3 M nBot nTop A : Nat) (hhi : 2 * hi3 + 1 ≤ N)
    (u : Nat → Bool)
    (hu_ev : ∀ t, 2 * t < N → u (2 * t) = decide (A ≤ t))
    (hu_od : ∀ t, 2 * t + 1 < N → u (2 * t + 1) = decide (A + 1 ≤ t)) (w : Nat) (hw : w < N) :
    applyCEs (deltaS3Pruned lo3 hi3 M nBot nTop) u w = swapAt (2 * A + 1) w := by
  rw [applyCEs_deltaS3Pruned_at]; dsimp only [swapAt]
  generalize hb : (w - 1) / 2 = b
  by_cases hc : 1 ≤ w ∧ lo3 ≤ b ∧ b < hi3 ∧ keepEvenRank M nBot nTop b = true
  · have h1 := hu_od b (by omega); have h2 := hu_ev (b + 1) (by omega)
    rw [show 2 * (b + 1) = 2 * b + 2 by omega] at h2
    simp only [eq_true hc, ↓reduceIte, h1, h2]
    by_cases hw1 : w = 2 * b + 1
    · simp only [eq_true hw1, ↓reduceIte, show w ≠ 2 * A + 1 - 1 by omega]
      by_cases h2' : w = 2 * A + 1
      · simp only [eq_true h2', ↓reduceIte]; exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false (by omega)))
      · simp only [eq_false h2', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
    · simp only [eq_false hw1, ↓reduceIte, show w ≠ 2 * A + 1 by omega]
      by_cases h1' : w = 2 * A + 1 - 1
      · simp only [eq_true h1', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq, iff_true]; omega)
      · simp only [eq_false h1', ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  · simp only [eq_false hc, ↓reduceIte]
    by_cases hev : w % 2 = 0
    · rw [show w = 2 * (w / 2) by omega, hu_ev (w / 2) (by omega), show 2 * (w / 2) = w by omega]
      by_cases h1' : w = 2 * A + 1 - 1
      · simp only [eq_true h1', ↓reduceIte]; exact decide_eq_true (by omega)
      · simp only [eq_false h1', show w ≠ 2 * A + 1 by omega, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
    · rw [show w = 2 * (w / 2) + 1 by omega, hu_od (w / 2) (by omega), show 2 * (w / 2) + 1 = w by omega]
      by_cases h2' : w = 2 * A + 1
      · simp only [show w ≠ 2 * A + 1 - 1 by omega, eq_true h2', ↓reduceIte]; exact decide_eq_false (by omega)
      · simp only [show w ≠ 2 * A + 1 - 1 by omega, eq_false h2', ↓reduceIte]; exact decide_eq_decide.mpr (by omega)

private theorem deltaS12_mod4 (n lo1 hi1 y0 y1 y2 y3 : Nat) (hn : 3 ≤ n)
    (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1)
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2)
    (h0M : y0 ≤ 2 ^ (n - 2)) (h1M : y1 ≤ 2 ^ (n - 2))
    (hcov1 : y0 = y2 + 2 → lo1 ≤ y2 ∧ y2 < hi1) (hcov2 : y1 = y3 + 2 → lo1 ≤ y3 ∧ y3 < hi1) :
    let u := applyCEs (deltaS1Band lo1 hi1 ++ deltaS2Band lo1 hi1) (mod4Init y0 y1 y2 y3)
    (∀ t, 2 * t < 2 ^ n → u (2 * t) = decide (y0 + y2 ≤ t)) ∧
    (∀ t, 2 * t + 1 < 2 ^ n → u (2 * t + 1) = decide (y1 + y3 ≤ t)) := by
  have h4 := pow2_split_4 n (by omega)
  have hs1 := deltaS1Band_spec (2 ^ (n - 2)) lo1 hi1 y0 y2 hle1 hhi1 h20 h02 h0M
    (mod4Init y0 y1 y2 y3)
    (fun m _ => by unfold mod4Init; simp [show 4 * m % 4 = 0 by omega, show 4 * m / 4 = m by omega])
    (fun m _ => by unfold mod4Init; simp [show (4 * m + 2) % 4 = 2 by omega, show (4 * m + 2) / 4 = m by omega])
  let v1 := applyCEs (deltaS1Band lo1 hi1) (mod4Init y0 y1 y2 y3)
  have hs2 := deltaS2Band_spec (2 ^ (n - 2)) lo1 hi1 y1 y3 (Nat.two_pow_pos _) hle1 hhi1 h31 h13 h1M v1
    (fun m _ => by dsimp only [v1]; rw [hs1.1 _ (by omega)]; unfold mod4Init; simp [show (4 * m + 1) % 4 = 1 by omega, show (4 * m + 1) / 4 = m by omega])
    (fun m _ => by dsimp only [v1]; rw [hs1.1 _ (by omega)]; unfold mod4Init; simp [show (4 * m + 3) % 4 = 3 by omega, show (4 * m + 3) / 4 = m by omega])
  exact ⟨fun t ht => by rw [applyCEs_append, hs2.1 _ (by omega)]; exact hs1.2 hcov1 t (by omega),
         fun t ht => by rw [applyCEs_append]; exact hs2.2 hcov2 t (by omega)⟩

/-- Unified `i0Map`/`i1Map` interleaving: clean vectors and both even/odd single-swap vectors map
    strictly to `mod4Init` threshold profiles! -/
private theorem interleave_to_mod4 (y0 y1 y2 y3 w : Nat) (v f0 f1 : Nat → Bool)
    (hv0 : ∀ x, i0Map x = w → v w = f0 x)
    (hv1 : ∀ x, i1Map x = w → v w = f1 x)
    (hf0 : ∀ x, f0 x = if x % 2 = 0 then decide (y0 ≤ x / 2) else decide (y1 ≤ x / 2))
    (hf1 : ∀ x, f1 x = if x % 2 = 0 then decide (y2 ≤ x / 2) else decide (y3 ≤ x / 2)) :
    v w = mod4Init y0 y1 y2 y3 w := by
  unfold mod4Init; let x := 2 * (w / 4) + w % 2
  by_cases hmod : (w % 4) / 2 = 0
  · rw [hv0 x (by unfold i0Map; omega), hf0 x]
    rcases (show w % 4 = 0 ∨ w % 4 = 1 by omega) with hp | hp <;>
      simp only [hp, show x % 2 = w % 4 % 2 by omega, show x / 2 = w / 4 by omega, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (0 : Nat) % 2 = 0 by rfl]
  · rw [hv1 x (by unfold i1Map; omega), hf1 x]
    rcases (show w % 4 = 2 ∨ w % 4 = 3 by omega) with hp | hp <;>
      simp only [hp, show x % 2 = w % 4 % 2 by omega, show x / 2 = w / 4 by omega, ↓reduceIte,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, show (2 : Nat) % 2 = 0 by rfl, show (3 : Nat) % 2 ≠ 0 by decide]

private theorem decide_col_split (U x : Nat) :
    decide (U ≤ x) = if x % 2 = 0 then decide ((U + 1) / 2 ≤ x / 2) else decide (U / 2 ≤ x / 2) := by
  by_cases h : x % 2 = 0 <;> (simp only [h, ↓reduceIte]; exact decide_eq_decide.mpr (by omega))

private theorem swapAt_even_col_split (J x : Nat) :
    swapAt (4 * J + 2) x = if x % 2 = 0 then decide (2 * J + 2 ≤ x / 2) else decide (2 * J ≤ x / 2) := by
  unfold swapAt
  by_cases h : x % 2 = 0
  · simp only [h, ↓reduceIte, show x ≠ 4 * J + 2 - 1 by omega]
    by_cases h2 : x = 4 * J + 2 <;> simp [h2] <;> omega
  · simp only [h, ↓reduceIte, show x ≠ 4 * J + 2 by omega]
    by_cases h1 : x = 4 * J + 1 <;> simp [h1] <;> omega

private theorem swapAt_odd_col_split (s x : Nat) :
    swapAt (2 * s + 1) x = if x % 2 = 0 then decide (s ≤ x / 2) else decide (s + 1 ≤ x / 2) := by
  unfold swapAt
  by_cases h : x % 2 = 0
  · simp only [h, ↓reduceIte, show x ≠ 2 * s + 1 by omega]
    by_cases h1 : x = 2 * s <;> simp [h1] <;> omega
  · simp only [h, ↓reduceIte, show x ≠ 2 * s + 1 - 1 by omega]
    by_cases h2 : x = 2 * s + 1 <;> simp [h2] <;> omega

/-! ### Section 4: Base Leaf `lv = 2` (`alphaNet n 2 ++ prunedDelta`) -/

private theorem deltaS1Full_quadInit2 (M y0 y2 : Nat) (hM : 2 ≤ M) (hMev : M % 2 = 0)
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h0M : y0 ≤ M) (v : Nat → Bool)
    (hv_ev : ∀ t, t < 2 * M → v (2 * t) = if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2)) :
    (∀ w, w % 2 = 1 → applyCEs (deltaS1Band 0 (M - 1)) v w = v w) ∧
    (∀ t, t < 2 * M → applyCEs (deltaS1Band 0 (M - 1)) v (2 * t) = decide (y0 + y2 ≤ t)) := by
  have hdisj := deltaS1Band_disjoint 0 (M - 1)
  have hmono_gen : ∀ m, ¬ (y0 % 2 = 1 ∧ y2 % 2 = 1 ∧ m = (y0 + y2) / 2 - 1) →
      (if ((2 * m + 1) / 2) % 2 = 0 then decide (y0 ≤ 2 * ((2 * m + 1) / 4) + (2 * m + 1) % 2)
       else decide (y2 ≤ 2 * ((2 * m + 1) / 4) + (2 * m + 1) % 2)) = true →
      (if ((2 * m + 2) / 2) % 2 = 0 then decide (y0 ≤ 2 * ((2 * m + 2) / 4) + (2 * m + 2) % 2)
       else decide (y2 ≤ 2 * ((2 * m + 2) / 4) + (2 * m + 2) % 2)) = true := fun m h hm => by
    by_cases hp : m % 2 = 0
    · simp only [show ((2 * m + 1) / 2) % 2 = 0 by omega, show ((2 * m + 2) / 2) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at hm ⊢; omega
    · simp only [show ((2 * m + 1) / 2) % 2 = 1 by omega, show ((2 * m + 2) / 2) % 2 = 0 by omega, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at hm ⊢; omega
  have heq_gen : ∀ t, ¬ (y0 % 2 = 1 ∧ y2 % 2 = 1 ∧ (t = 2 * ((y0 + y2) / 2 - 1) + 1 ∨ t = 2 * ((y0 + y2) / 2 - 1) + 2)) →
      (if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2)) = decide (y0 + y2 ≤ t) := fun t h => by
    by_cases hp : (t / 2) % 2 = 0 <;> (simp only [hp, ↓reduceIte]; exact decide_eq_decide.mpr (by omega))
  refine ⟨fun w hw => applyCEs_untouched _ _ w fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩, fun t ht => ?_⟩
  by_cases hodd : y0 % 2 = 1 ∧ y2 % 2 = 1
  · let m0 := (y0 + y2) / 2 - 1
    have hmem : (4 * m0 + 2, 4 * m0 + 4) ∈ deltaS1Band 0 (M - 1) :=
      List.mem_map.mpr ⟨m0, List.mem_range.mpr (by omega), by ext <;> omega⟩
    have ha0 : v (4 * m0 + 2) = true := by
      rw [show 4 * m0 + 2 = 2 * (2 * m0 + 1) by omega, hv_ev (2 * m0 + 1) (by omega)]
      by_cases hp : m0 % 2 = 0 <;> simp [show ((2 * m0 + 1) / 2) % 2 = m0 % 2 by omega, hp] <;> omega
    have hb0 : v (4 * m0 + 4) = false := by
      rw [show 4 * m0 + 4 = 2 * (2 * m0 + 2) by omega, hv_ev (2 * m0 + 2) (by omega)]
      by_cases hp : m0 % 2 = 0
      · rw [show ((2 * m0 + 2) / 2) % 2 = 1 by omega]; simp; omega
      · rw [show ((2 * m0 + 2) / 2) % 2 = 0 by omega]; simp; omega
    by_cases ht1 : t = 2 * m0 + 1
    · rw [ht1, show 2 * (2 * m0 + 1) = 4 * m0 + 2 by omega, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).1, ha0, hb0]; simp; omega
    · by_cases ht2 : t = 2 * m0 + 2
      · rw [ht2, show 2 * (2 * m0 + 2) = 4 * m0 + 4 by omega, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).2, ha0, hb0]; simp; omega
      · have hfix : applyCEs (deltaS1Band 0 (M - 1)) v (2 * t) = v (2 * t) := by
          by_cases hin : ∃ m, m < M - 1 ∧ (2 * t = 4 * m + 2 ∨ 2 * t = 4 * m + 4)
          · rcases hin with ⟨m, hm, h1 | h2⟩
            · have hgm : (4 * m + 2, 4 * m + 4) ∈ deltaS1Band 0 (M - 1) := List.mem_map.mpr ⟨m, List.mem_range.mpr hm, by ext <;> omega⟩
              have hm' : v (4 * m + 2) = true → v (4 * m + 4) = true := fun h => by
                rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, hv_ev _ (by omega)] at h
                rw [show 4 * m + 4 = 2 * (2 * m + 2) by omega, hv_ev _ (by omega)]
                exact hmono_gen m (by omega) h
              rw [h1, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).1]; cases h : v _ <;> simp [hm', h]
            · have hgm : (4 * m + 2, 4 * m + 4) ∈ deltaS1Band 0 (M - 1) := List.mem_map.mpr ⟨m, List.mem_range.mpr hm, by ext <;> omega⟩
              have hm' : v (4 * m + 2) = true → v (4 * m + 4) = true := fun h => by
                rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, hv_ev _ (by omega)] at h
                rw [show 4 * m + 4 = 2 * (2 * m + 2) by omega, hv_ev _ (by omega)]
                exact hmono_gen m (by omega) h
              rw [h2, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).2]; cases h : v _ <;> simp [hm', h]
          · exact applyCEs_untouched _ _ _ fun g hg => by
              rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
              exact ⟨fun h => hin ⟨m, List.mem_range.mp hm, Or.inl (by omega)⟩, fun h => hin ⟨m, List.mem_range.mp hm, Or.inr (by omega)⟩⟩
        rw [hfix, hv_ev t ht]; exact heq_gen t (by omega)
  · rw [applyCEs_noop _ _ fun g hg h => by
      rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rw [show 4 * (0 + m) + 2 = 2 * (2 * m + 1) by omega, hv_ev _ (by omega)] at h
      rw [show 4 * (0 + m) + 4 = 2 * (2 * m + 2) by omega, hv_ev _ (by omega)]
      exact hmono_gen m (fun ⟨h1, h2, _⟩ => hodd ⟨h1, h2⟩) h, hv_ev t ht]
    exact heq_gen t (fun ⟨h1, h2, _⟩ => hodd ⟨h1, h2⟩)

private theorem alpha2_prunedDelta_equiv (n lo3 hi3 nBot nTop : Nat) (hn : 4 ≤ n)
    (hlo : 2 ≤ lo3) (hhi : hi3 ≤ 2 ^ (n - 1) - 3) (v : Nat → Bool) :
    applyCEs (alphaNet n 2 ++ prunedDelta n 1 (2 ^ (n - 2) - 2) lo3 hi3 nBot nTop) v =
      applyCEs (deltaS1Band 0 (2 ^ (n - 2) - 1) ++ deltaS2Band 0 (2 ^ (n - 2) - 1) ++
        deltaS3Pruned lo3 hi3 (2 ^ (n - 2)) nBot nTop ++ [(3, 4), (2 ^ n - 5, 2 ^ n - 4)]) v := by
  let M := 2 ^ (n - 2)
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ M := by calc 4 = 2 ^ 2 := by decide
                             _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have mk_band : ∀ c, c = 2 ∨ c = 3 →
      applyCEs ([(c, c + 2), (2 ^ n - 8 + c, 2 ^ n - 6 + c)] ++
        (List.range (M - 2 - 1)).map fun m => (4 * (1 + m) + c, 4 * (1 + m) + c + 2)) =
      applyCEs ((List.range (M - 1)).map fun m => (4 * m + c, 4 * m + c + 2)) := fun c hc => by
    funext u w
    have hdR : DisjointLayer ((List.range (M - 2 - 1)).map fun m => (4 * (1 + m) + c, 4 * (1 + m) + c + 2)) :=
      disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)
    have hd1 : DisjointLayer ([(c, c + 2), (2 ^ n - 8 + c, 2 ^ n - 6 + c)] ++
        (List.range (M - 2 - 1)).map fun m => (4 * (1 + m) + c, 4 * (1 + m) + c + 2)) := by
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (rfl | rfl) | h; omega; omega
        rcases List.mem_map.mp h with ⟨m, _, rfl⟩; omega
      · rw [List.cons_append, List.cons_append, List.nil_append, List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun g hg => ?_, fun g hg => ?_, hdR.2⟩
        · rcases List.mem_cons.mp hg with rfl | h
          · omega
          · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
        · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
    have hd2 : DisjointLayer ((List.range (M - 1)).map fun m => (4 * m + c, 4 * m + c + 2)) :=
      disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)
    refine applyCEs_disjoint_eq _ _ hd1 hd2 (fun g => ⟨fun hg => ?_, fun hg => ?_⟩) u w
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl) | h
      · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · exact List.mem_map.mpr ⟨M - 2, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨1 + m, List.mem_range.mpr (by omega), by ext <;> omega⟩
    · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      by_cases hm0 : m = 0
      · subst hm0; left; left; exact Prod.ext (by omega) (by omega)
      · by_cases hme : m = M - 2
        · subst hme; left; right; exact Prod.ext (by omega) (by omega)
        · right; exact List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by ext <;> omega⟩
  have hs1 : applyCEs ([(2, 4), (2 ^ n - 6, 2 ^ n - 4)] ++ deltaS1Band 1 (M - 2)) = applyCEs (deltaS1Band 0 (M - 1)) := by
    have h := mk_band 2 (Or.inl rfl)
    simpa only [deltaS1Band, Nat.sub_zero, Nat.zero_add, show 2 ^ n - 8 + 2 = 2 ^ n - 6 by omega,
                show 2 ^ n - 6 + 2 = 2 ^ n - 4 by omega] using h
  have hs2 : applyCEs ([(3, 5), (2 ^ n - 5, 2 ^ n - 3)] ++ deltaS2Band 1 (M - 2)) = applyCEs (deltaS2Band 0 (M - 1)) := by
    have h := mk_band 3 (Or.inr rfl)
    simpa only [deltaS2Band, Nat.sub_zero, Nat.zero_add, show 2 ^ n - 8 + 3 = 2 ^ n - 5 by omega,
                show 2 ^ n - 6 + 3 = 2 ^ n - 3 by omega, Nat.add_assoc] using h
  have hα2 : alphaNet n 2 = [(2, 4), (3, 5)] ++ [(3, 4)] ++ [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)] ++ [(2 ^ n - 5, 2 ^ n - 4)] := by
    unfold alphaNet; simp [show (2 : Nat) ^ 2 = 4 by decide, Nat.sub_sub]
  have hc1 := applyCEs_comm_disjoint [(3, 4)] [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)]
    (fun g1 h1 g2 h2 => by simp at h1 h2; subst h1; rcases h2 with rfl | rfl <;> omega)
  have hc2 := applyCEs_comm_disjoint [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] (prunedDelta n 1 (M - 2) lo3 hi3 nBot nTop)
    (fun g1 h1 g2 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, prunedDelta, List.mem_append] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with (h | h) | h
      all_goals rcases List.mem_map.mp h with ⟨m, hm, rfl⟩
      all_goals first | (have := List.mem_range.mp hm; omega) | (have := List.mem_range.mp (List.mem_filter.mp hm).1; omega))
  have hc4 := applyCEs_comm_disjoint [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (deltaS1Band 1 (M - 2))
    (fun g1 h1 g2 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases List.mem_map.mp h2 with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rcases h1 with rfl | rfl <;> omega)
  rw [hα2, show [(2, 4), (3, 5)] ++ [(3, 4)] ++ [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)] ++ [(2 ^ n - 5, 2 ^ n - 4)] ++
      prunedDelta n 1 (M - 2) lo3 hi3 nBot nTop =
      [(2, 4), (3, 5)] ++ ([(3, 4)] ++ [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)]) ++
      ([(2 ^ n - 5, 2 ^ n - 4)] ++ prunedDelta n 1 (M - 2) lo3 hi3 nBot nTop) by simp only [List.append_assoc]]
  rw [applyCEs_append, applyCEs_append, applyCEs_append, hc1, applyCEs_append,
      ← applyCEs_append [(3, 4)] [(2 ^ n - 5, 2 ^ n - 4)],
      show [(3, 4)] ++ [(2 ^ n - 5, 2 ^ n - 4)] = [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] by rfl,
      ← applyCEs_append [(3, 4), (2 ^ n - 5, 2 ^ n - 4)], hc2, applyCEs_append]
  rw [applyCEs_append _ [(3, 4), (2 ^ n - 5, 2 ^ n - 4)]]
  congr 1; unfold prunedDelta; simp only [applyCEs_append]; congr 1
  rw [show applyCEs [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)] (applyCEs [(2, 4), (3, 5)] v) =
        applyCEs [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (applyCEs [(2, 4), (2 ^ n - 6, 2 ^ n - 4)] v) by
        simp only [applyCEs]; rw [applyCE_comm 3 5 (2 ^ n - 6) (2 ^ n - 4) (by omega) (by omega) (by omega) (by omega)],
      ← applyCEs_append [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (deltaS1Band 1 (M - 2)), hc4, applyCEs_append,
      ← applyCEs_append [(2, 4), (2 ^ n - 6, 2 ^ n - 4)], hs1,
      ← applyCEs_append [(3, 5), (2 ^ n - 5, 2 ^ n - 3)], hs2]

/-! ### Section 5: Scale-Invariant Single-Swap Key Lemma (`prunedF2_spec`) -/

private def absDelta (a0 a1 a2 a3 : Nat) : Nat :=
  if a0 + a3 ≥ a1 + a2 then a0 + a3 - (a1 + a2) else a1 + a2 - (a0 + a3)

private def NodePost (n rem a0 a1 a2 a3 : Nat) (v : Nat → Bool) : Prop :=
  let Z := a0 + a1 + a2 + a3
  let d := absDelta a0 a1 a2 a3
  match rem with
  | 0 =>
    (d ≤ 1 → ∀ w, w < 2 ^ n → v w = decide (Z ≤ w)) ∧
    (d = 2 → (∀ w, w < 2 ^ n → v w = decide (Z ≤ w)) ∨
      (Z % 4 = 2 ∧ 6 ≤ Z ∧ Z + 6 ≤ 2 ^ n ∧ ∀ w, w < 2 ^ n → v w = swapAt Z w))
  | k + 1 =>
    (d ≤ 2 ^ (k + 1) → ∀ w, w < 2 ^ n → v w = decide (Z ≤ w)) ∧
    (d = 2 ^ (k + 1) + 1 → (∀ w, w < 2 ^ n → v w = decide (Z ≤ w)) ∨
      (Z % 2 = 1 ∧ 9 ≤ Z ∧ Z + 9 ≤ 2 ^ n ∧ ∀ w, w < 2 ^ n → v w = swapAt Z w))

private def MarginOk (M depth rem : Nat) (isLeft : Bool) (a0 a1 a2 a3 : Nat) : Prop :=
  let s := M - a0
  let Z := a0 + a1 + a2 + a3
  match depth, rem with
  | 0, 0 => True
  | 0, 1 => True
  | 0, k + 2 => 2 ^ (2 * k + 1) + 2 ^ k ≤ a3 ∧ 2 ^ (2 * k + 1) + 2 ^ k ≤ s ∧ 3 ≤ absDelta a0 a1 a2 a3
  | _ + 1, 0 => True
  | 1, 1 =>
    (if isLeft then 2 else 1) ≤ a3 ∧ (if isLeft then 1 else 2) ≤ s ∧
    (isLeft = false → a3 = 1 → Z = 6 → a1 = 1 ∧ a2 = 1) ∧
    (isLeft = true → s = 1 → Z + 6 = 4 * M → M - a1 = 1 ∧ M - a2 = 1)
  | d + 2, 1 =>
    2 ^ (d + 1) + (if isLeft then 1 else 0) ≤ a3 ∧
    2 ^ (d + 1) + (if isLeft then 0 else 1) ≤ s
  | d + 1, k + 2 =>
    2 ^ (d + 2 * k + 2) + 2 ^ k ≤ a3 ∧
    2 ^ (d + 2 * k + 2) + 2 ^ k ≤ s

private theorem keepEvenRank_of_margin (M nBot nTop Z B : Nat)
    (hlo : 4 * nBot + 4 ≤ Z) (hhi : Z + 4 * nTop + 4 ≤ 4 * M) :
    (Z = 2 * B + 2 → keepEvenRank M nBot nTop B = true) ∧
    (Z = 2 * B + 3 → keepEvenRank M nBot nTop B = true ∧ keepEvenRank M nBot nTop (B + 1) = true) := by
  unfold keepEvenRank; refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩ <;> exact decide_eq_true (by omega)

private theorem margin_dropBounds (M depth k : Nat) (isLeft : Bool) (a0 a1 a2 a3 : Nat)
    (hge2 : 2 ≤ depth ∨ 1 ≤ k) (hm : MarginOk M depth (k + 1) isLeft a0 a1 a2 a3) :
    (dropBounds depth isLeft).1 + 1 ≤ a3 ∨ depth = 0 := by
  cases depth with
  | zero => exact Or.inr rfl
  | succ d =>
    left; cases k with
    | zero =>
      cases d with
      | zero => omega
      | succ d' => have := Nat.two_pow_pos (d' + 1); simp only [MarginOk, dropBounds] at hm ⊢; cases isLeft <;> simp at hm ⊢ <;> omega
    | succ k' =>
      simp only [MarginOk] at hm
      have h1 : 2 ^ d ≤ 2 ^ (d + 2 * k' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ k' := Nat.two_pow_pos k'
      cases d with
      | zero => simp only [dropBounds]; omega
      | succ d' => have := Nat.two_pow_pos (d' + 1); simp only [dropBounds]; cases isLeft <;> simp <;> omega

private theorem margin_dropBounds_hi (M depth k : Nat) (isLeft : Bool) (a0 a1 a2 a3 : Nat)
    (hge2 : 2 ≤ depth ∨ 1 ≤ k) (hm : MarginOk M depth (k + 1) isLeft a0 a1 a2 a3) :
    (dropBounds depth isLeft).2 + 1 ≤ M - a0 ∨ depth = 0 := by
  cases depth with
  | zero => exact Or.inr rfl
  | succ d =>
    left; cases k with
    | zero =>
      cases d with
      | zero => omega
      | succ d' => have := Nat.two_pow_pos (d' + 1); simp only [MarginOk, dropBounds] at hm ⊢; cases isLeft <;> simp at hm ⊢ <;> omega
    | succ k' =>
      simp only [MarginOk] at hm
      have h1 : 2 ^ d ≤ 2 ^ (d + 2 * k' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ k' := Nat.two_pow_pos k'
      cases d with
      | zero => simp only [dropBounds]; omega
      | succ d' => have := Nat.two_pow_pos (d' + 1); simp only [dropBounds]; cases isLeft <;> simp <;> omega

private theorem absDelta_dual (M a0 a1 a2 a3 : Nat)
    (h0 : a0 ≤ M) (h1 : a1 ≤ M) (h2 : a2 ≤ M) (h3 : a3 ≤ M) :
    absDelta (M - a3) (M - a2) (M - a1) (M - a0) = absDelta a0 a1 a2 a3 := by
  unfold absDelta; split <;> split <;> omega

private theorem margin_step (M depth rem : Nat) (isLeft : Bool) (a0 a1 a2 a3 : Nat)
    (hMev : M % 2 = 0) (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0) (h0M : a0 ≤ M)
    (hm : MarginOk M depth rem isLeft a0 a1 a2 a3) :
    MarginOk (M / 2) (depth + 1) (rem - 1) true ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2) ∧
    MarginOk (M / 2) (depth + 1) (rem - 1) false (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) := by
  have hsL : M / 2 - (a0 + 1) / 2 = (M - a0) / 2 := by omega
  have hsR : M / 2 - a0 / 2 = (M - a0 + 1) / 2 := by omega
  cases rem with
  | zero => exact ⟨trivial, trivial⟩
  | succ r =>
    cases r with
    | zero => exact ⟨trivial, trivial⟩
    | succ k =>
      cases depth with
      | zero =>
        simp only [MarginOk] at hm
        cases k with
        | zero =>
          simp only [Nat.add_sub_cancel, MarginOk, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, hsL, hsR]
          refine ⟨⟨by omega, by omega, by simp, fun _ hs hsum => ?_⟩,
                  ⟨by omega, by omega, fun _ ha3 hsum => ?_, by simp⟩⟩
          · have : M / 2 - (a1 + 1) / 2 = (M - a1) / 2 := by omega
            have : M / 2 - (a2 + 1) / 2 = (M - a2) / 2 := by omega
            have : M / 2 - (a3 + 1) / 2 = (M - a3) / 2 := by omega
            unfold absDelta at hm; split at hm <;> omega
          · unfold absDelta at hm; split at hm <;> omega
        | succ k' =>
          simp only [Nat.add_sub_cancel, MarginOk, hsL, hsR]
          have h1 : 2 ^ (2 * (k' + 1) + 1) = 2 * 2 ^ (0 + 2 * k' + 2) := by rw [show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; simp
          have h2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      | succ d =>
        simp only [MarginOk] at hm
        cases k with
        | zero =>
          simp only [Nat.add_sub_cancel, MarginOk, ↓reduceIte, Bool.false_eq_true, hsL, hsR]
          rw [show d + 2 * 0 + 2 = d + 2 by omega, show (2 : Nat) ^ 0 = 1 by rfl] at hm
          have h1 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        | succ k' =>
          simp only [Nat.add_sub_cancel, MarginOk, hsL, hsR]
          have h1 : 2 ^ (d + 2 * (k' + 1) + 2) = 2 * 2 ^ (d + 1 + 2 * k' + 2) := by
            rw [show d + 2 * (k' + 1) + 2 = (d + 1 + 2 * k' + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have h2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem absDelta_split (a0 a1 a2 a3 : Nat) :
    let u0 := (a0 + 1) / 2; let u1 := (a1 + 1) / 2; let u2 := (a2 + 1) / 2; let u3 := (a3 + 1) / 2
    let w0 := a0 / 2; let w1 := a1 / 2; let w2 := a2 / 2; let w3 := a3 / 2
    let U := u0 + u1 + u2 + u3; let V := w0 + w1 + w2 + w3
    let d := absDelta a0 a1 a2 a3; let du := absDelta u0 u1 u2 u3; let dw := absDelta w0 w1 w2 w3
    (du + dw = d ∨ du = dw + d ∨ dw = du + d) ∧
    (du ≤ dw + 2 ∧ dw ≤ du + 2) ∧
    (2 * du ≤ d + 2 ∧ 2 * dw ≤ d + 2) ∧
    ((du = dw + 2 ∨ dw = du + 2) → U = V + 2) ∧
    ((du = dw + 1 ∨ dw = du + 1) → U = V + 1 ∨ U = V + 3) ∧
    (U % 2 = 1 → V % 2 = 1 → (U + V) % 4 = 2 → 2 ≤ d) := by
  have haux : ∀ (w0 w1 w2 w3 r0 r1 r2 r3 : Nat), r0 ≤ 1 → r1 ≤ 1 → r2 ≤ 1 → r3 ≤ 1 →
      let u0 := w0 + r0; let u1 := w1 + r1; let u2 := w2 + r2; let u3 := w3 + r3
      let U := u0 + u1 + u2 + u3; let V := w0 + w1 + w2 + w3
      let d := absDelta (2 * w0 + r0) (2 * w1 + r1) (2 * w2 + r2) (2 * w3 + r3)
      let du := absDelta u0 u1 u2 u3; let dw := absDelta w0 w1 w2 w3
      (du + dw = d ∨ du = dw + d ∨ dw = du + d) ∧
      (du ≤ dw + 2 ∧ dw ≤ du + 2) ∧
      (2 * du ≤ d + 2 ∧ 2 * dw ≤ d + 2) ∧
      ((du = dw + 2 ∨ dw = du + 2) → U = V + 2) ∧
      ((du = dw + 1 ∨ dw = du + 1) → U = V + 1 ∨ U = V + 3) ∧
      (U % 2 = 1 → V % 2 = 1 → (U + V) % 4 = 2 → 2 ≤ d) := by
    intro w0 w1 w2 w3 r0 r1 r2 r3 hr0 hr1 hr2 hr3
    have habs : ∀ x0 x1 x2 x3 : Nat, (absDelta x0 x1 x2 x3 : Int) = Int.natAbs ((x0 : Int) + x3 - (x1 + x2)) := fun x0 x1 x2 x3 => by
      unfold absDelta; split <;> omega
    dsimp only
    have h0 := habs (2 * w0 + r0) (2 * w1 + r1) (2 * w2 + r2) (2 * w3 + r3)
    have h1 := habs (w0 + r0) (w1 + r1) (w2 + r2) (w3 + r3)
    have h2 := habs w0 w1 w2 w3
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => by omega, fun _ => by omega, fun _ _ _ => by omega⟩
  have h := haux (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) (a0 % 2) (a1 % 2) (a2 % 2) (a3 % 2)
    (by omega) (by omega) (by omega) (by omega)
  have e0 : 2 * (a0 / 2) + a0 % 2 = a0 := by omega
  have e1 : 2 * (a1 / 2) + a1 % 2 = a1 := by omega
  have e2 : 2 * (a2 / 2) + a2 % 2 = a2 := by omega
  have e3 : 2 * (a3 / 2) + a3 % 2 = a3 := by omega
  have u0 : a0 / 2 + a0 % 2 = (a0 + 1) / 2 := by omega
  have u1 : a1 / 2 + a1 % 2 = (a1 + 1) / 2 := by omega
  have u2 : a2 / 2 + a2 % 2 = (a2 + 1) / 2 := by omega
  have u3 : a3 / 2 + a3 % 2 = (a3 + 1) / 2 := by omega
  simpa only [e0, e1, e2, e3, u0, u1, u2, u3] using h

private theorem alphaStepL_props (M H z0 z1 z2 z3 : Nat) (hM : 4 ≤ M) (hH : 4 ≤ H)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ M) (hspan : z0 ≤ z3 + H)
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    let (a0, a1, a2, a3) := alphaStepL z0 z1 z2 z3
    a3 ≤ a2 ∧ a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 ≤ M ∧ a0 ≤ a3 + H ∧
    a0 ≤ a1 + a2 + 1 ∧ M - a3 ≤ (M - a1) + (M - a2) + 1 ∧
    ¬ (a1 = 1 ∧ a2 = 1) ∧ a0 + a1 + a2 + a3 = z0 + z1 + z2 + z3 ∧
    absDelta a0 a1 a2 a3 ≤ absDelta z0 z1 z2 z3 ∧
    ((z3 = 0 → z1 + z2 ≤ z0 + 1) ∧ (1 < z3 → z0 ≤ z1 + z2) →
      (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) ∧
    ((M - z0 = 0 → (M - z1) + (M - z2) ≤ (M - z3) + 1) ∧ (1 < M - z0 → M - z3 ≤ (M - z1) + (M - z2)) →
      (M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧ (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2))) := by
  unfold alphaStepL absDelta
  by_cases h11 : z1 = 1 ∧ z2 = 1
  · rcases h11 with ⟨rfl, rfl⟩
    by_cases hz0 : z0 = 1
    · subst hz0; simp only [and_self, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by split <;> split <;> omega, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
    · simp only [and_self, hz0, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by split <;> split <;> omega, fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · simp only [eq_false h11, ↓reduceIte]
    exact ⟨h32, h21, h10, h0M, hspan, h9, h10b, not_false, trivial, Nat.le_refl _, id, id⟩

private theorem split_uv_lo (a0 a1 a2 a3 : Nat) (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0)
    (h9 : a0 ≤ a1 + a2 + 1) (hnoL : ¬ (a1 = 1 ∧ a2 = 1)) :
    let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
    let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
    (U + V ≤ 6 → U ≤ V + 2) ∧ (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧
    (((a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) →
      (((a3 + 1) / 2 = 0 → (a1 + 1) / 2 + (a2 + 1) / 2 ≤ (a0 + 1) / 2 + 1) ∧
       (1 < (a3 + 1) / 2 → (a0 + 1) / 2 ≤ (a1 + 1) / 2 + (a2 + 1) / 2) ∧
       (U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1)))) := by
  have haux : ∀ (q0 q1 q2 q3 r0 r1 r2 r3 : Nat), r0 ≤ 1 → r1 ≤ 1 → r2 ≤ 1 → r3 ≤ 1 →
      2 * q3 + r3 ≤ 2 * q2 + r2 → 2 * q2 + r2 ≤ 2 * q1 + r1 → 2 * q1 + r1 ≤ 2 * q0 + r0 →
      2 * q0 + r0 ≤ 2 * q1 + r1 + (2 * q2 + r2) + 1 → ¬ (2 * q1 + r1 = 1 ∧ 2 * q2 + r2 = 1) →
      let U := (q0 + r0) + (q1 + r1) + (q2 + r2) + (q3 + r3)
      let V := q0 + q1 + q2 + q3
      (U + V ≤ 6 → U ≤ V + 2) ∧ (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧
      (((2 * q3 + r3 = 0 → 2 * q1 + r1 + (2 * q2 + r2) ≤ 2 * q0 + r0 + 1) ∧
        (1 < 2 * q3 + r3 → 2 * q0 + r0 ≤ 2 * q1 + r1 + (2 * q2 + r2))) →
        (q3 + r3 = 0 → q1 + r1 + (q2 + r2) ≤ q0 + r0 + 1) ∧
        (1 < q3 + r3 → q0 + r0 ≤ q1 + r1 + (q2 + r2)) ∧
        (U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1))) := by
    intro q0 q1 q2 q3 r0 r1 r2 r3 hr0 hr1 hr2 hr3 h32' h21' h10' h9' hnoL'
    have hnoL'' : 2 * q1 + r1 ≠ 1 ∨ 2 * q2 + r2 ≠ 1 := by
      by_cases h1 : 2 * q1 + r1 = 1; exact Or.inr fun h2 => hnoL' ⟨h1, h2⟩; exact Or.inl h1
    have hq32 : q3 ≤ q2 := by omega
    have hq21 : q2 ≤ q1 := by omega
    have hq10 : q1 ≤ q0 := by omega
    refine ⟨fun h6 => by rcases hnoL'' with h | h <;> omega, fun h4 ⟨hUo, hVo⟩ => ?_,
      fun ⟨hL1, hL2⟩ => ⟨fun _ => by have := hL1 (by omega); omega, fun _ => by have := hL2 (by omega); omega, fun h6 ⟨hUo, hVo⟩ => ?_⟩⟩
    · have hq : q0 = 1 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
        clear h32' h21' h10' h9' hnoL' hnoL''; exact ⟨by omega, by omega, by omega, by omega⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
      rcases hnoL'' with h' | h' <;> omega
    · have hqr : (q0 + q1 + q2 + q3 = 3 ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0) ∨
                 (q0 + q1 + q2 + q3 = 1 ∧ r0 = 1 ∧ r1 = 1 ∧ r2 = 1 ∧ r3 = 1) := by
        clear h32' h21' h10' h9' hnoL' hnoL'' hL1 hL2 hq32 hq21 hq10; omega
      rcases hqr with ⟨_, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl⟩
      · have := hL1 (by omega); omega
      · have hq : q0 = 1 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by clear h32' h21' h10' h9' hnoL' hnoL'' hL1 hL2; exact ⟨by omega, by omega, by omega, by omega⟩
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hq; exact hnoL' ⟨rfl, rfl⟩
  have h := haux (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) (a0 % 2) (a1 % 2) (a2 % 2) (a3 % 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e0 : 2 * (a0 / 2) + a0 % 2 = a0 := by omega
  have e1 : 2 * (a1 / 2) + a1 % 2 = a1 := by omega
  have e2 : 2 * (a2 / 2) + a2 % 2 = a2 := by omega
  have e3 : 2 * (a3 / 2) + a3 % 2 = a3 := by omega
  have u0 : a0 / 2 + a0 % 2 = (a0 + 1) / 2 := by omega
  have u1 : a1 / 2 + a1 % 2 = (a1 + 1) / 2 := by omega
  have u2 : a2 / 2 + a2 % 2 = (a2 + 1) / 2 := by omega
  have u3 : a3 / 2 + a3 % 2 = (a3 + 1) / 2 := by omega
  simpa only [e0, e1, e2, e3, u0, u1, u2, u3] using h

private theorem split_uv_lo_f2n (a0 a1 a2 a3 : Nat) (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0)
    (h9 : a0 ≤ a1 + a2 + 1) :
    let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
    let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
    U % 2 = 1 → V % 2 = 1 → 2 < U + V := by
  dsimp only; intro hU hV
  refine Nat.lt_of_not_le fun hle => ?_
  have hsum : a0 + a1 + a2 + a3 ≤ 2 := by clear hU hV; omega
  have ha3 : a3 = 0 := by clear hU hV; omega
  subst ha3
  rcases (show a0 = 0 ∨ a0 = 1 ∨ a0 = 2 by clear hU hV; omega) with rfl | rfl | rfl <;>
    rcases (show a1 = 0 ∨ a1 = 1 by clear hU hV; omega) with rfl | rfl <;>
    rcases (show a2 = 0 ∨ a2 = 1 by clear hU hV; omega) with rfl | rfl <;>
    omega

private theorem prunedDelta_valid (n lo1 hi1 lo3 hi3 nBot nTop : Nat) (hn : 3 ≤ n)
    (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n) :
    ∀ g ∈ prunedDelta n lo1 hi1 lo3 hi3 nBot nTop, g.1 < g.2 ∧ g.2 < 2 ^ n := by
  have h4 := pow2_split_4 n (by omega)
  intro g hg; unfold prunedDelta at hg; simp only [List.mem_append] at hg
  rcases hg with (h | h) | h
  · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
  · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
  · rcases List.mem_map.mp h with ⟨j, hj, rfl⟩; have := List.mem_range.mp (List.mem_filter.mp hj).1; omega

private theorem prunedF2_valid (lv n depth : Nat) (useL useH isLeft : Bool)
    (hlv : 2 ≤ lv) (hn : lv + 2 ≤ n) :
    ∀ g ∈ prunedF2 n lv useL useH depth isLeft, g.1 < g.2 ∧ g.2 < 2 ^ n := by
  induction lv generalizing n depth useL useH isLeft with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
      have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                         _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2r : 4 ≤ 2 ^ (j + 2) := by calc 4 = 2 ^ 2 := by decide
                                            _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4r : 4 * 2 ^ (j + 2) ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hn; rwa [Nat.pow_add, Nat.mul_comm] at this
      have hα : ∀ g ∈ alphaNet n (j + 2), g.1 < g.2 ∧ g.2 < 2 ^ n := fun g hg => by
        unfold alphaNet at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      cases j with
      | zero =>
        simp only [prunedF2, List.mem_append]; intro g hg
        rcases hg with h | h
        · exact hα g h
        · exact prunedDelta_valid n _ _ _ _ _ _ (by omega) (by omega) (by cases useH <;> simp <;> omega) g h
      | succ j' =>
        have hi0 := ih (n - 1) (depth + 1) useL false true (by omega) (by omega)
        have hi1 := ih (n - 1) (depth + 1) false useH false (by omega) (by omega)
        cases useL <;> cases useH <;> (simp only [prunedF2, List.mem_append]; intro g hg)
        · rcases hg with (h | h) | h
          · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := hi0 p hp; unfold i0Map; omega
          · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := hi1 p hp; unfold i1Map; omega
          · exact prunedDelta_valid n _ _ _ _ _ _ (by omega) (by omega) (by omega) g h
        all_goals rcases hg with ((h | h) | h) | h
        all_goals first
          | exact hα g h
          | (rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := hi0 p hp; unfold i0Map; omega)
          | (rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := hi1 p hp; unfold i1Map; omega)
          | exact prunedDelta_valid n _ _ _ _ _ _ (by omega) (by omega) (by simp only [↓reduceIte, Bool.false_eq_true]; omega) g h

/-- Leaf case `lv = 2` (`depth ≥ 2`) of the scale-invariant single-swap Key Lemma. -/
private theorem prunedF2_leaf_spec (n depth rem : Nat) (useL useH isLeft : Bool)
    (hn : 4 ≤ n) (hd : 2 ≤ depth) (y0 y1 y2 y3 : Nat)
    (h32 : y3 ≤ y2) (h21 : y2 ≤ y1) (h10 : y1 ≤ y0) (h0M : y0 ≤ 2 ^ (n - 2)) (hspan : y0 ≤ y3 + 2)
    (h9 : y0 ≤ y1 + y2 + 1) (h10b : 2 ^ (n - 2) - y3 ≤ (2 ^ (n - 2) - y1) + (2 ^ (n - 2) - y2) + 1)
    (hm : MarginOk (2 ^ (n - 2)) depth rem isLeft y0 y1 y2 y3) :
    NodePost n rem y0 y1 y2 y3 (applyCEs (prunedF2 n 2 useL useH depth isLeft) (quadInit 2 y0 y1 y2 y3)) := by
  let M := 2 ^ (n - 2); let lo3 := if useL then 3 else 2; let hi3 := 2 * M - if useH then 4 else 3
  let nb := (dropBounds depth isLeft).1; let nt := (dropBounds depth isLeft).2
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ M := by calc 4 = 2 ^ 2 := by decide
                             _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hMev : M % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
  have hq_ev : ∀ t, t < 2 * M → quadInit 2 y0 y1 y2 y3 (2 * t) =
      if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2) := fun t _ => by
    unfold quadInit quadOf posOf
    rw [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 - 1) = 2 by decide,
        show 2 * t / 4 = t / 2 by omega, show 2 * t % 2 = 0 by omega, show 2 * 4 = 8 by decide,
        show 2 * t / 8 = t / 4 by omega, show 2 * t % 4 / 2 = t % 2 by omega, Nat.add_zero]
    rcases (show (t / 2) % 2 = 0 ∨ (t / 2) % 2 = 1 by omega) with h | h <;>
      simp only [h, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show 1 * 2 = 2 by rfl, show 0 * 2 = 0 by rfl,
                 show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, Nat.mul_comm]
  have hs1 := deltaS1Full_quadInit2 M y0 y2 (by omega) hMev (by omega) (by omega) h0M (quadInit 2 y0 y1 y2 y3) hq_ev
  let v1 := applyCEs (deltaS1Band 0 (M - 1)) (quadInit 2 y0 y1 y2 y3)
  have hs2_od : ∀ t, t < 2 * M → applyCEs (deltaS2Band 0 (M - 1)) v1 (2 * t + 1) = decide (y1 + y3 ≤ t) := fun t ht => by
    let Ld := dualNet (4 * M) (deltaS1Band 0 (M - 1))
    have hdm : ∀ g, g ∈ deltaS2Band 0 (M - 1) ↔ g ∈ Ld := fun g => ⟨fun hg => by
      rcases List.mem_map.mp hg with ⟨m, hm', rfl⟩; have := List.mem_range.mp hm'
      exact List.mem_map.mpr ⟨(4 * (M - 2 - m) + 2, 4 * (M - 2 - m) + 4),
        List.mem_map.mpr ⟨M - 2 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩, by ext <;> omega⟩,
      fun hg => by
        rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨m, hm', rfl⟩
        have := List.mem_range.mp hm'; exact List.mem_map.mpr ⟨M - 2 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩⟩
    have hdd : DisjointLayer Ld := by
      unfold Ld dualNet deltaS1Band; rw [List.map_map]
      exact disjointLayer_range_map (M - 1 - 0)
        (fun m => (4 * M - 1 - (4 * (0 + m) + 4), 4 * M - 1 - (4 * (0 + m) + 2)))
        (fun _ _ => by omega) (fun _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩)
    have hsv : ∀ g ∈ deltaS1Band 0 (M - 1), g.1 < g.2 ∧ g.2 < 4 * M := fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, hm', rfl⟩; have := List.mem_range.mp hm'; omega
    have hdv := deltaS1Full_quadInit2 M (M - y3) (M - y1) (by omega) hMev (by omega) (by omega) (by omega) (dualVec (4 * M) v1)
      fun s hs => by
        unfold dualVec; rw [show 4 * M - 1 - 2 * s = 2 * (2 * M - 1 - s) + 1 by omega]
        dsimp only [v1]; rw [hs1.1 _ (by omega), show 2 * (2 * M - 1 - s) + 1 = 2 ^ n - 1 - 2 * s by omega]
        have hq := dualVec_quadInit n 2 y0 y1 y2 y3 (by omega) (by omega) h0M (by omega) (by omega) (by omega) (2 * s) (by omega)
        unfold dualVec at hq; rw [hq]; unfold quadInit quadOf posOf
        rw [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 - 1) = 2 by decide,
            show 2 * s / 4 = s / 2 by omega, show 2 * s % 2 = 0 by omega, show 2 * 4 = 8 by decide,
            show 2 * s / 8 = s / 4 by omega, show 2 * s % 4 / 2 = s % 2 by omega, Nat.add_zero]
        rcases (show (s / 2) % 2 = 0 ∨ (s / 2) % 2 = 1 by omega) with h | h <;>
          simp only [h, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show 1 * 2 = 2 by rfl, show 0 * 2 = 0 by rfl,
                     show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, Nat.mul_comm] <;> rfl
    rw [applyCEs_disjoint_eq _ _ (deltaS2Band_disjoint 0 (M - 1)) hdd hdm v1 (2 * t + 1),
        ← applyCEs_congr (4 * M) Ld (dualVec (4 * M) (dualVec (4 * M) v1)) v1
            (fun g hg => by rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hsv p hp; exact ⟨by omega, by omega⟩)
            (dualVec_invol (4 * M) v1) (2 * t + 1) (by omega),
        applyCEs_dual (4 * M) _ hsv _ (2 * t + 1) (by omega)]
    change (!applyCEs _ _ (4 * M - 1 - (2 * t + 1))) = _
    rw [show 4 * M - 1 - (2 * t + 1) = 2 * (2 * M - 1 - t) by omega, hdv.2 (2 * M - 1 - t) (by omega)]
    exact Bool.eq_iff_iff.mpr (by simp; omega)
  let u := applyCEs (deltaS1Band 0 (M - 1) ++ deltaS2Band 0 (M - 1) ++ deltaS3Pruned lo3 hi3 M nb nt) (quadInit 2 y0 y1 y2 y3)
  have hu : ∀ w, w < 2 ^ n → u w =
      if y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true)
      then swapAt (y0 + y1 + y2 + y3) w else decide (y0 + y1 + y2 + y3 ≤ w) := fun w hw => by
    dsimp only [u]; rw [applyCEs_append]
    have hsp := deltaS3Pruned_spec_le2 (2 ^ n) lo3 hi3 M nb nt (y0 + y2) (y1 + y3)
      (by cases useH <;> simp [hi3] <;> omega) (by omega) (by omega)
      (applyCEs (deltaS2Band 0 (M - 1)) v1)
      (fun t ht => by rw [applyCEs_untouched _ v1 _ (fun g hg => by rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; omega)]; exact hs1.2 t (by omega))
      (fun t ht => hs2_od t (by omega)) w hw
    rw [show y0 + y2 + (y1 + y3) = y0 + y1 + y2 + y3 by omega] at hsp
    rw [applyCEs_append]; exact hsp
  have heq_out : ∀ w, applyCEs (prunedF2 n 2 useL useH depth isLeft) (quadInit 2 y0 y1 y2 y3) w =
      applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] u w := fun w => by
    simp only [prunedF2]; rw [alpha2_prunedDelta_equiv n lo3 hi3 nb nt hn
      (by cases useL <;> simp [lo3]) (by cases useH <;> simp [hi3] <;> omega), applyCEs_append]
  have hclean_u : (¬ (y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true))) →
      ∀ w, w < 2 ^ n → applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] u w = decide (y0 + y1 + y2 + y3 ≤ w) := fun hno w hw => by
    rw [applyCEs_noop _ u fun g hg h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> (rw [hu _ (by omega)] at h; rw [hu _ (by omega)]; simp only [eq_false hno, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega),
      hu w hw]; simp only [eq_false hno, ↓reduceIte]
  have hfix_edges : y0 + y2 = y1 + y3 + 2 → (y1 + y3) % 2 = 1 →
      ∀ w, w < 2 ^ n → applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] u w = decide (y0 + y1 + y2 + y3 ≤ w) := fun hgap hodd w hw => by
    have hk : keepEvenRank M nb nt (y1 + y3) = true := decide_eq_true (Or.inl hodd)
    by_cases h1 : y1 + y3 = 1
    · have hc : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true) :=
        ⟨hgap, fun h => by cases useL <;> simp [lo3] at h <;> omega⟩
      have h34 : ∀ x, x < 2 ^ n → applyCE 3 4 u x = decide (4 ≤ x) := fun x hx => by
        unfold applyCE; by_cases hx3 : x = 3
        · subst hx3; simp [hu 3 (by omega), hu 4 (by omega), hc, swapAt, show y0 + y1 + y2 + y3 = 4 by omega]
        · by_cases hx4 : x = 4
          · subst hx4; simp [hu 3 (by omega), hu 4 (by omega), hc, swapAt, show y0 + y1 + y2 + y3 = 4 by omega]
          · simp only [hx3, hx4, ↓reduceIte, hu x hx, eq_true hc, swapAt, show y0 + y1 + y2 + y3 = 4 by omega, show (4 : Nat) - 1 = 3 by rfl]
      simp only [applyCEs]; rw [applyCE_noop _ _ _ (fun h => by rw [h34 _ (by omega)] at h; rw [h34 _ (by omega)]; simp only [decide_eq_true_eq] at h ⊢; omega), h34 w hw]
      exact decide_eq_decide.mpr (by omega)
    · by_cases h2' : y1 + y3 = 2 * M - 3
      · have hc : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true) :=
          ⟨hgap, fun h => by cases useH <;> simp [hi3] at h <;> omega⟩
        simp only [applyCEs]
        rw [applyCE_noop 3 4 u fun h => by
          rw [hu 3 (by omega)] at h; rw [hu 4 (by omega)]
          simp only [eq_true hc, ↓reduceIte, swapAt, show y0 + y1 + y2 + y3 = 4 * M - 4 by omega,
            show (3 : Nat) ≠ 4 * M - 4 - 1 by omega, show (3 : Nat) ≠ 4 * M - 4 by omega,
            show (4 : Nat) ≠ 4 * M - 4 - 1 by omega, show (4 : Nat) ≠ 4 * M - 4 by omega, decide_eq_true_eq] at h ⊢; omega]
        unfold applyCE
        by_cases hw1 : w = 2 ^ n - 5
        · subst hw1; simp only [↓reduceIte, show 2 ^ n - 5 = 4 * M - 5 by omega, show 2 ^ n - 4 = 4 * M - 4 by omega,
            hu (4 * M - 5) (by omega), hu (4 * M - 4) (by omega), eq_true hc, swapAt, show y0 + y1 + y2 + y3 = 4 * M - 4 by omega,
            show 4 * M - 4 - 1 = 4 * M - 5 by omega, show 4 * M - 4 ≠ 4 * M - 5 by omega, Bool.and_false]
          exact (decide_eq_false (by omega)).symm
        · by_cases hw2 : w = 2 ^ n - 4
          · subst hw2; simp only [↓reduceIte, show 2 ^ n - 5 = 4 * M - 5 by omega, show 2 ^ n - 4 = 4 * M - 4 by omega,
              hu (4 * M - 5) (by omega), hu (4 * M - 4) (by omega), eq_true hc, swapAt, show y0 + y1 + y2 + y3 = 4 * M - 4 by omega,
              show 4 * M - 4 - 1 = 4 * M - 5 by omega, show 4 * M - 4 ≠ 4 * M - 5 by omega, Bool.true_or]
            exact (decide_eq_true (by omega)).symm
          · simp only [hw1, hw2, ↓reduceIte, hu w hw, eq_true hc, swapAt, show y0 + y1 + y2 + y3 = 4 * M - 4 by omega,
              show w ≠ 4 * M - 4 - 1 by omega, show w ≠ 4 * M - 4 by omega]
      · exact hclean_u (fun ⟨_, hnot⟩ => hnot ⟨by cases useL <;> simp [lo3] <;> omega, by cases useH <;> simp [hi3] <;> omega, hk⟩) w hw
  clear hs1 hs2_od hq_ev
  cases rem with
  | zero =>
    refine ⟨fun hd1 w hw => ?_, fun hd2 => ?_⟩
    · rw [heq_out w]
      by_cases hgap : y0 + y2 = y1 + y3 + 2
      · exact hfix_edges hgap (by unfold absDelta at hd1; split at hd1 <;> omega) w hw
      · exact hclean_u (fun h => hgap h.1) w hw
    · by_cases hgap : y0 + y2 = y1 + y3 + 2
      · by_cases hodd : (y1 + y3) % 2 = 1
        · exact Or.inl fun w hw => by rw [heq_out w]; exact hfix_edges hgap hodd w hw
        · by_cases hin : lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true
          · exact Or.inl fun w hw => by rw [heq_out w]; exact hclean_u (fun h => h.2 hin) w hw
          · have hcond : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank M nb nt (y1 + y3) = true) := ⟨hgap, hin⟩
            have hzb : (y0 + y1 + y2 + y3) % 4 = 2 ∧ 6 ≤ y0 + y1 + y2 + y3 ∧ y0 + y1 + y2 + y3 + 6 ≤ 2 ^ n := by
              clear hu heq_out hclean_u hfix_edges hin hcond hm; omega
            refine Or.inr ⟨hzb.1, hzb.2.1, hzb.2.2, fun w hw => ?_⟩
            rw [heq_out w, applyCEs_noop _ u fun g hg h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> (
                rw [hu _ (by omega)] at h; rw [hu _ (by omega)]
                simp only [eq_true hcond, ↓reduceIte, swapAt] at h ⊢
                split at h
                · omega
                · split at h
                  · cases h
                  · simp only [decide_eq_true_eq] at h
                    split
                    · rfl
                    · split
                      · omega
                      · exact decide_eq_true (by omega)),
              hu w hw]
            simp only [eq_true hcond, ↓reduceIte]
      · exact Or.inl fun w hw => by rw [heq_out w]; exact hclean_u (fun h => hgap h.1) w hw
  | succ k =>
    have hlo : nb + 1 ≤ y3 := (margin_dropBounds M depth k isLeft y0 y1 y2 y3 (Or.inl hd) hm).resolve_right (by omega)
    have hhi' : nt + 1 ≤ M - y0 := (margin_dropBounds_hi M depth k isLeft y0 y1 y2 y3 (Or.inl hd) hm).resolve_right (by omega)
    have hnb1 : 1 ≤ nb ∧ 1 ≤ nt := by
      cases depth with | zero => omega | succ d => cases d with | zero => omega | succ d' =>
        have : 2 ≤ 2 ^ (d' + 1) := Nat.le_self_pow (by omega) 2
        dsimp only [nb, nt, dropBounds]; cases isLeft <;> simp <;> omega
    have hall : ∀ w, w < 2 ^ n → applyCEs (prunedF2 n 2 useL useH depth isLeft) (quadInit 2 y0 y1 y2 y3) w =
        decide (y0 + y1 + y2 + y3 ≤ w) := fun w hw => by
      rw [heq_out w]
      refine hclean_u (fun ⟨hgap, hnot⟩ => by
        clear u v1 hu heq_out hclean_u hfix_edges hm
        exact hnot ⟨by dsimp only [lo3]; cases useL <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega,
          by dsimp only [hi3]; cases useH <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega,
          (keepEvenRank_of_margin M nb nt (y0 + y1 + y2 + y3) (y1 + y3) (by omega) (by omega)).1 (by omega)⟩) w hw
    exact ⟨fun _ => hall, fun _ => Or.inl hall⟩

private theorem half_sum_dual (M a0 a1 a2 a3 : Nat) (hMev : M % 2 = 0)
    (h0 : a0 ≤ M) (h1 : a1 ≤ M) (h2 : a2 ≤ M) (h3 : a3 ≤ M) :
    (M - a3 + 1) / 2 + (M - a2 + 1) / 2 + (M - a1 + 1) / 2 + (M - a0 + 1) / 2 =
      2 * M - (a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2) ∧
    (M - a3) / 2 + (M - a2) / 2 + (M - a1) / 2 + (M - a0) / 2 =
      2 * M - ((a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2) := by
  have d0 : (M - a0 + 1) / 2 + a0 / 2 = M / 2 ∧ (M - a0) / 2 + (a0 + 1) / 2 = M / 2 := by omega
  have d1 : (M - a1 + 1) / 2 + a1 / 2 = M / 2 ∧ (M - a1) / 2 + (a1 + 1) / 2 = M / 2 := by omega
  have d2 : (M - a2 + 1) / 2 + a2 / 2 = M / 2 ∧ (M - a2) / 2 + (a2 + 1) / 2 = M / 2 := by omega
  have d3 : (M - a3 + 1) / 2 + a3 / 2 = M / 2 ∧ (M - a3) / 2 + (a3 + 1) / 2 = M / 2 := by omega
  generalize (M - a0 + 1) / 2 = x0, (M - a1 + 1) / 2 = x1, (M - a2 + 1) / 2 = x2, (M - a3 + 1) / 2 = x3,
    (M - a0) / 2 = y0, (M - a1) / 2 = y1, (M - a2) / 2 = y2, (M - a3) / 2 = y3,
    (a0 + 1) / 2 = u0, (a1 + 1) / 2 = u1, (a2 + 1) / 2 = u2, (a3 + 1) / 2 = u3,
    a0 / 2 = w0, a1 / 2 = w1, a2 / 2 = w2, a3 / 2 = w3 at d0 d1 d2 d3 ⊢
  omega

private theorem half_sum_add (M a0 a1 a2 a3 : Nat) (hMev : M % 2 = 0)
    (h0 : a0 ≤ M) (h1 : a1 ≤ M) (h2 : a2 ≤ M) (h3 : a3 ≤ M) :
    let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
    let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
    U + V = a0 + a1 + a2 + a3 ∧ V ≤ U ∧ U ≤ V + 4 ∧ U ≤ 2 * M := by
  have s0 : (a0 + 1) / 2 + a0 / 2 = a0 ∧ a0 / 2 ≤ (a0 + 1) / 2 ∧ (a0 + 1) / 2 ≤ a0 / 2 + 1 ∧ 2 * ((a0 + 1) / 2) ≤ M := by omega
  have s1 : (a1 + 1) / 2 + a1 / 2 = a1 ∧ a1 / 2 ≤ (a1 + 1) / 2 ∧ (a1 + 1) / 2 ≤ a1 / 2 + 1 ∧ 2 * ((a1 + 1) / 2) ≤ M := by omega
  have s2 : (a2 + 1) / 2 + a2 / 2 = a2 ∧ a2 / 2 ≤ (a2 + 1) / 2 ∧ (a2 + 1) / 2 ≤ a2 / 2 + 1 ∧ 2 * ((a2 + 1) / 2) ≤ M := by omega
  have s3 : (a3 + 1) / 2 + a3 / 2 = a3 ∧ a3 / 2 ≤ (a3 + 1) / 2 ∧ (a3 + 1) / 2 ≤ a3 / 2 + 1 ∧ 2 * ((a3 + 1) / 2) ≤ M := by omega
  dsimp only
  generalize (a0 + 1) / 2 = u0, a0 / 2 = w0, (a1 + 1) / 2 = u1, a1 / 2 = w1,
    (a2 + 1) / 2 = u2, a2 / 2 = w2, (a3 + 1) / 2 = u3, a3 / 2 = w3 at s0 s1 s2 s3 ⊢
  omega

private theorem comb_run_le2 (n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 : Nat) (v f0 f1 : Nat → Bool)
    (hn3 : 3 ≤ n) (h4 : 4 * 2 ^ (n - 2) = 2 ^ n) (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (h0 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i0Map x) = f0 x) (h1 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i1Map x) = f1 x)
    (hf0 : ∀ x, f0 x = if x % 2 = 0 then decide (y0 ≤ x / 2) else decide (y1 ≤ x / 2))
    (hf1 : ∀ x, f1 x = if x % 2 = 0 then decide (y2 ≤ x / 2) else decide (y3 ≤ x / 2))
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2) (hy0 : y0 ≤ 2 ^ (n - 2)) (hy1 : y1 ≤ 2 ^ (n - 2))
    (hba : y1 + y3 ≤ y0 + y2) (hab : y0 + y2 ≤ y1 + y3 + 2)
    (hc1 : y0 = y2 + 2 → lo1 ≤ y2 ∧ y2 < hi1) (hc2 : y1 = y3 + 2 → lo1 ≤ y3 ∧ y3 < hi1)
    (w : Nat) (hw : w < 2 ^ n) :
    applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v w =
      if y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3 ∧ keepEvenRank (2 ^ (n - 2)) nBot nTop (y1 + y3) = true)
      then swapAt (y0 + y1 + y2 + y3) w else decide (y0 + y1 + y2 + y3 ≤ w) := by
  have hdb : ∀ g ∈ prunedDelta n lo1 hi1 lo3 hi3 nBot nTop, g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    let h := prunedDelta_valid n lo1 hi1 lo3 hi3 nBot nTop hn3 hhi1 hhi3 g hg; ⟨Nat.lt_trans h.1 h.2, h.2⟩
  have hsum : y0 + y2 + (y1 + y3) = y0 + y1 + y2 + y3 := by omega
  have h12 := deltaS12_mod4 n lo1 hi1 y0 y1 y2 y3 hn3 hle1 hhi1 h20 h02 h31 h13 hy0 hy1 hc1 hc2
  rw [applyCEs_congr (2 ^ n) _ v (mod4Init y0 y1 y2 y3) hdb (fun t ht =>
    interleave_to_mod4 y0 y1 y2 y3 t v f0 f1 (fun x hx => by rw [← hx]; exact h0 x (by unfold i0Map at hx; omega))
      (fun x hx => by rw [← hx]; exact h1 x (by unfold i1Map at hx; omega)) hf0 hf1) w hw]
  unfold prunedDelta; rw [applyCEs_append]
  simpa only [hsum] using
    deltaS3Pruned_spec_le2 (2 ^ n) lo3 hi3 (2 ^ (n - 2)) nBot nTop (y0 + y2) (y1 + y3) hhi3 hba hab _ h12.1 h12.2 w hw

private theorem comb_run_gap3 (n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 B Z : Nat) (v f0 f1 : Nat → Bool)
    (hn3 : 3 ≤ n) (h4 : 4 * 2 ^ (n - 2) = 2 ^ n) (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (hZB : Z = 2 * B + 3) (hA : y0 + y2 = B + 3) (hB : y1 + y3 = B) (hloB : lo3 ≤ B) (hhiB : B + 1 < hi3)
    (hk0 : keepEvenRank (2 ^ (n - 2)) nBot nTop B = true) (hk1 : keepEvenRank (2 ^ (n - 2)) nBot nTop (B + 1) = true)
    (h0 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i0Map x) = f0 x) (h1 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i1Map x) = f1 x)
    (hf0 : ∀ x, f0 x = if x % 2 = 0 then decide (y0 ≤ x / 2) else decide (y1 ≤ x / 2))
    (hf1 : ∀ x, f1 x = if x % 2 = 0 then decide (y2 ≤ x / 2) else decide (y3 ≤ x / 2))
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2) (hy0 : y0 ≤ 2 ^ (n - 2)) (hy1 : y1 ≤ 2 ^ (n - 2))
    (hc1 : y0 = y2 + 2 → lo1 ≤ y2 ∧ y2 < hi1) (hc2 : y1 = y3 + 2 → lo1 ≤ y3 ∧ y3 < hi1)
    (w : Nat) (hw : w < 2 ^ n) :
    applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v w = swapAt Z w := by
  have hdb : ∀ g ∈ prunedDelta n lo1 hi1 lo3 hi3 nBot nTop, g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    let h := prunedDelta_valid n lo1 hi1 lo3 hi3 nBot nTop hn3 hhi1 hhi3 g hg; ⟨Nat.lt_trans h.1 h.2, h.2⟩
  have h12 := deltaS12_mod4 n lo1 hi1 y0 y1 y2 y3 hn3 hle1 hhi1 h20 h02 h31 h13 hy0 hy1 hc1 hc2
  rw [applyCEs_congr (2 ^ n) _ v (mod4Init y0 y1 y2 y3) hdb (fun t ht =>
    interleave_to_mod4 y0 y1 y2 y3 t v f0 f1 (fun x hx => by rw [← hx]; exact h0 x (by unfold i0Map at hx; omega))
      (fun x hx => by rw [← hx]; exact h1 x (by unfold i1Map at hx; omega)) hf0 hf1) w hw]
  unfold prunedDelta; rw [applyCEs_append, hZB]
  exact deltaS3Pruned_spec_gap3 (2 ^ n) lo3 hi3 (2 ^ (n - 2)) nBot nTop B hhi3 hloB hhiB hk0 hk1 _
    (by simpa only [hA] using h12.1) (by simpa only [hB] using h12.2) w hw

private theorem comb_run_rev1 (n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 A Z : Nat) (v f0 f1 : Nat → Bool)
    (hn3 : 3 ≤ n) (h4 : 4 * 2 ^ (n - 2) = 2 ^ n) (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (hZA : Z = 2 * A + 1) (hA : y0 + y2 = A) (hB : y1 + y3 = A + 1)
    (h0 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i0Map x) = f0 x) (h1 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i1Map x) = f1 x)
    (hf0 : ∀ x, f0 x = if x % 2 = 0 then decide (y0 ≤ x / 2) else decide (y1 ≤ x / 2))
    (hf1 : ∀ x, f1 x = if x % 2 = 0 then decide (y2 ≤ x / 2) else decide (y3 ≤ x / 2))
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2) (hy0 : y0 ≤ 2 ^ (n - 2)) (hy1 : y1 ≤ 2 ^ (n - 2))
    (hc1 : y0 = y2 + 2 → lo1 ≤ y2 ∧ y2 < hi1) (hc2 : y1 = y3 + 2 → lo1 ≤ y3 ∧ y3 < hi1)
    (w : Nat) (hw : w < 2 ^ n) :
    applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v w = swapAt Z w := by
  have hdb : ∀ g ∈ prunedDelta n lo1 hi1 lo3 hi3 nBot nTop, g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    let h := prunedDelta_valid n lo1 hi1 lo3 hi3 nBot nTop hn3 hhi1 hhi3 g hg; ⟨Nat.lt_trans h.1 h.2, h.2⟩
  have h12 := deltaS12_mod4 n lo1 hi1 y0 y1 y2 y3 hn3 hle1 hhi1 h20 h02 h31 h13 hy0 hy1 hc1 hc2
  rw [applyCEs_congr (2 ^ n) _ v (mod4Init y0 y1 y2 y3) hdb (fun t ht =>
    interleave_to_mod4 y0 y1 y2 y3 t v f0 f1 (fun x hx => by rw [← hx]; exact h0 x (by unfold i0Map at hx; omega))
      (fun x hx => by rw [← hx]; exact h1 x (by unfold i1Map at hx; omega)) hf0 hf1) w hw]
  unfold prunedDelta; rw [applyCEs_append, hZA]
  exact deltaS3Pruned_spec_rev1 (2 ^ n) lo3 hi3 (2 ^ (n - 2)) nBot nTop A hhi3 _
    (by simpa only [hA] using h12.1) (by simpa only [hB] using h12.2) w hw

private theorem comb_both_clean (n lo1 hi1 lo3 hi3 nBot nTop U V Z : Nat) (v : Nat → Bool)
    (hn3 : 3 ≤ n) (h4 : 4 * 2 ^ (n - 2) = 2 ^ n) (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (hZ : U + V = Z) (hVU : V ≤ U) (hUV4 : U ≤ V + 4) (hUM : U ≤ 2 * 2 ^ (n - 2))
    (hc1 : (U + 1) / 2 = (V + 1) / 2 + 2 → lo1 ≤ (V + 1) / 2 ∧ (V + 1) / 2 < hi1)
    (hc2 : U / 2 = V / 2 + 2 → lo1 ≤ V / 2 ∧ V / 2 < hi1)
    (hc3 : U % 2 = 1 → V % 2 = 1 → lo3 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < hi3)
    (h0 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i0Map x) = decide (U ≤ x))
    (h1 : ∀ x, x < 2 * 2 ^ (n - 2) → v (i1Map x) = decide (V ≤ x))
    (w : Nat) (hw : w < 2 ^ n) :
    applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v w =
      if U % 2 = 1 ∧ V % 2 = 1 ∧ keepEvenRank (2 ^ (n - 2)) nBot nTop (U / 2 + V / 2) = false
      then swapAt Z w else decide (Z ≤ w) := by
  have hr := comb_run_le2 n lo1 hi1 lo3 hi3 nBot nTop ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) v
    (fun x => decide (U ≤ x)) (fun x => decide (V ≤ x)) hn3 h4 hle1 hhi1 hhi3
    h0 h1 (decide_col_split U) (decide_col_split V) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hc1 hc2 w hw
  rw [hr, show (U + 1) / 2 + U / 2 + (V + 1) / 2 + V / 2 = Z by omega]
  by_cases ho : U % 2 = 1 ∧ V % 2 = 1
  · have ⟨hlo, hhi⟩ := hc3 ho.1 ho.2
    have hplus : (U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2 := by omega
    cases hke : keepEvenRank (2 ^ (n - 2)) nBot nTop (U / 2 + V / 2) <;>
      simp only [hplus, hlo, hhi, ho.1, ho.2, and_self, and_false,
                 Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ↓reduceIte]
  · have hne : (U + 1) / 2 + (V + 1) / 2 ≠ U / 2 + V / 2 + 2 := by omega
    have hno : ¬ (U % 2 = 1 ∧ V % 2 = 1 ∧ keepEvenRank (2 ^ (n - 2)) nBot nTop (U / 2 + V / 2) = false) :=
      fun h => ho ⟨h.1, h.2.1⟩
    simp only [hne, false_and, eq_false hno, ↓reduceIte]

private theorem half_sum_dual_odd (M u v : Nat) (hu : u ≤ 2 * M) (hv : v ≤ 2 * M)
    (huo : u % 2 = 1) (hvo : v % 2 = 1) : (2 * M - v) % 2 = 1 ∧ (2 * M - u) % 2 = 1 := by omega

set_option hygiene false in
local macro "comega" : tactic =>
  `(tactic| (
    (try clear hv0); (try clear hv1); (try clear hkeep_def); (try clear hkd); (try clear hkc); (try clear hcov3);
    (try clear hboth_clean); (try clear hclean_all); (try clear hrl2); (try clear hrg3); (try clear hrr1);
    (try clear hsw); (try clear hs_odd); (try clear hs_e1); (try clear hs_e2);
    omega))

/-- Core combine step across `deltaS1Band ++ deltaS2Band ++ deltaS3Pruned` for `lv ≥ 3`. -/
private theorem combine_prunedDelta (n rem lo1 hi1 lo3 hi3 nBot nTop a0 a1 a2 a3 : Nat) (hn : 6 ≤ n)
    (hlo1 : lo1 = 0 ∨ lo1 = 1) (hhi1 : hi1 = 2 ^ (n - 2) - 1 ∨ hi1 = 2 ^ (n - 2) - 2)
    (hlo3 : lo3 = 1 ∨ lo3 = 2 ∨ lo3 = 3)
    (hhi3 : hi3 = 2 * 2 ^ (n - 2) - 2 ∨ hi3 = 2 * 2 ^ (n - 2) - 3 ∨ hi3 = 2 * 2 ^ (n - 2) - 4)
    (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0) (h0M : a0 ≤ 2 ^ (n - 2))
    (hcov12 : let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
              let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
              (((U + 1) / 2 = (V + 1) / 2 + 2 → lo1 ≤ (V + 1) / 2 ∧ (V + 1) / 2 < hi1) ∧
               (U / 2 = V / 2 + 2 → lo1 ≤ V / 2 ∧ V / 2 < hi1)) ∧
              (U % 2 = 1 → V % 2 = 1 → lo3 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < hi3))
    (hkeep_clean : 1 ≤ rem →
      ∀ U V, U = (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 →
        V = a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2 → U % 2 = 1 → V % 2 = 1 →
        keepEvenRank (2 ^ (n - 2)) nBot nTop (U / 2 + V / 2) = true)
    (hkeep_def : rem = 1 →
      let Z := a0 + a1 + a2 + a3
      (∀ B, Z = 2 * B + 2 → 4 ≤ B → B + 6 ≤ 2 * 2 ^ (n - 2) → keepEvenRank (2 ^ (n - 2)) nBot nTop B = true) ∧
      (absDelta a0 a1 a2 a3 = 3 → ∀ B, Z = 2 * B + 3 →
        keepEvenRank (2 ^ (n - 2)) nBot nTop B = true ∧ keepEvenRank (2 ^ (n - 2)) nBot nTop (B + 1) = true))
    (v : Nat → Bool)
    (hv0 : NodePost (n - 1) (rem - 1) ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2) (fun x => v (i0Map x)))
    (hv1 : NodePost (n - 1) (rem - 1) (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) (fun x => v (i1Map x))) :
    NodePost n rem a0 a1 a2 a3 (applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v) := by
  have hhn3 : 3 ≤ n := Nat.le_trans (by decide) hn
  have h4 : 4 * 2 ^ (n - 2) = 2 ^ n := pow2_split_4 n (Nat.le_trans (by decide) hn)
  have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := two_pow_pred_mul n (Nat.le_trans (by decide) hn)
  have h2m : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hM4 : 4 ≤ n - 2 := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hM : 16 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hM4
  have hMev : 2 ^ (n - 2) % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega); clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hle1 : lo1 ≤ hi1 := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hhi1' : hi1 ≤ 2 ^ (n - 2) - 1 := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hhi3' : 2 * hi3 + 1 ≤ 2 ^ n := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hlo1_b : lo1 ≤ 1 := by rcases hlo1 with rfl | rfl <;> decide
  have hhi1_b : 2 ^ (n - 2) - 2 ≤ hi1 := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  have hlo3_b : 1 ≤ lo3 ∧ lo3 ≤ 3 := by rcases hlo3 with rfl | rfl | rfl <;> decide
  have hhi3_b : 2 * 2 ^ (n - 2) - 4 ≤ hi3 ∧ hi3 ≤ 2 * 2 ^ (n - 2) - 2 := by clear v hv0 hv1 hcov12 hkeep_clean hkeep_def; omega
  clear hlo1 hhi1 hlo3 hhi3
  have ha := half_sum_add (2 ^ (n - 2)) a0 a1 a2 a3 hMev h0M (Nat.le_trans h10 h0M) (Nat.le_trans h21 (Nat.le_trans h10 h0M)) (Nat.le_trans h32 (Nat.le_trans h21 (Nat.le_trans h10 h0M)))
  have hs := absDelta_split a0 a1 a2 a3
  dsimp only at ha hs hcov12
  have hkc : 1 ≤ rem → ((a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2) % 2 = 1 →
      (a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2) % 2 = 1 →
      keepEvenRank (2 ^ (n - 2)) nBot nTop (((a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2) / 2 + (a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2) / 2) = true :=
    fun hr hUo hVo => hkeep_clean hr _ _ rfl rfl hUo hVo
  clear hkeep_clean h32 h21 h10 h0M
  dsimp only [NodePost] at hv0 hv1 ⊢
  generalize (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 = U at ha hs hkc hcov12 hv0
  generalize a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2 = V at ha hs hkc hcov12 hv1
  generalize a0 + a1 + a2 + a3 = Z at ha hkeep_def ⊢
  generalize absDelta ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2) = du at hs hv0
  generalize absDelta (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) = dw at hs hv1
  generalize absDelta a0 a1 a2 a3 = d at hs hkeep_def ⊢
  clear a0 a1 a2 a3
  rcases hs with ⟨hs_tri, hs_diff, hs_half, hs_e2, hs_e1, hs_odd⟩
  have hZ := ha.1; have hUV := ha.2; clear ha
  have hboth_clean := comb_both_clean n lo1 hi1 lo3 hi3 nBot nTop U V Z v hhn3 h4 hle1 hhi1' hhi3' hZ hUV.1 hUV.2.1 hUV.2.2 hcov12.1.1 hcov12.1.2 hcov12.2
  have hrl2 := fun y0 y1 y2 y3 f0 f1 => comb_run_le2 n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 v f0 f1 hhn3 h4 hle1 hhi1' hhi3'
  have hrg3 := fun y0 y1 y2 y3 B Z f0 f1 => comb_run_gap3 n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 B Z v f0 f1 hhn3 h4 hle1 hhi1' hhi3'
  have hrr1 := fun y0 y1 y2 y3 A Z f0 f1 => comb_run_rev1 n lo1 hi1 lo3 hi3 nBot nTop y0 y1 y2 y3 A Z v f0 f1 hhn3 h4 hle1 hhi1' hhi3'
  revert hboth_clean hrl2 hrg3 hrr1
  generalize applyCEs (prunedDelta n lo1 hi1 lo3 hi3 nBot nTop) v = out
  intro hboth_clean hrl2 hrg3 hrr1
  have hcov3 := hcov12.2; clear hcov12
  have hU_ge := hUV.1; have hU_le := hUV.2.1; have hU_M := hUV.2.2; clear hUV
  rw [h2m] at hv0 hv1
  let M := 2 ^ (n - 2)
  cases rem with
  | zero =>
    simp only [Nat.zero_sub] at hv0 hv1 ⊢
    refine ⟨fun hd1 w hw => ?_, fun hd2 => ?_⟩
    · rw [hboth_clean (hv0.1 (by comega)) (hv1.1 (by comega)) w hw]
      split
      · rename_i hc; have := hs_odd hc.1 hc.2.1; unfold keepEvenRank at hc; simp only [decide_eq_false_iff_not, not_or] at hc; comega
      · rfl
    · by_cases hdu2 : du = 2
      · have h1 := hv1.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inl (by comega))
        rcases hv0.2 hdu2 with h0 | ⟨hmod, hlo, hhi, hsw⟩
        · exact Or.inl fun w hw => by
            rw [hboth_clean h0 h1 w hw]; split
            · rename_i hc; unfold keepEvenRank at hc; simp only [decide_eq_false_iff_not, not_or] at hc; comega
            · rfl
        · let J := U / 4
          have hU4 : U = 4 * J + 2 ∧ V = 4 * J ∧ 1 ≤ J ∧ 2 * J + 4 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
          have hr : ∀ w, w < 2 ^ n → out w =
              if keepEvenRank M nBot nTop (4 * J) = false then swapAt Z w else decide (Z ≤ w) := fun w hw => by
            rw [hrl2 (2 * J + 2) (2 * J) (2 * J) (2 * J) (swapAt (4 * J + 2)) (fun x => decide (4 * J ≤ x))
              (fun x hx => by rw [← hU4.1]; exact hsw x hx) (fun x hx => by rw [← hU4.2.1]; exact h1 x hx)
              (swapAt_even_col_split J) (by intro x; simpa only [show (4 * J + 1) / 2 = 2 * J by comega, show 4 * J / 2 = 2 * J by comega] using decide_col_split (4 * J) x)
              (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
              (fun _ => by comega) (fun _ => by comega) w hw]
            rw [show 2 * J + 2 * J = 4 * J by comega, show 2 * J + 2 + 2 * J + 2 * J + 2 * J = Z by comega]
            cases hke : keepEvenRank M nBot nTop (4 * J) <;>
              simp only [show 2 * J + 2 + 2 * J = 4 * J + 2 by comega, show lo3 ≤ 4 * J by comega, show 4 * J < hi3 by comega,
                         and_true, and_false, Bool.false_eq_true, Bool.true_eq_false,
                         not_false_eq_true, not_true_eq_false, ↓reduceIte]
          cases hke : keepEvenRank M nBot nTop (4 * J)
          · exact Or.inr ⟨by comega, by comega, by comega, fun w hw => by rw [hr w hw, hke]; rfl⟩
          · exact Or.inl fun w hw => by rw [hr w hw, hke]; rfl
      · by_cases hdw2 : dw = 2
        · have h0 := hv0.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inr (by comega))
          rcases hv1.2 hdw2 with h1 | ⟨hmod, hlo, hhi, hsw⟩
          · exact Or.inl fun w hw => by
              rw [hboth_clean h0 h1 w hw]; split
              · rename_i hc; unfold keepEvenRank at hc; simp only [decide_eq_false_iff_not, not_or] at hc; comega
              · rfl
          · let K := V / 4
            have hV4 : V = 4 * K + 2 ∧ U = 4 * K + 4 ∧ 1 ≤ K ∧ 2 * K + 4 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
            have hr : ∀ w, w < 2 ^ n → out w =
                if keepEvenRank M nBot nTop (4 * K + 2) = false then swapAt Z w else decide (Z ≤ w) := fun w hw => by
              rw [hrl2 (2 * K + 2) (2 * K + 2) (2 * K + 2) (2 * K) (fun x => decide (4 * K + 4 ≤ x)) (swapAt (4 * K + 2))
                (fun x hx => by rw [← hV4.2.1]; exact h0 x hx) (fun x hx => by rw [← hV4.1]; exact hsw x hx)
                (by intro x; simpa only [show (4 * K + 5) / 2 = 2 * K + 2 by comega, show (4 * K + 4) / 2 = 2 * K + 2 by comega] using decide_col_split (4 * K + 4) x) (swapAt_even_col_split K)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
                (fun _ => by comega) (fun _ => by comega) w hw]
              rw [show 2 * K + 2 + 2 * K = 4 * K + 2 by comega, show 2 * K + 2 + (2 * K + 2) + (2 * K + 2) + 2 * K = Z by comega]
              cases hke : keepEvenRank M nBot nTop (4 * K + 2) <;>
                simp only [show 2 * K + 2 + (2 * K + 2) = 4 * K + 2 + 2 by comega, show lo3 ≤ 4 * K + 2 by comega, show 4 * K + 2 < hi3 by comega,
                           true_and, and_true, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ↓reduceIte]
            cases hke : keepEvenRank M nBot nTop (4 * K + 2)
            · exact Or.inr ⟨by comega, by comega, by comega, fun w hw => by rw [hr w hw, hke]; rfl⟩
            · exact Or.inl fun w hw => by rw [hr w hw, hke]; rfl
        · have h0 := hv0.1 (by comega); have h1 := hv1.1 (by comega)
          by_cases hke : U % 2 = 1 ∧ V % 2 = 1 ∧ keepEvenRank M nBot nTop (U / 2 + V / 2) = false
          · have hc := hcov3 hke.1 hke.2.1
            have hkf := hke.2.2; unfold keepEvenRank at hkf; simp only [decide_eq_false_iff_not, not_or] at hkf
            exact Or.inr ⟨by comega, by comega, by comega, fun w hw => by
              rw [hboth_clean h0 h1 w hw]
              split
              · rfl
              · exact absurd hke ‹_›⟩
          · exact Or.inl fun w hw => by
              rw [hboth_clean h0 h1 w hw]
              split
              · exact absurd ‹_› hke
              · rfl
  | succ k =>
    have hclean_all : (∀ x, x < 2 * M → v (i0Map x) = decide (U ≤ x)) →
        (∀ x, x < 2 * M → v (i1Map x) = decide (V ≤ x)) →
        ∀ w, w < 2 ^ n → out w = decide (Z ≤ w) := fun h0 h1 w hw => by
      rw [hboth_clean h0 h1 w hw]; split
      · rename_i hc; have := hkc (Nat.succ_pos k) hc.1 hc.2.1; rw [this] at hc; cases hc.2.2
      · rfl
    cases k with
    | zero =>
      simp only [Nat.add_sub_cancel] at hv0 hv1 ⊢
      have hkd := hkeep_def rfl
      refine ⟨fun hd2 w hw => ?_, fun hd3 => ?_⟩
      · by_cases hdu2 : du = 2
        · have h1 := hv1.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inl (by comega))
          rcases hv0.2 hdu2 with h0 | ⟨hmod, hlo, hhi, hsw⟩
          · exact hclean_all h0 h1 w hw
          · let J := U / 4
            have hJ : U = 4 * J + 2 ∧ V = 4 * J ∧ 1 ≤ J ∧ 2 * J + 4 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
            rw [hrl2 (2 * J + 2) (2 * J) (2 * J) (2 * J) (swapAt (4 * J + 2)) (fun x => decide (4 * J ≤ x))
              (fun x hx => by rw [← hJ.1]; exact hsw x hx) (fun x hx => by rw [← hJ.2.1]; exact h1 x hx)
              (swapAt_even_col_split J) (by intro x; simpa only [show (4 * J + 1) / 2 = 2 * J by comega, show 4 * J / 2 = 2 * J by comega] using decide_col_split (4 * J) x)
              (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
              (fun _ => by comega) (fun _ => by comega) w hw]
            simp only [show 2 * J + 2 * J = 4 * J by comega, hkd.1 (4 * J) (by comega) (by comega) (by comega),
                       show lo3 ≤ 4 * J by comega, show 4 * J < hi3 by comega, and_self, not_true_eq_false, and_false, ↓reduceIte,
                       show 2 * J + 2 + 2 * J + 2 * J + 2 * J = Z by comega]
        · by_cases hdw2 : dw = 2
          · have h0 := hv0.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inr (by comega))
            rcases hv1.2 hdw2 with h1 | ⟨hmod, hlo, hhi, hsw⟩
            · exact hclean_all h0 h1 w hw
            · let K := V / 4
              have hK : V = 4 * K + 2 ∧ U = 4 * K + 4 ∧ 1 ≤ K ∧ 2 * K + 4 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
              rw [hrl2 (2 * K + 2) (2 * K + 2) (2 * K + 2) (2 * K) (fun x => decide (4 * K + 4 ≤ x)) (swapAt (4 * K + 2))
                (fun x hx => by rw [← hK.2.1]; exact h0 x hx) (fun x hx => by rw [← hK.1]; exact hsw x hx)
                (by intro x; simpa only [show (4 * K + 5) / 2 = 2 * K + 2 by comega, show (4 * K + 4) / 2 = 2 * K + 2 by comega] using decide_col_split (4 * K + 4) x) (swapAt_even_col_split K)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
                (fun _ => by comega) (fun _ => by comega) w hw]
              simp only [show 2 * K + 2 + 2 * K = 4 * K + 2 by comega, hkd.1 (4 * K + 2) (by comega) (by comega) (by comega),
                         show lo3 ≤ 4 * K + 2 by comega, show 4 * K + 2 < hi3 by comega, and_self, not_true_eq_false, and_false, ↓reduceIte,
                         show 2 * K + 2 + (2 * K + 2) + (2 * K + 2) + 2 * K = Z by comega]
          · exact hclean_all (hv0.1 (by comega)) (hv1.1 (by comega)) w hw
      · by_cases hdu2 : du = 2
        · have h1 := hv1.1 (by comega); have hUV13 := hs_e1 (Or.inl (by comega))
          rcases hv0.2 hdu2 with h0 | ⟨hmod, hlo, hhi, hsw⟩
          · exact Or.inl (hclean_all h0 h1)
          · let J := U / 4
            have hJ : U = 4 * J + 2 ∧ 1 ≤ J ∧ 2 * J + 4 ≤ M := ⟨by comega, by comega, by comega⟩
            right; refine ⟨by comega, by comega, by comega, fun w hw => ?_⟩
            rcases hUV13 with h1' | h3'
            · have ⟨hk0, hk1⟩ := hkd.2 hd3 (4 * J) (by comega)
              exact hrg3 (2 * J + 2) (2 * J) (2 * J + 1) (2 * J) (4 * J) Z
                (swapAt (4 * J + 2)) (fun x => decide (4 * J + 1 ≤ x))
                (by comega) (by comega) (by comega) (by comega) (by comega) hk0 hk1
                (fun x hx => by rw [← hJ.1]; exact hsw x hx) (fun x hx => by rw [show 4 * J + 1 = V by comega]; exact h1 x hx)
                (swapAt_even_col_split J) (by intro x; simpa only [show (4 * J + 2) / 2 = 2 * J + 1 by comega, show (4 * J + 1) / 2 = 2 * J by comega] using decide_col_split (4 * J + 1) x)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
            · have ⟨hk0, hk1⟩ := hkd.2 hd3 (4 * J - 1) (by comega)
              exact hrg3 (2 * J + 2) (2 * J) (2 * J) (2 * J - 1) (4 * J - 1) Z
                (swapAt (4 * J + 2)) (fun x => decide (4 * J - 1 ≤ x))
                (by comega) (by comega) (by comega) (by comega) (by comega) hk0 hk1
                (fun x hx => by rw [← hJ.1]; exact hsw x hx) (fun x hx => by rw [show 4 * J - 1 = V by comega]; exact h1 x hx)
                (swapAt_even_col_split J) (by intro x; simpa only [show (4 * J - 1 + 1) / 2 = 2 * J by comega, show (4 * J - 1) / 2 = 2 * J - 1 by comega] using decide_col_split (4 * J - 1) x)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
        · have hdw2 : dw = 2 := by comega
          have h0 := hv0.1 (by comega); have hUV13 := hs_e1 (Or.inr (by comega))
          rcases hv1.2 hdw2 with h1 | ⟨hmod, hlo, hhi, hsw⟩
          · exact Or.inl (hclean_all h0 h1)
          · let K := V / 4
            have hK : V = 4 * K + 2 ∧ 1 ≤ K ∧ 2 * K + 4 ≤ M := ⟨by comega, by comega, by comega⟩
            right; refine ⟨by comega, by comega, by comega, fun w hw => ?_⟩
            rcases hUV13 with h1' | h3'
            · have ⟨hk0, hk1⟩ := hkd.2 hd3 (4 * K + 1) (by comega)
              exact hrg3 (2 * K + 2) (2 * K + 1) (2 * K + 2) (2 * K) (4 * K + 1) Z
                (fun x => decide (4 * K + 3 ≤ x)) (swapAt (4 * K + 2))
                (by comega) (by comega) (by comega) (by comega) (by comega) hk0 hk1
                (fun x hx => by rw [show 4 * K + 3 = U by comega]; exact h0 x hx) (fun x hx => by rw [← hK.1]; exact hsw x hx)
                (by intro x; simpa only [show (4 * K + 4) / 2 = 2 * K + 2 by comega, show (4 * K + 3) / 2 = 2 * K + 1 by comega] using decide_col_split (4 * K + 3) x) (swapAt_even_col_split K)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
            · have ⟨hk0, hk1⟩ := hkd.2 hd3 (4 * K + 2) (by comega)
              exact hrg3 (2 * K + 3) (2 * K + 2) (2 * K + 2) (2 * K) (4 * K + 2) Z
                (fun x => decide (4 * K + 5 ≤ x)) (swapAt (4 * K + 2))
                (by comega) (by comega) (by comega) (by comega) (by comega) hk0 hk1
                (fun x hx => by rw [show 4 * K + 5 = U by comega]; exact h0 x hx) (fun x hx => by rw [← hK.1]; exact hsw x hx)
                (by intro x; simpa only [show (4 * K + 6) / 2 = 2 * K + 3 by comega, show (4 * K + 5) / 2 = 2 * K + 2 by comega] using decide_col_split (4 * K + 5) x) (swapAt_even_col_split K)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
    | succ k' =>
      simp only [Nat.add_sub_cancel] at hv0 hv1 ⊢
      let P := 2 ^ (k' + 1)
      have hP2 : 2 ^ (k' + 1 + 1) = 2 * P := by dsimp only [P]; rw [Nat.pow_succ, Nat.mul_comm]
      have hPge : 2 ≤ P := Nat.le_self_pow (Nat.succ_ne_zero k') 2
      rw [hP2]
      refine ⟨fun hdP w hw => ?_, fun hdP1 => ?_⟩
      · by_cases hdu : du = P + 1
        · have h1 := hv1.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inl (by comega))
          rcases hv0.2 hdu with h0 | ⟨hmod, hlo, hhi, hsw⟩
          · exact hclean_all h0 h1 w hw
          · let s := U / 2
            have hsU : U = 2 * s + 1 ∧ V = 2 * s - 1 ∧ 4 ≤ s ∧ s + 5 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
            simpa only [show s + (s + 1) + s + (s - 1) = Z by comega, show s + s ≠ s + 1 + (s - 1) + 2 by comega, false_and, ↓reduceIte] using
              hrl2 s (s + 1) s (s - 1) (swapAt (2 * s + 1)) (fun x => decide (2 * s - 1 ≤ x))
                (fun x hx => by rw [← hsU.1]; exact hsw x hx) (fun x hx => by rw [← hsU.2.1]; exact h1 x hx)
                (swapAt_odd_col_split s) (by intro x; simpa only [show (2 * s - 1 + 1) / 2 = s by comega, show (2 * s - 1) / 2 = s - 1 by comega] using decide_col_split (2 * s - 1) x)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
                (fun _ => by comega) (fun _ => by comega) w hw
        · by_cases hdw : dw = P + 1
          · have h0 := hv0.1 (by comega); have hUV2 : U = V + 2 := hs_e2 (Or.inr (by comega))
            rcases hv1.2 hdw with h1 | ⟨hmod, hlo, hhi, hsw⟩
            · exact hclean_all h0 h1 w hw
            · let s := V / 2
              have hsV : V = 2 * s + 1 ∧ U = 2 * s + 3 ∧ 4 ≤ s ∧ s + 5 ≤ M := ⟨by comega, by comega, by comega, by comega⟩
              simpa only [show s + 2 + (s + 1) + s + (s + 1) = Z by comega, show s + 2 + s ≠ s + 1 + (s + 1) + 2 by comega, false_and, ↓reduceIte] using
                hrl2 (s + 2) (s + 1) s (s + 1) (fun x => decide (2 * s + 3 ≤ x)) (swapAt (2 * s + 1))
                  (fun x hx => by rw [← hsV.2.1]; exact h0 x hx) (fun x hx => by rw [← hsV.1]; exact hsw x hx)
                  (by intro x; simpa only [show (2 * s + 4) / 2 = s + 2 by comega, show (2 * s + 3) / 2 = s + 1 by comega] using decide_col_split (2 * s + 3) x) (swapAt_odd_col_split s)
                  (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (by comega)
                  (fun _ => by comega) (fun _ => by comega) w hw
          · exact hclean_all (hv0.1 (by comega)) (hv1.1 (by comega)) w hw
      · by_cases hdu : du = P + 1
        · have h1 := hv1.1 (by comega); have hUV13 := hs_e1 (Or.inl (by comega))
          rcases hv0.2 hdu with h0 | ⟨hmod, hlo, hhi, hsw⟩
          · exact Or.inl (hclean_all h0 h1)
          · let s := U / 2
            have hsU : U = 2 * s + 1 ∧ 4 ≤ s ∧ s + 5 ≤ M := ⟨by comega, by comega, by comega⟩
            right; refine ⟨by comega, by comega, by comega, fun w hw => ?_⟩
            rcases hUV13 with h1' | h3'
            · exact hrr1 s (s + 1) s s (2 * s) Z (swapAt (2 * s + 1)) (fun x => decide (2 * s ≤ x))
                (by comega) (by comega) (by comega)
                (fun x hx => by rw [← hsU.1]; exact hsw x hx) (fun x hx => by rw [show 2 * s = V by comega]; exact h1 x hx)
                (swapAt_odd_col_split s) (by intro x; simpa only [show (2 * s + 1) / 2 = s by comega, show 2 * s / 2 = s by comega] using decide_col_split (2 * s) x)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
            · exact hrr1 s (s + 1) (s - 1) (s - 1) (2 * s - 1) Z (swapAt (2 * s + 1)) (fun x => decide (2 * s - 2 ≤ x))
                (by comega) (by comega) (by comega)
                (fun x hx => by rw [← hsU.1]; exact hsw x hx) (fun x hx => by rw [show 2 * s - 2 = V by comega]; exact h1 x hx)
                (swapAt_odd_col_split s) (by intro x; simpa only [show (2 * s - 2 + 1) / 2 = s - 1 by comega, show (2 * s - 2) / 2 = s - 1 by comega] using decide_col_split (2 * s - 2) x)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
        · have hdw : dw = P + 1 := by comega
          have h0 := hv0.1 (by comega); have hUV13 := hs_e1 (Or.inr (by comega))
          rcases hv1.2 hdw with h1 | ⟨hmod, hlo, hhi, hsw⟩
          · exact Or.inl (hclean_all h0 h1)
          · let s := V / 2
            have hsV : V = 2 * s + 1 ∧ 4 ≤ s ∧ s + 5 ≤ M := ⟨by comega, by comega, by comega⟩
            right; refine ⟨by comega, by comega, by comega, fun w hw => ?_⟩
            rcases hUV13 with h1' | h3'
            · exact hrr1 (s + 1) (s + 1) s (s + 1) (2 * s + 1) Z (fun x => decide (2 * s + 2 ≤ x)) (swapAt (2 * s + 1))
                (by comega) (by comega) (by comega)
                (fun x hx => by rw [show 2 * s + 2 = U by comega]; exact h0 x hx) (fun x hx => by rw [← hsV.1]; exact hsw x hx)
                (by intro x; simpa only [show (2 * s + 3) / 2 = s + 1 by comega, show (2 * s + 2) / 2 = s + 1 by comega] using decide_col_split (2 * s + 2) x) (swapAt_odd_col_split s)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw
            · exact hrr1 (s + 2) (s + 2) s (s + 1) (2 * s + 2) Z (fun x => decide (2 * s + 4 ≤ x)) (swapAt (2 * s + 1))
                (by comega) (by comega) (by comega)
                (fun x hx => by rw [show 2 * s + 4 = U by comega]; exact h0 x hx) (fun x hx => by rw [← hsV.1]; exact hsw x hx)
                (by intro x; simpa only [show (2 * s + 5) / 2 = s + 2 by comega, show (2 * s + 4) / 2 = s + 2 by comega] using decide_col_split (2 * s + 4) x) (swapAt_odd_col_split s)
                (by comega) (by comega) (by comega) (by comega) (by comega) (by comega) (fun _ => by comega) (fun _ => by comega) w hw

private theorem f2n_cov3 (M z0 z1 z2 z3 : Nat) (hMev : M % 2 = 0)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ M)
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    let U := (z0 + 1) / 2 + (z1 + 1) / 2 + (z2 + 1) / 2 + (z3 + 1) / 2
    let V := z0 / 2 + z1 / 2 + z2 / 2 + z3 / 2
    U % 2 = 1 → V % 2 = 1 → 1 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 * M - 2 := by
  dsimp only; intro hUo hVo
  have hlo : 2 < ((z0 + 1) / 2 + (z1 + 1) / 2 + (z2 + 1) / 2 + (z3 + 1) / 2) + (z0 / 2 + z1 / 2 + z2 / 2 + z3 / 2) :=
    split_uv_lo_f2n z0 z1 z2 z3 h32 h21 h10 h9 hUo hVo
  have h1M := Nat.le_trans h10 h0M
  have h2M := Nat.le_trans h21 h1M
  have h3M := Nat.le_trans h32 h2M
  have ⟨hUs, hVs⟩ := half_sum_dual M z0 z1 z2 z3 hMev h0M h1M h2M h3M
  have hza := half_sum_add M z0 z1 z2 z3 hMev h0M h1M h2M h3M
  dsimp only at hza
  have hoddR := half_sum_dual_odd M _ _ hza.2.2.2 (Nat.le_trans hza.2.1 hza.2.2.2) hUo hVo
  have hhi : 2 < ((M - z3 + 1) / 2 + (M - z2 + 1) / 2 + (M - z1 + 1) / 2 + (M - z0 + 1) / 2) +
      ((M - z3) / 2 + (M - z2) / 2 + (M - z1) / 2 + (M - z0) / 2) :=
    split_uv_lo_f2n (M - z3) (M - z2) (M - z1) (M - z0)
      (Nat.sub_le_sub_left h10 M) (Nat.sub_le_sub_left h21 M) (Nat.sub_le_sub_left h32 M)
      (Nat.add_comm (M - z1) (M - z2) ▸ h10b)
      (by rw [hUs]; exact hoddR.1) (by rw [hVs]; exact hoddR.2)
  rw [hUs, hVs] at hhi
  have hUM := hza.2.2.2; have hVU := hza.2.1
  clear hUs hVs hza hoddR h32 h21 h10 h0M h1M h2M h3M h9 h10b
  generalize (z0 + 1) / 2 + (z1 + 1) / 2 + (z2 + 1) / 2 + (z3 + 1) / 2 = U at hlo hhi hUM hVU hUo ⊢
  generalize z0 / 2 + z1 / 2 + z2 / 2 + z3 / 2 = V at hlo hhi hVU hVo ⊢
  omega

private theorem f2a_cov3 (M a0 a1 a2 a3 : Nat) (useL useH : Bool) (hM : 16 ≤ M) (hMev : M % 2 = 0)
    (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0) (h0M : a0 ≤ M)
    (h9 : a0 ≤ a1 + a2 + 1) (h10b : M - a3 ≤ (M - a1) + (M - a2) + 1)
    (hnoL : ¬ (a1 = 1 ∧ a2 = 1)) (hnoR : ¬ (M - a1 = 1 ∧ M - a2 = 1))
    (haL : useL = true → (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2))
    (haH : useH = true → (M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧
      (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2))) :
    let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
    let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
    let lo3 := if useL then 3 else 2
    let hi3 := 2 * M - if useH then 4 else 3
    (((U + 1) / 2 = (V + 1) / 2 + 2 → 1 ≤ (V + 1) / 2 ∧ (V + 1) / 2 < M - 2) ∧
     (U / 2 = V / 2 + 2 → 1 ≤ V / 2 ∧ V / 2 < M - 2)) ∧
    (U % 2 = 1 → V % 2 = 1 → lo3 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < hi3) := by
  have hspL := split_uv_lo a0 a1 a2 a3 h32 h21 h10 h9 hnoL
  have hspR := split_uv_lo (M - a3) (M - a2) (M - a1) (M - a0)
    (Nat.sub_le_sub_left h10 M) (Nat.sub_le_sub_left h21 M) (Nat.sub_le_sub_left h32 M)
    (Nat.add_comm (M - a1) (M - a2) ▸ h10b) (fun h => hnoR ⟨h.2, h.1⟩)
  have h1M := Nat.le_trans h10 h0M
  have h2M := Nat.le_trans h21 h1M
  have h3M := Nat.le_trans h32 h2M
  have ⟨hUsR, hVsR⟩ := half_sum_dual M a0 a1 a2 a3 hMev h0M h1M h2M h3M
  have haa := half_sum_add M a0 a1 a2 a3 hMev h0M h1M h2M h3M
  dsimp only at hspL hspR haa ⊢
  rw [hUsR, hVsR] at hspR
  have hL6 := hspL.1; have hL4 := hspL.2.1
  have hR6 := hspR.1; have hR4 := hspR.2.1
  have hL6o : useL = true → _ → _ := fun hu => (hspL.2.2 (haL hu)).2.2
  have hR6o : useH = true → _ → _ := fun hu =>
    (hspR.2.2 (by have hh := haH hu; clear hspL hspR hUsR hVsR haa hL6 hL4 hR6 hR4 hL6o; exact ⟨fun h0 => by omega, fun h1 => by omega⟩)).2.2
  have hUM := haa.2.2.2; have hVU := haa.2.1; have hU4 := haa.2.2.1
  clear hspL hspR hUsR hVsR haa haL haH hnoL hnoR h9 h10b h32 h21 h10 h0M h1M h2M h3M
  generalize (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 = U at hL6 hL4 hR6 hR4 hL6o hR6o hUM hVU hU4 ⊢
  generalize a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2 = V at hL6 hL4 hR6 hR4 hL6o hR6o hVU hU4 ⊢
  refine ⟨?_, fun hUo hVo => ?_⟩
  · clear hL4 hR4 hL6o hR6o
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : 6 < U + V := Nat.lt_of_not_le fun hle => by have := hL6 hle; omega
      have h2 : U + V + 6 < 4 * M := Nat.lt_of_not_le fun hge => by have := hR6 (by omega); omega
      omega
    · have h1 : 6 < U + V := Nat.lt_of_not_le fun hle => by have := hL6 hle; omega
      have h2 : U + V + 6 < 4 * M := Nat.lt_of_not_le fun hge => by have := hR6 (by omega); omega
      omega
  · have hoddR := half_sum_dual_odd M U V hUM (by omega) hUo hVo
    have h4lo : 4 < U + V := Nat.lt_of_not_le fun h => hL4 h ⟨hUo, hVo⟩
    have h4hi : U + V + 4 < 4 * M := Nat.lt_of_not_le fun h => hR4 (by omega) hoddR
    constructor
    · cases useL with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; clear hL6 hL4 hR6 hR4 hL6o hR6o hoddR; omega
      | true => simp only [↓reduceIte]; exact Nat.le_of_not_lt fun hlt => hL6o rfl (by clear hL6 hL4 hR6 hR4 hL6o hR6o hoddR; omega) ⟨hUo, hVo⟩
    · cases useH with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; clear hL6 hL4 hR6 hR4 hL6o hR6o hoddR; omega
      | true => simp only [↓reduceIte]; exact Nat.lt_of_not_le fun hge => hR6o rfl (by clear hL6 hL4 hR6 hR4 hL6o hR6o hoddR; omega) hoddR

private theorem half_skew_hi_ceil (M x1 x2 x3 : Nat) (hMe : M % 2 = 0)
    (h1 : x1 ≤ M) (h2 : x2 ≤ M) (h3 : x3 ≤ M) (hb : M - x3 ≤ (M - x1) + (M - x2) + 1) :
    M / 2 - (x3 + 1) / 2 ≤ M / 2 - (x1 + 1) / 2 + (M / 2 - (x2 + 1) / 2) + 1 := by omega

private theorem half_skew_hi_floor (M x1 x2 x3 : Nat) (hMe : M % 2 = 0)
    (h1 : x1 ≤ M) (h2 : x2 ≤ M) (h3 : x3 ≤ M) (hb : M - x3 ≤ (M - x1) + (M - x2) + 1) :
    M / 2 - x3 / 2 ≤ M / 2 - x1 / 2 + (M / 2 - x2 / 2) + 1 := by omega

private theorem absDelta_odd_sum (x0 x1 x2 x3 : Nat) (h : absDelta x0 x1 x2 x3 = 3) :
    (x0 + x1 + x2 + x3) % 2 = 1 := by unfold absDelta at h; split at h <;> omega

private theorem alphaStepL_delta3_lb (x0 x1 x2 x3 : Nat)
    (h32 : x3 ≤ x2) (h21 : x2 ≤ x1) (h10 : x1 ≤ x0) (h1 : 1 ≤ x3) (h9 : x0 ≤ x1 + x2 + 1)
    (hd3 : let r := alphaStepL x0 x1 x2 x3; absDelta r.1 r.2.1 r.2.2.1 r.2.2.2 = 3) :
    9 ≤ x0 + x1 + x2 + x3 := by
  dsimp only at hd3; unfold alphaStepL at hd3
  split at hd3
  · split at hd3 <;> (dsimp only [absDelta] at hd3; split at hd3 <;> omega)
  · dsimp only [absDelta] at hd3; split at hd3 <;> omega

private theorem nodePost_congr (n rem a0 a1 a2 a3 : Nat) (u v : Nat → Bool)
    (heq : ∀ w, w < 2 ^ n → u w = v w) (hu : NodePost n rem a0 a1 a2 a3 u) :
    NodePost n rem a0 a1 a2 a3 v := by
  cases rem with
  | zero =>
    exact ⟨fun h w hw => by rw [← heq w hw]; exact hu.1 h w hw,
           fun h => (hu.2 h).imp (fun hc w hw => by rw [← heq w hw]; exact hc w hw)
             (fun ⟨a, b, c, hs⟩ => ⟨a, b, c, fun w hw => by rw [← heq w hw]; exact hs w hw⟩)⟩
  | succ r =>
    exact ⟨fun h w hw => by rw [← heq w hw]; exact hu.1 h w hw,
           fun h => (hu.2 h).imp (fun hc w hw => by rw [← heq w hw]; exact hc w hw)
             (fun ⟨a, b, c, hs⟩ => ⟨a, b, c, fun w hw => by rw [← heq w hw]; exact hs w hw⟩)⟩

set_option hygiene false in
local macro "pomega" : tactic => `(tactic| (
  (try clear ih); (try clear hkeep_std); (try clear hf2_eq); (try clear hαL); (try clear hαR);
  (try clear hα_eq); (try clear hrest_b); (try clear h0g); (try clear h1g); (try clear hstep);
  (try clear hr0); (try clear hr1); (try clear hspL); (try clear hspR); (try clear hms);
  (try clear hm_after); (try clear hv0'); (try clear hv1'); (try clear mid);
  (try clear ε0); (try clear ε1);
  omega))

/-- **Master Inductive Theorem (`∀ lv ≥ 2, depth, rem`):** Exact single-swap specification of
    `prunedF2 n lv useL useH depth isLeft` under the `MarginOk` parity-corner prefix/suffix guard. -/
private theorem prunedF2_spec (lv : Nat) :
    ∀ n depth rem (useL useH isLeft : Bool) z0 z1 z2 z3,
      2 ≤ lv → 4 ≤ lv + depth → n = 2 * lv + depth →
      (depth = 0 → useL = true ∧ useH = true) →
      (depth = 1 → useL = true ∨ useH = true) →
      z3 ≤ z2 → z2 ≤ z1 → z1 ≤ z0 → z0 ≤ 2 ^ (n - 2) → z0 ≤ z3 + 2 ^ (lv - 1) →
      z0 ≤ z1 + z2 + 1 → 2 ^ (n - 2) - z3 ≤ (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2) + 1 →
      (useL = true → (z3 = 0 → z1 + z2 ≤ z0 + 1) ∧ (1 < z3 → z0 ≤ z1 + z2)) →
      (useH = true → (2 ^ (n - 2) - z0 = 0 → (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2) ≤ (2 ^ (n - 2) - z3) + 1) ∧
                     (1 < 2 ^ (n - 2) - z0 → 2 ^ (n - 2) - z3 ≤ (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2))) →
      MarginOk (2 ^ (n - 2)) depth rem isLeft z0 z1 z2 z3 →
      NodePost n rem z0 z1 z2 z3 (applyCEs (prunedF2 n lv useL useH depth isLeft) (quadInit lv z0 z1 z2 z3)) := by
  induction lv with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ k ih =>
    cases k with
    | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
    | succ j =>
      cases j with
      | zero =>
        intro n depth rem useL useH isLeft z0 z1 z2 z3 _ hr hn _ _ h32 h21 h10 h0M hspan h9 h10b _ _ hm
        change NodePost n rem z0 z1 z2 z3 (applyCEs (prunedF2 n 2 useL useH depth isLeft) (quadInit 2 z0 z1 z2 z3))
        exact prunedF2_leaf_spec n depth rem useL useH isLeft (by pomega) (by pomega) z0 z1 z2 z3 h32 h21 h10 h0M hspan h9 h10b hm
      | succ j' =>
        intro n depth rem useL useH isLeft z0 z1 z2 z3 _ hr hn hd0 hd1 h32 h21 h10 h0M hspan h9 h10b hL hH hm
        let lv := j' + 3
        let M := 2 ^ (n - 2)
        let H := 2 ^ (lv - 1)
        change z0 ≤ z3 + H at hspan
        change NodePost n rem z0 z1 z2 z3 (applyCEs (prunedF2 n lv useL useH depth isLeft) (quadInit lv z0 z1 z2 z3))
        let nb := (dropBounds depth isLeft).1; let nt := (dropBounds depth isLeft).2
        have h4 := pow2_split_4 n (by pomega); have h2 := two_pow_pred_mul n (by pomega)
        have hM2 : 2 ^ (n - 1 - 2) = M / 2 := by
          have := two_pow_pred_mul (n - 2) (by pomega); rw [show n - 1 - 2 = n - 2 - 1 by pomega]; pomega
        have hH2 : 2 ^ (j' + 2 - 1) = H / 2 := by
          have : 2 * 2 ^ (j' + 1) = 2 ^ (j' + 2) := two_pow_pred_mul (j' + 2) (Nat.succ_pos _)
          change 2 ^ (j' + 1) = 2 ^ (j' + 2) / 2; pomega
        have hMev : M % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
        have hHev : H % 2 = 0 := by have := two_pow_pred_mul (lv - 1) (by omega); omega
        have hM16 : 16 ≤ M := by
          have : 4 ≤ n - 2 := by clear ih hL hH hm hd0 hd1; omega
          exact Nat.pow_le_pow_right (show 1 ≤ 2 by decide) this
        have hH4 : 4 ≤ H := by
          have : 2 ≤ lv - 1 := by clear ih hL hH hm hd0 hd1; omega
          exact Nat.pow_le_pow_right (show 1 ≤ 2 by decide) this
        have hkeep_std : ∀ r0 a0 a1 a2 a3, rem = r0 + 1 → 2 ≤ depth ∨ 1 ≤ r0 → 1 ≤ depth →
            a3 ≤ a2 → a2 ≤ a1 → a1 ≤ a0 → a0 ≤ M → MarginOk M depth (r0 + 1) isLeft a0 a1 a2 a3 →
            (∀ B, a0 + a1 + a2 + a3 = 2 * B + 2 → keepEvenRank M nb nt B = true) ∧
            (∀ B, a0 + a1 + a2 + a3 = 2 * B + 3 → keepEvenRank M nb nt B = true ∧ keepEvenRank M nb nt (B + 1) = true) :=
          fun r0 a0 a1 a2 a3 _ hge2 hdpos ha32 ha21 ha10 ha0M hma => by
            have hlo := (margin_dropBounds M depth r0 isLeft a0 a1 a2 a3 hge2 hma).resolve_right (by omega)
            have hhi := (margin_dropBounds_hi M depth r0 isLeft a0 a1 a2 a3 hge2 hma).resolve_right (by omega)
            exact ⟨fun B hB => (keepEvenRank_of_margin M nb nt _ B (by omega) (by omega)).1 hB,
                   fun B hB => (keepEvenRank_of_margin M nb nt _ B (by omega) (by omega)).2 hB⟩
        by_cases hnoα : useL = false ∧ useH = false
        · rcases hnoα with ⟨rfl, rfl⟩
          have hd2 : 2 ≤ depth := Nat.le_of_not_lt fun hlt => by
            cases depth with
            | zero => have := hd0 rfl; cases this.1
            | succ d => cases d with | zero => rcases hd1 rfl with h | h <;> cases h | succ _ => omega
          let ε0 := prunedF2 (n - 1) (j' + 2) false false (depth + 1) true
          let ε1 := prunedF2 (n - 1) (j' + 2) false false (depth + 1) false
          have h0g : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg =>
            let h := prunedF2_valid (j' + 2) (n - 1) (depth + 1) false false true (by omega) (by omega) g hg
            ⟨Nat.lt_trans h.1 h.2, h.2⟩
          have h1g : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg =>
            let h := prunedF2_valid (j' + 2) (n - 1) (depth + 1) false false false (by omega) (by omega) g hg
            ⟨Nat.lt_trans h.1 h.2, h.2⟩
          have hms := margin_step M depth rem isLeft z0 z1 z2 z3 hMev h32 h21 h10 h0M hm
          have hstep := applyCEs_i0_i1_quadInit n lv z0 z1 z2 z3 (by omega) ε0 ε1 h0g h1g
          have hr0 := ih (n - 1) (depth + 1) (rem - 1) false false true
            ((z0 + 1) / 2) ((z1 + 1) / 2) ((z2 + 1) / 2) ((z3 + 1) / 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by rw [hM2]; omega) (by rw [hH2]; omega)
            (by omega) (by rw [hM2]; omega) (fun h => by cases h) (fun h => by cases h) (by rw [hM2]; exact hms.1)
          have hr1 := ih (n - 1) (depth + 1) (rem - 1) false false false
            (z0 / 2) (z1 / 2) (z2 / 2) (z3 / 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by rw [hM2]; omega) (by rw [hH2]; omega)
            (by omega) (by rw [hM2]; omega) (fun h => by cases h) (fun h => by cases h) (by rw [hM2]; exact hms.2)
          simp only [prunedF2, lv]; rw [applyCEs_append]
          refine combine_prunedDelta n rem 0 (M - 1) 1 (2 * M - 2) nb nt z0 z1 z2 z3 (by omega)
            (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) h32 h21 h10 h0M
            ⟨by
              have hza := half_sum_add M z0 z1 z2 z3 hMev h0M (by omega) (by omega) (by omega)
              dsimp only at hza
              generalize (z0 + 1) / 2 + (z1 + 1) / 2 + (z2 + 1) / 2 + (z3 + 1) / 2 = U at hza ⊢
              generalize z0 / 2 + z1 / 2 + z2 / 2 + z3 / 2 = V at hza ⊢
              clear h0g h1g hms hstep hr0 hr1 ih hkeep_std; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩,
             f2n_cov3 M z0 z1 z2 z3 hMev h32 h21 h10 h0M h9 h10b⟩
            (fun hrem U V hU hV hUo hVo => by
              have hza := half_sum_add M z0 z1 z2 z3 hMev h0M (by omega) (by omega) (by omega)
              dsimp only at hza; rw [← hU, ← hV] at hza; clear hU hV
              cases rem with
              | zero => omega
              | succ r0 => exact (hkeep_std r0 z0 z1 z2 z3 rfl (Or.inl hd2) (by omega) h32 h21 h10 h0M hm).1 (U / 2 + V / 2) (by omega))
            (fun hrem => by
              subst hrem
              have hk := hkeep_std 0 z0 z1 z2 z3 rfl (Or.inl hd2) (by omega) h32 h21 h10 h0M hm
              exact ⟨fun B hB _ _ => hk.1 B (by omega), fun _ => hk.2⟩)
            _ (nodePost_congr (n - 1) (rem - 1) _ _ _ _ _ _ (fun x hx => (hstep.1 x hx).symm) hr0)
              (nodePost_congr (n - 1) (rem - 1) _ _ _ _ _ _ (fun x hx => (hstep.2 x hx).symm) hr1)
        · have hsome : useL = true ∨ useH = true := by cases useL <;> cases useH <;> simp at hnoα ⊢
          let ε0 := prunedF2 (n - 1) (j' + 2) useL false (depth + 1) true
          let ε1 := prunedF2 (n - 1) (j' + 2) false useH (depth + 1) false
          let lo3 := if useL then 3 else 2; let hi3 := 2 * M - if useH then 4 else 3
          have hf2_eq : prunedF2 n lv useL useH depth isLeft =
              alphaNet n lv ++ (substNet i0Map ε0 ++ substNet i1Map ε1 ++ prunedDelta n 1 (M - 2) lo3 hi3 nb nt) := by
            cases useL <;> cases useH
            · exact absurd ⟨rfl, rfl⟩ hnoα
            all_goals simp only [prunedF2, lv, ε0, ε1, M, lo3, hi3, nb, nt, ↓reduceIte, Bool.false_eq_true, List.append_assoc]
          have hpL := alphaStepL_props M H z0 z1 z2 z3 (by pomega) hH4 h32 h21 h10 h0M hspan h9 h10b
          have hαL := alphaL_quadInit lv z0 z1 z2 z3 (by pomega) h32 h21 h10
          rcases hstL : alphaStepL z0 z1 z2 z3 with ⟨b0, b1, b2, b3⟩
          rw [hstL] at hpL hαL; dsimp only at hpL hαL
          rcases hpL with ⟨hb32, hb21, hb10, hb0M, hbspan, hb9, hb10b, hbnoL, hbsum, hbd, hbL, hbH⟩
          have hpR := alphaStepL_props M H (M - b3) (M - b2) (M - b1) (M - b0) (by pomega) hH4
            (Nat.sub_le_sub_left hb10 M) (Nat.sub_le_sub_left hb21 M) (Nat.sub_le_sub_left hb32 M) (Nat.sub_le M b3)
            (by clear hL hH hm hstL hbL hbH hbd; pomega) (Nat.add_comm (M - b1) (M - b2) ▸ hb10b)
            (by clear hL hH hm hstL hbL hbH hbd; pomega)
          have hαR := alphaR_quadInit n lv b0 b1 b2 b3 (by pomega) (by pomega) hb32 hb21 hb10 hb0M
          dsimp only [alphaStepR] at hαR
          rcases hstR : alphaStepL (M - b3) (M - b2) (M - b1) (M - b0) with ⟨d0, d1, d2, d3⟩
          rw [hstR] at hpR hαR; dsimp only at hpR hαR
          rcases hpR with ⟨hd32, hd21, hd10, hd0M, hdspan, hd9, hd10b, hdnoL, hdsum, hdd, hdL, hdH⟩
          let a0 := M - d3; let a1 := M - d2; let a2 := M - d1; let a3 := M - d0
          have ha_ord : a3 ≤ a2 ∧ a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 ≤ M ∧ a0 ≤ a3 + H ∧
              a0 ≤ a1 + a2 + 1 ∧ M - a3 ≤ (M - a1) + (M - a2) + 1 := by
            clear hL hH hm hstL hstR hbL hbH hdL hdH hbd hdd
            exact ⟨by pomega, by pomega, by pomega, by pomega, by pomega, by pomega, by pomega⟩
          have ha_noLR : ¬ (a1 = 1 ∧ a2 = 1) ∧ ¬ (M - a1 = 1 ∧ M - a2 = 1) := by
            clear hL hH hm hstL hbL hbH hdL hdH
            refine ⟨?_, by pomega⟩
            unfold alphaStepL at hstR; split at hstR
            · split at hstR <;> (simp only [Prod.mk.injEq] at hstR; pomega)
            · simp only [Prod.mk.injEq] at hstR; pomega
          have ha_sum : a0 + a1 + a2 + a3 = z0 + z1 + z2 + z3 := by
            have hd1M := Nat.le_trans hd10 hd0M
            have hd2M := Nat.le_trans hd21 hd1M
            have hd3M := Nat.le_trans hd32 hd2M
            have hb1M := Nat.le_trans hb10 hb0M
            have hb2M := Nat.le_trans hb21 hb1M
            have hb3M := Nat.le_trans hb32 hb2M
            have ha1 : a0 + a1 + a2 + a3 + (d0 + d1 + d2 + d3) = 4 * M := by
              clear hL hH hm hstL hstR hbL hbH hdL hdH ha_noLR ha_ord hsome hnoα h4 h2 hM2 hH2 hMev hHev hM16 hH4 hd0 hd1 h32 h21 h10 h0M hspan h9 h10b hbspan hb9 hb10b hbnoL hbd hdspan hd9 hd10b hdnoL hdd hbsum hdsum hb32 hb21 hb10 hb0M hb1M hb2M hb3M
              dsimp only [a0, a1, a2, a3]; pomega
            have hb1' : (M - b3) + (M - b2) + (M - b1) + (M - b0) + (b0 + b1 + b2 + b3) = 4 * M := by
              clear hL hH hm hstL hstR hbL hbH hdL hdH ha_noLR ha_ord hsome hnoα h4 h2 hM2 hH2 hMev hHev hM16 hH4 hd0 hd1 h32 h21 h10 h0M hspan h9 h10b hbspan hb9 hb10b hbnoL hbd hdspan hd9 hd10b hdnoL hdd hbsum hdsum hd32 hd21 hd10 hd0M hd1M hd2M hd3M ha1
              pomega
            rw [hdsum] at ha1; rw [hbsum] at hb1'
            exact Nat.add_right_cancel (ha1.trans (hb1'.symm.trans (Nat.add_comm _ _)))
          have ha_delta : absDelta a0 a1 a2 a3 ≤ absDelta z0 z1 z2 z3 := by
            have hd1M := Nat.le_trans hd10 hd0M; have hd2M := Nat.le_trans hd21 hd1M; have hd3M := Nat.le_trans hd32 hd2M
            have hb1M := Nat.le_trans hb10 hb0M; have hb2M := Nat.le_trans hb21 hb1M; have hb3M := Nat.le_trans hb32 hb2M
            have had1 := absDelta_dual M a0 a1 a2 a3 ha_ord.2.2.2.1 (Nat.le_trans ha_ord.2.2.1 ha_ord.2.2.2.1) (Nat.le_trans ha_ord.2.1 (Nat.le_trans ha_ord.2.2.1 ha_ord.2.2.2.1)) (Nat.le_trans ha_ord.1 (Nat.le_trans ha_ord.2.1 (Nat.le_trans ha_ord.2.2.1 ha_ord.2.2.2.1)))
            have had2 := absDelta_dual M b0 b1 b2 b3 hb0M hb1M hb2M hb3M
            rw [show M - a3 = d0 from Nat.sub_sub_self hd0M, show M - a2 = d1 from Nat.sub_sub_self hd1M,
                show M - a1 = d2 from Nat.sub_sub_self hd2M, show M - a0 = d3 from Nat.sub_sub_self hd3M] at had1
            exact Nat.le_trans (had1 ▸ hdd) (had2 ▸ hbd)
          have ha_L : useL = true → (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2) := fun hu => by
            have h1 := hbL (hL hu)
            have hb1M := Nat.le_trans hb10 hb0M; have hb2M := Nat.le_trans hb21 hb1M; have hb3M := Nat.le_trans hb32 hb2M
            rw [Nat.sub_sub_self hb3M, Nat.sub_sub_self hb2M, Nat.sub_sub_self hb1M, Nat.sub_sub_self hb0M] at hdH
            have h2 := hdH ⟨fun h => Nat.add_comm b1 b2 ▸ h1.1 h, fun h => Nat.add_comm b1 b2 ▸ h1.2 h⟩
            exact ⟨fun h => Nat.add_comm a2 a1 ▸ h2.1 h, fun h => Nat.add_comm a2 a1 ▸ h2.2 h⟩
          have ha_H : useH = true → (M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧
              (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2)) := fun hu => by
            have h1 := hbH (hH hu)
            have hd1M := Nat.le_trans hd10 hd0M; have hd2M := Nat.le_trans hd21 hd1M; have hd3M := Nat.le_trans hd32 hd2M
            have h2 := hdL ⟨fun h => Nat.add_comm (M - b1) (M - b2) ▸ h1.1 h, fun h => Nat.add_comm (M - b1) (M - b2) ▸ h1.2 h⟩
            rw [show M - a0 = d3 from Nat.sub_sub_self hd3M, show M - a1 = d2 from Nat.sub_sub_self hd2M,
                show M - a2 = d1 from Nat.sub_sub_self hd1M, show M - a3 = d0 from Nat.sub_sub_self hd0M]
            exact ⟨fun h => Nat.add_comm d1 d2 ▸ h2.1 h, fun h => Nat.add_comm d1 d2 ▸ h2.2 h⟩
          have ha_id : (2 ≤ z3 → b0 = z0 ∧ b1 = z1 ∧ b2 = z2 ∧ b3 = z3) ∧
              (2 ≤ M - z0 → 2 ≤ M - b0 ∧ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
            clear hL hH hm hbL hbH hdL hdH hbd hdd ha_L ha_H ha_delta ha_sum ha_noLR ha_ord hbsum hdsum hbspan hb9 hb10b hbnoL hdspan hd9 hd10b hdnoL hd32 hd21 hd10 hd0M hspan h9 h10b h4 h2 hM2 hH2 hMev hHev hH4 hd0 hd1 hsome hnoα
            refine ⟨fun hz => by
                      have hne : ¬ (z1 = 1 ∧ z2 = 1) := fun h => Nat.not_le_of_lt (h.2 ▸ show 1 < 2 by decide) (Nat.le_trans hz h32)
                      unfold alphaStepL at hstL; simp only [eq_false hne, ↓reduceIte, Prod.mk.injEq] at hstL
                      exact ⟨hstL.1.symm, hstL.2.1.symm, hstL.2.2.1.symm, hstL.2.2.2.symm⟩,
                    fun hs => ?_⟩
            have hmb : 2 ≤ M - b0 := by
              clear hstR hb32 hb21 hb10 hb0M
              unfold alphaStepL at hstL; split at hstL
              · split at hstL <;> (simp only [Prod.mk.injEq] at hstL; pomega)
              · simp only [Prod.mk.injEq] at hstL; pomega
            have hneR : ¬ (M - b2 = 1 ∧ M - b1 = 1) := by
              clear hstL hstR h32 h21 h10 h0M hs; pomega
            unfold alphaStepL at hstR; simp only [eq_false hneR, ↓reduceIte, Prod.mk.injEq] at hstR
            have hb1M := Nat.le_trans hb10 hb0M; have hb2M := Nat.le_trans hb21 hb1M; have hb3M := Nat.le_trans hb32 hb2M
            exact ⟨hmb, by dsimp only [a0]; rw [← hstR.2.2.2, Nat.sub_sub_self hb0M],
                        by dsimp only [a1]; rw [← hstR.2.2.1, Nat.sub_sub_self hb1M],
                        by dsimp only [a2]; rw [← hstR.2.1, Nat.sub_sub_self hb2M],
                        by dsimp only [a3]; rw [← hstR.1, Nat.sub_sub_self hb3M]⟩
          have hm_after : MarginOk M depth rem isLeft z0 z1 z2 z3 →
              MarginOk (M / 2) (depth + 1) (rem - 1) true ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2) ∧
              MarginOk (M / 2) (depth + 1) (rem - 1) false (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) := fun hm' => by
            cases rem with
            | zero => cases depth <;> exact ⟨trivial, trivial⟩
            | succ r0 =>
              cases r0 with
              | zero => exact ⟨trivial, trivial⟩
              | succ r1 =>
                have h2lo : 2 ≤ z3 ∧ 2 ≤ M - z0 := by
                  cases depth with
                  | zero =>
                    simp only [MarginOk] at hm'
                    have h2p : 2 ≤ 2 ^ (2 * r1 + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
                    exact ⟨Nat.le_trans h2p (Nat.le_trans (Nat.le_add_right _ _) hm'.1),
                           Nat.le_trans h2p (Nat.le_trans (Nat.le_add_right _ _) hm'.2.1)⟩
                  | succ d =>
                    simp only [MarginOk] at hm'
                    have h2p : 2 ≤ 2 ^ (d + 2 * r1 + 2) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
                    exact ⟨Nat.le_trans h2p (Nat.le_trans (Nat.le_add_right _ _) hm'.1),
                           Nat.le_trans h2p (Nat.le_trans (Nat.le_add_right _ _) hm'.2)⟩
                have hb := ha_id.1 h2lo.1; have ha := ha_id.2 h2lo.2
                rw [ha.2.1.trans hb.1, ha.2.2.1.trans hb.2.1, ha.2.2.2.1.trans hb.2.2.1, ha.2.2.2.2.trans hb.2.2.2]
                exact margin_step M depth (r1 + 2) isLeft z0 z1 z2 z3 hMev h32 h21 h10 h0M hm'
          clear hbL hbH hdL hdH hbd hdd hsome hnoα hbspan hb9 hb10b hbnoL hbsum hdspan hd9 hd10b hdnoL hdsum
          have h0g : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg =>
            let h := prunedF2_valid (j' + 2) (n - 1) (depth + 1) useL false true (by omega) (by omega) g hg
            ⟨Nat.lt_trans h.1 h.2, h.2⟩
          have h1g : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg =>
            let h := prunedF2_valid (j' + 2) (n - 1) (depth + 1) false useH false (by omega) (by omega) g hg
            ⟨Nat.lt_trans h.1 h.2, h.2⟩
          have hrest_b : ∀ g ∈ substNet i0Map ε0 ++ substNet i1Map ε1 ++ prunedDelta n 1 (M - 2) lo3 hi3 nb nt,
              g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => by
            simp only [List.mem_append] at hg
            rcases hg with (h | h) | h
            · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := h0g p hp; unfold i0Map; omega
            · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; have := h1g p hp; unfold i1Map; omega
            · have := prunedDelta_valid n 1 (M - 2) lo3 hi3 nb nt (by omega) (by omega) (by cases useH <;> simp [hi3] <;> omega) g h
              exact ⟨Nat.lt_trans this.1 this.2, this.2⟩
          have hα_eq : ∀ w, w < 2 ^ n → applyCEs (alphaNet n lv) (quadInit lv z0 z1 z2 z3) w = quadInit lv a0 a1 a2 a3 w := fun w hw => by
            rw [show alphaNet n lv = alphaL lv ++ alphaR n lv from rfl, applyCEs_append, funext hαL, hαR w hw]
          have hms := hm_after hm
          have hspL := split_uv_lo a0 a1 a2 a3 ha_ord.1 ha_ord.2.1 ha_ord.2.2.1 ha_ord.2.2.2.2.2.1 ha_noLR.1
          have hspR := split_uv_lo (M - a3) (M - a2) (M - a1) (M - a0)
            (Nat.sub_le_sub_left ha_ord.2.2.1 M) (Nat.sub_le_sub_left ha_ord.2.1 M)
            (Nat.sub_le_sub_left ha_ord.1 M) (Nat.add_comm (M - a1) (M - a2) ▸ ha_ord.2.2.2.2.2.2)
            (fun h => ha_noLR.2 ⟨h.2, h.1⟩)
          dsimp only at hspL hspR
          have hstep := applyCEs_i0_i1_quadInit n lv a0 a1 a2 a3 (by pomega) ε0 ε1 h0g h1g
          have ⟨ha32, ha21, ha10, ha0M, haspan, ha9, ha10b⟩ := ha_ord
          have hdsub : M - a3 = d0 ∧ M - a2 = d1 ∧ M - a1 = d2 ∧ M - a0 = d3 := by
            have hd1M := Nat.le_trans hd10 hd0M; have hd2M := Nat.le_trans hd21 hd1M; have hd3M := Nat.le_trans hd32 hd2M
            exact ⟨Nat.sub_sub_self hd0M, Nat.sub_sub_self hd1M, Nat.sub_sub_self hd2M, Nat.sub_sub_self hd3M⟩
          clear hb32 hb21 hb10 hb0M hd32 hd21 hd10 hd0M
          have ha1M := Nat.le_trans ha10 ha0M; have ha2M := Nat.le_trans ha21 ha1M; have ha3M := Nat.le_trans ha32 ha2M
          have hr0 := ih (n - 1) (depth + 1) (rem - 1) useL false true
            ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2)
            (Nat.le_add_left 2 j') (by pomega) (by pomega) (by pomega) (fun h => Or.inl (hd0 (by pomega)).1)
            (Nat.div_le_div_right (Nat.add_le_add_right ha32 1))
            (Nat.div_le_div_right (Nat.add_le_add_right ha21 1))
            (Nat.div_le_div_right (Nat.add_le_add_right ha10 1))
            (by rw [hM2]; clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b; pomega)
            (by rw [hH2]; clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b; pomega)
            (by clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b; pomega)
            (by rw [hM2]; exact half_skew_hi_ceil M a1 a2 a3 hMev ha1M ha2M ha3M ha10b)
            (fun hu => let h := hspL.2.2 (ha_L hu); ⟨h.1, h.2.1⟩) (fun h => by cases h) (by rw [hM2]; exact hms.1)
          have hr1 := ih (n - 1) (depth + 1) (rem - 1) false useH false
            (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)
            (Nat.le_add_left 2 j') (by pomega) (by pomega) (by pomega) (fun h => Or.inr (hd0 (by pomega)).2)
            (Nat.div_le_div_right ha32)
            (Nat.div_le_div_right ha21)
            (Nat.div_le_div_right ha10)
            (by rw [hM2]; exact Nat.div_le_div_right ha0M)
            (by rw [hH2]; clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b; pomega)
            (by clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b; pomega)
            (by rw [hM2]; exact half_skew_hi_floor M a1 a2 a3 hMev ha1M ha2M ha3M ha10b)
            (fun h => by cases h)
            (fun hu => by
              have h := hspR.2.2 (by have hh := ha_H hu; exact ⟨fun h0 => Nat.add_comm (M - a1) (M - a2) ▸ hh.1 h0, fun h1 => Nat.add_comm (M - a1) (M - a2) ▸ hh.2 h1⟩)
              rw [hM2]; clear hstL hstR ha_id ha_L ha_H hL hH hm h32 h21 h10 h0M hspan h9 h10b
              have hd : ∀ x, x ≤ M → M / 2 - x / 2 = (M - x + 1) / 2 := fun x hx => by pomega
              rw [hd a0 ha0M, hd a1 ha1M, hd a2 ha2M, hd a3 ha3M]
              exact ⟨fun h0 => Nat.add_comm ((M - a2 + 1) / 2) ((M - a1 + 1) / 2) ▸ h.1 h0,
                     fun h1 => Nat.add_comm ((M - a2 + 1) / 2) ((M - a1 + 1) / 2) ▸ h.2.1 h1⟩)
            (by rw [hM2]; exact hms.2)
          have hrew : ∀ w, w < 2 ^ n → applyCEs (prunedF2 n lv useL useH depth isLeft) (quadInit lv z0 z1 z2 z3) w =
              applyCEs (prunedDelta n 1 (M - 2) lo3 hi3 nb nt)
                (applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit lv a0 a1 a2 a3)) w := fun w hw => by
            rw [hf2_eq, applyCEs_append, applyCEs_congr (2 ^ n) _ _ _ hrest_b hα_eq w hw, applyCEs_append]
          suffices hcomb : NodePost n rem a0 a1 a2 a3
              (applyCEs (prunedDelta n 1 (M - 2) lo3 hi3 nb nt)
                (applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit lv a0 a1 a2 a3))) by
            clear hf2_eq hα_eq hrest_b h0g h1g hαL hαR ih hstep hr0 hr1 hspL hspR hms hm_after ha_id ha_L ha_H hkeep_std hL hH hm hstL hstR
            cases rem with
            | zero =>
              simp only [NodePost] at hcomb ⊢
              refine ⟨fun h w hw => by rw [hrew w hw, ← ha_sum]; exact hcomb.1 (by omega) w hw, fun h => ?_⟩
              by_cases h2' : absDelta a0 a1 a2 a3 = 2
              · exact (hcomb.2 h2').imp (fun hc w hw => by rw [hrew w hw, ← ha_sum]; exact hc w hw)
                  (fun ⟨a, b, c, hs⟩ => ⟨by omega, by omega, by omega, fun w hw => by rw [hrew w hw, ← ha_sum]; exact hs w hw⟩)
              · exact Or.inl fun w hw => by rw [hrew w hw, ← ha_sum]; exact hcomb.1 (by omega) w hw
            | succ r0 =>
              simp only [NodePost] at hcomb ⊢
              refine ⟨fun h w hw => by rw [hrew w hw, ← ha_sum]; exact hcomb.1 (by omega) w hw, fun h => ?_⟩
              by_cases h2' : absDelta a0 a1 a2 a3 = 2 ^ (r0 + 1) + 1
              · exact (hcomb.2 h2').imp (fun hc w hw => by rw [hrew w hw, ← ha_sum]; exact hc w hw)
                  (fun ⟨a, b, c, hs⟩ => ⟨by omega, by omega, by omega, fun w hw => by rw [hrew w hw, ← ha_sum]; exact hs w hw⟩)
              · exact Or.inl fun w hw => by rw [hrew w hw, ← ha_sum]; exact hcomb.1 (by omega) w hw
          clear hrew hf2_eq hα_eq hrest_b h0g h1g hαL hαR ih hm_after hms hL hH
          have hv0' : NodePost (n - 1) (rem - 1) ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2)
              (fun x => applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit lv a0 a1 a2 a3) (i0Map x)) :=
            nodePost_congr (n - 1) (rem - 1) _ _ _ _ _ _ (fun x hx => (hstep.1 x hx).symm) hr0
          have hv1' : NodePost (n - 1) (rem - 1) (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)
              (fun x => applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit lv a0 a1 a2 a3) (i1Map x)) :=
            nodePost_congr (n - 1) (rem - 1) _ _ _ _ _ _ (fun x hx => (hstep.2 x hx).symm) hr1
          clear hr0 hr1 hstep
          revert hv0' hv1'
          generalize applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit lv a0 a1 a2 a3) = mid
          clear ε0 ε1
          intro hv0' hv1'
          refine combine_prunedDelta n rem 1 (M - 2) lo3 hi3 nb nt a0 a1 a2 a3 (by pomega)
            (Or.inr rfl) (Or.inr rfl) (by cases useL <;> simp [lo3]) (by cases useH <;> simp [hi3, M])
            ha32 ha21 ha10 ha0M
            (f2a_cov3 M a0 a1 a2 a3 useL useH hM16 hMev ha32 ha21 ha10 ha0M ha9 ha10b ha_noLR.1 ha_noLR.2 ha_L ha_H)
            (fun hrem U V hU hV hUo hVo => by
              have haa := half_sum_add M a0 a1 a2 a3 hMev ha0M ha1M ha2M ha3M
              dsimp only at haa; rw [← hU, ← hV] at haa
              have ⟨hUsR, hVsR⟩ := half_sum_dual M a0 a1 a2 a3 hMev ha0M ha1M ha2M ha3M
              rw [← hV] at hUsR; rw [← hU] at hVsR
              rw [← hU, ← hV] at hspL; rw [hUsR, hVsR] at hspR
              have h4lo : 4 < U + V := Nat.lt_of_not_le fun hle => hspL.2.1 hle ⟨hUo, hVo⟩
              have hoddR := half_sum_dual_odd M U V haa.2.2.2 (Nat.le_trans haa.2.1 haa.2.2.2) hUo hVo
              have h4hi : U + V + 4 < 4 * M := Nat.lt_of_not_le fun hge => hspR.2.1 (by clear hU hV hUsR hVsR hstL hstR ha_id ha_L ha_H; pomega) hoddR
              cases rem with
              | zero => exact absurd hrem (Nat.not_le_of_lt Nat.zero_lt_one)
              | succ r0 =>
                by_cases hge2 : depth = 0 ∨ 2 ≤ depth ∨ 1 ≤ r0
                · by_cases hdz : depth = 0
                  · subst hdz
                    dsimp only [nb, nt, dropBounds]; unfold keepEvenRank; exact decide_eq_true (by clear hU hV hUsR hVsR hstL hstR ha_id ha_L ha_H; pomega)
                  · clear hU hV hUsR hVsR
                    have h' : 2 ≤ depth ∨ 1 ≤ r0 := by clear hstL hstR ha_id ha_L ha_H; pomega
                    exact (hkeep_std r0 z0 z1 z2 z3 rfl h' (by pomega) h32 h21 h10 h0M hm).1 (U / 2 + V / 2) (by clear hstL hstR ha_id ha_L ha_H; pomega)
                · have hd1' : depth = 1 ∧ r0 = 0 := by clear hU hV hUsR hVsR hstL hstR ha_id ha_L ha_H; pomega
                  rcases hd1' with ⟨rfl, rfl⟩
                  simp only [MarginOk] at hm; simp only [nb, nt, dropBounds]
                  unfold keepEvenRank; apply decide_eq_true
                  by_cases hodd : (U / 2 + V / 2) % 2 = 1
                  · exact Or.inl hodd
                  · right
                    have hzsum : U + V = z0 + z1 + z2 + z3 := haa.1.trans ha_sum
                    clear ha_ord ha32 ha21 ha10 ha0M haspan ha9 ha10b ha1M ha2M ha3M ha_L ha_H ha_delta ha_noLR hoddR haa h4 h2 hM2 hH2 hHev hH4
                    constructor
                    · cases isLeft
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
                        by_cases h6 : z0 + z1 + z2 + z3 = 6
                        · have hz3 : z3 = 1 := by clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                          have h11 : z1 = 1 ∧ z2 = 1 := hm.2.2.1 trivial hz3 h6
                          have hz0 : z0 = 3 := by clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                          rw [hz0, h11.1, h11.2, hz3] at hstL
                          simp only [alphaStepL, and_self, ↓reduceIte, show (3 = 1) = False by decide, Prod.mk.injEq] at hstL
                          have ha := ha_id.2 (by clear hU hV hUsR hVsR hstL hstR ha_id; pomega)
                          rw [ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ← hstL.1, ← hstL.2.1, ← hstL.2.2.1, ← hstL.2.2.2] at hU
                          exact absurd hUo (by rw [hU]; decide)
                        · clear hU hV hUsR hVsR hstL hstR ha_id hm; pomega
                      · simp only [↓reduceIte] at hm; clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                    · cases isLeft
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hm; clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                      · simp only [↓reduceIte] at hm
                        by_cases h6 : z0 + z1 + z2 + z3 + 6 = 4 * M
                        · have hz0 : M - z0 = 1 := by clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                          have h11 : M - z1 = 1 ∧ M - z2 = 1 := hm.2.2.2 trivial hz0 h6
                          have hz3 : M - z3 = 3 := by clear hU hV hUsR hVsR hstL hstR ha_id; pomega
                          have hb := ha_id.1 (by clear hU hV hUsR hVsR hstL hstR ha_id; pomega)
                          rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hz3, h11.2, h11.1, hz0] at hstR
                          simp only [alphaStepL, and_self, ↓reduceIte, show (3 = 1) = False by decide, Prod.mk.injEq] at hstR
                          have hdM : d0 ≤ M ∧ d1 ≤ M ∧ d2 ≤ M ∧ d3 ≤ M := by
                            rw [← hstR.1, ← hstR.2.1, ← hstR.2.2.1, ← hstR.2.2.2]; clear hU hV hUsR hVsR hstL hstR ha_id hm; pomega
                          rw [show M - a3 = d0 from Nat.sub_sub_self hdM.1, show M - a2 = d1 from Nat.sub_sub_self hdM.2.1,
                              show M - a1 = d2 from Nat.sub_sub_self hdM.2.2.1, show M - a0 = d3 from Nat.sub_sub_self hdM.2.2.2,
                              ← hstR.1, ← hstR.2.1, ← hstR.2.2.1, ← hstR.2.2.2] at hUsR
                          clear hU hV hVsR hstL hstR ha_id hm; pomega
                        · clear hU hV hUsR hVsR hstL hstR ha_id hm; pomega)
            (fun hrem => by
              subst hrem
              clear h4 h2 hM2 hH2 hHev hH4 ha_L ha_H ha_noLR ha_ord ha1M ha2M ha3M
              by_cases hdz : depth = 0
              · subst hdz; dsimp only [nb, nt, dropBounds]; unfold keepEvenRank
                clear hstL hstR ha_id
                refine ⟨fun _ _ _ _ => decide_eq_true (by pomega), fun hd3 B hB => ?_⟩
                unfold absDelta at hd3
                exact ⟨decide_eq_true (by split at hd3 <;> pomega), decide_eq_true (by split at hd3 <;> pomega)⟩
              · by_cases hd2 : 2 ≤ depth
                · have hk := hkeep_std 0 z0 z1 z2 z3 rfl (Or.inl hd2) (by pomega) h32 h21 h10 h0M hm
                  clear hstL hstR ha_id ha32 ha21 ha10 ha0M haspan ha9 ha10b hm
                  exact ⟨fun B hB _ _ => hk.1 B (by pomega), fun _ B hB => hk.2 B (by pomega)⟩
                · have : depth = 1 := by clear hstL hstR ha_id; pomega
                  subst this; simp only [MarginOk] at hm; simp only [nb, nt, dropBounds]
                  exact ⟨fun B _ hBlo hBhi => by unfold keepEvenRank; exact decide_eq_true (by clear hstL hstR ha_id hm; pomega), fun hd3 B hB => by
                    have hlb : 9 ≤ a0 + a1 + a2 + a3 := by
                      cases isLeft
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hm
                        have ha := ha_id.2 (by clear hstL hstR ha_id hd3 hdsub; pomega)
                        rw [ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2] at hd3
                        rw [ha_sum]
                        exact alphaStepL_delta3_lb z0 z1 z2 z3 h32 h21 h10 hm.1 h9 (by rw [hstL]; exact hd3)
                      · simp only [↓reduceIte] at hm; have hz3_2 : 2 ≤ z3 := hm.1
                        have hodd_a := absDelta_odd_sum a0 a1 a2 a3 hd3
                        rw [ha_sum] at hodd_a ⊢; clear hstL hstR ha_id hm hdsub hd3 ha32 ha21 ha10 ha0M haspan ha9 ha10b; pomega
                    have hub : a0 + a1 + a2 + a3 + 9 ≤ 4 * M := by
                      cases isLeft
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hm; have hs_2 : 2 ≤ M - z0 := hm.2.1
                        have hodd_a := absDelta_odd_sum a0 a1 a2 a3 hd3
                        rw [ha_sum] at hodd_a ⊢; clear hstL hstR ha_id hm hdsub hd3 ha32 ha21 ha10 ha0M haspan ha9 ha10b; pomega
                      · simp only [↓reduceIte] at hm
                        have hb := ha_id.1 (by clear hstL hstR ha_id hd3 hdsub; pomega)
                        rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hstR
                        have hd3' : absDelta d0 d1 d2 d3 = 3 := by
                          have hd := absDelta_dual M a0 a1 a2 a3 ha0M (Nat.le_trans ha10 ha0M) (Nat.le_trans ha21 (Nat.le_trans ha10 ha0M)) (Nat.le_trans ha32 (Nat.le_trans ha21 (Nat.le_trans ha10 ha0M)))
                          rw [hdsub.1, hdsub.2.1, hdsub.2.2.1, hdsub.2.2.2] at hd; exact hd.trans hd3
                        have h9R := alphaStepL_delta3_lb (M - z3) (M - z2) (M - z1) (M - z0)
                          (Nat.sub_le_sub_left h10 M) (Nat.sub_le_sub_left h21 M) (Nat.sub_le_sub_left h32 M)
                          hm.2.1 (Nat.add_comm (M - z1) (M - z2) ▸ h10b) (by rw [hstR]; exact hd3')
                        clear hstL hstR ha_id hm hb hd3 hd3' hdsub ha32 ha21 ha10 ha0M haspan ha9 ha10b; pomega
                    exact (keepEvenRank_of_margin M 1 1 _ B (by clear hstL hstR ha_id hm hd3 hdsub; pomega) (by clear hstL hstR ha_id hm hd3 hdsub; pomega)).2 hB⟩)
            mid hv0' hv1'

/-! ### Section 6: Exact Tree Comparator Counting & Van Voorhis Construction 1 -/

private theorem filter_range_keepEvenRank_len (lo3 hi3 M nBot nTop : Nat)
    (hlo : 1 ≤ lo3 ∧ lo3 ≤ 3) (hhi : 2 * M - 4 ≤ hi3 ∧ hi3 ≤ 2 * M - 2)
    (hnb : 1 ≤ nBot) (hnt : 1 ≤ nTop) (hdisj : nBot + nTop + 2 ≤ M) :
    ((List.range (hi3 - lo3)).filter fun j => keepEvenRank M nBot nTop (lo3 + j)).length =
      (hi3 / 2 - lo3 / 2) + (M - 2 - nBot - nTop) := by
  have hcount : ∀ a b : Nat, a ≤ b →
      ((List.range (b - a)).filter fun j => decide ((a + j) % 2 = 1)).length = b / 2 - a / 2 := by
    intro a b hab
    have hgen : ∀ t, ((List.range t).filter fun j => decide ((a + j) % 2 = 1)).length = (a + t) / 2 - a / 2 := fun t => by
      induction t with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
        by_cases h : (a + k) % 2 = 1 <;> simp [h] <;> omega
    simpa [Nat.add_sub_cancel' hab] using hgen (b - a)
  have hcount_ev : ∀ a b L R : Nat, a ≤ 2 * L → 2 * R ≤ b → L ≤ R →
      ((List.range (b - a)).filter fun j => decide ((a + j) % 2 = 0 ∧ L ≤ (a + j) / 2 ∧ (a + j) / 2 < R)).length = R - L := by
    intro a b L R ha hb hLR
    have hgen : ∀ t, ((List.range t).filter fun j => decide ((a + j) % 2 = 0 ∧ L ≤ (a + j) / 2 ∧ (a + j) / 2 < R)).length =
        min ((a + t + 1) / 2) R - L := fun t => by
      induction t with
      | zero => simp; omega
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
        by_cases h : (a + k) % 2 = 0 ∧ L ≤ (a + k) / 2 ∧ (a + k) / 2 < R <;> simp [h] <;> omega
    have := hgen (b - a); rw [Nat.add_sub_cancel' (by omega)] at this; omega
  have hsplit : ∀ (xs : List Nat) (p q : Nat → Bool), (∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) →
      (xs.filter fun x => p x || q x).length = (xs.filter p).length + (xs.filter q).length := by
    intro xs p q hdis
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx := hdis x (List.mem_cons_self ..)
      have ihr := ih fun y hy => hdis y (List.mem_cons_of_mem _ hy)
      simp only [List.filter_cons]
      cases hp : p x <;> cases hq : q x <;> simp_all <;> omega
  have heq : (fun j => keepEvenRank M nBot nTop (lo3 + j)) =
      (fun j => decide ((lo3 + j) % 2 = 1) || decide ((lo3 + j) % 2 = 0 ∧ nBot + 1 ≤ (lo3 + j) / 2 ∧ (lo3 + j) / 2 < M - 1 - nTop)) := by
    funext j; unfold keepEvenRank
    rcases (show (lo3 + j) % 2 = 1 ∨ (lo3 + j) % 2 = 0 by omega) with h | h
    · simp only [h, true_or, decide_true, Bool.true_or]
    · simp only [h, show (0 : Nat) ≠ 1 by decide, false_or, true_and, decide_false, Bool.false_or]
      exact decide_eq_decide.mpr (by omega)
  rw [heq, hsplit _ _ _ (fun j _ ⟨h1, h2⟩ => by simp at h1 h2; omega),
      hcount lo3 hi3 (by omega), hcount_ev lo3 hi3 (nBot + 1) (M - 1 - nTop) (by omega) (by omega) (by omega)]
  omega

private theorem prunedF2_sub_length (lv : Nat) :
    ∀ n depth (useL useH isLeft : Bool),
      2 ≤ lv → 2 ≤ depth → n = 2 * lv + depth →
      3 * (prunedF2 n lv useL useH depth isLeft).length + 12 * (2 ^ (lv - 1) - 1) + 2 ^ depth * (4 ^ (lv - 1) - 1) =
        3 * (lv - 1) * 2 ^ n := by
  induction lv with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    cases k with
    | zero => intro _ _ _ _ _ h; omega
    | succ j =>
      intro n depth useL useH isLeft _ hd hn
      let M := 2 ^ (n - 2); let nb := (dropBounds depth isLeft).1; let nt := (dropBounds depth isLeft).2
      have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
      have h2d : 4 ≤ 2 ^ depth := by calc 4 = 2 ^ 2 := by decide
                                         _ ≤ 2 ^ depth := Nat.pow_le_pow_right (by omega) hd
      have hnb_sum : 1 ≤ nb ∧ 1 ≤ nt ∧ nb + nt = 2 ^ depth - 1 := by
        cases depth with | zero => omega | succ d => cases d with | zero => omega | succ d' =>
          have : 2 ^ (d' + 2) = 2 * 2 ^ (d' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          dsimp only [nb, nt, dropBounds]; cases isLeft <;> simp <;> omega
      have hdM : 4 * 2 ^ depth ≤ M := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show depth + 2 ≤ n - 2 by omega)
        rwa [Nat.pow_add, Nat.mul_comm] at this
      have hdelta_α : (alphaNet n (j + 2) ++ prunedDelta n 1 (M - 2) (if useL then 3 else 2) (2 * M - if useH then 4 else 3) nb nt).length =
          2 ^ n - 4 - 2 ^ depth := by
        simp only [List.length_append, alphaNet, List.length_cons, List.length_nil, prunedDelta,
                   deltaS1Band, deltaS2Band, deltaS3Pruned, List.length_map, List.length_range]
        rw [filter_range_keepEvenRank_len _ _ M nb nt (by cases useL <;> simp) (by cases useH <;> simp <;> omega)
            hnb_sum.1 hnb_sum.2.1 (by omega)]
        cases useL <;> cases useH <;> simp <;> omega
      cases j with
      | zero =>
        simp only [prunedF2, show 2 - 1 = 1 by rfl, Nat.pow_one]
        rw [hdelta_α]; omega
      | succ j' =>
        have h0 := ih (n - 1) (depth + 1) useL false true (by omega) (by omega) (by omega)
        have h1 := ih (n - 1) (depth + 1) false useH false (by omega) (by omega) (by omega)
        have h2d1 : 2 ^ (depth + 1) = 2 * 2 ^ depth := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2j : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h4j : 4 ^ (j' + 2) = 4 * 4 ^ (j' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hp2pos : 1 ≤ 2 ^ (j' + 1) := Nat.two_pow_pos _
        have hp4pos : 1 ≤ 4 ^ (j' + 1) := Nat.one_le_pow _ _ (by omega)
        have hmul : 3 * (j' + 2) * 2 ^ n = 2 * (3 * (j' + 1) * 2 ^ (n - 1)) + 3 * 2 ^ n := by
          have : (j' + 2) * 2 ^ n = (j' + 1) * (2 * 2 ^ (n - 1)) + 2 ^ n := by rw [h2, Nat.succ_mul]
          rw [Nat.mul_assoc 3, this, Nat.mul_add]; congr 1; ac_rfl
        have hstep_len : (prunedF2 n (j' + 3) useL useH depth isLeft).length =
            (prunedF2 (n - 1) (j' + 2) useL false (depth + 1) true).length +
            (prunedF2 (n - 1) (j' + 2) false useH (depth + 1) false).length + (2 ^ n - 4 - 2 ^ depth) := by
          dsimp only [M, nb, nt] at hdelta_α
          cases useL <;> cases useH
          · simp only [prunedF2, List.length_append, substNet, List.length_map, prunedDelta,
                       deltaS1Band, deltaS2Band, deltaS3Pruned, List.length_range]
            rw [filter_range_keepEvenRank_len 1 (2 * 2 ^ (n - 2) - 2) (2 ^ (n - 2)) (dropBounds depth isLeft).1 (dropBounds depth isLeft).2
                (by omega) (by omega) hnb_sum.1 hnb_sum.2.1 (by omega)]
            dsimp only [M, nb, nt] at hnb_sum hdM; omega
          all_goals
            simp only [prunedF2, List.length_append, substNet, List.length_map, ↓reduceIte, Bool.false_eq_true,
                       alphaNet, List.length_cons, List.length_nil, prunedDelta, deltaS1Band, deltaS2Band,
                       deltaS3Pruned, List.length_range]
            rw [filter_range_keepEvenRank_len _ _ (2 ^ (n - 2)) (dropBounds depth isLeft).1 (dropBounds depth isLeft).2
                (by omega) (by omega) hnb_sum.1 hnb_sum.2.1 (by omega)]
            dsimp only [M, nb, nt] at hnb_sum hdM; omega
        simp only [Nat.add_sub_cancel] at h0 h1 ⊢
        rw [hstep_len, hmul, h2j, h4j]
        rw [h2d1] at h0 h1
        have h2mul : 2 * 2 ^ depth * (4 ^ (j' + 1) - 1) + 2 * 2 ^ depth * (4 ^ (j' + 1) - 1) + 3 * 2 ^ depth =
            2 ^ depth * (4 * 4 ^ (j' + 1) - 1) := by
          rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one,
              show 2 * 2 ^ depth * 4 ^ (j' + 1) = 2 * (2 ^ depth * 4 ^ (j' + 1)) by rw [Nat.mul_assoc],
              show 2 ^ depth * (4 * 4 ^ (j' + 1)) = 4 * (2 ^ depth * 4 ^ (j' + 1)) by rw [Nat.mul_left_comm]]
          have : 2 ^ depth ≤ 2 ^ depth * 4 ^ (j' + 1) := Nat.le_mul_of_pos_right _ hp4pos
          omega
        generalize (prunedF2 (n - 1) (j' + 2) useL false (depth + 1) true).length = len0 at h0 ⊢
        generalize (prunedF2 (n - 1) (j' + 2) false useH (depth + 1) false).length = len1 at h1 ⊢
        omega

private theorem prunedF2_root_length (r : Nat) (hr : 4 ≤ r) :
    3 * (prunedF2 (2 * r) r true true 0 false).length + 4 ^ (r - 1) + 12 * 2 ^ (r - 1) =
      3 * (r - 1) * 4 ^ r + 1 := by
  cases r with | zero => omega | succ r1 =>
  cases r1 with | zero => omega | succ r2 =>
  cases r2 with | zero => omega | succ r3 =>
  cases r3 with | zero => omega | succ m =>
  have hsub := fun (uL uH isL : Bool) =>
    prunedF2_sub_length (m + 2) (2 * m + 6) 2 uL uH isL (by omega) (by omega) (by omega)
  have h40 := hsub true false true; have h41 := hsub false false false
  have h42 := hsub false false true; have h43 := hsub false true false
  have hp_r : 2 ^ (2 * (m + 4)) = 4 ^ (m + 4) := (pow4_eq_pow2_two (m + 4)).symm
  have hp_r1 : 2 ^ (2 * (m + 4) - 1) = 2 * 4 ^ (m + 3) := by
    have := two_pow_pred_mul (2 * (m + 4)) (by omega); rw [hp_r, show 4 ^ (m + 4) = 4 * 4 ^ (m + 3) by rw [Nat.pow_succ, Nat.mul_comm]] at this; omega
  have hp_r2 : 2 ^ (2 * m + 6) = 4 ^ (m + 3) := by rw [show 2 * m + 6 = 2 * (m + 3) by omega, ← pow4_eq_pow2_two]
  have h4eq : 4 ^ (m + 3) = 4 * 4 ^ (m + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4eq2 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4eq0 : 4 ^ (m + 4) = 4 * 4 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2eq : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by rw [show m + 3 = (m + 1) + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have h4pos : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  have h2pos : 1 ≤ 2 ^ (m + 1) := Nat.two_pow_pos _
  have hd0_len : (prunedDelta (2 * (m + 4)) 1 (2 ^ (2 * (m + 4) - 2) - 2) 3 (2 * 2 ^ (2 * (m + 4) - 2) - 4) 0 0).length =
      4 ^ (m + 4) - 13 := by
    have hM : 2 ^ (2 * (m + 4) - 2) = 4 ^ (m + 3) := by rw [show 2 * (m + 4) - 2 = 2 * (m + 3) by omega, ← pow4_eq_pow2_two]
    have hall : ((List.range (2 * 4 ^ (m + 3) - 4 - 3)).filter fun j => keepEvenRank (4 ^ (m + 3)) 0 0 (3 + j)) =
        List.range (2 * 4 ^ (m + 3) - 4 - 3) := List.filter_eq_self.mpr fun j hj => by
      have := List.mem_range.mp hj; unfold keepEvenRank; exact decide_eq_true (by omega)
    simp only [prunedDelta, deltaS1Band, deltaS2Band, deltaS3Pruned, hM, List.length_append, List.length_map, hall, List.length_range]
    omega
  have hd1_len : ∀ uL uH : Bool, (uL = true ∧ uH = false ∨ uL = false ∧ uH = true) →
      (prunedDelta (2 * (m + 4) - 1) 1 (2 ^ (2 * (m + 4) - 1 - 2) - 2) (if uL then 3 else 2) (2 * 2 ^ (2 * (m + 4) - 1 - 2) - if uH then 4 else 3) 1 1).length =
      2 * 4 ^ (m + 3) - 13 := fun uL uH h => by
    have hM : 2 ^ (2 * (m + 4) - 1 - 2) = 2 * 4 ^ (m + 2) := by
      rw [show 2 * (m + 4) - 1 - 2 = 2 * (m + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm, ← pow4_eq_pow2_two]
    simp only [prunedDelta, deltaS1Band, deltaS2Band, deltaS3Pruned, hM, List.length_append, List.length_map, List.length_range]
    rw [filter_range_keepEvenRank_len _ _ (2 * 4 ^ (m + 2)) 1 1 (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
        (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega) (by omega) (by omega) (by omega)]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
  have hunf : (prunedF2 (2 * (m + 4)) (m + 4) true true 0 false).length =
      6 + (6 + (prunedF2 (2 * m + 6) (m + 2) true false 2 true).length +
               (prunedF2 (2 * m + 6) (m + 2) false false 2 false).length + (2 * 4 ^ (m + 3) - 13)) +
          (6 + (prunedF2 (2 * m + 6) (m + 2) false false 2 true).length +
               (prunedF2 (2 * m + 6) (m + 2) false true 2 false).length + (2 * 4 ^ (m + 3) - 13)) +
          (4 ^ (m + 4) - 13) := by
    have hr_sub : 2 * (m + 4) - 1 - 1 = 2 * m + 6 := by omega
    have hstep1 : prunedF2 (2 * (m + 4)) (m + 4) true true 0 false =
        alphaNet (2 * (m + 4)) (m + 4) ++
          substNet i0Map (prunedF2 (2 * (m + 4) - 1) (m + 3) true false 1 true) ++
          substNet i1Map (prunedF2 (2 * (m + 4) - 1) (m + 3) false true 1 false) ++
          prunedDelta (2 * (m + 4)) 1 (2 ^ (2 * (m + 4) - 2) - 2) 3 (2 * 2 ^ (2 * (m + 4) - 2) - 4) 0 0 := rfl
    have hstepL : prunedF2 (2 * (m + 4) - 1) (m + 3) true false 1 true =
        alphaNet (2 * (m + 4) - 1) (m + 3) ++
          substNet i0Map (prunedF2 (2 * (m + 4) - 1 - 1) (m + 2) true false 2 true) ++
          substNet i1Map (prunedF2 (2 * (m + 4) - 1 - 1) (m + 2) false false 2 false) ++
          prunedDelta (2 * (m + 4) - 1) 1 (2 ^ (2 * (m + 4) - 1 - 2) - 2) 3 (2 * 2 ^ (2 * (m + 4) - 1 - 2) - 3) 1 1 := rfl
    have hstepR : prunedF2 (2 * (m + 4) - 1) (m + 3) false true 1 false =
        alphaNet (2 * (m + 4) - 1) (m + 3) ++
          substNet i0Map (prunedF2 (2 * (m + 4) - 1 - 1) (m + 2) false false 2 true) ++
          substNet i1Map (prunedF2 (2 * (m + 4) - 1 - 1) (m + 2) false true 2 false) ++
          prunedDelta (2 * (m + 4) - 1) 1 (2 ^ (2 * (m + 4) - 1 - 2) - 2) 2 (2 * 2 ^ (2 * (m + 4) - 1 - 2) - 4) 1 1 := rfl
    have hdl := hd1_len true false (Or.inl ⟨rfl, rfl⟩)
    have hdr := hd1_len false true (Or.inr ⟨rfl, rfl⟩)
    simp only [↓reduceIte, Bool.false_eq_true] at hdl hdr
    rw [hstep1, hstepL, hstepR]
    simp only [List.length_append, substNet, List.length_map, hd0_len, hdl, hdr,
               hr_sub, alphaNet, List.length_cons, List.length_nil]
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 4 - 1 = m + 3 by omega, hp_r2, show (2 : Nat) ^ 2 = 4 by decide] at h40 h41 h42 h43 ⊢
  rw [hunf]
  have hmul_m : 3 * (m + 3) * 4 ^ (m + 4) = 4 * (3 * (m + 1) * 4 ^ (m + 3)) + 2 * 3 * 4 ^ (m + 4) := by
    rw [h4eq0, show m + 3 = (m + 1) + 2 by omega, Nat.mul_add 3, Nat.add_mul,
        show 3 * (m + 1) * (4 * 4 ^ (m + 3)) = 4 * (3 * (m + 1) * 4 ^ (m + 3)) by ac_rfl]
  have hsub4 : 4 * (4 ^ (m + 1) - 1) = 4 ^ (m + 2) - 4 := by rw [Nat.mul_sub, Nat.mul_one, h4eq2]
  have hsub2 : 12 * (2 ^ (m + 1) - 1) = 3 * 2 ^ (m + 3) - 12 := by rw [Nat.mul_sub, Nat.mul_one, h2eq]; omega
  rw [hsub4, hsub2] at h40 h41 h42 h43
  rw [show m + 1 + 1 + 1 + 1 = m + 4 from rfl] at ⊢
  rw [hmul_m]
  have h40' : 3 * (prunedF2 (2 * m + 6) (m + 2) true false 2 true).length + (3 * 2 ^ (m + 3) - 12) + (4 ^ (m + 2) - 4) = 3 * (m + 1) * 4 ^ (m + 3) := h40
  have h41' : 3 * (prunedF2 (2 * m + 6) (m + 2) false false 2 false).length + (3 * 2 ^ (m + 3) - 12) + (4 ^ (m + 2) - 4) = 3 * (m + 1) * 4 ^ (m + 3) := h41
  have h42' : 3 * (prunedF2 (2 * m + 6) (m + 2) false false 2 true).length + (3 * 2 ^ (m + 3) - 12) + (4 ^ (m + 2) - 4) = 3 * (m + 1) * 4 ^ (m + 3) := h42
  have h43' : 3 * (prunedF2 (2 * m + 6) (m + 2) false true 2 false).length + (3 * 2 ^ (m + 3) - 12) + (4 ^ (m + 2) - 4) = 3 * (m + 1) * 4 ^ (m + 3) := h43
  omega

/-- Exact parity-corner input extraction after `gamma1 r γ ++ gamma2 r` for any `2^r × 2^r` Young diagram. -/
private theorem exists_pow2_bracket (d : Nat) (hd : 3 ≤ d) :
    ∃ k : Nat, 2 ^ (k + 1) + 1 ≤ d ∧ d ≤ 2 ^ (k + 2) := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn3 : n < 3
    · exact ⟨0, by omega, by omega⟩
    · rcases ih (by omega) with ⟨k, hlo, hhi⟩
      by_cases heq : n = 2 ^ (k + 2)
      · exact ⟨k + 1, by rw [show k + 1 + 1 = k + 2 by omega]; omega, by rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ]; have := Nat.two_pow_pos (k + 2); omega⟩
      · exact ⟨k, by omega, by omega⟩

private theorem vanVoorhis_construction1 (r : Nat) (sortR youngR : List (Nat × Nat))
    (hS : IsSortingNet (2 ^ r) sortR) (hY : IsYoungMerger r youngR) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (4 ^ r) net ∧ net.length = 2 * 2 ^ r * sortR.length + youngR.length := by
  let M := 2 ^ r
  have hM2 : M * M = 4 ^ r := by dsimp only [M]; rw [← Nat.mul_pow]
  have hMpos : 0 < M := Nat.two_pow_pos r
  let rowMap : Nat → Nat → Nat := fun i j => i * M + j
  let colMap : Nat → Nat → Nat := fun j i => i * M + j
  let net := mapCopies M rowMap sortR ++ mapCopies M colMap sortR ++ youngR
  have hS_b : ∀ g ∈ sortR, g.1 < M ∧ g.2 < M := fun g hg => ⟨Nat.lt_trans (hS.1 g hg).1 (hS.1 g hg).2, (hS.1 g hg).2⟩
  have hrow_inj : ∀ i1 j1 i2 j2, i1 < M → j1 < M → i2 < M → j2 < M → rowMap i1 j1 = rowMap i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 _ hj1 _ hj2 h; unfold rowMap at h
    have hq : i1 = i2 := by
      have h1 : (i1 * M + j1) / M = i1 := by rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj1, Nat.add_zero]
      have h2 : (i2 * M + j2) / M = i2 := by rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj2, Nat.add_zero]
      rw [← h1, ← h2, h]
    subst hq; exact ⟨rfl, by omega⟩
  have hcol_inj : ∀ j1 i1 j2 i2, j1 < M → i1 < M → j2 < M → i2 < M → colMap j1 i1 = colMap j2 i2 → j1 = j2 ∧ i1 = i2 :=
    fun j1 i1 j2 i2 hj1 hi1 hj2 hi2 h => let p := hrow_inj i1 j1 i2 j2 hi1 hj1 hi2 hj2 h; ⟨p.2, p.1⟩
  refine ⟨net, ⟨?_, fun v => ?_⟩, ?_⟩
  · intro g hg; simp only [net, List.mem_append] at hg
    rcases hg with (h1 | h2) | h3
    · rcases mapCopies_mem M rowMap sortR g h1 with ⟨i, hi, p, hp, rfl⟩
      have := hS.1 p hp; have : i * M + M ≤ M * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hi
      unfold rowMap; omega
    · rcases mapCopies_mem M colMap sortR g h2 with ⟨j, hj, p, hp, rfl⟩
      have hpS := hS.1 p hp
      have hle1 : p.1 * M + M ≤ p.2 * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hpS.1
      have hle2 : p.2 * M + M ≤ M * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hpS.2
      unfold colMap; omega
    · exact hY.1 g h3
  · dsimp only [net]; rw [applyCEs_append, applyCEs_append]
    let v1 := applyCEs (mapCopies M rowMap sortR) v
    let v2 := applyCEs (mapCopies M colMap sortR) v1
    have hv1_row : ∀ i j1 j2, i < M → j1 ≤ j2 → j2 < M → v1 (i * M + j1) = true → v1 (i * M + j2) = true := fun i j1 j2 hi h12 hj2 h1 => by
      have ha := (applyCEs_mapCopies M M rowMap hrow_inj sortR hS_b v).1 i j1 hi (by omega)
      have hb := (applyCEs_mapCopies M M rowMap hrow_inj sortR hS_b v).1 i j2 hi hj2
      dsimp only [v1, rowMap] at ha hb h1 ⊢; rw [ha] at h1; rw [hb]
      exact hS.2 (fun t => v (i * M + t)) j1 j2 h12 hj2 h1
    let mat : Nat → Nat → Bool := fun i j => v2 (i * M + j)
    have hmat_Y : IsYoungDiagram M M mat := fun i1 i2 j1 j2 hi12 hi2 hj12 hj2 h1 => by
      have hrow_le : mat i1 j1 = true → mat i2 j1 = true := fun hm1 => by
        have ha := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j1 i1 (by omega) (by omega)
        have hb := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j1 i2 (by omega) hi2
        dsimp only [mat, v2, colMap] at ha hb hm1 ⊢; rw [ha] at hm1; rw [hb]
        exact hS.2 (fun t => v1 (t * M + j1)) i1 i2 hi12 hi2 hm1
      have ha := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j1 i2 (by omega) hi2
      have hb := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j2 i2 hj2 hi2
      have hm1 := hrow_le h1
      dsimp only [mat, v2, colMap] at ha hb hm1 ⊢; rw [ha] at hm1; rw [hb]
      let w1 : Nat → Bool := fun t => if t < M then v1 (t * M + j1) else false
      let w2 : Nat → Bool := fun t => if t < M then v1 (t * M + j2) else false
      rw [applyCEs_congr M sortR _ w1 hS_b (fun t ht => by simp [w1, ht]) i2 hi2] at hm1
      rw [applyCEs_congr M sortR _ w2 hS_b (fun t ht => by simp [w2, ht]) i2 hi2]
      exact applyCEs_monotone sortR (fun t ht1 => by
        by_cases ht : t < M
        · simp only [w1, ht, ↓reduceIte] at ht1; simp only [w2, ht, ↓reduceIte]; exact hv1_row t j1 j2 ht hj12 hj2 ht1
        · simp [w1, ht] at ht1) i2 hm1
    have hcongr := applyCEs_congr (4 ^ r) youngR v2 (fun w => mat (w / M) (w % M))
      (fun g hg => ⟨Nat.lt_trans (hY.1 g hg).1 (hY.1 g hg).2, (hY.1 g hg).2⟩)
      (fun w _ => by dsimp only [mat]; have := Nat.div_add_mod w M; rw [Nat.mul_comm] at this; rw [this])
    intro a b hab hb ha
    rw [hcongr a (by omega)] at ha; rw [hcongr b hb]; exact hY.2 mat hmat_Y a b hab hb ha
  · simp only [net, List.length_append, mapCopies_length, M]; rw [← Nat.two_mul, Nat.mul_assoc]

/-! ### Section 7: Public Headline Theorems -/

public section

/-- Exact comparator count of `prunedYoung4Step r` for every `r ≥ 4`:
    matches Van Voorhis (1974)'s `vvYoung4StepLen r` minus `deltaY4 r = (4^(r-1) + 20)/3 - 2^(r-1) - 2*r`. -/
theorem prunedYoung4Step_length (r : Nat) (hr : 4 ≤ r) :
    (prunedYoung4Step r).length = vvYoung4StepLen r - deltaY4 r ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  have hroot := prunedF2_root_length r hr
  have h4eq : 4 ^ r = 4 * 4 ^ (r - 1) := by cases r with | zero => omega | succ k => rw [Nat.pow_succ, Nat.mul_comm]; rfl
  have h4ge : 64 ≤ 4 ^ (r - 1) := by calc 64 = 4 ^ 3 := by decide
                                       _ ≤ 4 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2le : 8 * 2 ^ (r - 1) ≤ 4 ^ (r - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 2 ^ (r - 1) * 2 ^ (r - 1) = 4 ^ (r - 1) := by rw [← Nat.mul_pow]
    have := Nat.mul_le_mul_right (2 ^ (r - 1)) this; omega
  have hrle : ∀ t, 2 * t ≤ 2 ^ t := fun t => by
    induction t with | zero => decide | succ k ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  have hr2 := hrle (r - 1)
  have hdvd : (4 ^ (r - 1) + 20) % 3 = 0 := by
    have hmod : ∀ t, 4 ^ t % 3 = 1 := fun t => by induction t with | zero => rfl | succ k ih => rw [Nat.pow_succ]; omega
    have := hmod (r - 1); omega
  have h3d : 3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by unfold deltaY4; omega
  have hmul : 3 * 4 ^ (r - 1) ≤ (r - 1) * 4 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
  have hlen : (prunedYoung4Step r).length = (4 ^ r - 2 ^ r) / 2 + (prunedF2 (2 * r) r true true 0 false).length := by
    simp only [prunedYoung4Step, gamma2, List.length_append, List.length_map, List.length_range]
  have hmul4 : (r - 1) * 4 ^ r = 4 * ((r - 1) * 4 ^ (r - 1)) := by rw [h4eq, Nat.mul_left_comm]
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := (two_pow_pred_mul r (by omega)).symm
  rw [Nat.mul_assoc 3] at hroot
  unfold vvYoung4StepLen
  exact ⟨by omega, h3d⟩

/-- **All-`r` Pruned Four-Quadrant Young-Diagram Recombination (`r ≥ 4`):**
    Composing `gamma1 r γ` for any `[2^(r-1), 2^(r-1)]` Young merger `γ` with the explicit
    search-free `prunedYoung4Step r = γ2(r) ++ prunedF2(2r, r)` yields a valid `[2^r, 2^r]`
    Young merger strictly saving `deltaY4 r = (4^(r-1) + 20)/3 - 2^(r-1) - 2*r` comparators. -/
theorem exists_pruned_young4_pow2 (r : Nat) (hr : 4 ≤ r)
    (γ : List (Nat × Nat)) (hγ : IsYoungMerger (r - 1) γ) :
    IsYoungMerger r (gamma1 r γ ++ prunedYoung4Step r) ∧
    (gamma1 r γ ++ prunedYoung4Step r).length = 4 * γ.length + (vvYoung4StepLen r - deltaY4 r) ∧
    3 * deltaY4 r + 3 * 2 ^ (r - 1) + 6 * r = 4 ^ (r - 1) + 20 := by
  let h := 2 ^ (r - 1)
  have hh : 2 * h = 2 ^ r := two_pow_pred_mul r (by omega)
  have hhpos : 0 < h := Nat.two_pow_pos (r - 1)
  have h4sub : 4 ^ (r - 1) = h * h := by dsimp only [h]; rw [← Nat.mul_pow]
  have h4r2 : 4 ^ r = 2 ^ (2 * r) := pow4_eq_pow2_two r
  have hM_eq : 2 ^ (2 * r - 2) = h * h := by
    rw [show 2 * r - 2 = 2 * (r - 1) by omega, ← pow4_eq_pow2_two (r - 1), h4sub]
  have hγ_b : ∀ g ∈ γ, g.1 < 4 ^ (r - 1) ∧ g.2 < 4 ^ (r - 1) := fun g hg =>
    ⟨Nat.lt_trans (hγ.1 g hg).1 (hγ.1 g hg).2, (hγ.1 g hg).2⟩
  have hg1_eq : gamma1 r γ = mapCopies 4 (quadIdx r) γ := by
    simp [gamma1, mapCopies, substNet, relabelNet, List.range_succ, List.append_assoc]
  have hf2_v := prunedF2_valid r (2 * r) 0 true true false (by omega) (by omega)
  have hg2_v : ∀ g ∈ gamma2 r, g.1 < g.2 ∧ g.2 < 4 ^ r := fun g hg => by
    rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
    have := List.mem_range.mp hm
    have : 2 ^ r ≤ 4 ^ r := by rw [h4r2]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hvalid : ∀ g ∈ gamma1 r γ ++ prunedYoung4Step r, g.1 < g.2 ∧ g.2 < 4 ^ r := by
    intro g hg; unfold prunedYoung4Step at hg; rw [hg1_eq] at hg; simp only [List.mem_append] at hg
    rcases hg with h1 | h2 | h3
    · rcases mapCopies_mem 4 (quadIdx r) γ g h1 with ⟨q, hq, p, hp, rfl⟩
      have hpv := hγ.1 p hp
      have hmono : ∀ t1 t2, t1 < t2 → quadIdx r q t1 < quadIdx r q t2 := fun t1 t2 h12 => by
        unfold quadIdx; have : t1 / h ≤ t2 / h := Nat.div_le_div_right (Nat.le_of_lt h12)
        have hm1 : t1 % h < h := Nat.mod_lt t1 hhpos; have hm2 : t2 % h < h := Nat.mod_lt t2 hhpos
        by_cases hd : t1 / h = t2 / h
        · have h1m : t1 % h < t2 % h := by
            have hdm1 := Nat.div_add_mod t1 h; have hdm2 := Nat.div_add_mod t2 h
            rw [hd] at hdm1; omega
          dsimp only [h] at hd h1m; rw [hd]; omega
        · have hstep : 2 * (t1 / 2 ^ (r - 1)) + q / 2 + 2 ≤ 2 * (t2 / 2 ^ (r - 1)) + q / 2 := by dsimp only [h] at *; omega
          have hsc := Nat.mul_le_mul_left (2 ^ r) hstep
          rw [Nat.mul_add] at hsc; dsimp only [h] at hm1 hm2 hh; omega
      have hlt : quadIdx r q p.2 < 4 ^ r := by
        unfold quadIdx; have hd : p.2 / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr (by rw [← h4sub]; exact hpv.2)
        have hm : p.2 % h < h := Nat.mod_lt p.2 hhpos
        have hsc := Nat.mul_le_mul_left (2 ^ r) (show 2 * (p.2 / 2 ^ (r - 1)) + q / 2 + 1 ≤ 2 ^ r by dsimp only [h] at hd hh; omega)
        rw [Nat.mul_add, Nat.mul_one, show 2 ^ r * 2 ^ r = 4 ^ r by rw [← Nat.mul_pow]] at hsc
        dsimp only [h] at hm hd hh; omega
      exact ⟨hmono p.1 p.2 hpv.1, hlt⟩
    · exact hg2_v g h2
    · have := hf2_v g h3; omega
  have hplen := prunedYoung4Step_length r hr
  refine ⟨⟨hvalid, fun M hY => ?_⟩, ?_, hplen.2⟩
  · have hY2 : IsYoungDiagram (2 * h) (2 * h) M := by rwa [hh]
    have hskew := youngQuarterSplit_skew h h M hY2
    have hpc := youngQuarterSplit_parityCorner h h M hY2
    let z0 := countZeros2D h h (fun i j => M (2 * i) (2 * j))
    let z1 := countZeros2D h h (fun i j => M (2 * i) (2 * j + 1))
    let z2 := countZeros2D h h (fun i j => M (2 * i + 1) (2 * j))
    let z3 := countZeros2D h h (fun i j => M (2 * i + 1) (2 * j + 1))
    have hz0_le : z0 ≤ h * h := PeriodicMerge.countZeros2D_le h h _
    have hcz2d : ∀ (A : Nat → Nat → Bool), countZeros (h * h) (fun u => A (u / h) (u % h)) = countZeros2D h h A := fun A => by
      unfold countZeros countZeros2D countZeros1D
      have hgen : ∀ k, k ≤ h → sumRange (fun u => if A (u / h) (u % h) = false then 1 else 0) (k * h) =
          sumRange (fun i => sumRange (fun j => if A i j = false then 1 else 0) h) k := fun k hk => by
        induction k with
        | zero => simp [sumRange]
        | succ m ih =>
          have hadd : ∀ (f : Nat → Nat) (a b : Nat), sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := fun f a b => by
            induction b with | zero => simp [sumRange] | succ t iht => rw [← Nat.add_assoc]; simp only [sumRange, iht]; omega
          rw [Nat.succ_mul, hadd, ih (by omega)]; simp only [sumRange]; congr 1
          refine sumRange_congr fun j hj => by
            rw [Nat.mul_comm m h, Nat.mul_add_div hhpos, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      exact hgen h (Nat.le_refl h)
    have hquad_apply := (applyCEs_mapCopies 4 (4 ^ (r - 1)) (quadIdx r)
      (fun q1 t1 q2 t2 hq1 _ hq2 _ heq => quadIdx_inj r q1 t1 q2 t2 (by omega) hq1 hq2 heq)
      γ hγ_b (fun w => M (w / 2 ^ r) (w % 2 ^ r))).1
    have hv1_eq : ∀ w, w < 4 ^ r → applyCEs (gamma1 r γ) (fun x => M (x / 2 ^ r) (x % 2 ^ r)) w = quadInit r z0 z1 z2 z3 w := fun w hw => by
      have ⟨hq, ht', hidx⟩ := quadIdx_of_wire (2 * r) r w (by omega) (by omega) (by rwa [← h4r2])
      have ht : posOf r w < 4 ^ (r - 1) := by rwa [hM_eq, ← h4sub] at ht'
      rw [← hidx, hg1_eq, hquad_apply _ _ hq ht, quadInit_quadIdx r z0 z1 z2 z3 _ _ (by omega) hq]
      let q := quadOf r w; let Mq (i j : Nat) : Bool := M (2 * i + q / 2) (2 * j + q % 2)
      have hMq_Y : IsYoungDiagram (2 ^ (r - 1)) (2 ^ (r - 1)) Mq := by
        have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
        rcases this with h0 | h1 | h2 | h3
        · simpa [Mq, h0, h] using hskew.1
        · simpa [Mq, h1, h] using hskew.2.1
        · simpa [Mq, h2, h] using hskew.2.2.1
        · simpa [Mq, h3, h] using hskew.2.2.2.1
      rw [applyCEs_congr (4 ^ (r - 1)) γ _ (fun u => Mq (u / h) (u % h)) hγ_b
            (fun u _ => by have hdm := quadIdx_div_mod r q u (by omega) hq; dsimp only [Mq]; rw [hdm.1, hdm.2]) _ ht,
          isSorted_iff_decide_countZeros (4 ^ (r - 1)) _ (hγ.2 Mq hMq_Y) _ ht,
          countZeros_applyCEs (4 ^ (r - 1)) γ hγ_b, h4sub, hcz2d Mq]
      have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases hq4 with hq0 | hq1 | hq2 | hq3
      · simp [q, Mq, z0, hq0]
      · simp [q, Mq, z1, hq1]
      · simp [q, Mq, z2, hq2]
      · simp [q, Mq, z3, hq3]
    obtain ⟨_, _, _, _, ⟨h10, h01⟩, ⟨h32, h23⟩, ⟨h20, h02⟩, ⟨h31, h13⟩, _⟩ := hskew
    let a0 := min z0 (z3 + h); let a1 := max z1 z2; let a2 := min z1 z2; let a3 := max z3 (z0 - h)
    have hlow : ∀ y0 y1 y2 y3, y1 ≤ y0 → y2 ≤ y0 → y3 ≤ y1 → y3 ≤ y2 →
        y0 ≤ y1 + h → y0 ≤ y2 + h → y1 ≤ y3 + h → y2 ≤ y3 + h →
        absDelta y0 y1 y2 y3 * (absDelta y0 y1 y2 y3 - 1) ≤ 2 * y3 →
        let b0 := min y0 (y3 + h); let b1 := max y1 y2; let b2 := min y1 y2; let b3 := max y3 (y0 - h)
        b0 ≤ b1 + b2 + 1 ∧ (b3 = 0 → b1 + b2 ≤ b0 + 1) ∧ (1 < b3 → b0 ≤ b1 + b2) := by
      intro y0 y1 y2 y3 _ _ _ _ _ _ _ _ hq
      have hd : absDelta y0 y1 y2 y3 = 0 ∨ absDelta y0 y1 y2 y3 = 1 ∨
          (2 ≤ y3 + 1 ∧ (absDelta y0 y1 y2 y3 = 2 ∨ 3 ≤ y3) ∧ absDelta y0 y1 y2 y3 ≤ y3 + 1 ∧ (2 ≤ y3 → absDelta y0 y1 y2 y3 ≤ y3)) := by
        generalize absDelta y0 y1 y2 y3 = d at hq ⊢
        rcases d with _ | _ | _ | p
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · simp only [Nat.add_sub_cancel] at hq; exact Or.inr (Or.inr ⟨by omega, Or.inl rfl, by omega, fun _ => by omega⟩)
        · rw [show p + 3 - 1 = p + 2 by omega] at hq
          have h3p : 3 * (p + 2) ≤ 2 * y3 := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hq
          exact Or.inr (Or.inr ⟨by omega, Or.inr (by omega), by omega, fun _ => by omega⟩)
      unfold absDelta at hd; dsimp only
      by_cases hcmp : y1 + y2 ≤ y0 + y3
      · simp only [eq_true hcmp, ↓reduceIte] at hd
        rcases hd with h | h | ⟨_, h2 | h3, hle1, hle2⟩ <;> omega
      · simp only [eq_false hcmp, ↓reduceIte] at hd
        rcases hd with h | h | ⟨_, h2 | h3, hle1, hle2⟩ <;> omega
    have hpc' : absDelta z0 z1 z2 z3 * (absDelta z0 z1 z2 z3 - 1) ≤ 2 * z3 ∧
        absDelta z0 z1 z2 z3 * (absDelta z0 z1 z2 z3 - 1) ≤ 2 * (h * h - z0) := hpc
    have hfL := hlow z0 z1 z2 z3 h10 h20 h31 h32 h01 h02 h13 h23 hpc'.1
    have hfH := hlow (h * h - z3) (h * h - z2) (h * h - z1) (h * h - z0)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [absDelta_dual (h * h) z0 z1 z2 z3 hz0_le (by omega) (by omega) (by omega)]; exact hpc'.2)
    dsimp only at hfL hfH
    have hda : absDelta a0 a1 a2 a3 = absDelta z0 z1 z2 z3 := by
      clear hv1_eq hquad_apply hcz2d hvalid hg2_v hf2_v hg1_eq hγ hγ_b hY hY2 hpc hpc' hfL hfH
      unfold absDelta; dsimp only [a0, a1, a2, a3]; split <;> split <;> omega
    have hrem : ∃ rem, 1 ≤ rem ∧ absDelta a0 a1 a2 a3 ≤ 2 ^ rem ∧ MarginOk (2 ^ (2 * r - 2)) 0 rem false a0 a1 a2 a3 := by
      clear hv1_eq hquad_apply hcz2d hvalid hg2_v hf2_v hg1_eq hγ hγ_b hY hY2 hpc hfL hfH
      by_cases hle2 : absDelta a0 a1 a2 a3 ≤ 2
      · exact ⟨1, by omega, hle2, trivial⟩
      · rcases exists_pow2_bracket (absDelta a0 a1 a2 a3) (by omega) with ⟨k, hlo, hhi⟩
        refine ⟨k + 2, by omega, hhi, ?_⟩
        simp only [MarginOk, hM_eq]
        have hprod : 2 * (2 ^ (2 * k + 1) + 2 ^ k) ≤ absDelta z0 z1 z2 z3 * (absDelta z0 z1 z2 z3 - 1) := by
          have heq : 2 * (2 ^ (2 * k + 1) + 2 ^ k) = (2 ^ (k + 1) + 1) * 2 ^ (k + 1) := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega,
                Nat.pow_succ 2 (2 * k + 1), Nat.pow_succ 2 k]; omega
          rw [heq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h1 : 2 ^ (2 * k + 1) + 2 ^ k ≤ z3 := by have := hpc'.1; omega
        have h2 : 2 ^ (2 * k + 1) + 2 ^ k ≤ h * h - z0 := by have := hpc'.2; omega
        exact ⟨by dsimp only [a3]; omega, by dsimp only [a0]; omega, by omega⟩
    rcases hrem with ⟨rem, hrem1, hdle, hmarg⟩
    have ha32 : a3 ≤ a2 := Nat.max_le.mpr ⟨Nat.le_min.mpr ⟨h31, h32⟩, Nat.le_min.mpr ⟨Nat.sub_le_iff_le_add.mpr h01, Nat.sub_le_iff_le_add.mpr h02⟩⟩
    have ha21 : a2 ≤ a1 := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
    have ha10 : a1 ≤ a0 := Nat.max_le.mpr ⟨Nat.le_min.mpr ⟨h10, h13⟩, Nat.le_min.mpr ⟨h20, h23⟩⟩
    have ha0M : a0 ≤ 2 ^ (2 * r - 2) := by rw [hM_eq]; exact Nat.le_trans (Nat.min_le_left _ _) hz0_le
    have haspan : a0 ≤ a3 + 2 ^ (r - 1) := Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right (Nat.le_max_left _ _) h)
    have hr4 : 4 ≤ r := hr
    have h2r_ge : 4 ≤ r + 0 := hr
    have hdual_a : h * h - a3 = min (h * h - z3) (h * h - z0 + h) ∧
        h * h - a2 = max (h * h - z2) (h * h - z1) ∧
        h * h - a1 = min (h * h - z2) (h * h - z1) ∧
        h * h - a0 = max (h * h - z0) (h * h - z3 - h) := by
      dsimp only [a0, a1, a2, a3]
      clear hv1_eq hquad_apply hcz2d hvalid hg2_v hf2_v hg1_eq hpc hpc' hγ hγ_b hY hY2 hmarg hda hfL hfH
      generalize z0 = g0, z1 = g1, z2 = g2, z3 = g3 at hz0_le h10 h20 h31 h32 h01 h02 h13 h23 ⊢
      omega
    have ha10b : 2 ^ (2 * r - 2) - a3 ≤ (2 ^ (2 * r - 2) - a1) + (2 ^ (2 * r - 2) - a2) + 1 := by
      rw [hM_eq, hdual_a.1, hdual_a.2.1, hdual_a.2.2.1, Nat.add_comm (min _ _)]; exact hfH.1
    have haH : (2 ^ (2 * r - 2) - a0 = 0 → (2 ^ (2 * r - 2) - a1) + (2 ^ (2 * r - 2) - a2) ≤ (2 ^ (2 * r - 2) - a3) + 1) ∧
        (1 < 2 ^ (2 * r - 2) - a0 → 2 ^ (2 * r - 2) - a3 ≤ (2 ^ (2 * r - 2) - a1) + (2 ^ (2 * r - 2) - a2)) := by
      rw [hM_eq, hdual_a.1, hdual_a.2.1, hdual_a.2.2.1, hdual_a.2.2.2, Nat.add_comm (min _ _)]; exact hfH.2
    have hspec := prunedF2_spec r (2 * r) 0 rem true true false a0 a1 a2 a3
      (Nat.le_trans (by decide) hr) hr rfl (fun _ => ⟨rfl, rfl⟩) (by intro h0; cases h0)
      ha32 ha21 ha10 ha0M haspan hfL.1 ha10b (fun _ => ⟨hfL.2.1, hfL.2.2⟩) (fun _ => haH) hmarg
    have hsorted_f2 : ∀ w, w < 4 ^ r → applyCEs (prunedF2 (2 * r) r true true 0 false) (quadInit r a0 a1 a2 a3) w =
        decide (a0 + a1 + a2 + a3 ≤ w) := fun w hw => by
      cases rem with
      | zero => exact absurd hrem1 (by decide)
      | succ r0 => exact hspec.1 hdle w (h4r2 ▸ hw)
    have hv2_eq : ∀ w, w < 4 ^ r →
        applyCEs (gamma2 r) (applyCEs (gamma1 r γ) (fun x => M (x / 2 ^ r) (x % 2 ^ r))) w = quadInit r a0 a1 a2 a3 w := fun w hw => by
      rw [applyCEs_congr (4 ^ r) (gamma2 r) _ _ (fun g hg => ⟨Nat.lt_trans (hg2_v g hg).1 (hg2_v g hg).2, (hg2_v g hg).2⟩) hv1_eq w hw]
      exact gamma2_quadInit r z0 z1 z2 z3 (by omega) (by rwa [h4sub]) w hw
    have hf2_b : ∀ g ∈ prunedF2 (2 * r) r true true 0 false, g.1 < 4 ^ r ∧ g.2 < 4 ^ r := fun g hg =>
      let p := hf2_v g hg; ⟨h4r2 ▸ Nat.lt_trans p.1 p.2, h4r2 ▸ p.2⟩
    intro i j hij hj hi
    unfold prunedYoung4Step at hi ⊢
    rw [applyCEs_append, applyCEs_append, applyCEs_congr (4 ^ r) _ _ _ hf2_b hv2_eq i (by omega), hsorted_f2 i (by omega)] at hi
    rw [applyCEs_append, applyCEs_append, applyCEs_congr (4 ^ r) _ _ _ hf2_b hv2_eq j hj, hsorted_f2 j hj]
    simp only [decide_eq_true_eq] at hi ⊢; omega
  · rw [List.length_append, hg1_eq, mapCopies_length, hplen.1]

/-- **All-`r` Super-Linear Young-Diagram Merger Family (`r ≥ 4`):**
    Iterating `exists_pruned_young4_pow2` from `VanVoorhis1974.exists_young16_rowMajor_1719`
    yields for every `r ≥ 4` an explicit `[2^r, 2^r]` Young merger satisfying the exact identity
    `96 * net.length + (8 * r - 31) * 4^r + 48 * 2^r + 64 * r = 96 * fVV r + 128`,
    saving `(1/12) * r * 4^r - (31/96) * 4^r + O(2^r)` comparators over Van Voorhis (1974). -/
theorem exists_young_merger_pow2_superlinear (r : Nat) (hr : 4 ≤ r) :
    ∃ net : List (Nat × Nat),
      IsYoungMerger r net ∧
      96 * net.length + (8 * r - 31) * 4 ^ r + 48 * 2 ^ r + 64 * r = 96 * fVV r + 128 := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k = 3
    · subst hk3
      rcases VanVoorhis1974.exists_young16_rowMajor_1719 with ⟨net, hYM, hlen⟩
      exact ⟨net, hYM, by rw [hlen]; decide⟩
    · rcases ih (by omega) with ⟨γ, hγ, hγlen⟩
      rcases exists_pruned_young4_pow2 (k + 1) (by omega) γ hγ with ⟨hYM, hlen, h3d⟩
      refine ⟨_, hYM, ?_⟩
      have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hvv : fVV (k + 1) = 4 * fVV k + vvYoung4StepLen (k + 1) := by
        cases k with | zero => omega | succ a => cases a with | zero => omega | succ b =>
          cases b with | zero => omega | succ c =>
            change (4 * fVV (c + 3) + (4 ^ (c + 4) - 2 ^ (c + 4)) / 2) +
              ((c + 3) * 4 ^ (c + 4) - 5 * 2 ^ (c + 3) - 2 * (c + 4) + 7) =
              4 * fVV (c + 3) + ((4 ^ (c + 4) - 2 ^ (c + 4)) / 2 +
              ((c + 3) * 4 ^ (c + 4) - 5 * 2 ^ (c + 3) - 2 * (c + 4) + 7))
            exact Nat.add_assoc _ _ _
      have hd_le : deltaY4 (k + 1) ≤ vvYoung4StepLen (k + 1) := by
        have h4ge : 64 ≤ 4 ^ k := by calc 64 = 4 ^ 3 := by decide
                                         _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have h3k : 3 * 4 ^ k ≤ k * 4 ^ k := Nat.mul_le_mul_right _ (by omega)
        have h2k : 4 * 2 ^ k ≤ 4 ^ k := by
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
          have := Nat.mul_le_mul_right (2 ^ k) this; omega
        unfold vvYoung4StepLen; simp only [Nat.add_sub_cancel] at h3d ⊢; omega
      simp only [Nat.add_sub_cancel] at h3d
      rw [hlen, hvv]
      have hm1 : (8 * (k + 1) - 31) * 4 ^ (k + 1) = 4 * ((8 * k - 31) * 4 ^ k) + 32 * 4 ^ k := by
        rw [h4pow, show 8 * (k + 1) - 31 = (8 * k - 31) + 8 by omega, Nat.add_mul, Nat.mul_left_comm (8 * k - 31) 4]; omega
      rw [hm1, h2pow]; omega

/-- **Headline 52-Year Van Voorhis Breakthrough Theorem (`m ≥ 2`, `N = 4^(2^m)`):**
    For every `m ≥ 2`, setting `N = 4^(2^m)` (`log2 N = 2^(m+1)`, `log2 (log2 N) = m + 1`),
    there exists an explicit standard-form `N`-wire sorting network beating both Van Voorhis's
    `sVV m` by `((m - 3) / 24) * N * log2 N` and `0.25 N (log2 N)^2` by a full
    `(1/24) N log2 N log2 log2 N` super-linear term with no positive `O(N log2 N)` overhead:
    1. `24 * net.length + m * N * 2^(m + 1) ≤ 24 * sVV m + 3 * N * 2^(m + 1)`, and
    2. `24 * net.length + (m + 1) * N * 2^(m + 1) ≤ 6 * N * (2^(m + 1)) ^ 2`. -/
theorem exists_sort_4pow2m_superlinear (m : Nat) (hm : 2 ≤ m) :
    let N := 4 ^ (2 ^ m)
    let lgN := 2 ^ (m + 1)
    ∃ net : List (Nat × Nat),
      IsSortingNet N net ∧
      24 * net.length + m * N * lgN ≤ 24 * sVV m + 3 * N * lgN ∧
      24 * net.length + (m + 1) * N * lgN ≤ 6 * N * lgN ^ 2 := by
  have hstrong : ∀ m, 2 ≤ m →
      let N := 4 ^ (2 ^ m)
      let lgN := 2 ^ (m + 1)
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        24 * net.length * 4 + (4 * m * lgN + 31) * N ≤ 24 * sVV m * 4 + 12 * N * lgN := by
    intro m0 hm0
    induction m0 with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        rcases YoungCornerSort.exists_sort16_60 with ⟨s16, hs16, hs16len⟩
        rcases VanVoorhis1974.exists_young16_rowMajor_1719 with ⟨y16, hy16, hy16len⟩
        rcases vanVoorhis_construction1 4 s16 y16 hs16 hy16 with ⟨net, hnet, hlen⟩
        exact ⟨net, hnet, by rw [hlen, hs16len, hy16len]; decide⟩
      · rcases ih (by omega) with ⟨sPrev, hsPrev, hsPrevLen⟩
        have hr4 : 4 ≤ 2 ^ (k + 1) := by calc 4 = 2 ^ 2 := by decide
                                              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        rcases exists_young_merger_pow2_superlinear (2 ^ (k + 1)) hr4 with ⟨yCur, hyCur, hyCurLen⟩
        have hpow_eq : 2 ^ (2 ^ (k + 1)) = 4 ^ (2 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm, pow4_eq_pow2_two]
        have hsPrev' : IsSortingNet (2 ^ (2 ^ (k + 1))) sPrev := by rwa [hpow_eq]
        rcases vanVoorhis_construction1 (2 ^ (k + 1)) sPrev yCur hsPrev' hyCur with ⟨net, hnet, hlen⟩
        refine ⟨net, hnet, ?_⟩
        let N0 := 4 ^ (2 ^ k); let N1 := 4 ^ (2 ^ (k + 1))
        let L0 := 2 ^ (k + 1); let L1 := 2 ^ (k + 2)
        have hsq : N1 = N0 * N0 := by dsimp only [N0, N1]; rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
        have hL : L1 = 2 * L0 := by dsimp only [L0, L1]; rw [Nat.pow_succ, Nat.mul_comm]
        have hsvv : sVV (k + 1) = 2 * N0 * sVV k + fVV L0 := by
          cases k with | zero => omega | succ t => simp only [sVV, N0, L0, ← hpow_eq]
        have hprev_scaled := Nat.mul_le_mul_left (2 * N0) hsPrevLen
        have hA : 2 * N0 * (24 * sPrev.length * 4 + (4 * k * L0 + 31) * N0) =
            24 * (2 * N0 * sPrev.length) * 4 + (4 * k * L1 + 62) * N1 := by
          rw [Nat.mul_add, hsq, hL]
          have p1 : 2 * N0 * (24 * sPrev.length * 4) = 24 * (2 * N0 * sPrev.length) * 4 := by ac_rfl
          have p2 : 2 * N0 * ((4 * k * L0 + 31) * N0) = (4 * k * (2 * L0) + 62) * (N0 * N0) := by
            rw [show 4 * k * (2 * L0) + 62 = 2 * (4 * k * L0 + 31) by rw [Nat.mul_add, show 4 * k * (2 * L0) = 2 * (4 * k * L0) by ac_rfl]]; ac_rfl
          rw [p1, p2]
        have hB : 2 * N0 * (24 * sVV k * 4 + 12 * N0 * L0) = 24 * (2 * N0 * sVV k) * 4 + 12 * N1 * L1 := by
          rw [Nat.mul_add, hsq, hL]
          have p1 : 2 * N0 * (24 * sVV k * 4) = 24 * (2 * N0 * sVV k) * 4 := by ac_rfl
          have p2 : 2 * N0 * (12 * N0 * L0) = 12 * (N0 * N0) * (2 * L0) := by ac_rfl
          rw [p1, p2]
        rw [hA, hB] at hprev_scaled
        have hy_le : 96 * yCur.length + (8 * L0 - 31) * N1 ≤ 96 * fVV L0 := by
          have : 4 ≤ L0 := hr4
          have : 128 ≤ 48 * 2 ^ L0 + 64 * L0 := by omega
          dsimp only [L0, N1]; omega
        have hcoeff : (4 * (k + 1) * L1 + 31) * N1 + 31 * N1 ≤ (4 * k * L1 + 62) * N1 + (8 * L0 - 31) * N1 + 31 * N1 := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
          refine Nat.mul_le_mul_right N1 ?_
          have : 4 * (k + 1) * L1 = 4 * k * L1 + 8 * L0 := by rw [Nat.mul_add 4, Nat.mul_one, Nat.add_mul, hL]; omega
          omega
        have hrhs : 24 * (2 * N0 * sVV k + fVV L0) * 4 = 24 * (2 * N0 * sVV k) * 4 + 96 * fVV L0 := by
          rw [Nat.mul_add 24, Nat.add_mul]; omega
        have hsum_le := Nat.add_le_add hprev_scaled hy_le
        have hstep_le : 24 * (2 * N0 * sPrev.length) * 4 + 96 * yCur.length + (4 * (k + 1) * L1 + 31) * N1 ≤
            24 * (2 * N0 * sVV k) * 4 + 96 * fVV L0 + 12 * N1 * L1 := by
          generalize 24 * (2 * N0 * sPrev.length) * 4 = A1, 96 * yCur.length = A2,
            24 * (2 * N0 * sVV k) * 4 = B1, 96 * fVV L0 = B2,
            (4 * (k + 1) * L1 + 31) * N1 = Cnew, (4 * k * L1 + 62) * N1 = C1,
            (8 * L0 - 31) * N1 = C2, 31 * N1 = C3, 12 * N1 * L1 = D at hsum_le hcoeff ⊢
          omega
        rw [hlen, hpow_eq, hsvv, Nat.mul_add 24, Nat.add_mul, hrhs, show 24 * yCur.length * 4 = 96 * yCur.length by omega]
        exact hstep_le
  have hfvv_ub : ∀ r, 3 ≤ r → 2 * fVV r ≤ r * r * 4 ^ r := fun r hr => by
    induction r with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 2
      · subst hk2; decide
      · have ih' := ih (by omega)
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2k : 4 ≤ 2 ^ k := by calc 4 = 2 ^ 2 := by decide
                                       _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep : fVV (k + 1) = 4 * fVV k + (4 ^ (k + 1) - 2 ^ (k + 1)) / 2 +
            (k * 4 ^ (k + 1) - 5 * 2 ^ k - 2 * (k + 1) + 7) := by
          cases k with | zero => omega | succ a => cases a with | zero => omega | succ b => rfl
        have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h4le : 12 * 2 ^ k + 2 * (k + 1) ≤ k * 4 ^ (k + 1) := by
          have : 4 ≤ 2 ^ k := h2k
          have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
          have := Nat.mul_le_mul_right (2 ^ k) this
          have hlin : ∀ t, t + 1 ≤ 2 ^ t := fun t => by induction t with | zero => decide | succ j ihj => rw [Nat.pow_succ]; omega
          have := hlin k; have := Nat.mul_le_mul_right (4 ^ (k + 1)) (show 3 ≤ k by omega); omega
        have hexp : (k + 1) * (k + 1) * 4 ^ (k + 1) = 4 * (k * k * 4 ^ k) + (2 * k + 1) * 4 ^ (k + 1) := by
          rw [h4, show (k + 1) * (k + 1) = k * k + (2 * k + 1) by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega,
              Nat.add_mul, Nat.mul_left_comm (k * k) 4]
        have h2k4 : (2 * k + 1) * 4 ^ (k + 1) = 2 * (k * 4 ^ (k + 1)) + 4 ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        rw [hstep, hexp, h2k4]; omega
  have hsvv_ub : ∀ m0, 2 ≤ m0 →
      24 * sVV m0 + 4 * 4 ^ (2 ^ m0) * 2 ^ (m0 + 1) ≤ 6 * 4 ^ (2 ^ m0) * (2 ^ (m0 + 1)) ^ 2 := by
    intro m0 hm0
    induction m0 with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        have h44 : (4 : Nat) ^ 4 = 256 := by decide
        have hf3 : fVV 3 = 221 := by decide
        have hf4 : fVV 4 = 1731 := by change 4 * fVV 3 + (4 ^ 4 - 2 ^ 4) / 2 + (3 * 4 ^ 4 - 5 * 2 ^ 3 - 2 * 4 + 7) = 1731; rw [hf3, h44]
        have hs2 : sVV 2 = 3651 := by change 2 * 2 ^ (2 ^ 2) * sVV 1 + fVV (2 ^ 2) = 3651; rw [show (2 : Nat) ^ 2 = 4 by decide, hf4]; rfl
        rw [show (1 : Nat) + 1 = 2 by rfl, hs2, show (2 : Nat) ^ 2 = 4 by decide, h44]; decide
      · have ih' := ih (by omega)
        let N0 := 4 ^ (2 ^ k); let N1 := 4 ^ (2 ^ (k + 1))
        let L0 := 2 ^ (k + 1); let L1 := 2 ^ (k + 2)
        have hpow_eq : 2 ^ L0 = N0 := by dsimp only [L0, N0]; rw [Nat.pow_succ, Nat.mul_comm, pow4_eq_pow2_two]
        have hsq : N1 = N0 * N0 := by dsimp only [N0, N1]; rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
        have hL : L1 = 2 * L0 := by dsimp only [L0, L1]; rw [Nat.pow_succ, Nat.mul_comm]
        have hsvv : sVV (k + 1) = 2 * N0 * sVV k + fVV L0 := by
          cases k with | zero => omega | succ t => simp only [sVV, L0, hpow_eq]
        have hf := hfvv_ub L0 (by calc 3 ≤ 2 ^ 2 := by decide
                                       _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega))
        have hsc := Nat.mul_le_mul_left (2 * N0) ih'
        have hp1 : 2 * N0 * (24 * sVV k + 4 * N0 * L0) = 24 * (2 * N0 * sVV k) + 4 * N1 * L1 := by
          rw [Nat.mul_add, hsq, hL]; congr 1
          · ac_rfl
          · show 2 * N0 * (4 * N0 * L0) = 4 * (N0 * N0) * (2 * L0); ac_rfl
        have hp2 : 2 * N0 * (6 * N0 * L0 ^ 2) = 12 * (L0 * L0 * N1) := by
          rw [hsq, Nat.pow_two]; exact show 2 * N0 * (6 * N0 * (L0 * L0)) = (2 * 6) * (L0 * L0 * (N0 * N0)) by ac_rfl
        have hp3 : 6 * N1 * L1 ^ 2 = 12 * (L0 * L0 * N1) + 12 * (L0 * L0 * N1) := by
          rw [hL, Nat.pow_two, show 6 * N1 * (2 * L0 * (2 * L0)) = (6 * 2 * 2) * (L0 * L0 * N1) by ac_rfl]; omega
        have hf' : 24 * fVV L0 ≤ 12 * (L0 * L0 * N1) := by
          have h12 : 12 * (2 * fVV L0) ≤ 12 * (L0 * L0 * 4 ^ L0) := Nat.mul_le_mul_left 12 hf
          exact show 24 * fVV L0 ≤ 12 * (L0 * L0 * 4 ^ L0) by omega
        have htot : 24 * (2 * N0 * sVV k) + 24 * fVV L0 + 4 * N1 * L1 ≤ 12 * (L0 * L0 * N1) + 12 * (L0 * L0 * N1) := by
          rw [hp1, hp2] at hsc
          have hadd := Nat.add_le_add hsc hf'
          have : 24 * (2 * N0 * sVV k) + 24 * fVV L0 + 4 * N1 * L1 =
              24 * (2 * N0 * sVV k) + 4 * N1 * L1 + 24 * fVV L0 := by ac_rfl
          rw [this]; exact hadd
        rw [hsvv, Nat.mul_add 24, hp3]; exact htot
  rcases hstrong m hm with ⟨net, hnet, hlen⟩
  have hsv := hsvv_ub m hm
  let N := 4 ^ (2 ^ m); let lgN := 2 ^ (m + 1)
  have h1 : 24 * net.length * 4 + 4 * (m * (N * lgN)) + 31 * N ≤ 24 * sVV m * 4 + 12 * (N * lgN) := by
    simpa only [N, lgN, Nat.add_mul, Nat.add_assoc,
      show 4 * m * 2 ^ (m + 1) * 4 ^ 2 ^ m = 4 * (m * (4 ^ 2 ^ m * 2 ^ (m + 1))) by ac_rfl,
      show 12 * 4 ^ 2 ^ m * 2 ^ (m + 1) = 12 * (4 ^ 2 ^ m * 2 ^ (m + 1)) by ac_rfl] using hlen
  have h2 : 24 * sVV m + 4 * (N * lgN) ≤ 6 * N * lgN ^ 2 := by
    simpa only [N, lgN, Nat.mul_assoc] using hsv
  have h3 : (m + 1) * (N * lgN) = m * (N * lgN) + N * lgN := by rw [Nat.add_mul, Nat.one_mul]
  refine ⟨net, hnet, ?_, ?_⟩
  · simpa only [N, lgN, Nat.mul_assoc] using (show 24 * net.length + m * (N * lgN) ≤ 24 * sVV m + 3 * (N * lgN) by omega)
  · simpa only [N, lgN, Nat.mul_assoc] using (show 24 * net.length + (m + 1) * (N * lgN) ≤ 6 * N * lgN ^ 2 by omega)

/-- Concrete exact four-quadrant step sizes `835, 4443, 22027, 104811, 485419` for `r = 4..8`. -/
theorem prunedYoung4Step_lengths_4_to_8 :
    (prunedYoung4Step 4).length = 835 ∧
    (prunedYoung4Step 5).length = 4443 ∧
    (prunedYoung4Step 6).length = 22027 ∧
    (prunedYoung4Step 7).length = 104811 ∧
    (prunedYoung4Step 8).length = 485419 := by
  have h4 := (prunedYoung4Step_length 4 (by omega)).1
  have h5 := (prunedYoung4Step_length 5 (by omega)).1
  have h6 := (prunedYoung4Step_length 6 (by omega)).1
  have h7 := (prunedYoung4Step_length 7 (by omega)).1
  have h8 := (prunedYoung4Step_length 8 (by omega)).1
  have h43 : (4 : Nat) ^ 3 = 64 := by rfl
  have h44 : (4 : Nat) ^ 4 = 256 := by rfl
  have h45 : (4 : Nat) ^ 5 = 1024 := by rfl
  have h46 : (4 : Nat) ^ 6 = 4096 := by rw [Nat.pow_succ, h45]
  have h47 : (4 : Nat) ^ 7 = 16384 := by rw [Nat.pow_succ, h46]
  have h48 : (4 : Nat) ^ 8 = 65536 := by rw [Nat.pow_succ, h47]
  unfold vvYoung4StepLen deltaY4 at h4 h5 h6 h7 h8
  simp only [show 4 - 1 = 3 by rfl, show 5 - 1 = 4 by rfl, show 6 - 1 = 5 by rfl,
             show 7 - 1 = 6 by rfl, show 8 - 1 = 7 by rfl, h43, h44, h45, h46, h47, h48] at h4 h5 h6 h7 h8
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Concrete exact Young-merger records `f(32,32) ≤ 11,319`, `f(64,64) ≤ 67,303`,
    `f(128,128) ≤ 374,023`, and `f(256,256) ≤ 1,981,511`. -/
theorem exists_young_merger_concrete_records :
    (∃ net, IsYoungMerger 5 net ∧ net.length = 11319) ∧
    (∃ net, IsYoungMerger 6 net ∧ net.length = 67303) ∧
    (∃ net, IsYoungMerger 7 net ∧ net.length = 374023) ∧
    (∃ net, IsYoungMerger 8 net ∧ net.length = 1981511) := by
  have h44 : (4 : Nat) ^ 4 = 256 := by decide
  have h45 : (4 : Nat) ^ 5 = 1024 := by rw [Nat.pow_succ, h44]
  have h46 : (4 : Nat) ^ 6 = 4096 := by rw [Nat.pow_succ, h45]
  have h47 : (4 : Nat) ^ 7 = 16384 := by rw [Nat.pow_succ, h46]
  have h48 : (4 : Nat) ^ 8 = 65536 := by rw [Nat.pow_succ, h47]
  have hf3 : fVV 3 = 221 := by decide
  have hf4 : fVV 4 = 1731 := by change 4 * fVV 3 + (4 ^ 4 - 2 ^ 4) / 2 + (3 * 4 ^ 4 - 5 * 2 ^ 3 - 2 * 4 + 7) = 1731; rw [hf3, h44]
  have hf5 : fVV 5 = 11433 := by change 4 * fVV 4 + (4 ^ 5 - 2 ^ 5) / 2 + (4 * 4 ^ 5 - 5 * 2 ^ 4 - 2 * 5 + 7) = 11433; rw [hf4, h45]
  have hf6 : fVV 6 = 68063 := by change 4 * fVV 5 + (4 ^ 6 - 2 ^ 6) / 2 + (5 * 4 ^ 6 - 5 * 2 ^ 5 - 2 * 6 + 7) = 68063; rw [hf5, h46]
  have hf7 : fVV 7 = 378357 := by change 4 * fVV 6 + (4 ^ 7 - 2 ^ 7) / 2 + (6 * 4 ^ 7 - 5 * 2 ^ 6 - 2 * 7 + 7) = 378357; rw [hf6, h47]
  have hf8 : fVV 8 = 2004171 := by change 4 * fVV 7 + (4 ^ 8 - 2 ^ 8) / 2 + (7 * 4 ^ 8 - 5 * 2 ^ 7 - 2 * 8 + 7) = 2004171; rw [hf7, h48]
  rcases exists_young_merger_pow2_superlinear 5 (by omega) with ⟨n5, h5, l5⟩
  rcases exists_young_merger_pow2_superlinear 6 (by omega) with ⟨n6, h6, l6⟩
  rcases exists_young_merger_pow2_superlinear 7 (by omega) with ⟨n7, h7, l7⟩
  rcases exists_young_merger_pow2_superlinear 8 (by omega) with ⟨n8, h8, l8⟩
  rw [h45, hf5] at l5; rw [h46, hf6] at l6; rw [h47, hf7] at l7; rw [h48, hf8] at l8
  exact ⟨⟨n5, h5, by omega⟩, ⟨n6, h6, by omega⟩, ⟨n7, h7, by omega⟩, ⟨n8, h8, by omega⟩⟩

/-- **Concrete Milestone (`m = 3`, `N = 65,536`):** Explicit standard-form `65,536`-input sorting
    network of exact size `3,844,679` (`-28,804` below Van Voorhis 1974's `3,873,483`,
    `-19,588` below `VanVoorhis1974.exists_sort_65536_3864267`'s `3,864,267`). -/
theorem exists_sort_65536_3844679 :
    ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3844679 := by
  rcases YoungCornerSort.exists_sort16_60 with ⟨s16, hs16, ls16⟩
  rcases VanVoorhis1974.exists_young16_rowMajor_1719 with ⟨y16, hy16, ly16⟩
  rcases vanVoorhis_construction1 4 s16 y16 hs16 hy16 with ⟨s256, hs256, ls256⟩
  rcases exists_young_merger_concrete_records.2.2.2 with ⟨y256, hy256, ly256⟩
  have h28 : (2 : Nat) ^ 8 = 4 ^ 4 := by decide
  have h48 : (4 : Nat) ^ 8 = 65536 := by decide
  rcases vanVoorhis_construction1 8 s256 y256 (by rwa [h28]) hy256 with ⟨net, hnet, lnet⟩
  rw [h48] at hnet; rw [ls256, ls16, ly16, ly256] at lnet
  exact ⟨net, hnet, lnet⟩

end

end VanVoorhisSuperLinearCore

