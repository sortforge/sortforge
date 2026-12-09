module

public import PeriodicMerge
public import YoungCornerSort

/-!
# Van Voorhis (1974) Constructions 1–6 & Unconditional Proof of `c = c_VV - 3/256`

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`) providing:
1. Complete machine-checked proofs of Van Voorhis (1974) Theorem 3 and Constructions 1–6
   (rescuing IBM Working Paper 16/A45 No. 1, Jan. 1974, cited as Ref. [13] in
   *An economical construction for sorting networks*, AFIPS NCC 1974, pp. 921–927),
   streamlined via bit-complement wire-reversal duality (`dualVec`/`dualNet`) and a
   unified disjoint-layer threshold algebra.
2. Knuth's Standard-Form Theorem for Young mergers (`exists_young16_rowMajor_1719`),
   lifting `YoungCornerSort.exists_young16_1719` (`f(16, 16) ≤ 1,719`) to row-major form.
3. Unconditional infinite families `exists_young_pow2_beats_vv`,
   `exists_sort_4pow2k_beats_vv` (`c = c_VV - 3/256 ≈ -0.407086`), and the concrete
   milestone `exists_sort_65536_3864267` (`S(65,536) ≤ 3,864,267`).
-/

@[expose] public section

namespace VanVoorhis1974

open YoungCornerSort (applyCE applyCEs IsSorted IsSortingNet)
open PeriodicMerge (IsYoungDiagram sumRange countZeros1D countZeros2D)

/-! ### Public Definitions: `[2^r, 2^r]` f-Networks, Quadrants, and `F2B/F2L/F2H/F2N` -/

/-- A standard-form `[2^r, 2^r]` f-network (Young-diagram merger) on `4^r` row-major wires. -/
def IsYoungMerger (r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 ^ r) ∧
  ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 ^ r) (2 ^ r) M →
    IsSorted (4 ^ r) (applyCEs net (fun w => M (w / 2 ^ r) (w % 2 ^ r)))

/-- Wire index of element `t` of quadrant `Q_q(·, 2^r)` (`q ∈ {0,1,2,3}`) in row-major order. -/
def quadIdx (r q t : Nat) : Nat :=
  2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2) + (2 * (t % 2 ^ (r - 1)) + q % 2)

/-- Wire index of element `s` of `COL2(·, 2^r, j)` (`0 ≤ j < 2^(r-1)`) in row-major order. -/
def col2Idx (r j s : Nat) : Nat :=
  2 ^ r * (s / 2) + 2 * j + s % 2

/-- Number of 0s (`false`) in `Q_q(z, 2^r)` for `z ∈ B(2^n)` (`2 ≤ r < n`). -/
def quadZeros (n r q : Nat) (z : Nat → Bool) : Nat :=
  countZeros1D (2 ^ (n - 2)) (fun t => z (quadIdx r q t))

/-- Number of 1s (`true`) in `Q_q(z, 2^r)` for `z ∈ B(2^n)` (`2 ≤ r < n`). -/
def quadOnes (n r q : Nat) (z : Nat → Bool) : Nat :=
  2 ^ (n - 2) - quadZeros n r q z

/-- All four parity quadrants `Q_0, Q_1, Q_2, Q_3` of `z ∈ B(2^n)` at width `2^r` are sorted. -/
def IsQuadSorted (n r : Nat) (z : Nat → Bool) : Prop :=
  ∀ q, q < 4 → IsSorted (2 ^ (n - 2)) (fun t => z (quadIdx r q t))

/-- Every double-column `COL2(z, 2^r, j)` (`0 ≤ j < 2^(r-1)`) of `z ∈ B(2^n)` is sorted. -/
def IsCol2Sorted (n r : Nat) (z : Nat → Bool) : Prop :=
  ∀ j, j < 2 ^ (r - 1) → IsSorted (2 ^ (n - r + 1)) (fun s => z (col2Idx r j s))

/-- Van Voorhis (1974) Eqs. (9)–(10) (`F2N` condition). -/
def F2CondN (n r : Nat) (z : Nat → Bool) : Prop :=
  quadZeros n r 0 z ≤ quadZeros n r 1 z + quadZeros n r 2 z + 1 ∧
  quadOnes n r 3 z ≤ quadOnes n r 1 z + quadOnes n r 2 z + 1

/-- Van Voorhis (1974) Eqs. (9)–(12) (`F2L` condition). -/
def F2CondL (n r : Nat) (z : Nat → Bool) : Prop :=
  F2CondN n r z ∧
  (quadZeros n r 3 z = 0 → quadZeros n r 1 z + quadZeros n r 2 z ≤ quadZeros n r 0 z + 1) ∧
  (1 < quadZeros n r 3 z → quadZeros n r 0 z ≤ quadZeros n r 1 z + quadZeros n r 2 z)

/-- Van Voorhis (1974) Eqs. (9)–(10), (13)–(14) (`F2H` condition). -/
def F2CondH (n r : Nat) (z : Nat → Bool) : Prop :=
  F2CondN n r z ∧
  (quadOnes n r 0 z = 0 → quadOnes n r 1 z + quadOnes n r 2 z ≤ quadOnes n r 3 z + 1) ∧
  (1 < quadOnes n r 0 z → quadOnes n r 3 z ≤ quadOnes n r 1 z + quadOnes n r 2 z)

/-- Van Voorhis (1974) Eqs. (9)–(14) (`F2B` condition). -/
def F2CondB (n r : Nat) (z : Nat → Bool) : Prop :=
  F2CondL n r z ∧ F2CondH n r z

/-- A standard-form `[2^n, 2^r]` F2N-network (Van Voorhis p. 924). -/
def IsF2N (n r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
  ∀ z : Nat → Bool, IsQuadSorted n r z → IsCol2Sorted n r z → F2CondN n r z →
    IsSorted (2 ^ n) (applyCEs net z)

/-- A standard-form `[2^n, 2^r]` F2L-network (Van Voorhis p. 924). -/
def IsF2L (n r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
  ∀ z : Nat → Bool, IsQuadSorted n r z → IsCol2Sorted n r z → F2CondL n r z →
    IsSorted (2 ^ n) (applyCEs net z)

/-- A standard-form `[2^n, 2^r]` F2H-network (Van Voorhis p. 924). -/
def IsF2H (n r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
  ∀ z : Nat → Bool, IsQuadSorted n r z → IsCol2Sorted n r z → F2CondH n r z →
    IsSorted (2 ^ n) (applyCEs net z)

/-- A standard-form `[2^n, 2^r]` F2B-network (Van Voorhis p. 924). -/
def IsF2B (n r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
  ∀ z : Nat → Bool, IsQuadSorted n r z → IsCol2Sorted n r z → F2CondB n r z →
    IsSorted (2 ^ n) (applyCEs net z)

/-- Substitution operator `S(net, f)` (Van Voorhis p. 922). -/
def substNet (f : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (f g.1, f g.2)

/-- Deletion operator `D(net, k, l)` on `N` wires (Van Voorhis p. 922):
    removes `(i : j)` whenever `i < k` or `j ≥ N - l`. -/
def deleteNet (N k l : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter fun g => decide (k ≤ g.1 ∧ g.2 + l < N)

/-- Van Voorhis Eq. (7): `γ1` applies `γ` to each of the four parity quadrants `Q_0, Q_1, Q_2, Q_3`. -/
def gamma1 (r : Nat) (γ : List (Nat × Nat)) : List (Nat × Nat) :=
  substNet (quadIdx r 0) γ ++ substNet (quadIdx r 1) γ ++
  substNet (quadIdx r 2) γ ++ substNet (quadIdx r 3) γ

/-- Van Voorhis Eq. (8): `γ2 = (1 : 2^r)(3 : 2^r + 2) ... (4^r - 2^r - 1 : 4^r - 2)`. -/
def gamma2 (r : Nat) : List (Nat × Nat) :=
  (List.range ((4 ^ r - 2 ^ r) / 2)).map fun m => (2 * m + 1, 2 * m + 2 ^ r)

/-- Van Voorhis Eq. (15): `[2^n, 4]` F2N-network `δ` of length `2^n - 5` (`n ≥ 3`). -/
def deltaNet (n : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ (n - 2) - 1)).map (fun m => (4 * m + 2, 4 * m + 4)) ++
  (List.range (2 ^ (n - 2) - 1)).map (fun m => (4 * m + 3, 4 * m + 5)) ++
  (List.range (2 ^ (n - 1) - 3)).map (fun u => (2 * u + 3, 2 * u + 4))

/-- Van Voorhis Eq. (16): `i0 = ⟨k | ((k % 4) / 2) = 0⟩`. -/
def i0Map (w : Nat) : Nat := 4 * (w / 2) + w % 2

/-- Van Voorhis Eq. (17): `i1 = ⟨k | ((k % 4) / 2) = 1⟩`. -/
def i1Map (w : Nat) : Nat := 4 * (w / 2) + 2 + w % 2

/-- Van Voorhis Eq. (18): 6-comparator prefix `α` for `[2^n, 2^r]` (`3 ≤ r`, `r + 2 ≤ n`). -/
def alphaNet (n r : Nat) : List (Nat × Nat) :=
  [ (2, 2 ^ r), (3, 2 ^ r + 1), (3, 2 ^ r),
    (2 ^ n - 2 ^ r - 2, 2 ^ n - 4),
    (2 ^ n - 2 ^ r - 1, 2 ^ n - 3),
    (2 ^ n - 2 ^ r - 1, 2 ^ n - 4) ]

/-- Exact Van Voorhis (1974) `f_VV(2^r, 2^r)` comparator count (Eqs. (20)–(21) & p. 926). -/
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

end VanVoorhis1974

end

namespace VanVoorhis1974

open YoungCornerSort (applyCE applyCEs IsSorted IsSortingNet applyCEs_append applyCEs_monotone
  applyCEs_congr countZeros countZeros_applyCEs isSorted_iff_decide_countZeros
  relabelNet applyCEs_relabel mapCopies mapCopies_length mapCopies_mem applyCEs_mapCopies)
open PeriodicMerge (IsYoungDiagram sumRange countZeros1D countZeros2D sumRange_congr
  sumRange_lt youngDiagram_dual youngQuarterSplit_skew youngQuarterSplit_parityCorner)

/-! ### Section 1: Duality Involution, Disjoint-Layer Algebra & Knuth Standard-Form Theorem -/

private theorem decide_le_and (a b t : Nat) :
    (decide (a ≤ t) && decide (b ≤ t)) = decide (max a b ≤ t) := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb] <;> omega

private theorem decide_le_or (a b t : Nat) :
    (decide (a ≤ t) || decide (b ≤ t)) = decide (min a b ≤ t) := by
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb] <;> omega

private theorem applyCE_noop (a b : Nat) (v : Nat → Bool) (h : v a = true → v b = true) :
    applyCE a b v = v := by
  funext w; unfold applyCE; by_cases h1 : w = a
  · subst h1; cases hva : v w with
    | false => simp
    | true => simp [h hva]
  · by_cases h2 : w = b
    · subst h2; cases hva : v a with
      | false => simp [h1]
      | true => simp [h1, h hva]
    · simp [h1, h2]

private theorem applyCEs_noop (net : List (Nat × Nat)) (v : Nat → Bool)
    (h : ∀ g ∈ net, v g.1 = true → v g.2 = true) : applyCEs net v = v := by
  induction net with
  | nil => rfl
  | cons g rest ih =>
    simp only [applyCEs]
    rw [applyCE_noop g.1 g.2 v (h g (List.mem_cons_self ..))]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

private theorem applyCEs_sorted_id (N : Nat) (net : List (Nat × Nat))
    (hvalid : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) (hs : IsSorted N v) :
    applyCEs net v = v :=
  applyCEs_noop net v fun g hg => hs g.1 g.2 (Nat.le_of_lt (hvalid g hg).1) (hvalid g hg).2

/-- Bit-complement + wire-reversal involution on `N` wires. -/
private def dualVec (N : Nat) (v : Nat → Bool) (w : Nat) : Bool := !(v (N - 1 - w))

/-- Dual comparator network on `N` wires: `(a, b) ↦ (N - 1 - b, N - 1 - a)`. -/
private def dualNet (N : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun g => (N - 1 - g.2, N - 1 - g.1)

private theorem dualVec_invol (N : Nat) (v : Nat → Bool) (w : Nat) (hw : w < N) :
    dualVec N (dualVec N v) w = v w := by
  simp only [dualVec, show N - 1 - (N - 1 - w) = w by omega, Bool.not_not]

private theorem applyCE_dual (N a b : Nat) (hab : a < b) (hb : b < N) (v : Nat → Bool)
    (w : Nat) (hw : w < N) :
    applyCE (N - 1 - b) (N - 1 - a) (dualVec N v) w = dualVec N (applyCE a b v) w := by
  unfold applyCE dualVec
  have hne : N - 1 - b ≠ N - 1 - a := by omega
  by_cases h1 : w = N - 1 - b
  · subst h1
    have hbw : N - 1 - (N - 1 - b) = b := by omega
    have hba : b ≠ a := by omega
    simp only [↓reduceIte, hbw, hba, show N - 1 - (N - 1 - a) = a by omega, Bool.not_or, Bool.and_comm]
  · by_cases h2 : w = N - 1 - a
    · subst h2
      have haw : N - 1 - (N - 1 - a) = a := by omega
      simp only [h1, ↓reduceIte, haw, show N - 1 - (N - 1 - b) = b by omega, Bool.not_and, Bool.or_comm]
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

private theorem isSorted_dual (N : Nat) (v : Nat → Bool) :
    IsSorted N (dualVec N v) ↔ IsSorted N v := by
  constructor
  · intro hs i j hij hj hi
    cases hvj : v j with
    | true => rfl
    | false =>
      have h1 := hs (N - 1 - j) (N - 1 - i) (by omega) (by omega) (by simp [dualVec, show N - 1 - (N - 1 - j) = j by omega, hvj])
      simp [dualVec, show N - 1 - (N - 1 - i) = i by omega, hi] at h1
  · intro hs i j hij hj hi
    cases hvj : v (N - 1 - j) with
    | false => simp [dualVec, hvj]
    | true =>
      have := hs (N - 1 - j) (N - 1 - i) (by omega) (by omega) hvj
      simp [dualVec, this] at hi

/-- A list of pairwise-disjoint comparators (every gate endpoint appears at most once). -/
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
      have hua : ∀ q ∈ rest, q.1 ≠ a ∧ q.2 ≠ a := fun q hq =>
        ⟨(hhead q hq).1.symm, (hhead q hq).2.1.symm⟩
      have hub : ∀ q ∈ rest, q.1 ≠ b ∧ q.2 ≠ b := fun q hq =>
        ⟨(hhead q hq).2.2.1.symm, (hhead q hq).2.2.2.symm⟩
      rw [applyCEs, applyCEs_untouched rest _ a hua, applyCEs_untouched rest _ b hub]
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

/-! #### Knuth's Standard-Form Theorem for Young Mergers (`exists_young16_rowMajor_1719_aux`) -/

private def swapFn (x y w : Nat) : Nat := if w = x then y else if w = y then x else w

private def standardizeAux (pi : Nat → Nat) : List (Nat × Nat) → (Nat → Nat) × List (Nat × Nat)
  | [] => (pi, [])
  | (a, b) :: rest =>
    let a' := pi a; let b' := pi b
    if a' < b' then
      let res := standardizeAux pi rest; (res.1, (a', b') :: res.2)
    else
      let res := standardizeAux (fun w => swapFn a' b' (pi w)) rest; (res.1, (b', a') :: res.2)

private theorem standardizeAux_spec (N : Nat) (net : List (Nat × Nat))
    (hdir : ∀ g ∈ net, g.1 ≠ g.2 ∧ g.1 < N ∧ g.2 < N)
    (pi : Nat → Nat) (hpi_lt : ∀ w, w < N → pi w < N)
    (hpi_inj : ∀ x y, x < N → y < N → pi x = pi y → x = y) :
    let res := standardizeAux pi net
    res.2.length = net.length ∧ (∀ g ∈ res.2, g.1 < g.2 ∧ g.2 < N) ∧
    (∀ w, w < N → res.1 w < N) ∧ (∀ x y, x < N → y < N → res.1 x = res.1 y → x = y) ∧
    (∀ u v : Nat → Bool, (∀ w, w < N → u (pi w) = v w) →
      ∀ w, w < N → applyCEs res.2 u (res.1 w) = applyCEs net v w) := by
  induction net generalizing pi with
  | nil => exact ⟨rfl, (fun _ h => by cases h), hpi_lt, hpi_inj, fun _ _ huv w hw => huv w hw⟩
  | cons g rest ih =>
    rcases g with ⟨a, b⟩
    have hg := hdir (a, b) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1 ≠ x.2 ∧ x.1 < N ∧ x.2 < N := fun x hx => hdir x (List.mem_cons_of_mem _ hx)
    have ha' := hpi_lt a hg.2.1; have hb' := hpi_lt b hg.2.2
    have hne' : pi a ≠ pi b := fun heq => hg.1 (hpi_inj a b hg.2.1 hg.2.2 heq)
    simp only [standardizeAux]
    by_cases hlt : pi a < pi b
    · simp only [hlt, ↓reduceIte]
      have hih := ih hrest pi hpi_lt hpi_inj
      refine ⟨by simp [hih.1], ?_, hih.2.2.1, hih.2.2.2.1, fun u v huv w hw => ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨hlt, hb'⟩; exact hih.2.1 x hx'
      · simp only [applyCEs]
        refine hih.2.2.2.2 _ _ (fun k hk => ?_) w hw
        unfold applyCE; by_cases hka : k = a
        · rw [hka]; simp [huv a hg.2.1, huv b hg.2.2]
        · have hne1 : pi k ≠ pi a := fun h => hka (hpi_inj k a hk hg.2.1 h)
          by_cases hkb : k = b
          · rw [hkb]; simp [hg.1.symm, hne'.symm, huv a hg.2.1, huv b hg.2.2]
          · have hne2 : pi k ≠ pi b := fun h => hkb (hpi_inj k b hk hg.2.2 h)
            simp [hka, hkb, hne1, hne2, huv k hk]
    · simp only [hlt, ↓reduceIte]
      let pi' := fun w => swapFn (pi a) (pi b) (pi w)
      have hpi'_lt : ∀ w, w < N → pi' w < N := fun w hw => by
        dsimp only [pi', swapFn]; split; exact hb'; split; exact ha'; exact hpi_lt w hw
      have hpi'_inj : ∀ x y, x < N → y < N → pi' x = pi' y → x = y := fun x y hx hy heq =>
        hpi_inj x y hx hy (by dsimp only [pi', swapFn] at heq; grind)
      have hih := ih hrest pi' hpi'_lt hpi'_inj
      refine ⟨by change (standardizeAux pi' rest).2.length + 1 = rest.length + 1; rw [hih.1],
              ?_, hih.2.2.1, hih.2.2.2.1, fun u v huv w hw => ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ⟨by omega, ha'⟩; exact hih.2.1 x hx'
      · simp only [applyCEs]
        refine hih.2.2.2.2 _ _ (fun k hk => ?_) w hw
        dsimp only [pi', swapFn]; unfold applyCE; by_cases hka : k = a
        · rw [hka]; simp only [↓reduceIte, huv a hg.2.1, huv b hg.2.2, Bool.and_comm]
        · have hne1 : pi k ≠ pi a := fun h => hka (hpi_inj k a hk hg.2.1 h)
          by_cases hkb : k = b
          · rw [hkb]; simp only [hg.1.symm, hne', hne'.symm, ↓reduceIte, huv a hg.2.1, huv b hg.2.2, Bool.or_comm]
          · have hne2 : pi k ≠ pi b := fun h => hkb (hpi_inj k b hk hg.2.2 h)
            simp [hka, hkb, hne1, hne2, huv k hk]

private theorem sumRange_bij (N : Nat) (phi : Nat → Nat) (f : Nat → Nat)
    (hlt : ∀ x, x < N → phi x < N)
    (hsurj : ∀ y, y < N → ∃ x, x < N ∧ phi x = y)
    (hinj : ∀ x1 x2, x1 < N → x2 < N → phi x1 = phi x2 → x1 = x2) :
    sumRange (fun x => f (phi x)) N = sumRange f N := by
  have hgen : ∀ k, k ≤ N →
      sumRange (fun x => if phi x < k then f (phi x) else 0) N = sumRange f k := by
    intro k hk; induction k with
    | zero =>
      rw [sumRange_congr (f2 := fun _ => 0) (fun _ _ => by simp)]
      have h0 : ∀ n, sumRange (fun _ => 0) n = 0 := fun n => by induction n with | zero => rfl | succ m ih => simp [sumRange, ih]
      exact h0 N
    | succ m ih =>
      rcases hsurj m (by omega) with ⟨x0, hx0, hpx0⟩
      have hsplit : ∀ (g : Nat → Nat) (M a : Nat), a < M →
          sumRange g M = sumRange (fun i => if i = a then 0 else g i) M + g a := fun g M a ha => by
        induction M with
        | zero => omega
        | succ t iht =>
          simp only [sumRange]
          by_cases h : a = t
          · subst h; rw [sumRange_congr (f1 := fun i => if i = a then 0 else g i) (f2 := g) fun i hi => by simp only [show i ≠ a by omega, ↓reduceIte]]; simp
          · rw [iht (by omega)]; simp [show t ≠ a by omega]; omega
      rw [hsplit _ N x0 hx0, sumRange_congr (f2 := fun x => if phi x < m then f (phi x) else 0) fun x hx => by
        by_cases hxm : x = x0
        · subst hxm; simp [hpx0]
        · have hne : phi x ≠ m := fun heq => hxm (hinj x x0 hx hx0 (by rw [heq, hpx0]))
          simp only [hxm, ↓reduceIte, show (phi x < m + 1) ↔ (phi x < m) by omega],
        ih (by omega)]; simp [hpx0, sumRange]
  rw [← hgen N (Nat.le_refl N)]
  exact sumRange_congr fun x hx => by simp [hlt x hx]

private theorem exists_young16_rowMajor_1719_aux :
    ∃ net : List (Nat × Nat), IsYoungMerger 4 net ∧ net.length = 1719 := by
  rcases YoungCornerSort.exists_young16_1719 with ⟨layout, net, hlt, hinj, hsurj, hvalid, hlen, hsorts⟩
  let toRow (w : Nat) : Nat :=
    if hw : w < 256 then
      have hex := hsurj w hw
      Classical.choose hex * 16 + Classical.choose (Classical.choose_spec hex)
    else w
  have htr : ∀ r c, r < 16 → c < 16 → toRow (layout r c) = r * 16 + c := fun r c hr hc => by
    have hw := hlt r c hr hc
    simp only [toRow, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec (hsurj (layout r c) hw))
    have ⟨h1, h2⟩ := hinj _ _ _ _ hspec.1 hspec.2.1 hr hc hspec.2.2
    omega
  have htr_lt : ∀ w, w < 256 → toRow w < 256 := fun w hw => by
    rcases hsurj w hw with ⟨r, c, hr, hc, rfl⟩; rw [htr r c hr hc]; omega
  have htr_inj : ∀ x y, x < 256 → y < 256 → toRow x = toRow y → x = y := fun x y hx hy heq => by
    rcases hsurj x hx with ⟨r1, c1, hr1, hc1, rfl⟩
    rcases hsurj y hy with ⟨r2, c2, hr2, hc2, rfl⟩
    rw [htr r1 c1 hr1 hc1, htr r2 c2 hr2 hc2] at heq
    rw [show r1 = r2 by omega, show c1 = c2 by omega]
  have htr_surj : ∀ y, y < 256 → ∃ x, x < 256 ∧ toRow x = y := fun y hy =>
    ⟨layout (y / 16) (y % 16), hlt _ _ (by omega) (by omega), by rw [htr _ _ (by omega) (by omega)]; omega⟩
  have hdir : ∀ g ∈ net, g.1 ≠ g.2 ∧ g.1 < 256 ∧ g.2 < 256 := fun g hg =>
    ⟨Nat.ne_of_lt (hvalid g hg).1, Nat.lt_trans (hvalid g hg).1 (hvalid g hg).2, (hvalid g hg).2⟩
  have hsp := standardizeAux_spec 256 net hdir toRow htr_lt htr_inj
  let res := standardizeAux toRow net
  have hpi_eq : ∀ w, w < 256 → res.1 w = w := fun w hw => by
    have hstep : ∀ m, m ≤ 256 → decide (m ≤ res.1 w) = decide (m ≤ w) := fun m hm => by
      let um : Nat → Bool := fun x => decide (m ≤ x)
      have hum_s : IsSorted 256 um := fun i j hij _ hi => by simp only [um, decide_eq_true_eq] at hi ⊢; omega
      have hY_m : IsYoungDiagram 16 16 (fun r c => decide (m ≤ r * 16 + c)) := fun r1 r2 c1 c2 hr12 _ hc12 _ h1 => by
        simp only [decide_eq_true_eq] at h1 ⊢; omega
      have h1 := hsp.2.2.2.2 um (fun x => um (toRow x)) (fun _ _ => rfl) w hw
      rw [applyCEs_sorted_id 256 res.2 hsp.2.1 um hum_s] at h1
      have hnet_s := hsorts _ hY_m (fun x => um (toRow x)) fun r c hr hc => by simp [um, htr r c hr hc]
      have hcz : countZeros 256 (applyCEs net (fun x => um (toRow x))) = m := by
        rw [countZeros_applyCEs 256 net (fun g hg => ⟨(hdir g hg).2.1, (hdir g hg).2.2⟩)]
        unfold countZeros countZeros1D
        rw [sumRange_bij 256 toRow (fun y => if um y = false then 1 else 0) htr_lt htr_surj htr_inj,
            sumRange_congr (f2 := fun y => if y < m then 1 else 0) fun y _ => by
              simp only [um]; by_cases h : y < m <;> simp [h, show (m ≤ y) ↔ ¬ (y < m) by omega]]
        exact sumRange_lt 256 m hm
      dsimp only [um] at h1
      rw [h1, isSorted_iff_decide_countZeros 256 _ hnet_s w hw, hcz]
    have hlt_res : res.1 w < 256 := hsp.2.2.1 w hw
    have hle1 : w ≤ res.1 w := of_decide_eq_true (by rw [hstep w (by omega)]; simp)
    have hle2 : res.1 w ≤ w := of_decide_eq_true (by rw [← hstep (res.1 w) (by omega)]; simp)
    omega
  refine ⟨res.2, ⟨hsp.2.1, fun M hY i j hij hj hi => ?_⟩, by rw [hsp.1, hlen]⟩
  let u : Nat → Bool := fun x => M (x / 16) (x % 16)
  have hnet_s := hsorts M hY (fun x => u (toRow x)) fun r c hr hc => by
    simp only [u, htr r c hr hc, show (r * 16 + c) / 16 = r by omega, show (r * 16 + c) % 16 = c by omega]
  have heq : ∀ x, x < 256 → applyCEs res.2 u x = applyCEs net (fun t => u (toRow t)) x := fun x hx => by
    have h1 := hsp.2.2.2.2 u (fun t => u (toRow t)) (fun _ _ => rfl) x hx
    rw [hpi_eq x hx] at h1; exact h1
  rw [heq i (by omega)] at hi; rw [heq j hj]
  exact hnet_s i j hij hj hi

/-! ### Section 2: `quadIdx`/`quadInit`, Van Voorhis Theorem 3 (via Duality), and Construction 2 -/

private theorem two_pow_pred_mul (r : Nat) (hr : 1 ≤ r) : 2 * 2 ^ (r - 1) = 2 ^ r := by
  cases r with | zero => omega | succ k => simp [Nat.pow_succ, Nat.mul_comm]

private theorem pow2_split_4 (n : Nat) (hn : 2 ≤ n) : 4 * 2 ^ (n - 2) = 2 ^ n := by
  have h1 := two_pow_pred_mul n (by omega); have h2 := two_pow_pred_mul (n - 1) (by omega)
  have heq : n - 1 - 1 = n - 2 := by omega
  rw [heq] at h2; omega

private theorem pow4_eq_pow2_two (r : Nat) : 4 ^ r = 2 ^ (2 * r) := by
  rw [Nat.pow_mul]

private theorem pow2_sub_mul (n r : Nat) (hr : r ≤ n) : 2 ^ r * 2 ^ (n - r) = 2 ^ n := by
  rw [← Nat.pow_add, Nat.add_sub_of_le hr]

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

private theorem quadIdx_lt (n r q t : Nat) (hr : 1 ≤ r) (hrn : r < n) (hq : q < 4) (ht : t < 2 ^ (n - 2)) :
    quadIdx r q t < 2 ^ n := by
  have h2 := two_pow_pred_mul r hr
  have h2n := two_pow_pred_mul n (by omega)
  have h4 := pow2_split_4 n (by omega)
  have hRpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have hmul : 2 ^ (n - r - 1) * 2 ^ (r - 1) = 2 ^ (n - 2) := by
    rw [← Nat.pow_add, show (n - r - 1) + (r - 1) = n - 2 by omega]
  have hdiv : t / 2 ^ (r - 1) < 2 ^ (n - r - 1) := (Nat.div_lt_iff_lt_mul hHpos).mpr (by rw [hmul]; exact ht)
  have hrow : 2 * (t / 2 ^ (r - 1)) + q / 2 < 2 ^ (n - r) := by
    have := two_pow_pred_mul (n - r) (by omega); omega
  have hcol : 2 * (t % 2 ^ (r - 1)) + q % 2 < 2 ^ r := by have := Nat.mod_lt t hHpos; omega
  have hbound : 2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2 + 1) ≤ 2 ^ n := by
    rw [← pow2_sub_mul n r (by omega)]; exact Nat.mul_le_mul_left _ hrow
  unfold quadIdx; rw [Nat.mul_succ] at hbound; omega

private theorem quadIdx_inj (r q1 t1 q2 t2 : Nat) (hr : 1 ≤ r) (hq1 : q1 < 4) (hq2 : q2 < 4)
    (heq : quadIdx r q1 t1 = quadIdx r q2 t2) : q1 = q2 ∧ t1 = t2 := by
  have h1 := quadIdx_div_mod r q1 t1 hr hq1; have h2 := quadIdx_div_mod r q2 t2 hr hq2
  rw [heq] at h1
  have hd : t1 / 2 ^ (r - 1) = t2 / 2 ^ (r - 1) := by omega
  have hm : t1 % 2 ^ (r - 1) = t2 % 2 ^ (r - 1) := by omega
  have ht1 := Nat.div_add_mod t1 (2 ^ (r - 1)); have ht2 := Nat.div_add_mod t2 (2 ^ (r - 1))
  rw [hd, hm] at ht1; exact ⟨by omega, by omega⟩

private def quadOf (r w : Nat) : Nat := 2 * ((w / 2 ^ r) % 2) + w % 2
private def posOf (r w : Nat) : Nat := (w / (2 * 2 ^ r)) * 2 ^ (r - 1) + (w % 2 ^ r) / 2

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
  have hqdiv : quadOf r w / 2 = (w / 2 ^ r) % 2 := by unfold quadOf; omega
  have hqmod : quadOf r w % 2 = w % 2 := by unfold quadOf; omega
  rw [hqdiv, hqmod]
  have h1 : 2 * (w / (2 * 2 ^ r)) + (w / 2 ^ r) % 2 = w / 2 ^ r := by
    rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul]; exact Nat.div_add_mod (w / 2 ^ r) 2
  have h2' : 2 * ((w % 2 ^ r) / 2) + w % 2 = w % 2 ^ r := by
    have : (w % 2 ^ r) % 2 = w % 2 := by
      have hdvd : 2 ∣ 2 ^ r := ⟨2 ^ (r - 1), h2.symm⟩
      exact Nat.mod_mod_of_dvd w hdvd
    rw [← this]; exact Nat.div_add_mod (w % 2 ^ r) 2
  rw [h1, h2']; exact Nat.div_add_mod w (2 ^ r)

/-- Exact duality of `quadIdx`: wire-reversal sends `(q, t)` to `(3 - q, M - 1 - t)`. -/
private theorem quadIdx_dual (n r q t : Nat) (hr : 1 ≤ r) (hrn : r < n) (hq : q < 4) (ht : t < 2 ^ (n - 2)) :
    2 ^ n - 1 - quadIdx r q t = quadIdx r (3 - q) (2 ^ (n - 2) - 1 - t) := by
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have h2 := two_pow_pred_mul r hr
  have hlt := quadIdx_lt n r q t hr hrn hq ht
  have hmul : 2 ^ (n - r - 1) * 2 ^ (r - 1) = 2 ^ (n - 2) := by
    rw [← Nat.pow_add, show n - r - 1 + (r - 1) = n - 2 by omega]
  have hmulN : 2 ^ r * 2 ^ (n - r) = 2 ^ n := pow2_sub_mul n r (by omega)
  have h2nr := two_pow_pred_mul (n - r) (by omega)
  have ht_eq := Nat.div_add_mod t (2 ^ (r - 1))
  have hm_lt : t % 2 ^ (r - 1) < 2 ^ (r - 1) := Nat.mod_lt t hHpos
  have hd_lt : t / 2 ^ (r - 1) < 2 ^ (n - r - 1) := (Nat.div_lt_iff_lt_mul hHpos).mpr (by rw [hmul]; exact ht)
  let t' := 2 ^ (n - 2) - 1 - t
  have ht'_eq : t' = (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) * 2 ^ (r - 1) + (2 ^ (r - 1) - 1 - t % 2 ^ (r - 1)) := by
    have h1 : (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) * 2 ^ (r - 1) + (t / 2 ^ (r - 1)) * 2 ^ (r - 1) =
        (2 ^ (n - r - 1) - 1) * 2 ^ (r - 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2' : (2 ^ (n - r - 1) - 1) * 2 ^ (r - 1) + 2 ^ (r - 1) = 2 ^ (n - 2) := by
      rw [← hmul, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))]
    have h3 : 2 ^ (r - 1) * (t / 2 ^ (r - 1)) = (t / 2 ^ (r - 1)) * 2 ^ (r - 1) := Nat.mul_comm _ _
    dsimp only [t']; omega
  have hrem_lt : 2 ^ (r - 1) - 1 - t % 2 ^ (r - 1) < 2 ^ (r - 1) := by omega
  have ht'_div : t' / 2 ^ (r - 1) = 2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1) := by
    rw [ht'_eq, Nat.mul_comm _ (2 ^ (r - 1)), Nat.mul_add_div hHpos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have ht'_mod : t' % 2 ^ (r - 1) = 2 ^ (r - 1) - 1 - t % 2 ^ (r - 1) := by
    rw [ht'_eq, Nat.mul_comm _ (2 ^ (r - 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  unfold quadIdx; rw [ht'_div, ht'_mod]
  have hrow_sum : (2 * (t / 2 ^ (r - 1)) + q / 2) + (2 * (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) + (3 - q) / 2) = 2 ^ (n - r) - 1 := by omega
  have hcol_sum : (2 * (t % 2 ^ (r - 1)) + q % 2) + (2 * (2 ^ (r - 1) - 1 - t % 2 ^ (r - 1)) + (3 - q) % 2) = 2 ^ r - 1 := by omega
  have hsum : (2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2) + (2 * (t % 2 ^ (r - 1)) + q % 2)) +
      (2 ^ r * (2 * (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) + (3 - q) / 2) + (2 * (2 ^ (r - 1) - 1 - t % 2 ^ (r - 1)) + (3 - q) % 2)) = 2 ^ n - 1 := by
    have hmul_sum : 2 ^ r * (2 ^ (n - r) - 1) + (2 ^ r - 1) = 2 ^ n - 1 := by
      rw [Nat.mul_sub, Nat.mul_one, hmulN]
      have hle : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      omega
    have hdist : 2 ^ r * (2 * (t / 2 ^ (r - 1)) + q / 2) + 2 ^ r * (2 * (2 ^ (n - r - 1) - 1 - t / 2 ^ (r - 1)) + (3 - q) / 2) =
        2 ^ r * (2 ^ (n - r) - 1) := by rw [← Nat.mul_add, hrow_sum]
    omega
  omega

/-- Canonical quadrant-sorted Boolean vector with zero-counts `(z0, z1, z2, z3)` at width `2^r`. -/
private def quadInit (r z0 z1 z2 z3 w : Nat) : Bool :=
  let q := quadOf r w; let t := posOf r w
  if q = 0 then decide (z0 ≤ t)
  else if q = 1 then decide (z1 ≤ t)
  else if q = 2 then decide (z2 ≤ t)
  else decide (z3 ≤ t)

private theorem quadInit_quadIdx (r z0 z1 z2 z3 q t : Nat) (hr : 1 ≤ r) (hq : q < 4) :
    quadInit r z0 z1 z2 z3 (quadIdx r q t) =
      if q = 0 then decide (z0 ≤ t) else if q = 1 then decide (z1 ≤ t)
      else if q = 2 then decide (z2 ≤ t) else decide (z3 ≤ t) := by
  have ⟨hd, hm⟩ := quadIdx_div_mod r q t hr hq
  have hq' : quadOf r (quadIdx r q t) = q := by
    unfold quadOf; rw [hd]
    have hmod2 : quadIdx r q t % 2 = q % 2 := by
      rw [← Nat.mod_mod_of_dvd (quadIdx r q t) ⟨2 ^ (r - 1), (two_pow_pred_mul r hr).symm⟩, hm]; omega
    rw [hmod2]; omega
  have hp' : posOf r (quadIdx r q t) = t := by
    unfold posOf; rw [hm]
    have hdiv2 : quadIdx r q t / (2 * 2 ^ r) = t / 2 ^ (r - 1) := by
      rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul, hd]; omega
    rw [hdiv2, show (2 * (t % 2 ^ (r - 1)) + q % 2) / 2 = t % 2 ^ (r - 1) by omega, Nat.mul_comm]
    exact Nat.div_add_mod t (2 ^ (r - 1))
  unfold quadInit; rw [hq', hp']

/-- Exact duality of `quadInit`: `dualVec (2^n) (quadInit r z0 z1 z2 z3) = quadInit r (M-z3) (M-z2) (M-z1) (M-z0)`. -/
private theorem dualVec_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 1 ≤ r) (hrn : r < n)
    (_h0 : z0 ≤ 2 ^ (n - 2)) (_h1 : z1 ≤ 2 ^ (n - 2)) (_h2 : z2 ≤ 2 ^ (n - 2)) (_h3 : z3 ≤ 2 ^ (n - 2))
    (w : Nat) (hw : w < 2 ^ n) :
    dualVec (2 ^ n) (quadInit r z0 z1 z2 z3) w =
      quadInit r (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) w := by
  have ⟨hq, ht, hidx⟩ := quadIdx_of_wire n r w hr hrn hw
  rw [← hidx]; unfold dualVec
  rw [quadIdx_dual n r _ _ hr hrn hq ht,
      quadInit_quadIdx r z0 z1 z2 z3 (3 - quadOf r w) _ hr (by omega),
      quadInit_quadIdx r _ _ _ _ (quadOf r w) _ hr hq]
  have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by omega
  rcases hq4 with h | h | h | h <;> (simp only [h, ↓reduceIte]; exact Bool.eq_iff_iff.mpr (by simp; omega))

private theorem quadZeros_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 1 ≤ r)
    (h0 : z0 ≤ 2 ^ (n - 2)) (h1 : z1 ≤ 2 ^ (n - 2)) (h2 : z2 ≤ 2 ^ (n - 2)) (h3 : z3 ≤ 2 ^ (n - 2)) :
    quadZeros n r 0 (quadInit r z0 z1 z2 z3) = z0 ∧
    quadZeros n r 1 (quadInit r z0 z1 z2 z3) = z1 ∧
    quadZeros n r 2 (quadInit r z0 z1 z2 z3) = z2 ∧
    quadZeros n r 3 (quadInit r z0 z1 z2 z3) = z3 := by
  have eval : ∀ q z, q < 4 → z ≤ 2 ^ (n - 2) →
      (∀ t, quadInit r z0 z1 z2 z3 (quadIdx r q t) = decide (z ≤ t)) →
      quadZeros n r q (quadInit r z0 z1 z2 z3) = z := fun q z _ hz hval => by
    unfold quadZeros countZeros1D
    rw [sumRange_congr (f2 := fun t => if t < z then 1 else 0) fun t _ => by
      dsimp only; simp only [hval t]; by_cases h : t < z <;> simp [h, show (z ≤ t) ↔ ¬ (t < z) by omega]]
    exact sumRange_lt _ z hz
  exact ⟨eval 0 z0 (by omega) h0 fun t => by simp [quadInit_quadIdx r z0 z1 z2 z3 0 t hr (by omega)],
         eval 1 z1 (by omega) h1 fun t => by simp [quadInit_quadIdx r z0 z1 z2 z3 1 t hr (by omega)],
         eval 2 z2 (by omega) h2 fun t => by simp [quadInit_quadIdx r z0 z1 z2 z3 2 t hr (by omega)],
         eval 3 z3 (by omega) h3 fun t => by simp [quadInit_quadIdx r z0 z1 z2 z3 3 t hr (by omega)]⟩

private theorem col2Idx_eq_quadIdx (r j s : Nat) (_hr : 1 ≤ r) (hj : j < 2 ^ (r - 1)) :
    col2Idx r j s = quadIdx r (2 * ((s / 2) % 2) + s % 2) ((s / 4) * 2 ^ (r - 1) + j) := by
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  unfold col2Idx quadIdx
  rw [Nat.mul_comm (s / 4), Nat.mul_add_div hHpos, Nat.div_eq_of_lt hj, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h1 : (2 * ((s / 2) % 2) + s % 2) / 2 = (s / 2) % 2 := by omega
  have h2 : (2 * ((s / 2) % 2) + s % 2) % 2 = s % 2 := by omega
  have h3 : 2 * (s / 4) + (s / 2) % 2 = s / 2 := by omega
  rw [h1, h2, h3]; omega

/-- Equivalence between `(IsQuadSorted, IsCol2Sorted)` and `quadInit` with `z3 ≤ z2 ≤ z1 ≤ z0 ≤ z3 + 2^(r-1)`. -/
private theorem quadInit_of_sorted (n r : Nat) (hr : 1 ≤ r) (hrn : r < n) (z : Nat → Bool)
    (hQ : IsQuadSorted n r z) (hC : IsCol2Sorted n r z) :
    let z0 := quadZeros n r 0 z; let z1 := quadZeros n r 1 z
    let z2 := quadZeros n r 2 z; let z3 := quadZeros n r 3 z
    z3 ≤ z2 ∧ z2 ≤ z1 ∧ z1 ≤ z0 ∧ z0 ≤ 2 ^ (n - 2) ∧ z0 ≤ z3 + 2 ^ (r - 1) ∧
    (∀ w, w < 2 ^ n → z w = quadInit r z0 z1 z2 z3 w) := by
  dsimp only
  have hqz : ∀ q t, q < 4 → t < 2 ^ (n - 2) → z (quadIdx r q t) = decide (quadZeros n r q z ≤ t) :=
    fun q t hq ht => isSorted_iff_decide_countZeros (2 ^ (n - 2)) (fun u => z (quadIdx r q u)) (hQ q hq) t ht
  have hle : ∀ q, quadZeros n r q z ≤ 2 ^ (n - 2) := fun q => YoungCornerSort.countZeros_le _ _
  have hHpos : 0 < 2 ^ (r - 1) := Nat.two_pow_pos (r - 1)
  have hmul : 2 ^ (n - r - 1) * 2 ^ (r - 1) = 2 ^ (n - 2) := by
    rw [← Nat.pow_add, show n - r - 1 + (r - 1) = n - 2 by omega]
  have hcol_cmp : ∀ q1 q2 d, q1 < 4 → q2 < 4 → (q1 < q2 ∧ d = 0 ∨ q1 = 3 ∧ q2 = 0 ∧ d = 2 ^ (r - 1)) →
      quadZeros n r q2 z ≤ quadZeros n r q1 z + d := fun q1 q2 d hq1 hq2 hcase => by
    refine Nat.le_of_not_lt fun hgt => ?_
    have ht1 : quadZeros n r q1 z < 2 ^ (n - 2) := by have := hle q2; omega
    let t := quadZeros n r q1 z
    let a := t / 2 ^ (r - 1); let j := t % 2 ^ (r - 1)
    have hj : j < 2 ^ (r - 1) := Nat.mod_lt t hHpos
    have ht_eq : a * 2 ^ (r - 1) + j = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 ^ (r - 1))
    have ha_lt : a < 2 ^ (n - r - 1) := (Nat.div_lt_iff_lt_mul hHpos).mpr (by rw [hmul]; exact ht1)
    have h4pow : 4 * 2 ^ (n - r - 1) = 2 ^ (n - r + 1) := by
      rw [show n - r + 1 = (n - r - 1) + 2 by omega, Nat.pow_add, Nat.mul_comm]
    rcases hcase with ⟨hq12, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hc := hC j hj (4 * a + q1) (4 * a + q2) (by omega) (by omega)
        (by dsimp only; rw [col2Idx_eq_quadIdx r j _ hr hj, show (4 * a + q1) / 4 = a by omega, ht_eq,
                show 2 * (((4 * a + q1) / 2) % 2) + (4 * a + q1) % 2 = q1 by omega, hqz q1 t hq1 ht1]; simp [t])
      dsimp only at hc
      rw [col2Idx_eq_quadIdx r j _ hr hj, show (4 * a + q2) / 4 = a by omega, ht_eq,
          show 2 * (((4 * a + q2) / 2) % 2) + (4 * a + q2) % 2 = q2 by omega, hqz q2 t hq2 ht1] at hc
      simp only [decide_eq_true_eq] at hc; omega
    · have ht2 : t + 2 ^ (r - 1) < 2 ^ (n - 2) := by have := hle 0; omega
      have ha1 : a + 1 < 2 ^ (n - r - 1) := by
        have h1 : (a + 1) * 2 ^ (r - 1) = a * 2 ^ (r - 1) + 2 ^ (r - 1) := by rw [Nat.add_mul, Nat.one_mul]
        exact (Nat.mul_lt_mul_right hHpos).mp (by rw [hmul, h1]; omega)
      have hc := hC j hj (4 * a + 3) (4 * (a + 1) + 0) (by omega) (by omega)
        (by dsimp only; rw [col2Idx_eq_quadIdx r j _ hr hj, show (4 * a + 3) / 4 = a by omega, ht_eq,
                show 2 * (((4 * a + 3) / 2) % 2) + (4 * a + 3) % 2 = 3 by omega, hqz 3 t (by omega) ht1]; simp [t])
      dsimp only at hc
      rw [col2Idx_eq_quadIdx r j _ hr hj, show (4 * (a + 1) + 0) / 4 = a + 1 by omega,
          show (a + 1) * 2 ^ (r - 1) + j = t + 2 ^ (r - 1) by rw [Nat.add_mul, Nat.one_mul]; omega,
          show 2 * (((4 * (a + 1) + 0) / 2) % 2) + (4 * (a + 1) + 0) % 2 = 0 by omega,
          hqz 0 (t + 2 ^ (r - 1)) (by omega) ht2] at hc
      simp only [decide_eq_true_eq] at hc; omega
  refine ⟨hcol_cmp 2 3 0 (by omega) (by omega) (Or.inl ⟨by omega, rfl⟩),
          hcol_cmp 1 2 0 (by omega) (by omega) (Or.inl ⟨by omega, rfl⟩),
          hcol_cmp 0 1 0 (by omega) (by omega) (Or.inl ⟨by omega, rfl⟩),
          hle 0, hcol_cmp 3 0 (2 ^ (r - 1)) (by omega) (by omega) (Or.inr ⟨rfl, rfl, rfl⟩), fun w hw => ?_⟩
  have ⟨hq, ht, hidx⟩ := quadIdx_of_wire n r w hr hrn hw
  rw [← hidx, hqz _ _ hq ht, quadInit_quadIdx r _ _ _ _ _ _ hr hq]
  have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by omega
  rcases hq4 with h | h | h | h <;> simp [h]

private theorem sorted_of_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 1 ≤ r) (_hrn : r < n)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (_h0 : z0 ≤ 2 ^ (n - 2)) (hspan : z0 ≤ z3 + 2 ^ (r - 1)) :
    IsQuadSorted n r (quadInit r z0 z1 z2 z3) ∧ IsCol2Sorted n r (quadInit r z0 z1 z2 z3) := by
  refine ⟨fun q hq t1 t2 h12 _ hi => ?_, fun j hj s1 s2 h12 _ hi => ?_⟩
  · dsimp only at hi ⊢
    rw [quadInit_quadIdx r z0 z1 z2 z3 q t1 hr hq] at hi
    rw [quadInit_quadIdx r z0 z1 z2 z3 q t2 hr hq]
    have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases hq4 with rfl | rfl | rfl | rfl <;> (simp at hi ⊢; omega)
  · dsimp only at hi ⊢
    have hq_eq : ∀ s, 2 * ((s / 2) % 2) + s % 2 = s % 4 := fun s => by omega
    rw [col2Idx_eq_quadIdx r j s1 hr hj, hq_eq, quadInit_quadIdx r z0 z1 z2 z3 _ _ hr (by omega)] at hi
    rw [col2Idx_eq_quadIdx r j s2 hr hj, hq_eq, quadInit_quadIdx r z0 z1 z2 z3 _ _ hr (by omega)]
    have h1 : (s1 / 4) * 2 ^ (r - 1) ≤ (s2 / 4) * 2 ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : s1 / 4 < s2 / 4 → (s1 / 4) * 2 ^ (r - 1) + 2 ^ (r - 1) ≤ (s2 / 4) * 2 ^ (r - 1) := fun hlt => by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
    have hm1 : s1 % 4 = 0 ∨ s1 % 4 = 1 ∨ s1 % 4 = 2 ∨ s1 % 4 = 3 := by omega
    have hm2 : s2 % 4 = 0 ∨ s2 % 4 = 1 ∨ s2 % 4 = 2 ∨ s2 % 4 = 3 := by omega
    by_cases heq : s1 / 4 = s2 / 4
    · rw [heq] at hi; have hs12 : s1 % 4 ≤ s2 % 4 := by omega
      rcases hm1 with h | h | h | h <;> rw [h] at hi hs12 <;> rcases hm2 with h' | h' | h' | h' <;>
        rw [h'] at hs12 ⊢ <;> (simp at hi ⊢; omega)
    · have := h2 (by omega)
      rcases hm1 with h | h | h | h <;> rw [h] at hi <;> rcases hm2 with h' | h' | h' | h' <;>
        rw [h'] <;> (simp at hi ⊢; omega)

/-! #### Van Voorhis (1974) Theorem 3 & Construction 2 (Halved via `youngDiagram_dual`) -/

private theorem gamma2_disjoint (r : Nat) (hr : 1 ≤ r) : DisjointLayer (gamma2 r) :=
  disjointLayer_range_map _ _ (fun _ _ => by have := two_pow_pred_mul r hr; have := Nat.two_pow_pos (r - 1); omega)
    (fun i j hij _ => by
      have h2 := two_pow_pred_mul r hr
      exact ⟨by omega, by omega, by omega, by omega⟩)

private theorem gamma2_quadInit (r z0 z1 z2 z3 : Nat) (hr : 2 ≤ r)
    (_h10 : z1 ≤ z0) (_h20 : z2 ≤ z0) (_h31 : z3 ≤ z1) (_h32 : z3 ≤ z2)
    (_h01 : z0 ≤ z1 + 2 ^ (r - 1)) (_h02 : z0 ≤ z2 + 2 ^ (r - 1))
    (_h13 : z1 ≤ z3 + 2 ^ (r - 1)) (_h23 : z2 ≤ z3 + 2 ^ (r - 1)) (h0 : z0 ≤ 4 ^ (r - 1)) :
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
  have hdisj := gamma2_disjoint r (by omega)
  have hmem12 : ∀ t, t < h * h → (quadIdx r 1 t, quadIdx r 2 t) ∈ gamma2 r := fun t ht => by
    have hd : t / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr ht
    have hm : t % h < h := Nat.mod_lt t hhpos
    have hmul : 2 * (t / h) * h + h ≤ 2 * (h * h) - h := by
      have h1 := Nat.mul_le_mul_right h (show 2 * (t / h) + 2 ≤ 2 * h by omega)
      have h2 : (2 * (t / h) + 2) * h = 2 * (t / h) * h + 2 * h := by rw [Nat.add_mul]
      rw [Nat.mul_assoc] at h1; omega
    refine List.mem_map.mpr ⟨2 * (t / h) * h + t % h, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
    unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, ← hh]
    have hx : 2 * h * (2 * (t / h)) = 2 * (2 * (t / h) * h) := by
      rw [Nat.mul_assoc, Nat.mul_comm h (2 * (t / h)), ← Nat.mul_assoc]
    have hy : 2 * h * (2 * (t / h) + 1) = 2 * (2 * (t / h) * h) + 2 * h := by rw [Nat.mul_add, Nat.mul_one, hx]
    ext
    · change 2 * (2 * (t / h) * h + t % h) + 1 = 2 * h * (2 * (t / h) + 0) + (2 * (t % h) + 1)
      simp only [Nat.add_zero]; rw [hx]; omega
    · change 2 * (2 * (t / h) * h + t % h) + 2 * h = 2 * h * (2 * (t / h) + 1) + (2 * (t % h) + 0)
      simp only [Nat.add_zero]; rw [hy]; omega
  have hmem30 : ∀ t, t + h < h * h → (quadIdx r 3 t, quadIdx r 0 (t + h)) ∈ gamma2 r := fun t ht => by
    have hd : t / h + 1 < h := by
      have : (t + h) / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr ht
      rw [Nat.add_div_right t hhpos] at this; exact this
    have hm : t % h < h := Nat.mod_lt t hhpos
    have hmul : (2 * (t / h) + 1) * h + h ≤ 2 * (h * h) - h := by
      have h1 := Nat.mul_le_mul_right h (show 2 * (t / h) + 3 ≤ 2 * h by omega)
      have h2 : (2 * (t / h) + 3) * h = (2 * (t / h) + 1) * h + 2 * h := by
        rw [show 2 * (t / h) + 3 = (2 * (t / h) + 1) + 2 by omega, Nat.add_mul]
      rw [Nat.mul_assoc] at h1; omega
    refine List.mem_map.mpr ⟨(2 * (t / h) + 1) * h + t % h, List.mem_range.mpr (by rw [hlen]; omega), ?_⟩
    unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, Nat.add_div_right t hhpos, Nat.add_mod_right, ← hh]
    have hx : 2 * h * (2 * (t / h) + 1) = 2 * ((2 * (t / h) + 1) * h) := by
      rw [Nat.mul_assoc, Nat.mul_comm h (2 * (t / h) + 1), ← Nat.mul_assoc]
    have hy : 2 * h * (2 * (t / h + 1)) = 2 * ((2 * (t / h) + 1) * h) + 2 * h := by
      rw [show 2 * (t / h + 1) = (2 * (t / h) + 1) + 1 by omega, Nat.mul_add, Nat.mul_one, hx]
    ext
    · change 2 * ((2 * (t / h) + 1) * h + t % h) + 1 = 2 * h * (2 * (t / h) + 1) + (2 * (t % h) + 1)
      rw [hx]; omega
    · change 2 * ((2 * (t / h) + 1) * h + t % h) + 2 * h = 2 * h * (2 * (t / h + 1) + 0) + (2 * (t % h) + 0)
      simp only [Nat.add_zero]; rw [hy]; omega
  intro w hw
  have hw2 : w < 2 ^ (2 * r) := by rwa [← pow4_eq_pow2_two]
  have ⟨hq, ht', hidx⟩ := quadIdx_of_wire (2 * r) r w (by omega) (by omega) hw2
  have ht : posOf r w < h * h := by
    rwa [show 2 * r - 2 = 2 * (r - 1) by omega, ← pow4_eq_pow2_two (r - 1), h4sub] at ht'
  rw [← hidx]
  have hq4 : quadOf r w = 0 ∨ quadOf r w = 1 ∨ quadOf r w = 2 ∨ quadOf r w = 3 := by omega
  rcases hq4 with hq0 | hq1 | hq2 | hq3
  · rw [hq0, quadInit_quadIdx r _ _ _ _ 0 _ (by omega) (by omega)]
    simp only [↓reduceIte]
    let t := posOf r w
    by_cases hth : h ≤ t
    · have hm := hmem30 (t - h) (by omega)
      rw [Nat.sub_add_cancel hth] at hm
      rw [(applyCEs_disjoint_endpoints _ hdisj _ _ hm _).2,
          quadInit_quadIdx r z0 z1 z2 z3 3 (t - h) (by omega) (by omega),
          quadInit_quadIdx r z0 z1 z2 z3 0 t (by omega) (by omega)]
      simp only [↓reduceIte, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]
      rw [show decide (z3 ≤ t - h) = decide (z3 + h ≤ t) from decide_eq_decide.mpr (by omega), decide_le_or, Nat.min_comm]
    · rw [applyCEs_untouched _ _ _ fun g hg => by
            rcases List.mem_map.mp hg with ⟨m, _, rfl⟩
            have hlt : quadIdx r 0 t < 2 ^ r := by
              unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hev : quadIdx r 0 t % 2 = 0 := by
              unfold quadIdx; rw [← hh, Nat.mul_assoc]; simp only [show (0 : Nat) % 2 = 0 by rfl]; omega
            dsimp only [t] at hlt hev
            exact ⟨by omega, by omega⟩,
          quadInit_quadIdx r z0 z1 z2 z3 0 t (by omega) (by omega)]
      simp only [↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  · rw [hq1, quadInit_quadIdx r _ _ _ _ 1 _ (by omega) (by omega)]
    simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
    let t := posOf r w
    rw [(applyCEs_disjoint_endpoints _ hdisj _ _ (hmem12 t ht) _).1,
        quadInit_quadIdx r z0 z1 z2 z3 1 t (by omega) (by omega),
        quadInit_quadIdx r z0 z1 z2 z3 2 t (by omega) (by omega)]
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, decide_le_and]; rfl
  · rw [hq2, quadInit_quadIdx r _ _ _ _ 2 _ (by omega) (by omega)]
    simp only [show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte]
    let t := posOf r w
    rw [(applyCEs_disjoint_endpoints _ hdisj _ _ (hmem12 t ht) _).2,
        quadInit_quadIdx r z0 z1 z2 z3 1 t (by omega) (by omega),
        quadInit_quadIdx r z0 z1 z2 z3 2 t (by omega) (by omega)]
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, decide_le_or]; rfl
  · rw [hq3, quadInit_quadIdx r _ _ _ _ 3 _ (by omega) (by omega)]
    simp only [show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega, ↓reduceIte]
    let t := posOf r w
    by_cases hth : t + h < h * h
    · rw [(applyCEs_disjoint_endpoints _ hdisj _ _ (hmem30 t hth) _).1,
          quadInit_quadIdx r z0 z1 z2 z3 3 t (by omega) (by omega),
          quadInit_quadIdx r z0 z1 z2 z3 0 (t + h) (by omega) (by omega)]
      simp only [↓reduceIte, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]
      rw [show decide (z0 ≤ t + h) = decide (z0 - h ≤ t) from decide_eq_decide.mpr (by omega), decide_le_and]
    · rw [applyCEs_untouched _ _ _ fun g hg => by
            rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
            have hm' := List.mem_range.mp hm
            have hge : 4 ^ r - 2 ^ r ≤ quadIdx r 3 t := by
              have hd : t / h = h - 1 := by
                have h1 : t / h < h := (Nat.div_lt_iff_lt_mul hhpos).mpr ht
                have h2 : (h - 1) * h ≤ t := by rw [Nat.sub_mul, Nat.one_mul]; omega
                have h3 : h - 1 ≤ t / h := (Nat.le_div_iff_mul_le hhpos).mpr h2
                omega
              unfold quadIdx; rw [show 2 ^ (r - 1) = h from rfl, hd, ← hh, show (3 : Nat) / 2 = 1 by rfl, show (3 : Nat) % 2 = 1 by rfl]
              have hprod : 2 * h * (2 * (h - 1) + 1) = 4 * (h * h) - 2 * h := by
                have h2h : 2 * (h - 1) + 1 = 2 * h - 1 := by omega
                rw [h2h, Nat.mul_sub, Nat.mul_one]
                have h4h : 2 * h * (2 * h) = 4 * (h * h) := by
                  rw [Nat.mul_assoc 2 h (2 * h), Nat.mul_left_comm h 2 h, ← Nat.mul_assoc]
                rw [h4h]
              have hlt_h : 2 * h ≤ 4 * (h * h) := by
                have : h ≤ h * h := Nat.le_mul_of_pos_right h hhpos
                omega
              omega
            have hodd : quadIdx r 3 t % 2 = 1 := by
              unfold quadIdx; rw [← hh, Nat.mul_assoc, show (3 : Nat) % 2 = 1 by rfl]; omega
            dsimp only [t] at hge hodd
            exact ⟨by omega, by omega⟩,
          quadInit_quadIdx r z0 z1 z2 z3 3 t (by omega) (by omega)]
      simp only [↓reduceIte, show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]
      exact decide_eq_decide.mpr (by omega)

/-- Pure arithmetic core of Van Voorhis Theorem 3 Eqs. (9)–(12) from 2-core parity corner. -/
private theorem vv_thm3_low_arith (H z0 z1 z2 z3 : Nat)
    (_h10 : z1 ≤ z0) (_h20 : z2 ≤ z0) (_h31 : z3 ≤ z1) (_h32 : z3 ≤ z2)
    (_h01 : z0 ≤ z1 + H) (_h02 : z0 ≤ z2 + H) (_h13 : z1 ≤ z3 + H) (_h23 : z2 ≤ z3 + H)
    (hpc : let d := if z0 + z3 ≥ z1 + z2 then z0 + z3 - (z1 + z2) else z1 + z2 - (z0 + z3)
           d * (d - 1) ≤ 2 * z3) :
    let z0' := min z0 (z3 + H); let z1' := max z1 z2; let z2' := min z1 z2; let z3' := max z3 (z0 - H)
    z0' ≤ z1' + z2' + 1 ∧ (z3' = 0 → z1' + z2' ≤ z0' + 1) ∧ (1 < z3' → z0' ≤ z1' + z2') := by
  dsimp only at hpc ⊢
  have hquad : ∀ d : Nat, d * (d - 1) ≤ 2 * z3 → (d ≤ 1 ∨ 1 ≤ z3) ∧ (d ≤ 2 ∨ 3 ≤ z3) ∧ (d ≤ z3 + 1) ∧ (2 ≤ z3 → d ≤ z3) := by
    intro d hd
    have h1 : d ≤ 1 ∨ 1 ≤ z3 := by
      cases d with | zero => omega | succ k => cases k with | zero => omega | succ m =>
        simp only [Nat.add_sub_cancel] at hd
        have : 2 * 1 ≤ (m + 1 + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    have h2 : d ≤ 2 ∨ 3 ≤ z3 := by
      cases d with | zero => omega | succ k => cases k with | zero => omega | succ m => cases m with | zero => omega | succ p =>
        simp only [Nat.add_sub_cancel] at hd
        have : 3 * 2 ≤ (p + 1 + 1 + 1) * (p + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    have h3 : d ≤ z3 + 1 := by
      cases d with | zero => omega | succ k => cases k with | zero => omega | succ m => cases m with | zero => omega | succ p =>
        simp only [Nat.add_sub_cancel] at hd
        have : 2 * (p + 1 + 1) ≤ (p + 1 + 1 + 1) * (p + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
    have h4 : 2 ≤ z3 → d ≤ z3 := fun hz3 => by
      cases d with | zero => omega | succ k => cases k with | zero => omega | succ m => cases m with | zero => omega | succ p =>
        simp only [Nat.add_sub_cancel] at hd
        have : 3 * (p + 1 + 1) ≤ (p + 1 + 1 + 1) * (p + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
    exact ⟨h1, h2, h3, h4⟩
  by_cases hge : z0 + z3 ≥ z1 + z2
  · simp only [hge, ↓reduceIte] at hpc
    have ⟨h1, h2, h3, h4⟩ := hquad (z0 + z3 - (z1 + z2)) hpc
    refine ⟨by omega, fun hz3 => by omega, fun hz3 => ?_⟩
    by_cases hswap : z0 ≤ z3 + H
    · have : max z3 (z0 - H) = z3 := Nat.max_eq_left (by omega)
      rw [this] at hz3; have := h4 (by omega); omega
    · have hmin : min z0 (z3 + H) = z3 + H := Nat.min_eq_right (by omega)
      have hsum : max z1 z2 + min z1 z2 = z1 + z2 := by omega
      rw [hmin, hsum]; omega
  · simp only [hge, ↓reduceIte] at hpc
    have ⟨h1, h2, _, _⟩ := hquad (z1 + z2 - (z0 + z3)) hpc
    refine ⟨by omega, fun hz3 => by omega, fun hz3 => by omega⟩

private theorem vanVoorhis_theorem3_aux (r : Nat) (hr : 2 ≤ r) (γ : List (Nat × Nat))
    (hγ : IsYoungMerger (r - 1) γ) (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 ^ r) (2 ^ r) M) :
    let z := applyCEs (gamma1 r γ ++ gamma2 r) (fun w => M (w / 2 ^ r) (w % 2 ^ r))
    IsQuadSorted (2 * r) r z ∧ IsCol2Sorted (2 * r) r z ∧ F2CondB (2 * r) r z := by
  dsimp only; rw [applyCEs_append]
  let h := 2 ^ (r - 1)
  have hh : 2 * h = 2 ^ r := two_pow_pred_mul r (by omega)
  have h4sub : 4 ^ (r - 1) = h * h := by dsimp only [h]; rw [← Nat.mul_pow]
  have hM_eq : 2 ^ (2 * r - 2) = h * h := by
    rw [show 2 * r - 2 = 2 * (r - 1) by omega, ← pow4_eq_pow2_two (r - 1), h4sub]
  have h4r2 : 4 ^ r = 2 ^ (2 * r) := pow4_eq_pow2_two r
  have hγ_b : ∀ g ∈ γ, g.1 < 4 ^ (r - 1) ∧ g.2 < 4 ^ (r - 1) := fun g hg =>
    ⟨Nat.lt_trans (hγ.1 g hg).1 (hγ.1 g hg).2, (hγ.1 g hg).2⟩
  -- `gamma1 r γ = mapCopies 4 (quadIdx r) γ`!
  have hg1_eq : gamma1 r γ = mapCopies 4 (quadIdx r) γ := by
    simp [gamma1, mapCopies, substNet, relabelNet, List.range_succ, List.append_assoc]
  have hquad_apply := (applyCEs_mapCopies 4 (4 ^ (r - 1)) (quadIdx r)
    (fun q1 t1 q2 t2 hq1 _ hq2 _ heq => quadIdx_inj r q1 t1 q2 t2 (by omega) hq1 hq2 heq)
    γ hγ_b (fun w => M (w / 2 ^ r) (w % 2 ^ r))).1
  have hY2 : IsYoungDiagram (2 * h) (2 * h) M := by rwa [hh]
  have hskew := youngQuarterSplit_skew h h M hY2
  have hpc := youngQuarterSplit_parityCorner h h M hY2
  let z0 := countZeros2D h h (fun i j => M (2 * i) (2 * j))
  let z1 := countZeros2D h h (fun i j => M (2 * i) (2 * j + 1))
  let z2 := countZeros2D h h (fun i j => M (2 * i + 1) (2 * j))
  let z3 := countZeros2D h h (fun i j => M (2 * i + 1) (2 * j + 1))
  have hz0_le : z0 ≤ h * h := PeriodicMerge.countZeros2D_le h h _
  have hcz2d : ∀ (A : Nat → Nat → Bool), countZeros (h * h) (fun u => A (u / h) (u % h)) = countZeros2D h h A := by
    intro A; unfold countZeros countZeros2D countZeros1D
    have hgen : ∀ k, k ≤ h →
        sumRange (fun u => if A (u / h) (u % h) = false then 1 else 0) (k * h) =
        sumRange (fun i => sumRange (fun j => if A i j = false then 1 else 0) h) k := by
      intro k hk; induction k with
      | zero => simp [sumRange]
      | succ m ih =>
        rw [Nat.succ_mul]
        have hadd : ∀ (f : Nat → Nat) (a b : Nat), sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := by
          intro f a b; induction b with | zero => simp [sumRange] | succ t iht => rw [← Nat.add_assoc]; simp only [sumRange, iht]; omega
        rw [hadd, ih (by omega)]; simp only [sumRange]; congr 1
        refine sumRange_congr fun j hj => ?_
        have hhpos : 0 < h := Nat.two_pow_pos (r - 1)
        rw [Nat.mul_comm m h, Nat.mul_add_div hhpos, Nat.div_eq_of_lt hj, Nat.add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact hgen h (Nat.le_refl h)
  have hv1_eq : ∀ w, w < 4 ^ r → applyCEs (gamma1 r γ) (fun x => M (x / 2 ^ r) (x % 2 ^ r)) w = quadInit r z0 z1 z2 z3 w := by
    intro w hw
    have ⟨hq, ht', hidx⟩ := quadIdx_of_wire (2 * r) r w (by omega) (by omega) (by rwa [← h4r2])
    have ht : posOf r w < 4 ^ (r - 1) := by rwa [hM_eq, ← h4sub] at ht'
    rw [← hidx, hg1_eq, hquad_apply _ _ hq ht, quadInit_quadIdx r z0 z1 z2 z3 _ _ (by omega) hq]
    let q := quadOf r w; let t := posOf r w
    let Mq (i j : Nat) : Bool := M (2 * i + q / 2) (2 * j + q % 2)
    have hMq_Y : IsYoungDiagram (2 ^ (r - 1)) (2 ^ (r - 1)) Mq := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      rcases this with h0 | h1 | h2 | h3
      · simpa [Mq, h0, h] using hskew.1
      · simpa [Mq, h1, h] using hskew.2.1
      · simpa [Mq, h2, h] using hskew.2.2.1
      · simpa [Mq, h3, h] using hskew.2.2.2.1
    rw [applyCEs_congr (4 ^ (r - 1)) γ _ (fun u => Mq (u / h) (u % h)) hγ_b
        (fun u _ => by have hdm := quadIdx_div_mod r q u (by omega) hq; dsimp only [Mq]; rw [hdm.1, hdm.2]) t ht,
        isSorted_iff_decide_countZeros (4 ^ (r - 1)) _ (hγ.2 Mq hMq_Y) t ht,
        countZeros_applyCEs (4 ^ (r - 1)) γ hγ_b, h4sub, hcz2d Mq]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · simp only [q, t, Mq, z0] at h0 ⊢; simp [h0]
    · simp only [q, t, Mq, z1] at h1 ⊢; simp [h1]
    · simp only [q, t, Mq, z2] at h2 ⊢; simp [h2]
    · simp only [q, t, Mq, z3] at h3 ⊢; simp [h3]
  have ⟨_, _, _, _, ⟨h10, h01⟩, ⟨h32, h23⟩, ⟨h20, h02⟩, ⟨h31, h13⟩, _⟩ := hskew
  let z0' := min z0 (z3 + h); let z1' := max z1 z2; let z2' := min z1 z2; let z3' := max z3 (z0 - h)
  have hg2_b : ∀ g ∈ gamma2 r, g.1 < 4 ^ r ∧ g.2 < 4 ^ r := fun g hg => by
    rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
    have := List.mem_range.mp hm; have : 2 * ((4 ^ r - 2 ^ r) / 2) ≤ 4 ^ r - 2 ^ r := by omega
    have : 2 ^ r ≤ 4 ^ r := by rw [h4r2]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hv2_eq : ∀ w, w < 4 ^ r →
      applyCEs (gamma2 r) (applyCEs (gamma1 r γ) (fun x => M (x / 2 ^ r) (x % 2 ^ r))) w =
      quadInit r z0' z1' z2' z3' w := fun w hw => by
    rw [applyCEs_congr (4 ^ r) (gamma2 r) _ _ hg2_b hv1_eq w hw]
    exact gamma2_quadInit r z0 z1 z2 z3 hr h10 h20 h31 h32 h01 h02 h13 h23 (by rw [h4sub]; exact hz0_le) w hw
  have hcan := sorted_of_quadInit (2 * r) r z0' z1' z2' z3' (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [hM_eq]; omega) (by omega)
  have hqz := quadZeros_quadInit (2 * r) r z0' z1' z2' z3' (by omega)
    (by rw [hM_eq]; omega) (by rw [hM_eq]; omega) (by rw [hM_eq]; omega) (by rw [hM_eq]; omega)
  have hqz_eq : ∀ q, q < 4 → quadZeros (2 * r) r q (applyCEs (gamma2 r) (applyCEs (gamma1 r γ) (fun x => M (x / 2 ^ r) (x % 2 ^ r)))) =
      quadZeros (2 * r) r q (quadInit r z0' z1' z2' z3') := fun q hq => by
    unfold quadZeros countZeros1D
    refine sumRange_congr fun t ht => ?_
    simp only [hv2_eq _ (by rw [h4r2]; exact quadIdx_lt (2 * r) r q t (by omega) (by omega) hq ht)]
  -- Low equations (9), (11), (12) directly from `vv_thm3_low_arith`; high equations (10), (13), (14) by exact symmetry!
  have hLow := vv_thm3_low_arith h z0 z1 z2 z3 h10 h20 h31 h32 h01 h02 h13 h23 hpc.1
  have hd_dual :
      (if (h * h - z3) + (h * h - z0) ≥ (h * h - z2) + (h * h - z1)
       then (h * h - z3) + (h * h - z0) - ((h * h - z2) + (h * h - z1))
       else (h * h - z2) + (h * h - z1) - ((h * h - z3) + (h * h - z0))) =
      (if z0 + z3 ≥ z1 + z2 then z0 + z3 - (z1 + z2) else z1 + z2 - (z0 + z3)) := by
    clear hγ hγ_b hg1_eq hquad_apply hY hY2 hskew hpc hcz2d hv1_eq hg2_b hv2_eq hcan hqz hqz_eq hLow
    by_cases h1 : (h * h - z3) + (h * h - z0) ≥ (h * h - z2) + (h * h - z1) <;>
    by_cases h2 : z0 + z3 ≥ z1 + z2 <;> simp only [h1, h2, ↓reduceIte] <;> omega
  have hHigh := vv_thm3_low_arith h (h * h - z3) (h * h - z2) (h * h - z1) (h * h - z0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by dsimp only; rw [hd_dual]; exact hpc.2)
  refine ⟨fun q hq t1 t2 h12 ht2 hi => ?_, fun j hj s1 s2 h12 hs2 hi => ?_, ?_⟩
  · dsimp only at hi ⊢
    rw [hv2_eq _ (by rw [h4r2]; exact quadIdx_lt (2 * r) r q t1 (by omega) (by omega) hq (by omega))] at hi
    rw [hv2_eq _ (by rw [h4r2]; exact quadIdx_lt (2 * r) r q t2 (by omega) (by omega) hq ht2)]
    exact hcan.1 q hq t1 t2 h12 ht2 hi
  · dsimp only at hi ⊢
    have hcol_lt : ∀ s, s < 2 ^ (2 * r - r + 1) → col2Idx r j s < 4 ^ r := fun s hs => by
      rw [col2Idx_eq_quadIdx r j s (by omega) hj, h4r2]
      refine quadIdx_lt (2 * r) r _ _ (by omega) (by omega) (by omega) ?_
      have h4p : 4 * 2 ^ (r - 1) = 2 ^ (2 * r - r + 1) := by
        rw [show 2 * r - r + 1 = (r - 1) + 2 by omega, Nat.pow_add, Nat.mul_comm]
      have h1 : (s / 4 + 1) * h ≤ h * h := Nat.mul_le_mul_right h (by omega)
      rw [hM_eq]; rw [Nat.add_mul, Nat.one_mul] at h1; dsimp only [h] at h1 ⊢; omega
    rw [hv2_eq _ (hcol_lt s1 (by omega))] at hi; rw [hv2_eq _ (hcol_lt s2 hs2)]
    exact hcan.2 j hj s1 s2 h12 hs2 hi
  · unfold F2CondB F2CondL F2CondH F2CondN quadOnes
    rw [hqz_eq 0 (by omega), hqz_eq 1 (by omega), hqz_eq 2 (by omega), hqz_eq 3 (by omega),
        hqz.1, hqz.2.1, hqz.2.2.1, hqz.2.2.2, hM_eq]
    dsimp only at hLow hHigh
    have hD : min (h * h - z3) (h * h - z0 + h) = h * h - z3' ∧
              max (h * h - z2) (h * h - z1) = h * h - z2' ∧
              min (h * h - z2) (h * h - z1) = h * h - z1' ∧
              max (h * h - z0) (h * h - z3 - h) = h * h - z0' := by
      clear hγ hγ_b hg1_eq hquad_apply hY hY2 hskew hpc hcz2d hv1_eq hg2_b hv2_eq hcan hqz hqz_eq hLow hHigh
      dsimp only [z0', z1', z2', z3']; exact ⟨by omega, by omega, by omega, by omega⟩
    rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2, Nat.add_comm (h * h - z2') (h * h - z1')] at hHigh
    exact ⟨⟨⟨hLow.1, hHigh.1⟩, hLow.2.1, hLow.2.2⟩, ⟨⟨hLow.1, hHigh.1⟩, hHigh.2.1, hHigh.2.2⟩⟩

private theorem vanVoorhis_construction2_aux (r : Nat) (hr : 2 ≤ r)
    (γ εB : List (Nat × Nat)) (hγ : IsYoungMerger (r - 1) γ) (hε : IsF2B (2 * r) r εB) :
    IsYoungMerger r (gamma1 r γ ++ gamma2 r ++ εB) ∧
    (gamma1 r γ ++ gamma2 r ++ εB).length = 4 * γ.length + (4 ^ r - 2 ^ r) / 2 + εB.length := by
  have h4r2 : 4 ^ r = 2 ^ (2 * r) := pow4_eq_pow2_two r
  have hM_eq : 4 ^ (r - 1) = 2 ^ (2 * r - 2) := by rw [pow4_eq_pow2_two, show 2 * (r - 1) = 2 * r - 2 by omega]
  have hvalid : ∀ g ∈ gamma1 r γ ++ gamma2 r ++ εB, g.1 < g.2 ∧ g.2 < 4 ^ r := by
    intro g hg; simp only [List.mem_append] at hg
    rcases hg with (h1 | h2) | h3
    · have hg1 : gamma1 r γ = mapCopies 4 (quadIdx r) γ := by
        simp [gamma1, mapCopies, substNet, relabelNet, List.range_succ, List.append_assoc]
      rw [hg1] at h1
      rcases mapCopies_mem 4 (quadIdx r) γ g h1 with ⟨q, hq, p, hp, rfl⟩
      have hpv := hγ.1 p hp
      have hmono : ∀ t1 t2, t1 < t2 → quadIdx r q t1 < quadIdx r q t2 := fun t1 t2 h12 => by
        have hH := Nat.two_pow_pos (r - 1); have h2 := two_pow_pred_mul r (by omega)
        have hlt1 : t1 % 2 ^ (r - 1) < 2 ^ (r - 1) := Nat.mod_lt t1 hH
        have hlt2 : t2 % 2 ^ (r - 1) < 2 ^ (r - 1) := Nat.mod_lt t2 hH
        have hdiv : t1 / 2 ^ (r - 1) ≤ t2 / 2 ^ (r - 1) := Nat.div_le_div_right (Nat.le_of_lt h12)
        unfold quadIdx
        by_cases heq : t1 / 2 ^ (r - 1) = t2 / 2 ^ (r - 1)
        · have h1 := Nat.div_add_mod t1 (2 ^ (r - 1)); have h2' := Nat.div_add_mod t2 (2 ^ (r - 1))
          rw [heq] at h1; rw [heq]; omega
        · have : 2 ^ r * (2 * (t1 / 2 ^ (r - 1)) + q / 2 + 2) ≤ 2 ^ r * (2 * (t2 / 2 ^ (r - 1)) + q / 2) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add] at this; omega
      exact ⟨hmono p.1 p.2 hpv.1, by rw [h4r2]; exact quadIdx_lt (2 * r) r q p.2 (by omega) (by omega) hq (by rw [← hM_eq]; exact hpv.2)⟩
    · rcases List.mem_map.mp h2 with ⟨m, hm, rfl⟩
      have := List.mem_range.mp hm; have : 2 ≤ 2 ^ r := by calc 2 = 2 ^ 1 := rfl
                                                                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 ^ r ≤ 4 ^ r := by rw [h4r2]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have := hε.1 g h3; rw [← h4r2] at this; exact this
  refine ⟨⟨hvalid, fun M hY => ?_⟩, ?_⟩
  · rw [applyCEs_append]
    have hT3 := vanVoorhis_theorem3_aux r hr γ hγ M hY
    have hs := hε.2 _ hT3.1 hT3.2.1 hT3.2.2
    rwa [← h4r2] at hs
  · simp only [List.length_append, gamma1, gamma2, substNet, List.length_map, List.length_range]; omega

/-! ### Section 3: Unified `deltaNet` / `deleteNet` Band Algebra, Constructions 3 & 4 -/

private def deltaS1Band (lo hi : Nat) : List (Nat × Nat) :=
  (List.range (hi - lo)).map fun m => (4 * (lo + m) + 2, 4 * (lo + m) + 4)

private def deltaS2Band (lo hi : Nat) : List (Nat × Nat) :=
  (List.range (hi - lo)).map fun m => (4 * (lo + m) + 3, 4 * (lo + m) + 5)

private def deltaS3Band (lo hi : Nat) : List (Nat × Nat) :=
  (List.range (hi - lo)).map fun u => (2 * (lo + u) + 1, 2 * (lo + u) + 2)

private theorem deltaS1Band_disjoint (lo hi : Nat) : DisjointLayer (deltaS1Band lo hi) :=
  disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ h _ => ⟨by omega, by omega, by omega, by omega⟩)

private theorem deltaS2Band_disjoint (lo hi : Nat) : DisjointLayer (deltaS2Band lo hi) :=
  disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ h _ => ⟨by omega, by omega, by omega, by omega⟩)

private theorem deltaS3Band_disjoint (lo hi : Nat) : DisjointLayer (deltaS3Band lo hi) :=
  disjointLayer_range_map _ _ (fun _ _ => by omega) (fun _ _ h _ => ⟨by omega, by omega, by omega, by omega⟩)

private theorem deltaNet_eq_bands (n : Nat) (hn : 3 ≤ n) :
    deltaNet n = deltaS1Band 0 (2 ^ (n - 2) - 1) ++ deltaS2Band 0 (2 ^ (n - 2) - 1) ++
      deltaS3Band 1 (2 ^ (n - 1) - 2) := by
  have h2 : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
    have := two_pow_pred_mul (n - 1) (by omega); rwa [show n - 1 - 1 = n - 2 by omega] at this
  have h4 : 2 ≤ 2 ^ (n - 2) := by calc 2 = 2 ^ 1 := rfl
                                    _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold deltaNet deltaS1Band deltaS2Band deltaS3Band
  simp only [Nat.sub_zero, Nat.zero_add, show 2 ^ (n - 1) - 2 - 1 = 2 ^ (n - 1) - 3 by omega]
  congr 1; refine List.map_congr_left fun u _ => by ext <;> omega

private theorem filter_range_map_band {α : Type} (N lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ N)
    (f : Nat → α) (p : α → Bool) (hp : ∀ m, m < N → p (f m) = decide (lo ≤ m ∧ m < hi)) :
    ((List.range N).map f).filter p = (List.range (hi - lo)).map (fun m => f (lo + m)) := by
  have hgen : ∀ k, k ≤ N →
      ((List.range k).map f).filter p =
      (List.range (min k hi - lo)).map (fun m => f (lo + m)) := fun k hk => by
    induction k with
    | zero => simp
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.filter_append, ih (by omega),
          List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, hp t (by omega)]
      by_cases hband : lo ≤ t ∧ t < hi
      · simp only [hband, and_self, decide_true, ↓reduceIte]
        rw [show min (t + 1) hi - lo = (min t hi - lo) + 1 by omega, List.range_succ, List.map_append,
            List.map_cons, List.map_nil, show lo + (min t hi - lo) = t by omega]
      · simp only [hband, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil,
                   show min (t + 1) hi - lo = min t hi - lo by omega]
  rw [hgen N (Nat.le_refl N), Nat.min_eq_right hhi]

private theorem deleteNet_delta_eq (n k l : Nat) (hn : 4 ≤ n) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6) :
    deleteNet (2 ^ n) k l (deltaNet n) =
      deltaS1Band 1 (2 ^ (n - 2) - 2) ++ deltaS2Band 1 (2 ^ (n - 2) - 2) ++
      deltaS3Band (if k = 6 then 3 else 2) (2 ^ (n - 1) - (if l = 6 then 4 else 3)) := by
  have h4 := pow2_split_4 n (by omega)
  have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold deleteNet deltaNet deltaS1Band deltaS2Band deltaS3Band
  simp only [List.filter_append]
  have hs1 : ((List.range (2 ^ (n - 2) - 1)).map fun m => (4 * m + 2, 4 * m + 4)).filter
      (fun g => decide (k ≤ g.1 ∧ g.2 + l < 2 ^ n)) =
      (List.range (2 ^ (n - 2) - 2 - 1)).map fun m => (4 * (1 + m) + 2, 4 * (1 + m) + 4) :=
    filter_range_map_band _ 1 (2 ^ (n - 2) - 2) (by omega) (by omega) _ _ fun m hm => by
      dsimp only; rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> exact decide_eq_decide.mpr (by omega)
  have hs2 : ((List.range (2 ^ (n - 2) - 1)).map fun m => (4 * m + 3, 4 * m + 5)).filter
      (fun g => decide (k ≤ g.1 ∧ g.2 + l < 2 ^ n)) =
      (List.range (2 ^ (n - 2) - 2 - 1)).map fun m => (4 * (1 + m) + 3, 4 * (1 + m) + 5) :=
    filter_range_map_band _ 1 (2 ^ (n - 2) - 2) (by omega) (by omega) _ _ fun m hm => by
      dsimp only; rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> exact decide_eq_decide.mpr (by omega)
  have hs3 : ((List.range (2 ^ (n - 1) - 3)).map fun u => (2 * u + 3, 2 * u + 4)).filter
      (fun g => decide (k ≤ g.1 ∧ g.2 + l < 2 ^ n)) =
      (List.range (2 ^ (n - 1) - (if l = 6 then 4 else 3) - (if k = 6 then 3 else 2))).map
        fun u => (2 * ((if k = 6 then 3 else 2) + u) + 1, 2 * ((if k = 6 then 3 else 2) + u) + 2) := by
    have hf := filter_range_map_band (2 ^ (n - 1) - 3) (if k = 6 then 2 else 1)
      (2 ^ (n - 1) - (if l = 6 then 5 else 4))
      (by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp <;> omega)
      (by rcases hl with rfl | rfl <;> simp <;> omega)
      (fun u => (2 * u + 3, 2 * u + 4)) (fun g => decide (k ≤ g.1 ∧ g.2 + l < 2 ^ n)) fun u hu => by
        dsimp only; rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> exact decide_eq_decide.mpr (by simp; omega)
    rw [hf, show 2 ^ (n - 1) - (if l = 6 then 5 else 4) - (if k = 6 then 2 else 1) =
        2 ^ (n - 1) - (if l = 6 then 4 else 3) - (if k = 6 then 3 else 2) by
          rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp <;> omega]
    refine List.map_congr_left fun u _ => by rcases hk with rfl | rfl <;> ext <;> simp <;> omega
  rw [hs1, hs2, hs3]

private theorem deleteNet_delta_length (n k l : Nat) (hn : 4 ≤ n) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6) :
    (deleteNet (2 ^ n) k l (deltaNet n)).length =
      2 ^ n - 11 - (if k = 6 then 1 else 0) - (if l = 6 then 1 else 0) := by
  rw [deleteNet_delta_eq n k l hn hk hl]
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [List.length_append, deltaS1Band, deltaS2Band, deltaS3Band, List.length_map, List.length_range]
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp <;> omega

private theorem deltaNet_valid_gates (n : Nat) (hn : 3 ≤ n) :
    ∀ g ∈ deltaNet n, g.1 < g.2 ∧ g.2 < 2 ^ n := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  intro g hg; unfold deltaNet at hg; simp only [List.mem_append] at hg
  rcases hg with (h | h) | h <;> (rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega)

private theorem deleteNet_valid_gates (N k l : Nat) (net : List (Nat × Nat))
    (hv : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) :
    ∀ g ∈ deleteNet N k l net, g.1 < g.2 ∧ g.2 < N :=
  fun g hg => hv g (List.mem_filter.mp hg).1

/-- Core even-wire action of `deltaS1Band lo hi` on 4-column threshold vectors. -/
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
  · have hmem : (4 * y2 + 2, 4 * y2 + 4) ∈ deltaS1Band lo hi := by
      have ⟨h1, h2⟩ := hcov hgap
      exact List.mem_map.mpr ⟨y2 - lo, List.mem_range.mpr (by omega), by ext <;> omega⟩
    by_cases ht1 : 2 * t = 4 * y2 + 2
    · rw [ht1, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).1, hv2 y2 (by omega),
          show 4 * y2 + 4 = 4 * (y2 + 1) by omega, hv0 (y2 + 1) (by omega)]
      simp [show ¬ (y0 ≤ y2 + 1) by omega, show ¬ (y0 + y2 ≤ t) by omega]
    · by_cases ht2 : 2 * t = 4 * y2 + 4
      · rw [ht2, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).2, hv2 y2 (by omega),
            show 4 * y2 + 4 = 4 * (y2 + 1) by omega, hv0 (y2 + 1) (by omega)]
        simp [show y0 + y2 ≤ t by omega]
      · have hnoop_at : applyCEs (deltaS1Band lo hi) v (2 * t) = v (2 * t) := by
          by_cases hin : ∃ m, m < hi - lo ∧ (2 * t = 4 * (lo + m) + 2 ∨ 2 * t = 4 * (lo + m) + 4)
          · rcases hin with ⟨m, hm, hcase⟩
            have hne : lo + m ≠ y2 := by omega
            have hgm : (4 * (lo + m) + 2, 4 * (lo + m) + 4) ∈ deltaS1Band lo hi :=
              List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
            have hga := hv2 (lo + m) (by omega)
            have hgb := hv0 (lo + m + 1) (by omega)
            rcases hcase with h1 | h2
            · rw [h1, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).1, hga,
                  show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hgb]
              by_cases ha : y2 ≤ lo + m <;> by_cases hb : y0 ≤ lo + m + 1 <;> simp [ha, hb] <;> omega
            · rw [h2, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).2, hga,
                  show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hgb]
              by_cases ha : y2 ≤ lo + m <;> by_cases hb : y0 ≤ lo + m + 1 <;> simp [ha, hb] <;> omega
          · exact applyCEs_untouched _ _ _ fun g hg => by
              rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
              exact ⟨fun h => hin ⟨m, List.mem_range.mp hm, Or.inl h.symm⟩,
                     fun h => hin ⟨m, List.mem_range.mp hm, Or.inr h.symm⟩⟩
        rw [hnoop_at]
        by_cases hte : t % 2 = 0
        · rw [show 2 * t = 4 * (t / 2) by omega, hv0 (t / 2) (by omega)]
          exact decide_eq_decide.mpr (by omega)
        · rw [show 2 * t = 4 * (t / 2) + 2 by omega, hv2 (t / 2) (by omega)]
          exact decide_eq_decide.mpr (by omega)
  · have hnoop : applyCEs (deltaS1Band lo hi) v = v := applyCEs_noop _ _ fun g hg h => by
      rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rw [hv2 (lo + m) (by omega)] at h
      rw [show 4 * (lo + m) + 4 = 4 * (lo + m + 1) by omega, hv0 (lo + m + 1) (by omega)]
      simp only [decide_eq_true_eq] at h ⊢; omega
    rw [hnoop]
    by_cases hte : t % 2 = 0
    · rw [show 2 * t = 4 * (t / 2) by omega, hv0 (t / 2) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    · rw [show 2 * t = 4 * (t / 2) + 2 by omega, hv2 (t / 2) (by omega)]
      exact decide_eq_decide.mpr (by omega)

/-- Exact duality between `deltaS2Band` and `deltaS1Band`: proves `deltaS2Band_spec` in 15 lines! -/
private theorem deltaS2Band_spec (M lo hi y1 y3 : Nat) (hM1 : 1 ≤ M) (hle : lo ≤ hi) (hhi : hi ≤ M - 1)
    (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2) (h1M : y1 ≤ M) (v : Nat → Bool)
    (hv1 : ∀ m, m < M → v (4 * m + 1) = decide (y1 ≤ m))
    (hv3 : ∀ m, m < M → v (4 * m + 3) = decide (y3 ≤ m)) :
    (∀ w, w % 2 = 0 → applyCEs (deltaS2Band lo hi) v w = v w) ∧
    ((y1 = y3 + 2 → lo ≤ y3 ∧ y3 < hi) →
      ∀ t, t < 2 * M → applyCEs (deltaS2Band lo hi) v (2 * t + 1) = decide (y1 + y3 ≤ t)) := by
  have hdual_mem : ∀ g, g ∈ deltaS2Band lo hi ↔ g ∈ dualNet (4 * M) (deltaS1Band (M - 1 - hi) (M - 1 - lo)) := by
    intro g; constructor
    · intro hg; rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      exact List.mem_map.mpr ⟨(4 * (M - 2 - (lo + m)) + 2, 4 * (M - 2 - (lo + m)) + 4),
        List.mem_map.mpr ⟨hi - lo - 1 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩, by ext <;> omega⟩
    · intro hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      exact List.mem_map.mpr ⟨hi - lo - 1 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩
  have hd_disj : DisjointLayer (dualNet (4 * M) (deltaS1Band (M - 1 - hi) (M - 1 - lo))) := by
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
    · unfold dualNet deltaS1Band; rw [List.map_map]
      exact (disjointLayer_range_map (M - 1 - lo - (M - 1 - hi))
        (fun m => (4 * M - 1 - (4 * (M - 1 - hi + m) + 4), 4 * M - 1 - (4 * (M - 1 - hi + m) + 2)))
        (fun m hm => by omega) (fun i j hij hj => ⟨by omega, by omega, by omega, by omega⟩)).2
  have hs1_v : ∀ g ∈ deltaS1Band (M - 1 - hi) (M - 1 - lo), g.1 < g.2 ∧ g.2 < 4 * M := fun g hg => by
    rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
  refine ⟨fun w hw => applyCEs_untouched _ _ w fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩, fun hcov t ht => ?_⟩
  have hdv := deltaS1Band_spec M (M - 1 - hi) (M - 1 - lo) (M - y3) (M - y1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (dualVec (4 * M) v)
    (fun m hm => by unfold dualVec; rw [show 4 * M - 1 - 4 * m = 4 * (M - 1 - m) + 3 by omega, hv3 (M - 1 - m) (by omega)]
                    exact Bool.eq_iff_iff.mpr (by simp; omega))
    (fun m hm => by unfold dualVec; rw [show 4 * M - 1 - (4 * m + 2) = 4 * (M - 1 - m) + 1 by omega, hv1 (M - 1 - m) (by omega)]
                    exact Bool.eq_iff_iff.mpr (by simp; omega))
  have heq := applyCEs_disjoint_eq _ _ (deltaS2Band_disjoint lo hi) hd_disj hdual_mem v (2 * t + 1)
  have hdu := applyCEs_dual (4 * M) _ hs1_v (dualVec (4 * M) v) (2 * t + 1) (by omega)
  have hcongr := applyCEs_congr (4 * M) (dualNet (4 * M) (deltaS1Band (M - 1 - hi) (M - 1 - lo)))
    (dualVec (4 * M) (dualVec (4 * M) v)) v
    (fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hs1_v p hp; exact ⟨by omega, by omega⟩)
    (dualVec_invol (4 * M) v) (2 * t + 1) (by omega)
  rw [heq, ← hcongr, hdu]
  change (!applyCEs (deltaS1Band (M - 1 - hi) (M - 1 - lo)) (dualVec (4 * M) v) (4 * M - 1 - (2 * t + 1))) = _
  have hcov' : M - y3 = M - y1 + 2 → M - 1 - hi ≤ M - y1 ∧ M - y1 < M - 1 - lo := fun h => by
    have := hcov (by omega); omega
  rw [show 4 * M - 1 - (2 * t + 1) = 2 * (2 * M - 1 - t) by omega, hdv.2 hcov' (2 * M - 1 - t) (by omega)]
  exact Bool.eq_iff_iff.mpr (by simp; omega)

/-- Exact action of `deltaS3Band lo hi` on any even/odd threshold vector `(A, B)` with `B ≤ A ≤ B + 2`. -/
private theorem deltaS3Band_spec (N lo hi A B : Nat) (hle : lo ≤ hi) (hhi : 2 * hi + 1 ≤ N)
    (hBA : B ≤ A) (hAB2 : A ≤ B + 2) (u : Nat → Bool)
    (hu_ev : ∀ t, 2 * t < N → u (2 * t) = decide (A ≤ t))
    (hu_od : ∀ t, 2 * t + 1 < N → u (2 * t + 1) = decide (B ≤ t)) :
    ∀ w, w < N →
      applyCEs (deltaS3Band lo hi) u w =
        if A = B + 2 ∧ ¬ (lo ≤ B ∧ B < hi) then
          if w = 2 * B + 1 then true else if w = 2 * B + 2 then false else decide (A + B ≤ w)
        else decide (A + B ≤ w) := by
  have hdisj := deltaS3Band_disjoint lo hi
  have hu_base : ∀ w, w < N → u w =
      if A = B + 2 then if w = 2 * B + 1 then true else if w = 2 * B + 2 then false else decide (A + B ≤ w)
      else decide (A + B ≤ w) := fun w hw => by
    by_cases hev : w % 2 = 0
    · rw [show w = 2 * (w / 2) by omega, hu_ev (w / 2) (by omega)]
      by_cases h2 : A = B + 2
      · simp only [h2, ↓reduceIte, show 2 * (w / 2) ≠ 2 * B + 1 by omega]
        by_cases h2b : 2 * (w / 2) = 2 * B + 2
        · simp [h2b, show ¬ (B + 2 ≤ w / 2) by omega]
        · simp only [h2b, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
      · simp only [h2, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
    · rw [show w = 2 * (w / 2) + 1 by omega, hu_od (w / 2) (by omega)]
      by_cases h2 : A = B + 2
      · simp only [h2, ↓reduceIte, show 2 * (w / 2) + 1 ≠ 2 * B + 2 by omega]
        by_cases h2b : 2 * (w / 2) + 1 = 2 * B + 1
        · simp [h2b, show B ≤ w / 2 by omega]
        · simp only [h2b, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
      · simp only [h2, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  intro w hw
  by_cases hswap : A = B + 2 ∧ lo ≤ B ∧ B < hi
  · rcases hswap with ⟨h2, hloB, hBhi⟩
    simp only [h2, hloB, hBhi, and_self, not_true_eq_false, and_false, ↓reduceIte]
    have hmem : (2 * B + 1, 2 * B + 2) ∈ deltaS3Band lo hi :=
      List.mem_map.mpr ⟨B - lo, List.mem_range.mpr (by omega), by ext <;> omega⟩
    by_cases hw1 : w = 2 * B + 1
    · rw [hw1, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem u).1,
          hu_base _ (by omega), hu_base _ (by omega)]
      simp [h2, show ¬ (B + 2 + B ≤ 2 * B + 1) by omega]
    · by_cases hw2 : w = 2 * B + 2
      · rw [hw2, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem u).2,
            hu_base _ (by omega), hu_base _ (by omega)]
        simp [h2, show B + 2 + B ≤ 2 * B + 2 by omega]
      · have hfix : applyCEs (deltaS3Band lo hi) u w = u w := by
          by_cases hin : ∃ j, j < hi - lo ∧ (w = 2 * (lo + j) + 1 ∨ w = 2 * (lo + j) + 2)
          · rcases hin with ⟨j, hj, hcase⟩
            have hne : lo + j ≠ B := by omega
            have hgm : (2 * (lo + j) + 1, 2 * (lo + j) + 2) ∈ deltaS3Band lo hi :=
              List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
            have ha := hu_base (2 * (lo + j) + 1) (by omega)
            have hb := hu_base (2 * (lo + j) + 2) (by omega)
            rcases hcase with h1 | h2'
            · rw [h1, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm u).1, ha, hb]
              simp only [h2, ↓reduceIte, show 2 * (lo + j) + 1 ≠ 2 * B + 1 by omega,
                         show 2 * (lo + j) + 1 ≠ 2 * B + 2 by omega,
                         show 2 * (lo + j) + 2 ≠ 2 * B + 1 by omega,
                         show 2 * (lo + j) + 2 ≠ 2 * B + 2 by omega]
              by_cases h1' : B + 2 + B ≤ 2 * (lo + j) + 1 <;> by_cases h2'' : B + 2 + B ≤ 2 * (lo + j) + 2 <;>
                simp [h1', h2''] <;> omega
            · rw [h2', (applyCEs_disjoint_endpoints _ hdisj _ _ hgm u).2, ha, hb]
              simp only [h2, ↓reduceIte, show 2 * (lo + j) + 1 ≠ 2 * B + 1 by omega,
                         show 2 * (lo + j) + 1 ≠ 2 * B + 2 by omega,
                         show 2 * (lo + j) + 2 ≠ 2 * B + 1 by omega,
                         show 2 * (lo + j) + 2 ≠ 2 * B + 2 by omega]
              by_cases h1' : B + 2 + B ≤ 2 * (lo + j) + 1 <;> by_cases h2'' : B + 2 + B ≤ 2 * (lo + j) + 2 <;>
                simp [h1', h2''] <;> omega
          · exact applyCEs_untouched _ _ _ fun g hg => by
              rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
              exact ⟨fun h => hin ⟨j, List.mem_range.mp hj, Or.inl h.symm⟩,
                     fun h => hin ⟨j, List.mem_range.mp hj, Or.inr h.symm⟩⟩
        rw [hfix, hu_base w hw]; simp [h2, hw1, hw2]
  · have hnoop : applyCEs (deltaS3Band lo hi) u = u := applyCEs_noop _ _ fun g hg h => by
      rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩; have := List.mem_range.mp hj
      rw [hu_base _ (by omega)] at h; rw [hu_base _ (by omega)]
      by_cases h2 : A = B + 2
      · have hne : lo + j ≠ B := fun heq => hswap ⟨h2, by omega, by omega⟩
        simp only [h2, ↓reduceIte, show 2 * (lo + j) + 1 ≠ 2 * B + 1 by omega,
                   show 2 * (lo + j) + 1 ≠ 2 * B + 2 by omega,
                   show 2 * (lo + j) + 2 ≠ 2 * B + 1 by omega,
                   show 2 * (lo + j) + 2 ≠ 2 * B + 2 by omega, decide_eq_true_eq] at h ⊢; omega
      · simp only [h2, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega
    rw [hnoop, hu_base w hw]
    by_cases h2 : A = B + 2
    · have hnot : ¬ (lo ≤ B ∧ B < hi) := fun h => hswap ⟨h2, h⟩
      simp [h2, hnot]
    · simp [h2]

/-- 4-column mod-4 threshold vector: wire `4*m + q` holds `decide (y_q ≤ m)`. -/
private def mod4Init (y0 y1 y2 y3 w : Nat) : Bool :=
  if w % 4 = 0 then decide (y0 ≤ w / 4)
  else if w % 4 = 1 then decide (y1 ≤ w / 4)
  else if w % 4 = 2 then decide (y2 ≤ w / 4)
  else decide (y3 ≤ w / 4)

/-- Unified action of `deltaS1Band ++ deltaS2Band ++ deltaS3Band` on `mod4Init y0 y1 y2 y3`. -/
private theorem deltaBands_mod4 (n lo1 hi1 lo3 hi3 y0 y1 y2 y3 : Nat) (hn : 3 ≤ n)
    (hle1 : lo1 ≤ hi1) (hhi1 : hi1 ≤ 2 ^ (n - 2) - 1)
    (hle3 : lo3 ≤ hi3) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h31 : y3 ≤ y1) (h13 : y1 ≤ y3 + 2)
    (h0M : y0 ≤ 2 ^ (n - 2)) (h1M : y1 ≤ 2 ^ (n - 2))
    (hBA : y1 + y3 ≤ y0 + y2) (hAB2 : y0 + y2 ≤ y1 + y3 + 2)
    (hcov1 : y0 = y2 + 2 → lo1 ≤ y2 ∧ y2 < hi1)
    (hcov2 : y1 = y3 + 2 → lo1 ≤ y3 ∧ y3 < hi1) :
    ∀ w, w < 2 ^ n →
      applyCEs (deltaS1Band lo1 hi1 ++ deltaS2Band lo1 hi1 ++ deltaS3Band lo3 hi3) (mod4Init y0 y1 y2 y3) w =
        if y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) then
          if w = 2 * (y1 + y3) + 1 then true else if w = 2 * (y1 + y3) + 2 then false
          else decide (y0 + y1 + y2 + y3 ≤ w)
        else decide (y0 + y1 + y2 + y3 ≤ w) := by
  have h4 := pow2_split_4 n (by omega)
  have hM1 : 1 ≤ 2 ^ (n - 2) := Nat.two_pow_pos _
  have hs1 := deltaS1Band_spec (2 ^ (n - 2)) lo1 hi1 y0 y2 hle1 hhi1 h20 h02 h0M
    (mod4Init y0 y1 y2 y3)
    (fun m _ => by unfold mod4Init; simp [show 4 * m % 4 = 0 by omega, show 4 * m / 4 = m by omega])
    (fun m _ => by unfold mod4Init; simp [show (4 * m + 2) % 4 = 2 by omega, show (4 * m + 2) / 4 = m by omega])
  let v1 := applyCEs (deltaS1Band lo1 hi1) (mod4Init y0 y1 y2 y3)
  have hs2 := deltaS2Band_spec (2 ^ (n - 2)) lo1 hi1 y1 y3 hM1 hle1 hhi1 h31 h13 h1M v1
    (fun m _ => by dsimp only [v1]; rw [hs1.1 _ (by omega)]; unfold mod4Init; simp [show (4 * m + 1) % 4 = 1 by omega, show (4 * m + 1) / 4 = m by omega])
    (fun m _ => by dsimp only [v1]; rw [hs1.1 _ (by omega)]; unfold mod4Init; simp [show (4 * m + 3) % 4 = 3 by omega, show (4 * m + 3) / 4 = m by omega])
  let v2 := applyCEs (deltaS2Band lo1 hi1) v1
  have hs3 := deltaS3Band_spec (2 ^ n) lo3 hi3 (y0 + y2) (y1 + y3) hle3 hhi3 hBA hAB2 v2
    (fun t ht => by dsimp only [v2]; rw [hs2.1 _ (by omega)]; exact hs1.2 hcov1 t (by omega))
    (fun t ht => hs2.2 hcov2 t (by omega))
  intro w hw
  rw [applyCEs_append, applyCEs_append, hs3 w hw, show y0 + y2 + (y1 + y3) = y0 + y1 + y2 + y3 by omega]

private theorem deltaS1_q2_mono (y0 y2 m : Nat) (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2)
    (h : ¬ (y0 % 2 = 1 ∧ y2 % 2 = 1 ∧ m = (y0 + y2) / 2 - 1)) :
    (if ((2 * m + 1) / 2) % 2 = 0 then decide (y0 ≤ 2 * ((2 * m + 1) / 4) + (2 * m + 1) % 2)
     else decide (y2 ≤ 2 * ((2 * m + 1) / 4) + (2 * m + 1) % 2)) = true →
    (if ((2 * m + 2) / 2) % 2 = 0 then decide (y0 ≤ 2 * ((2 * m + 2) / 4) + (2 * m + 2) % 2)
     else decide (y2 ≤ 2 * ((2 * m + 2) / 4) + (2 * m + 2) % 2)) = true := by
  by_cases hm : m % 2 = 0
  · simp only [show ((2 * m + 1) / 2) % 2 = 0 by omega, show ((2 * m + 2) / 2) % 2 = 1 by omega,
               show (1 : Nat) ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq]; omega
  · simp only [show ((2 * m + 1) / 2) % 2 = 1 by omega, show ((2 * m + 2) / 2) % 2 = 0 by omega,
               show (1 : Nat) ≠ 0 by omega, ↓reduceIte, decide_eq_true_eq]; omega

private theorem deltaS1_q2_eq (y0 y2 t : Nat) (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2)
    (h : ¬ (y0 % 2 = 1 ∧ y2 % 2 = 1 ∧ (t = 2 * ((y0 + y2) / 2 - 1) + 1 ∨ t = 2 * ((y0 + y2) / 2 - 1) + 2))) :
    (if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2)) =
      decide (y0 + y2 ≤ t) := by
  by_cases ht : (t / 2) % 2 = 0
  · simp only [ht, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  · simp only [ht, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)

/-- Even-wire action of `deltaS1Band 0 (M - 1)` on `quadInit 2 y0 y1 y2 y3` (`y2 ≤ y0 ≤ y2 + 2`). -/
private theorem deltaS1Full_quadInit2 (M y0 y2 : Nat) (hM : 2 ≤ M) (hMev : M % 2 = 0)
    (h20 : y2 ≤ y0) (h02 : y0 ≤ y2 + 2) (h0M : y0 ≤ M) (v : Nat → Bool)
    (hv_ev : ∀ t, t < 2 * M → v (2 * t) = if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2)) :
    (∀ w, w % 2 = 1 → applyCEs (deltaS1Band 0 (M - 1)) v w = v w) ∧
    (∀ t, t < 2 * M → applyCEs (deltaS1Band 0 (M - 1)) v (2 * t) = decide (y0 + y2 ≤ t)) := by
  have hdisj := deltaS1Band_disjoint 0 (M - 1)
  refine ⟨fun w hw => applyCEs_untouched _ _ w fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩, fun t ht => ?_⟩
  by_cases hodd : y0 % 2 = 1 ∧ y2 % 2 = 1
  · let m0 := (y0 + y2) / 2 - 1
    have hm0_lt : m0 < M - 1 := by omega
    have hmem : (4 * m0 + 2, 4 * m0 + 4) ∈ deltaS1Band 0 (M - 1) :=
      List.mem_map.mpr ⟨m0, List.mem_range.mpr (by omega), by ext <;> omega⟩
    have ha0 : v (4 * m0 + 2) = true := by
      rw [show 4 * m0 + 2 = 2 * (2 * m0 + 1) by omega, hv_ev (2 * m0 + 1) (by omega)]
      by_cases hm : m0 % 2 = 0 <;> simp [show ((2 * m0 + 1) / 2) % 2 = m0 % 2 by omega, hm] <;> omega
    have hb0 : v (4 * m0 + 4) = false := by
      rw [show 4 * m0 + 4 = 2 * (2 * m0 + 2) by omega, hv_ev (2 * m0 + 2) (by omega)]
      by_cases hm : m0 % 2 = 0
      · rw [show ((2 * m0 + 2) / 2) % 2 = 1 by omega]; simp; omega
      · rw [show ((2 * m0 + 2) / 2) % 2 = 0 by omega]; simp; omega
    by_cases ht1 : t = 2 * m0 + 1
    · rw [ht1, show 2 * (2 * m0 + 1) = 4 * m0 + 2 by omega, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).1, ha0, hb0]; simp; omega
    · by_cases ht2 : t = 2 * m0 + 2
      · rw [ht2, show 2 * (2 * m0 + 2) = 4 * m0 + 4 by omega, (applyCEs_disjoint_endpoints _ hdisj _ _ hmem v).2, ha0, hb0]; simp; omega
      · have hfix : applyCEs (deltaS1Band 0 (M - 1)) v (2 * t) = v (2 * t) := by
          by_cases hin : ∃ m, m < M - 1 ∧ (2 * t = 4 * m + 2 ∨ 2 * t = 4 * m + 4)
          · rcases hin with ⟨m, hm, hcase⟩
            have hne : m ≠ m0 := by omega
            have hgm : (4 * m + 2, 4 * m + 4) ∈ deltaS1Band 0 (M - 1) :=
              List.mem_map.mpr ⟨m, List.mem_range.mpr hm, by ext <;> omega⟩
            have hmono_m : v (4 * m + 2) = true → v (4 * m + 4) = true := fun h => by
              rw [show 4 * m + 2 = 2 * (2 * m + 1) by omega, hv_ev (2 * m + 1) (by omega)] at h
              rw [show 4 * m + 4 = 2 * (2 * m + 2) by omega, hv_ev (2 * m + 2) (by omega)]
              exact deltaS1_q2_mono y0 y2 m h20 h02 (fun ⟨_, _, heq⟩ => hne heq) h
            rcases hcase with h1 | h2
            · rw [h1, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).1]
              cases hvm : v (4 * m + 2) with | false => rfl | true => simp [hmono_m hvm]
            · rw [h2, (applyCEs_disjoint_endpoints _ hdisj _ _ hgm v).2]
              cases hvm : v (4 * m + 2) with | false => simp | true => simp [hmono_m hvm]
          · exact applyCEs_untouched _ _ _ fun g hg => by
              rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
              exact ⟨fun h => hin ⟨m, List.mem_range.mp hm, Or.inl (by omega)⟩,
                     fun h => hin ⟨m, List.mem_range.mp hm, Or.inr (by omega)⟩⟩
        rw [hfix, hv_ev t ht]
        exact deltaS1_q2_eq y0 y2 t h20 h02 (fun ⟨_, _, h12⟩ => by rcases h12 with h1 | h2; exact ht1 h1; exact ht2 h2)
  · have hnoop : applyCEs (deltaS1Band 0 (M - 1)) v = v := applyCEs_noop _ _ fun g hg h => by
      rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rw [show 4 * (0 + m) + 2 = 2 * (2 * m + 1) by omega, hv_ev (2 * m + 1) (by omega)] at h
      rw [show 4 * (0 + m) + 4 = 2 * (2 * m + 2) by omega, hv_ev (2 * m + 2) (by omega)]
      exact deltaS1_q2_mono y0 y2 m h20 h02 (fun ⟨h1, h2, _⟩ => hodd ⟨h1, h2⟩) h
    rw [hnoop, hv_ev t ht]
    exact deltaS1_q2_eq y0 y2 t h20 h02 (fun ⟨h1, h2, _⟩ => hodd ⟨h1, h2⟩)

/-- Exact action of `deltaS1Full ++ deltaS2Full ++ deltaS3Band lo3 hi3` on `quadInit 2 y0 y1 y2 y3`! -/
private theorem deltaFull12_s3_quadInit2 (n lo3 hi3 y0 y1 y2 y3 : Nat) (hn : 3 ≤ n)
    (hle3 : lo3 ≤ hi3) (hhi3 : 2 * hi3 + 1 ≤ 2 ^ n)
    (h32 : y3 ≤ y2) (h21 : y2 ≤ y1) (h10 : y1 ≤ y0) (h0M : y0 ≤ 2 ^ (n - 2)) (hspan : y0 ≤ y3 + 2) :
    ∀ w, w < 2 ^ n →
      applyCEs (deltaS1Band 0 (2 ^ (n - 2) - 1) ++ deltaS2Band 0 (2 ^ (n - 2) - 1) ++ deltaS3Band lo3 hi3)
        (quadInit 2 y0 y1 y2 y3) w =
        if y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) then
          if w = 2 * (y1 + y3) + 1 then true else if w = 2 * (y1 + y3) + 2 then false
          else decide (y0 + y1 + y2 + y3 ≤ w)
        else decide (y0 + y1 + y2 + y3 ≤ w) := by
  have h4 := pow2_split_4 n (by omega)
  have hM : 2 ≤ 2 ^ (n - 2) := by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hMev : 2 ^ (n - 2) % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
  have hq_ev : ∀ t, t < 2 * 2 ^ (n - 2) → quadInit 2 y0 y1 y2 y3 (2 * t) =
      if (t / 2) % 2 = 0 then decide (y0 ≤ 2 * (t / 4) + t % 2) else decide (y2 ≤ 2 * (t / 4) + t % 2) := fun t _ => by
    unfold quadInit quadOf posOf
    rw [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 - 1) = 2 by decide,
        show 2 * t / 4 = t / 2 by omega, show 2 * t % 2 = 0 by omega, show 2 * 4 = 8 by decide,
        show 2 * t / 8 = t / 4 by omega, show 2 * t % 4 / 2 = t % 2 by omega, Nat.add_zero]
    by_cases h : (t / 2) % 2 = 0
    · simp [h, Nat.mul_comm]
    · have h1 : (t / 2) % 2 = 1 := by omega
      simp [h1, Nat.mul_comm]
  have hs1 := deltaS1Full_quadInit2 (2 ^ (n - 2)) y0 y2 hM hMev (by omega) (by omega) h0M (quadInit 2 y0 y1 y2 y3) hq_ev
  let v1 := applyCEs (deltaS1Band 0 (2 ^ (n - 2) - 1)) (quadInit 2 y0 y1 y2 y3)
  -- `deltaS2Band 0 (M - 1)` is exact dual of `deltaS1Band 0 (M - 1)`!
  have hs2_od : ∀ t, t < 2 * 2 ^ (n - 2) →
      applyCEs (deltaS2Band 0 (2 ^ (n - 2) - 1)) v1 (2 * t + 1) = decide (y1 + y3 ≤ t) := by
    let M := 2 ^ (n - 2)
    have hdual_mem : ∀ g, g ∈ deltaS2Band 0 (M - 1) ↔ g ∈ dualNet (4 * M) (deltaS1Band 0 (M - 1)) := fun g => by
      constructor
      · intro hg; rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨(4 * (M - 2 - m) + 2, 4 * (M - 2 - m) + 4),
          List.mem_map.mpr ⟨M - 2 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩, by ext <;> omega⟩
      · intro hg; unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨M - 2 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩
    have hd_disj : DisjointLayer (dualNet (4 * M) (deltaS1Band 0 (M - 1))) := by
      refine ⟨fun g hg => ?_, ?_⟩
      · unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
      · unfold dualNet deltaS1Band; rw [List.map_map]
        exact (disjointLayer_range_map (M - 1 - 0)
          (fun m => (4 * M - 1 - (4 * (0 + m) + 4), 4 * M - 1 - (4 * (0 + m) + 2)))
          (fun m hm => by omega) (fun i j hij hj => ⟨by omega, by omega, by omega, by omega⟩)).2
    have hs1_v : ∀ g ∈ deltaS1Band 0 (M - 1), g.1 < g.2 ∧ g.2 < 4 * M := fun g hg => by
      rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega
    have hdv := deltaS1Full_quadInit2 M (M - y3) (M - y1) hM hMev (by omega) (by omega) (by omega) (dualVec (4 * M) v1)
      (fun t ht => by
        unfold dualVec; rw [show 4 * M - 1 - 2 * t = 2 * (2 * M - 1 - t) + 1 by omega]
        dsimp only [v1]; rw [hs1.1 _ (by omega)]
        rw [show 2 * (2 * M - 1 - t) + 1 = 2 ^ n - 1 - 2 * t by omega]
        have hqdu := dualVec_quadInit n 2 y0 y1 y2 y3 (by omega) (by omega) h0M (by omega) (by omega) (by omega) (2 * t) (by omega)
        unfold dualVec at hqdu
        have h1 : (!quadInit 2 y0 y1 y2 y3 (2 ^ n - 1 - 2 * t)) =
            quadInit 2 (M - y3) (M - y2) (M - y1) (M - y0) (2 * t) := hqdu
        rw [h1]; unfold quadInit quadOf posOf
        rw [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 - 1) = 2 by decide,
            show 2 * t / 4 = t / 2 by omega, show 2 * t % 2 = 0 by omega, show 2 * 4 = 8 by decide,
            show 2 * t / 8 = t / 4 by omega, show 2 * t % 4 / 2 = t % 2 by omega, Nat.add_zero]
        by_cases h : (t / 2) % 2 = 0
        · simp [h, Nat.mul_comm]
        · have h1' : (t / 2) % 2 = 1 := by omega
          simp [h1', Nat.mul_comm])
    intro t ht
    have heq := applyCEs_disjoint_eq _ _ (deltaS2Band_disjoint 0 (M - 1)) hd_disj hdual_mem v1 (2 * t + 1)
    have hdu := applyCEs_dual (4 * M) _ hs1_v (dualVec (4 * M) v1) (2 * t + 1) (by omega)
    have hcongr := applyCEs_congr (4 * M) (dualNet (4 * M) (deltaS1Band 0 (M - 1))) (dualVec (4 * M) (dualVec (4 * M) v1)) v1
      (fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hs1_v p hp; exact ⟨by omega, by omega⟩)
      (dualVec_invol (4 * M) v1) (2 * t + 1) (by omega)
    rw [heq, ← hcongr, hdu]
    change (!applyCEs (deltaS1Band 0 (M - 1)) (dualVec (4 * M) v1) (4 * M - 1 - (2 * t + 1))) = _
    rw [show 4 * M - 1 - (2 * t + 1) = 2 * (2 * M - 1 - t) by omega, hdv.2 (2 * M - 1 - t) (by omega)]
    exact Bool.eq_iff_iff.mpr (by simp; omega)
  have hs2_ev : ∀ w, w % 2 = 0 → applyCEs (deltaS2Band 0 (2 ^ (n - 2) - 1)) v1 w = v1 w := fun w hw =>
    applyCEs_untouched _ _ w fun g hg => by rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; exact ⟨by omega, by omega⟩
  let v2 := applyCEs (deltaS2Band 0 (2 ^ (n - 2) - 1)) v1
  have hs3 := deltaS3Band_spec (2 ^ n) lo3 hi3 (y0 + y2) (y1 + y3) hle3 hhi3 (by omega) (by omega) v2
    (fun t ht => by dsimp only [v2]; rw [hs2_ev _ (by omega)]; exact hs1.2 t (by omega))
    (fun t ht => hs2_od t (by omega))
  intro w hw
  rw [applyCEs_append, applyCEs_append, hs3 w hw, show y0 + y2 + (y1 + y3) = y0 + y1 + y2 + y3 by omega]

/-- **Van Voorhis (1974) Construction 3 (`n ≥ 3`):** `deltaNet n` is a `[2^n, 4]` F2N-network of length `2^n - 5`. -/
private theorem vanVoorhis_construction3_aux (n : Nat) (hn : 3 ≤ n) :
    IsF2N n 2 (deltaNet n) ∧ (deltaNet n).length = 2 ^ n - 5 := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 2 ≤ 2 ^ (n - 2) := by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨⟨deltaNet_valid_gates n hn, fun z hQ hC hN => ?_⟩, ?_⟩
  · have hcan := quadInit_of_sorted n 2 (by omega) (by omega) z hQ hC
    dsimp only at hcan; unfold F2CondN quadOnes at hN
    let z0 := quadZeros n 2 0 z; let z1 := quadZeros n 2 1 z
    let z2 := quadZeros n 2 2 z; let z3 := quadZeros n 2 3 z
    have hdb : ∀ g ∈ deltaNet n, g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
      ⟨Nat.lt_trans (deltaNet_valid_gates n hn g hg).1 (deltaNet_valid_gates n hn g hg).2, (deltaNet_valid_gates n hn g hg).2⟩
    have hcongr := applyCEs_congr (2 ^ n) (deltaNet n) z (quadInit 2 z0 z1 z2 z3) hdb hcan.2.2.2.2.2
    have hsp := deltaFull12_s3_quadInit2 n 1 (2 ^ (n - 1) - 2) z0 z1 z2 z3 hn
      (by omega) (by omega) hcan.1 hcan.2.1 hcan.2.2.1 hcan.2.2.2.1 (by simpa using hcan.2.2.2.2.1)
    have hnoexc : ¬ (z0 + z2 = z1 + z3 + 2 ∧ ¬ (1 ≤ z1 + z3 ∧ z1 + z3 < 2 ^ (n - 1) - 2)) := by omega
    intro i j hij hj hi
    rw [hcongr i (by omega), deltaNet_eq_bands n hn, hsp i (by omega)] at hi
    rw [hcongr j hj, deltaNet_eq_bands n hn, hsp j hj]
    simp only [hnoexc, ↓reduceIte, decide_eq_true_eq] at hi ⊢; omega
  · unfold deltaNet; simp only [List.length_append, List.length_map, List.length_range]; omega

/-! #### `i0Map`/`i1Map` Interleaving, Unified `interleave_UV_deleteDelta`, and Construction 4 -/

private theorem i0Map_lt (n w : Nat) (hn : 2 ≤ n) (hw : w < 2 ^ (n - 1)) : i0Map w < 2 ^ n := by
  have := two_pow_pred_mul n (by omega); unfold i0Map; omega

private theorem i1Map_lt (n w : Nat) (hn : 2 ≤ n) (hw : w < 2 ^ (n - 1)) : i1Map w < 2 ^ n := by
  have := two_pow_pred_mul n (by omega); have := pow2_split_4 n hn; unfold i1Map; omega

private theorem i0Map_strictMono (a b : Nat) (h : a < b) : i0Map a < i0Map b := by unfold i0Map; omega
private theorem i1Map_strictMono (a b : Nat) (h : a < b) : i1Map a < i1Map b := by unfold i1Map; omega
private theorem i0Map_ne_i1Map (a b : Nat) : i0Map a ≠ i1Map b := by unfold i0Map i1Map; omega

private theorem quadInit_interleaveMap (c r a0 a1 a2 a3 x : Nat) (hr : 3 ≤ r) (hc : c = 0 ∨ c = 1) :
    quadInit r a0 a1 a2 a3 (4 * (x / 2) + 2 * c + x % 2) =
      quadInit (r - 1) ((a0 + 1 - c) / 2) ((a1 + 1 - c) / 2) ((a2 + 1 - c) / 2) ((a3 + 1 - c) / 2) x := by
  have h4r := pow2_split_4 r (by omega)
  have h2r1 : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
    have := two_pow_pred_mul (r - 1) (by omega); rwa [show r - 1 - 1 = r - 2 by omega] at this
  have h2r := two_pow_pred_mul r (by omega)
  have hdiv : (4 * (x / 2) + 2 * c + x % 2) / 2 ^ r = x / 2 ^ (r - 1) := by
    rw [← h4r, ← h2r1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have hq : quadOf r (4 * (x / 2) + 2 * c + x % 2) = quadOf (r - 1) x := by
    unfold quadOf; rw [hdiv]; omega
  have hp : posOf r (4 * (x / 2) + 2 * c + x % 2) = 2 * posOf (r - 1) x + c := by
    unfold posOf
    have hdiv2 : (4 * (x / 2) + 2 * c + x % 2) / (2 * 2 ^ r) = x / (2 * 2 ^ (r - 1)) := by
      rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm 2 (2 ^ (r - 1)), ← Nat.div_div_eq_div_mul]
    have hmod : ((4 * (x / 2) + 2 * c + x % 2) % 2 ^ r) / 2 = 2 * ((x % 2 ^ (r - 1)) / 2) + c := by
      have hsub := Nat.div_add_mod (4 * (x / 2) + 2 * c + x % 2) (2 ^ r)
      have hx_eq := Nat.div_add_mod x (2 ^ (r - 1))
      have h4eq : 2 ^ r * (x / 2 ^ (r - 1)) = 4 * (2 ^ (r - 2) * (x / 2 ^ (r - 1))) := by
        rw [← h4r, Nat.mul_assoc]
      have h2eq : 2 ^ (r - 1) * (x / 2 ^ (r - 1)) = 2 * (2 ^ (r - 2) * (x / 2 ^ (r - 1))) := by
        rw [← h2r1, Nat.mul_assoc]
      rw [hdiv, h4eq] at hsub
      rw [h2eq] at hx_eq
      rcases hc with rfl | rfl <;> omega
    rw [hdiv2, hmod, ← two_pow_pred_mul (r - 1) (by omega), show r - 1 - 1 = r - 2 by omega, Nat.mul_add, Nat.mul_left_comm]; omega
  unfold quadInit; dsimp only; rw [hq, hp]
  by_cases h0 : quadOf (r - 1) x = 0
  · simp only [h0, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  · by_cases h1 : quadOf (r - 1) x = 1
    · simp only [h1, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
    · by_cases h2 : quadOf (r - 1) x = 2
      · simp only [h2, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
      · simp only [h0, h1, h2, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)

private theorem quadInit_i0Map (r a0 a1 a2 a3 x : Nat) (hr : 3 ≤ r) :
    quadInit r a0 a1 a2 a3 (i0Map x) = quadInit (r - 1) ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2) x := by
  simpa [i0Map] using quadInit_interleaveMap 0 r a0 a1 a2 a3 x hr (Or.inl rfl)

private theorem quadInit_i1Map (r a0 a1 a2 a3 x : Nat) (hr : 3 ≤ r) :
    quadInit r a0 a1 a2 a3 (i1Map x) = quadInit (r - 1) (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) x := by
  simpa [i1Map] using quadInit_interleaveMap 1 r a0 a1 a2 a3 x hr (Or.inr rfl)

/-- Shared recursion step: applying `substNet i0Map ε0 ++ substNet i1Map ε1` to `quadInit r a0 a1 a2 a3`. -/
private theorem applyCEs_i0_i1_quadInit (n r a0 a1 a2 a3 : Nat) (hr : 3 ≤ r) (_hrn : r < n)
    (ε0 ε1 : List (Nat × Nat))
    (h0g : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1))
    (h1g : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1)) :
    let v := applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit r a0 a1 a2 a3)
    (∀ x, x < 2 ^ (n - 1) → v (i0Map x) = applyCEs ε0 (quadInit (r - 1) ((a0 + 1) / 2) ((a1 + 1) / 2) ((a2 + 1) / 2) ((a3 + 1) / 2)) x) ∧
    (∀ x, x < 2 ^ (n - 1) → v (i1Map x) = applyCEs ε1 (quadInit (r - 1) (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2)) x) := by
  have hi0 : ∀ x y, x < 2 ^ (n - 1) → y < 2 ^ (n - 1) → i0Map x = i0Map y → x = y := fun _ _ _ _ h => by unfold i0Map at h; omega
  have hi1 : ∀ x y, x < 2 ^ (n - 1) → y < 2 ^ (n - 1) → i1Map x = i1Map y → x = y := fun _ _ _ _ h => by unfold i1Map at h; omega
  have hsub0 := applyCEs_relabel (2 ^ (n - 1)) i0Map hi0 ε0 h0g (quadInit r a0 a1 a2 a3)
  have hsub1 := applyCEs_relabel (2 ^ (n - 1)) i1Map hi1 ε1 h1g (applyCEs (relabelNet i0Map ε0) (quadInit r a0 a1 a2 a3))
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change applyCEs (relabelNet i0Map ε0 ++ relabelNet i1Map ε1) (quadInit r a0 a1 a2 a3) (i0Map x) = _
    rw [applyCEs_append, hsub1.2 (i0Map x) (fun j _ => (i0Map_ne_i1Map x j).symm), hsub0.1 x hx]
    exact applyCEs_congr (2 ^ (n - 1)) ε0 _ _ h0g (fun t _ => quadInit_i0Map r a0 a1 a2 a3 t hr) x hx
  · change applyCEs (relabelNet i0Map ε0 ++ relabelNet i1Map ε1) (quadInit r a0 a1 a2 a3) (i1Map x) = _
    rw [applyCEs_append, hsub1.1 x hx]
    exact applyCEs_congr (2 ^ (n - 1)) ε1 _ _ h1g (fun t _ => by
      rw [hsub0.2 (i1Map t) (fun j _ => i0Map_ne_i1Map j t)]; exact quadInit_i1Map r a0 a1 a2 a3 t hr) x hx

/-- Interleaved `(U, V)` vectors ARE `mod4Init ((U+1)/2) (U/2) ((V+1)/2) (V/2)`! -/
private theorem interleave_UV_mod4 (U V w : Nat) (v : Nat → Bool)
    (hv0 : ∀ x, i0Map x = w → v w = decide (U ≤ x))
    (hv1 : ∀ x, i1Map x = w → v w = decide (V ≤ x)) :
    v w = mod4Init ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) w := by
  unfold mod4Init
  by_cases hmod : (w % 4) / 2 = 0
  · rw [hv0 (2 * (w / 4) + w % 2) (by unfold i0Map; omega)]
    have : w % 4 = 0 ∨ w % 4 = 1 := by omega
    rcases this with h | h <;> (simp only [h, ↓reduceIte, show (1 : Nat) ≠ 0 by omega]; exact decide_eq_decide.mpr (by omega))
  · rw [hv1 (2 * (w / 4) + w % 2) (by unfold i1Map; omega)]
    have : w % 4 = 2 ∨ w % 4 = 3 := by omega
    rcases this with h | h <;> (simp only [h, ↓reduceIte, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
      show (3 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 2 by omega]; exact decide_eq_decide.mpr (by omega))

/-- Pure arithmetic check that `deleteNet (2^n) k l (deltaNet n)` covers all inversions of `(U, V)`. -/
private theorem interleave_UV_cov (M k l U V : Nat) (hM : 4 ≤ M) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6)
    (hVU : V ≤ U) (hUV4 : U ≤ V + 4) (_hUM : U ≤ 2 * M)
    (hL_diff : U + V ≤ 6 → U ≤ V + 2) (hH_diff : 4 * M ≤ U + V + 6 → U ≤ V + 2)
    (hL_odd4 : U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1))
    (hH_odd4 : 4 * M ≤ U + V + 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1))
    (hL_odd6 : k = 6 → U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1))
    (hH_odd6 : l = 6 → U + V + 6 = 4 * M → ¬ (U % 2 = 1 ∧ V % 2 = 1)) :
    ((U + 1) / 2 = (V + 1) / 2 + 2 → 1 ≤ (V + 1) / 2 ∧ (V + 1) / 2 < M - 2) ∧
    (U / 2 = V / 2 + 2 → 1 ≤ V / 2 ∧ V / 2 < M - 2) ∧
    ¬ (((U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2) ∧
       ¬ ((if k = 6 then 3 else 2) ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 * M - (if l = 6 then 4 else 3))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨heq, hnot⟩ => ?_⟩
  · have : 6 < U + V := by by_cases h6 : U + V ≤ 6; have := hL_diff h6; omega; omega
    have : U + V + 6 < 4 * M := by by_cases h6 : 4 * M ≤ U + V + 6; have := hH_diff h6; omega; omega
    omega
  · have : 6 < U + V := by by_cases h6 : U + V ≤ 6; have := hL_diff h6; omega; omega
    have : U + V + 6 < 4 * M := by by_cases h6 : 4 * M ≤ U + V + 6; have := hH_diff h6; omega; omega
    omega
  · have hodd : U % 2 = 1 ∧ V % 2 = 1 := by omega
    have h4lo : 4 < U + V := by by_cases h4 : U + V ≤ 4; exact absurd hodd (hL_odd4 h4); omega
    have h4hi : U + V + 4 < 4 * M := by by_cases h4 : 4 * M ≤ U + V + 4; exact absurd hodd (hH_odd4 h4); omega
    have hlo : (if k = 6 then 3 else 2) ≤ U / 2 + V / 2 := by
      rcases hk with rfl | rfl
      · simp only [show (4 : Nat) ≠ 6 by omega, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have : U + V ≠ 6 := fun h6 => hL_odd6 rfl h6 hodd
        omega
    have hhi : U / 2 + V / 2 < 2 * M - (if l = 6 then 4 else 3) := by
      rcases hl with rfl | rfl
      · simp only [show (4 : Nat) ≠ 6 by omega, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have : U + V + 6 ≠ 4 * M := fun h6 => hH_odd6 rfl h6 hodd
        omega
    exact hnot ⟨hlo, hhi⟩

private theorem uv_mod4_bounds (M U V : Nat) (hVU : V ≤ U) (hUV4 : U ≤ V + 4) (hUM : U ≤ 2 * M) :
    (V + 1) / 2 ≤ (U + 1) / 2 ∧ (U + 1) / 2 ≤ (V + 1) / 2 + 2 ∧
    V / 2 ≤ U / 2 ∧ U / 2 ≤ V / 2 + 2 ∧
    (U + 1) / 2 ≤ M ∧ U / 2 ≤ M ∧
    U / 2 + V / 2 ≤ (U + 1) / 2 + (V + 1) / 2 ∧
    (U + 1) / 2 + (V + 1) / 2 ≤ U / 2 + V / 2 + 2 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Unified `interleave_UV_deleteDelta` in 20 lines via `deltaBands_mod4`! -/
private theorem interleave_UV_deleteDelta (n k l U V : Nat) (hn : 4 ≤ n)
    (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6)
    (hUV : V ≤ U ∧ U ≤ V + 4 ∧ U ≤ 2 ^ (n - 1) ∧
      (U + V ≤ 6 → U ≤ V + 2) ∧ (2 ^ n ≤ U + V + 6 → U ≤ V + 2) ∧
      (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧ (2 ^ n ≤ U + V + 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)))
    (hL6 : k = 6 → U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1))
    (hH6 : l = 6 → U + V + 6 = 2 ^ n → ¬ (U % 2 = 1 ∧ V % 2 = 1))
    (v : Nat → Bool)
    (hv0 : ∀ x, x < 2 ^ (n - 1) → v (i0Map x) = decide (U ≤ x))
    (hv1 : ∀ x, x < 2 ^ (n - 1) → v (i1Map x) = decide (V ≤ x)) :
    IsSorted (2 ^ n) (applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) v) := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdb : ∀ g ∈ deleteNet (2 ^ n) k l (deltaNet n), g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    let h := deleteNet_valid_gates (2 ^ n) k l (deltaNet n) (deltaNet_valid_gates n (by omega)) g hg
    ⟨Nat.lt_trans h.1 h.2, h.2⟩
  have hvq : ∀ w, w < 2 ^ n → v w = mod4Init ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) w := fun w hw =>
    interleave_UV_mod4 U V w v (fun x hx => by rw [← hx]; exact hv0 x (by unfold i0Map at hx; omega))
      (fun x hx => by rw [← hx]; exact hv1 x (by unfold i1Map at hx; omega))
  have hcongr := applyCEs_congr (2 ^ n) _ v _ hdb hvq
  have hcov := interleave_UV_cov (2 ^ (n - 2)) k l U V hM hk hl hUV.1 hUV.2.1 (by omega)
    hUV.2.2.2.1 (fun h => hUV.2.2.2.2.1 (by omega))
    hUV.2.2.2.2.2.1 (fun h => hUV.2.2.2.2.2.2 (by omega))
    hL6 (fun h1 h2 => hH6 h1 (by omega))
  have hbnd := uv_mod4_bounds (2 ^ (n - 2)) U V hUV.1 hUV.2.1 (by omega)
  have hlo3_le : (if k = 6 then 3 else 2) ≤ 2 ^ (n - 1) - (if l = 6 then 4 else 3) := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp <;> omega
  have hhi3_le : 2 * (2 ^ (n - 1) - (if l = 6 then 4 else 3)) + 1 ≤ 2 ^ n := by
    rcases hl with rfl | rfl <;> simp <;> omega
  have hsp := deltaBands_mod4 n 1 (2 ^ (n - 2) - 2) (if k = 6 then 3 else 2)
    (2 ^ (n - 1) - (if l = 6 then 4 else 3)) ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) (by omega)
    (by omega) (by omega) hlo3_le hhi3_le
    hbnd.1 hbnd.2.1 hbnd.2.2.1 hbnd.2.2.2.1 hbnd.2.2.2.2.1 hbnd.2.2.2.2.2.1 hbnd.2.2.2.2.2.2.1 hbnd.2.2.2.2.2.2.2
    hcov.1 hcov.2.1
  have hnoexc : ¬ (((U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2) ∧
      ¬ ((if k = 6 then 3 else 2) ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 ^ (n - 1) - (if l = 6 then 4 else 3))) := by
    have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by omega
    rw [← h2m]; exact hcov.2.2
  intro i j hij hj hi
  rw [hcongr i (by omega), deleteNet_delta_eq n k l hn hk hl, hsp i (by omega)] at hi
  rw [hcongr j hj, deleteNet_delta_eq n k l hn hk hl, hsp j hj]
  simp only [hnoexc, ↓reduceIte, decide_eq_true_eq] at hi ⊢; omega

/-- Sum of zero-counts across the 4 parity quadrants equals total zero-count on `[0, 2^n)`. -/
private theorem countZeros_eq_sum_quadZeros (n r : Nat) (hr : 1 ≤ r) (hrn : r < n) (v : Nat → Bool) :
    countZeros (2 ^ n) v =
      quadZeros n r 0 v + quadZeros n r 1 v + quadZeros n r 2 v + quadZeros n r 3 v := by
  let M' := 2 ^ (n - 2)
  have h4' : 4 * M' = 2 ^ n := pow2_split_4 n (by omega)
  let phi (x : Nat) : Nat := quadIdx r (x / M') (x % M')
  have hM'pos : 0 < M' := Nat.two_pow_pos _
  have hphi_lt : ∀ x, x < 2 ^ n → phi x < 2 ^ n := fun x hx =>
    quadIdx_lt n r (x / M') (x % M') hr hrn
      ((Nat.div_lt_iff_lt_mul hM'pos).mpr (by rw [← h4'] at hx; exact hx)) (Nat.mod_lt x hM'pos)
  have hphi_inj : ∀ x1 x2, x1 < 2 ^ n → x2 < 2 ^ n → phi x1 = phi x2 → x1 = x2 := fun x1 x2 h1 h2 heq => by
    have ⟨hq, ht⟩ := quadIdx_inj r _ _ _ _ hr
      ((Nat.div_lt_iff_lt_mul hM'pos).mpr (by rw [← h4'] at h1; exact h1))
      ((Nat.div_lt_iff_lt_mul hM'pos).mpr (by rw [← h4'] at h2; exact h2)) heq
    have d1 := Nat.div_add_mod x1 M'; have d2 := Nat.div_add_mod x2 M'; rw [hq, ht] at d1; omega
  have hphi_surj : ∀ y, y < 2 ^ n → ∃ x, x < 2 ^ n ∧ phi x = y := fun y hy => by
    have ⟨hq, ht, hidx⟩ := quadIdx_of_wire n r y hr hrn hy
    refine ⟨quadOf r y * M' + posOf r y, ?_, ?_⟩
    · have h1 : (quadOf r y + 1) * M' ≤ 4 * M' := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · unfold phi; rw [Nat.mul_comm _ M', Nat.mul_add_div hM'pos, Nat.div_eq_of_lt ht, Nat.add_zero,
                      Nat.mul_add_mod, Nat.mod_eq_of_lt ht]; exact hidx
  unfold countZeros quadZeros countZeros1D
  rw [← sumRange_bij (2 ^ n) phi (fun y => if v y = false then 1 else 0) hphi_lt hphi_surj hphi_inj, ← h4']
  have hadd : ∀ (f : Nat → Nat) (a b : Nat), sumRange f (a + b) = sumRange f a + sumRange (fun j => f (a + j)) b := by
    intro f a b; induction b with | zero => simp [sumRange] | succ t iht => rw [← Nat.add_assoc]; simp only [sumRange, iht]; omega
  rw [show 4 * M' = M' + M' + M' + M' by omega, hadd, hadd, hadd]
  have hblk : ∀ q, q < 4 → sumRange (fun j => if v (phi (q * M' + j)) = false then 1 else 0) M' =
      sumRange (fun j => if v (quadIdx r q j) = false then 1 else 0) M' := fun q _ =>
    sumRange_congr fun j hj => by
      unfold phi; rw [Nat.mul_comm q M', Nat.mul_add_div hM'pos, Nat.div_eq_of_lt hj, Nat.add_zero,
                      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h0' := hblk 0 (by omega); simp only [Nat.zero_mul, Nat.zero_add] at h0'
  have h1' := hblk 1 (by omega); simp only [Nat.one_mul] at h1'
  have h2' := hblk 2 (by omega); rw [show 2 * M' = M' + M' by omega] at h2'
  have h3' := hblk 3 (by omega); rw [show 3 * M' = M' + M' + M' by omega] at h3'
  rw [h0', h1', h2', h3']

private theorem uv_odd_check (M U V : Nat)
    (hdiv : (U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2) :
    U % 2 = 1 ∧ V % 2 = 1 ∧
    ((2 < U + V ∧ U + V + 2 < 4 * M) → 1 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 * M - 2) :=
  ⟨by omega, by omega, fun _ => by omega⟩

private theorem split_f2n_uv_aux (M w0 w1 w2 w3 r0 r1 r2 r3 : Nat) (hMev : M % 2 = 0)
    (hr0 : r0 ≤ 1) (hr1 : r1 ≤ 1) (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1)
    (h32 : 2 * w3 + r3 ≤ 2 * w2 + r2) (h21 : 2 * w2 + r2 ≤ 2 * w1 + r1)
    (h10 : 2 * w1 + r1 ≤ 2 * w0 + r0) (h0M : 2 * w0 + r0 ≤ M)
    (h9 : 2 * w0 + r0 ≤ 2 * w1 + r1 + (2 * w2 + r2) + 1)
    (h10b : M - (2 * w3 + r3) ≤ (M - (2 * w1 + r1)) + (M - (2 * w2 + r2)) + 1) :
    let U := (w0 + r0) + (w1 + r1) + (w2 + r2) + (w3 + r3)
    let V := w0 + w1 + w2 + w3
    V ≤ U ∧ U ≤ V + 4 ∧ U ≤ 2 * M ∧
    ¬ ((U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2 ∧ ¬ (1 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 * M - 2)) := by
  dsimp only
  have h10b' : 2 * w1 + r1 + (2 * w2 + r2) ≤ M + (2 * w3 + r3) + 1 := by omega
  have hle0 : w0 + r0 ≤ M / 2 := by clear h32 h21 h10 h9 h10b h10b'; omega
  have hle1 : w1 + r1 ≤ M / 2 := by clear h32 h21 h9 h10b h10b' hle0; omega
  have hle2 : w2 + r2 ≤ M / 2 := by clear h32 h9 h10b h10b' hle0 hle1; omega
  have hle3 : w3 + r3 ≤ M / 2 := by clear h9 h10b h10b' hle0 hle1 hle2; omega
  have hUM : w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) ≤ 2 * M := by clear h32 h21 h10 h0M h9 h10b h10b'; omega
  have hVU : w0 + w1 + w2 + w3 ≤ w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) := by clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM; omega
  have hUV4 : w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) ≤ w0 + w1 + w2 + w3 + 4 := by clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU; omega
  refine ⟨hVU, hUV4, hUM, fun ⟨heq, hnot⟩ => ?_⟩
  obtain ⟨hUo, hVo, hfin⟩ := uv_odd_check M _ _ heq
  have hw32 : w3 ≤ w2 := by clear hMev h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hUo hVo hfin; omega
  have hw21 : w2 ≤ w1 := by clear hMev h32 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hUo hVo hfin hw32; omega
  have hw10 : w1 ≤ w0 := by clear hMev h32 h21 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hUo hVo hfin hw32 hw21; omega
  have hlo : 2 < w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) + (w0 + w1 + w2 + w3) := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hV1 : w0 + w1 + w2 + w3 = 1 ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := by
      clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hfin hw32 hw21 hw10
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨hV1, rfl, rfl, rfl, rfl⟩ := hV1
    have hw : w0 = 1 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
      clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hfin hUo hVo hle
      exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    clear hMev h32 h21 h10 h0M h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hfin hUo hVo hle hw32 hw21 hw10 hV1
    omega
  have hhi : w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) + (w0 + w1 + w2 + w3) + 2 < 4 * M := by
    refine Nat.lt_of_not_le fun hge => ?_
    have hUhi : w0 + r0 + (w1 + r1) + (w2 + r2) + (w3 + r3) ≤ 2 * M - 1 := by
      clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hVU hUV4 heq hnot hfin hVo hge hlo hw32 hw21 hw10; omega
    have hEq : w0 + w1 + w2 + w3 = 2 * M - 1 ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := by
      clear hMev h32 h21 h10 h0M h9 h10b h10b' hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hfin hUo hVo hlo hw32 hw21 hw10
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨hVhi, rfl, rfl, rfl, rfl⟩ := hEq
    have hw : w0 = M / 2 ∧ w1 = M / 2 ∧ w2 = M / 2 ∧ w3 = M / 2 - 1 := by
      clear h32 h21 h10 h0M h9 h10b h10b' hUM hVU hUV4 heq hnot hfin hUo hVo hlo hge hUhi
      exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    clear h32 h21 h10 h0M h9 h10b hle0 hle1 hle2 hle3 hUM hVU hUV4 heq hnot hfin hUo hVo hlo hge hUhi hw32 hw21 hw10 hVhi
    omega
  exact hnot (hfin ⟨hlo, hhi⟩)

private theorem div2_f2n_hi (M z1 z2 z3 : Nat) (hMev : M % 2 = 0)
    (h1 : z1 ≤ M) (h2 : z2 ≤ M) (h3 : z3 ≤ M) (h : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    M / 2 - (z3 + 1) / 2 ≤ (M / 2 - (z1 + 1) / 2) + (M / 2 - (z2 + 1) / 2) + 1 ∧
    M / 2 - z3 / 2 ≤ (M / 2 - z1 / 2) + (M / 2 - z2 / 2) + 1 := by
  exact ⟨by omega, by omega⟩

private theorem split_f2n_arith (M H z0 z1 z2 z3 : Nat) (hMev : M % 2 = 0) (hHev : H % 2 = 0)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ M) (hspan : z0 ≤ z3 + H)
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    let u0 := (z0 + 1) / 2; let u1 := (z1 + 1) / 2; let u2 := (z2 + 1) / 2; let u3 := (z3 + 1) / 2
    let w0 := z0 / 2; let w1 := z1 / 2; let w2 := z2 / 2; let w3 := z3 / 2
    (u3 ≤ u2 ∧ u2 ≤ u1 ∧ u1 ≤ u0 ∧ u0 ≤ M / 2 ∧ u0 ≤ u3 + H / 2 ∧
     u0 ≤ u1 + u2 + 1 ∧ M / 2 - u3 ≤ (M / 2 - u1) + (M / 2 - u2) + 1) ∧
    (w3 ≤ w2 ∧ w2 ≤ w1 ∧ w1 ≤ w0 ∧ w0 ≤ M / 2 ∧ w0 ≤ w3 + H / 2 ∧
     w0 ≤ w1 + w2 + 1 ∧ M / 2 - w3 ≤ (M / 2 - w1) + (M / 2 - w2) + 1) ∧
    (let U := u0 + u1 + u2 + u3; let V := w0 + w1 + w2 + w3
     V ≤ U ∧ U ≤ V + 4 ∧ U ≤ 2 * M ∧
     ¬ ((U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2 ∧ ¬ (1 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 * M - 2))) := by
  have hhi := div2_f2n_hi M z1 z2 z3 hMev (by omega) (by omega) (by omega) h10b
  dsimp only; refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, hhi.1⟩,
                      ⟨by omega, by omega, by omega, by omega, by omega, by omega, hhi.2⟩, ?_⟩
  have h := split_f2n_uv_aux M (z0 / 2) (z1 / 2) (z2 / 2) (z3 / 2) (z0 % 2) (z1 % 2) (z2 % 2) (z3 % 2)
    hMev (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hu0 : (z0 + 1) / 2 = z0 / 2 + z0 % 2 := by omega
  have hu1 : (z1 + 1) / 2 = z1 / 2 + z1 % 2 := by omega
  have hu2 : (z2 + 1) / 2 = z2 / 2 + z2 % 2 := by omega
  have hu3 : (z3 + 1) / 2 = z3 / 2 + z3 % 2 := by omega
  simpa only [hu0, hu1, hu2, hu3] using h

private theorem deltaFull_interleave_UV (n U V : Nat) (hn : 3 ≤ n)
    (hVU : V ≤ U) (hUV4 : U ≤ V + 4) (hUM : U ≤ 2 ^ (n - 1))
    (hnoexc : ¬ (((U + 1) / 2 + (V + 1) / 2 = U / 2 + V / 2 + 2) ∧
        ¬ (1 ≤ U / 2 + V / 2 ∧ U / 2 + V / 2 < 2 ^ (n - 1) - 2)))
    (v : Nat → Bool)
    (hv0 : ∀ x, x < 2 ^ (n - 1) → v (i0Map x) = decide (U ≤ x))
    (hv1 : ∀ x, x < 2 ^ (n - 1) → v (i1Map x) = decide (V ≤ x)) :
    IsSorted (2 ^ n) (applyCEs (deltaNet n) v) := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 2 ≤ 2 ^ (n - 2) := by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdb : ∀ g ∈ deltaNet n, g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    ⟨Nat.lt_trans (deltaNet_valid_gates n hn g hg).1 (deltaNet_valid_gates n hn g hg).2, (deltaNet_valid_gates n hn g hg).2⟩
  have hvq : ∀ w, w < 2 ^ n → v w = mod4Init ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) w := fun w hw =>
    interleave_UV_mod4 U V w v (fun x hx => by rw [← hx]; exact hv0 x (by unfold i0Map at hx; omega))
      (fun x hx => by rw [← hx]; exact hv1 x (by unfold i1Map at hx; omega))
  have hcongr := applyCEs_congr (2 ^ n) (deltaNet n) v _ hdb hvq
  have hbnd := uv_mod4_bounds (2 ^ (n - 2)) U V hVU hUV4 (by omega)
  have hsp := deltaBands_mod4 n 0 (2 ^ (n - 2) - 1) 1 (2 ^ (n - 1) - 2)
    ((U + 1) / 2) (U / 2) ((V + 1) / 2) (V / 2) hn (by omega) (by omega) (by omega) (by omega)
    hbnd.1 hbnd.2.1 hbnd.2.2.1 hbnd.2.2.2.1 hbnd.2.2.2.2.1 hbnd.2.2.2.2.2.1 hbnd.2.2.2.2.2.2.1 hbnd.2.2.2.2.2.2.2
    (fun _ => by omega) (fun _ => by omega)
  intro i j hij hj hi
  rw [hcongr i (by omega), deltaNet_eq_bands n hn, hsp i (by omega)] at hi
  rw [hcongr j hj, deltaNet_eq_bands n hn, hsp j hj]
  simp only [hnoexc, ↓reduceIte, decide_eq_true_eq] at hi ⊢; omega

/-- **Van Voorhis (1974) Construction 4 (`3 ≤ r < n`):** Recursive `[2^n, 2^r]` F2N-network. -/
private theorem vanVoorhis_construction4_aux (n r : Nat) (hr : 3 ≤ r) (hrn : r < n)
    (εN : List (Nat × Nat)) (hε : IsF2N (n - 1) (r - 1) εN) :
    IsF2N n r (substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n) ∧
    (substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n).length = 2 * εN.length + (2 ^ n - 5) := by
  have hεb : ∀ g ∈ εN, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg => ⟨Nat.lt_trans (hε.1 g hg).1 (hε.1 g hg).2, (hε.1 g hg).2⟩
  have hvalid : ∀ g ∈ substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n, g.1 < g.2 ∧ g.2 < 2 ^ n := by
    intro g hg; simp only [List.mem_append] at hg
    rcases hg with (h | h) | h
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i0Map_strictMono _ _ (hε.1 p hp).1, i0Map_lt n _ (by omega) (hε.1 p hp).2⟩
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i1Map_strictMono _ _ (hε.1 p hp).1, i1Map_lt n _ (by omega) (hε.1 p hp).2⟩
    · exact deltaNet_valid_gates n (by omega) g h
  refine ⟨⟨hvalid, fun z hQ hC hN => ?_⟩, ?_⟩
  · have hcan := quadInit_of_sorted n r (by omega) hrn z hQ hC
    dsimp only at hcan; unfold F2CondN quadOnes at hN
    let z0 := quadZeros n r 0 z; let z1 := quadZeros n r 1 z
    let z2 := quadZeros n r 2 z; let z3 := quadZeros n r 3 z
    have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
    have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := two_pow_pred_mul (n - 1) (by omega)
    have hr1 : 1 ≤ r - 1 := by omega
    have hrn1 : r - 1 < n - 1 := by omega
    have hn3 : 3 ≤ n := by omega
    have hM2 : 2 ^ (n - 1 - 2) = 2 ^ (n - 2) / 2 := by
      have := two_pow_pred_mul (n - 2) (by omega); rw [show n - 1 - 2 = n - 2 - 1 by omega]; omega
    have hH2 : 2 ^ (r - 1 - 1) = 2 ^ (r - 1) / 2 := by have := two_pow_pred_mul (r - 1) (by omega); omega
    have hMev : 2 ^ (n - 2) % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
    have hHev : 2 ^ (r - 1) % 2 = 0 := by have := two_pow_pred_mul (r - 1) (by omega); omega
    have har := split_f2n_arith (2 ^ (n - 2)) (2 ^ (r - 1)) z0 z1 z2 z3 hMev hHev
      hcan.1 hcan.2.1 hcan.2.2.1 hcan.2.2.2.1 hcan.2.2.2.2.1 hN.1 hN.2
    dsimp only at har
    have hfb : ∀ g ∈ substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n, g.1 < 2 ^ n ∧ g.2 < 2 ^ n :=
      fun g hg => ⟨Nat.lt_trans (hvalid g hg).1 (hvalid g hg).2, (hvalid g hg).2⟩
    have hcongr := applyCEs_congr (2 ^ n) _ z (quadInit r z0 z1 z2 z3) hfb hcan.2.2.2.2.2
    have hstep := applyCEs_i0_i1_quadInit n r z0 z1 z2 z3 hr hrn εN εN hεb hεb
    let u0 := (z0 + 1) / 2; let u1 := (z1 + 1) / 2; let u2 := (z2 + 1) / 2; let u3 := (z3 + 1) / 2
    let w0 := z0 / 2; let w1 := z1 / 2; let w2 := z2 / 2; let w3 := z3 / 2
    have hqU := quadZeros_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1
      (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hM2]; exact Nat.le_trans har.1.2.2.1 har.1.2.2.2.1)
      (by rw [hM2]; exact Nat.le_trans har.1.2.1 (Nat.le_trans har.1.2.2.1 har.1.2.2.2.1))
      (by rw [hM2]; exact Nat.le_trans har.1.1 (Nat.le_trans har.1.2.1 (Nat.le_trans har.1.2.2.1 har.1.2.2.2.1)))
    have hqV := quadZeros_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1
      (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hM2]; exact Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1)
      (by rw [hM2]; exact Nat.le_trans har.2.1.2.1 (Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1))
      (by rw [hM2]; exact Nat.le_trans har.2.1.1 (Nat.le_trans har.2.1.2.1 (Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1)))
    have hsU := hε.2 (quadInit (r - 1) u0 u1 u2 u3)
      (sorted_of_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1 hrn1 har.1.1 har.1.2.1 har.1.2.2.1
        (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hH2]; exact har.1.2.2.2.2.1)).1
      (sorted_of_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1 hrn1 har.1.1 har.1.2.1 har.1.2.2.1
        (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hH2]; exact har.1.2.2.2.2.1)).2
      (by unfold F2CondN quadOnes; rw [hqU.1, hqU.2.1, hqU.2.2.1, hqU.2.2.2, hM2]; exact ⟨har.1.2.2.2.2.2.1, har.1.2.2.2.2.2.2⟩)
    have hsV := hε.2 (quadInit (r - 1) w0 w1 w2 w3)
      (sorted_of_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1 hrn1 har.2.1.1 har.2.1.2.1 har.2.1.2.2.1
        (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hH2]; exact har.2.1.2.2.2.2.1)).1
      (sorted_of_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1 hrn1 har.2.1.1 har.2.1.2.1 har.2.1.2.2.1
        (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hH2]; exact har.2.1.2.2.2.2.1)).2
      (by unfold F2CondN quadOnes; rw [hqV.1, hqV.2.1, hqV.2.2.1, hqV.2.2.2, hM2]; exact ⟨har.2.1.2.2.2.2.2.1, har.2.1.2.2.2.2.2.2⟩)
    have hczU : countZeros (2 ^ (n - 1)) (applyCEs εN (quadInit (r - 1) u0 u1 u2 u3)) = u0 + u1 + u2 + u3 := by
      rw [countZeros_applyCEs (2 ^ (n - 1)) εN hεb, countZeros_eq_sum_quadZeros (n - 1) (r - 1) hr1 hrn1,
          hqU.1, hqU.2.1, hqU.2.2.1, hqU.2.2.2]
    have hczV : countZeros (2 ^ (n - 1)) (applyCEs εN (quadInit (r - 1) w0 w1 w2 w3)) = w0 + w1 + w2 + w3 := by
      rw [countZeros_applyCEs (2 ^ (n - 1)) εN hεb, countZeros_eq_sum_quadZeros (n - 1) (r - 1) hr1 hrn1,
          hqV.1, hqV.2.1, hqV.2.2.1, hqV.2.2.2]
    have hsort := deltaFull_interleave_UV n (u0 + u1 + u2 + u3) (w0 + w1 + w2 + w3) hn3
      har.2.2.1 har.2.2.2.1 (by rw [← h2m]; exact har.2.2.2.2.1) (by rw [← h2m]; exact har.2.2.2.2.2)
      (applyCEs (substNet i0Map εN ++ substNet i1Map εN) (quadInit r z0 z1 z2 z3))
      (fun x hx => by rw [hstep.1 x hx, isSorted_iff_decide_countZeros (2 ^ (n - 1)) _ hsU x hx, hczU])
      (fun x hx => by rw [hstep.2 x hx, isSorted_iff_decide_countZeros (2 ^ (n - 1)) _ hsV x hx, hczV])
    intro i j hij hj hi
    rw [hcongr i (Nat.lt_of_le_of_lt hij hj), applyCEs_append] at hi
    rw [hcongr j hj, applyCEs_append]
    exact hsort i j hij hj hi
  · simp only [List.length_append, substNet, List.length_map, (vanVoorhis_construction3_aux n (by omega)).2]; omega

/-! ### Section 4: `alphaNet` Duality, Construction 5 (`r ≥ 4`), & Construction 6 (`r = 3`) -/

private theorem applyCE_comm (a b c d : Nat) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) (v : Nat → Bool) :
    applyCE c d (applyCE a b v) = applyCE a b (applyCE c d v) := by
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
    (hd : ∀ g1 ∈ l1, ∀ g2 ∈ l2, g1.1 ≠ g2.1 ∧ g1.1 ≠ g2.2 ∧ g1.2 ≠ g2.1 ∧ g1.2 ≠ g2.2) (v : Nat → Bool) :
    applyCEs (l1 ++ l2) v = applyCEs (l2 ++ l1) v := by
  induction l1 generalizing v with
  | nil => simp
  | cons g rest ih =>
    simp only [List.cons_append, applyCEs_append, applyCEs]
    rw [← applyCEs_append, ih (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b hb),
        applyCEs_append, applyCE_comm_list g.1 g.2 l2 (fun q hq => hd g (List.mem_cons_self ..) q hq)]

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
    unfold quadIdx quadOf posOf
    have h1 := Nat.div_add_mod w (2 ^ r); have h2 := Nat.div_add_mod (w / 2 ^ r) 2; have h3 := Nat.div_add_mod (w % 2 ^ r) 2
    have h4 : w / (2 * 2 ^ r) = (w / 2 ^ r) / 2 := by rw [Nat.mul_comm 2 (2 ^ r), ← Nat.div_div_eq_div_mul]
    have h5 : w % 2 = (w % 2 ^ r) % 2 := by rw [← Nat.mod_mod_of_dvd w ⟨2 ^ (r - 1), (two_pow_pred_mul r (by omega)).symm⟩]
    have hlt : (w % 2 ^ r) / 2 < 2 ^ (r - 1) := by have := Nat.mod_lt w (Nat.two_pow_pos r); omega
    have hpos := Nat.two_pow_pos (r - 1)
    rw [h4, Nat.mul_comm _ (2 ^ (r - 1)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, h5]
    have h6 : 2 * (w / 2 ^ r / 2) + (2 * (w / 2 ^ r % 2) + (w % 2 ^ r) % 2) / 2 = w / 2 ^ r := by omega
    have h7 : (2 * (w / 2 ^ r % 2) + (w % 2 ^ r) % 2) % 2 = (w % 2 ^ r) % 2 := by omega
    rw [h6, h7]; omega
  have hne23 : (2 : Nat) ≠ 3 := by omega
  have hne2R : (2 : Nat) ≠ 2 ^ r := by omega
  have hne2R1 : (2 : Nat) ≠ 2 ^ r + 1 := by omega
  have hne3R : (3 : Nat) ≠ 2 ^ r := by omega
  have hne3R1 : (3 : Nat) ≠ 2 ^ r + 1 := by omega
  have hneRR1 : 2 ^ r ≠ 2 ^ r + 1 := by omega
  have hout : ∀ w a0 a1 a2 a3, ¬ (w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1) →
      (a0 = z0 ∨ (z0 = 1 ∧ a0 = 2)) → (a1 = z1 ∨ (z1 = 1 ∧ a1 = 2)) →
      (a2 = z2 ∨ (z2 = 1 ∧ a2 = 0)) → (a3 = z3 ∨ (z3 = 1 ∧ a3 = 0)) →
      applyCEs (alphaL r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w := by
    intro w a0 a1 a2 a3 hw h0 h1 h2 h3
    rw [applyCEs_untouched (alphaL r) _ w (fun g hg => by
      simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact ⟨fun h => hw (by omega), fun h => hw (by omega)⟩)]
    unfold quadInit
    have hneq : (quadOf r w = 0 → posOf r w ≠ 1) ∧ (quadOf r w = 1 → posOf r w ≠ 1) ∧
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
    · subst hz0; simp only [alphaStepL, and_self, ↓reduceIte]
      intro w
      by_cases hw : w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1
      · rcases hz3 with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          simp [alphaL, applyCEs, applyCE, hv2, hv3, hvR, hvR1, hne23, hne23.symm, hne2R, hne2R.symm,
                hne2R1, hne2R1.symm, hne3R, hne3R.symm, hne3R1.symm]
      · exact hout w 2 (1 + z3) 0 0 hw (Or.inr ⟨rfl, rfl⟩) (by rcases hz3 with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨rfl, rfl⟩)
          (Or.inr ⟨rfl, rfl⟩) (by rcases hz3 with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨rfl, rfl⟩)
    · simp only [alphaStepL, and_self, ↓reduceIte, hz0]
      intro w
      by_cases hw : w = 2 ∨ w = 3 ∨ w = 2 ^ r ∨ w = 2 ^ r + 1
      · rcases hz3 with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          simp [alphaL, applyCEs, applyCE, hv2, hv3, hvR, hvR1, show ¬ (z0 ≤ 1) by omega,
                hne23, hne23.symm, hne2R, hne2R.symm, hne2R1, hne2R1.symm,
                hne3R, hne3R.symm, hne3R1.symm]
      · exact hout w z0 2 z3 0 hw (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
          (by rcases hz3 with rfl | rfl; exact Or.inr ⟨rfl, rfl⟩; exact Or.inl rfl)
          (by rcases hz3 with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨rfl, rfl⟩)
  · simp only [alphaStepL, h11, ↓reduceIte]
    have hnoop : applyCEs (alphaL r) (quadInit r z0 z1 z2 z3) = quadInit r z0 z1 z2 z3 :=
      applyCEs_noop (alphaL r) _ fun g hg h => by
        simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          (simp only [hv2, hv3, hvR, hvR1, decide_eq_true_eq] at h ⊢; omega)
    intro w; rw [hnoop]

/-- Exact action of `alphaR n r` on `quadInit r` in 12 lines by duality from `alphaL_quadInit`! -/
private theorem alphaR_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 3 ≤ r) (hrn : r + 2 ≤ n)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ 2 ^ (n - 2)) :
    let (a0, a1, a2, a3) := alphaStepR (2 ^ (n - 2)) z0 z1 z2 z3
    ∀ w, w < 2 ^ n → applyCEs (alphaR n r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w := by
  have h2r : 8 ≤ 2 ^ r := by calc 8 = 2 ^ 3 := by decide
                                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h4r : 4 * 2 ^ r ≤ 2 ^ n := by
    have : 2 ^ (r + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hrn
    rw [Nat.pow_add, Nat.mul_comm] at this; exact this
  have halphaR_eq : ∀ v, applyCEs (alphaR n r) v = applyCEs (dualNet (2 ^ n) (alphaL r)) v := fun v => by
    unfold alphaR dualNet alphaL; simp only [List.map_cons, List.map_nil, applyCEs]
    rw [show 2 ^ n - 1 - 2 ^ r = 2 ^ n - 2 ^ r - 1 by omega,
        show 2 ^ n - 1 - 2 = 2 ^ n - 3 by omega,
        show 2 ^ n - 1 - (2 ^ r + 1) = 2 ^ n - 2 ^ r - 2 by omega,
        show 2 ^ n - 1 - 3 = 2 ^ n - 4 by omega,
        applyCE_comm (2 ^ n - 2 ^ r - 2) (2 ^ n - 4) (2 ^ n - 2 ^ r - 1) (2 ^ n - 3)
          (by omega) (by omega) (by omega) (by omega)]
  have hvalL : ∀ g ∈ alphaL r, g.1 < g.2 ∧ g.2 < 2 ^ n := fun g hg => by
    simp only [alphaL, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> omega
  have hdb : ∀ g ∈ dualNet (2 ^ n) (alphaL r), g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => by
    unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hvalL p hp; exact ⟨by omega, by omega⟩
  have hL := alphaL_quadInit r (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) hr (by omega) (by omega) (by omega)
  dsimp only [alphaStepR]; rcases hst : alphaStepL (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0) with ⟨d0, d1, d2, d3⟩
  rw [hst] at hL; dsimp only at hL ⊢
  have hd_le : d0 ≤ 2 ^ (n - 2) ∧ d1 ≤ 2 ^ (n - 2) ∧ d2 ≤ 2 ^ (n - 2) ∧ d3 ≤ 2 ^ (n - 2) := by
    have hM4 : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold alphaStepL at hst; split at hst
    · split at hst <;> (simp only [Prod.mk.injEq] at hst; obtain ⟨h0, h1, h2, h3⟩ := hst; subst h0 h1 h2 h3; omega)
    · simp only [Prod.mk.injEq] at hst; obtain ⟨h0, h1, h2, h3⟩ := hst; subst h0 h1 h2 h3; omega
  intro w hw
  have hdu := applyCEs_dual (2 ^ n) (alphaL r) hvalL (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3)) w hw
  have hcongr1 := applyCEs_congr (2 ^ n) (dualNet (2 ^ n) (alphaL r))
    (dualVec (2 ^ n) (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3))) (quadInit r z0 z1 z2 z3) hdb
    (dualVec_invol (2 ^ n) _) w hw
  have hcongr2 := applyCEs_congr (2 ^ n) (alphaL r) (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3))
    (quadInit r (2 ^ (n - 2) - z3) (2 ^ (n - 2) - z2) (2 ^ (n - 2) - z1) (2 ^ (n - 2) - z0))
    (fun g hg => ⟨Nat.lt_trans (hvalL g hg).1 (hvalL g hg).2, (hvalL g hg).2⟩)
    (dualVec_quadInit n r z0 z1 z2 z3 (by omega) (by omega) h0M (by omega) (by omega) (by omega))
    (2 ^ n - 1 - w) (by omega)
  rw [halphaR_eq, ← hcongr1, hdu]
  change (!applyCEs (alphaL r) (dualVec (2 ^ n) (quadInit r z0 z1 z2 z3)) (2 ^ n - 1 - w)) = _
  rw [hcongr2, hL (2 ^ n - 1 - w)]
  exact dualVec_quadInit n r d0 d1 d2 d3 (by omega) (by omega) hd_le.1 hd_le.2.1 hd_le.2.2.1 hd_le.2.2.2 w hw

private theorem alphaStepL_preserves (M H z0 z1 z2 z3 : Nat) (hM : 4 ≤ M) (hH : 4 ≤ H)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ M) (hspan : z0 ≤ z3 + H)
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    let (a0, a1, a2, a3) := alphaStepL z0 z1 z2 z3
    a3 ≤ a2 ∧ a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 ≤ M ∧ a0 ≤ a3 + H ∧
    a0 ≤ a1 + a2 + 1 ∧ M - a3 ≤ (M - a1) + (M - a2) + 1 ∧
    ¬ (a1 = 1 ∧ a2 = 1) ∧
    ((z3 = 0 → z1 + z2 ≤ z0 + 1) ∧ (1 < z3 → z0 ≤ z1 + z2) →
      (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) ∧
    ((M - z0 = 0 → (M - z1) + (M - z2) ≤ (M - z3) + 1) ∧ (1 < M - z0 → M - z3 ≤ (M - z1) + (M - z2)) →
      (M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧ (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2))) := by
  by_cases h11 : z1 = 1 ∧ z2 = 1
  · rcases h11 with ⟨rfl, rfl⟩
    by_cases hz0 : z0 = 1
    · subst hz0; simp only [alphaStepL, true_and, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
    · simp only [alphaStepL, true_and, hz0, ↓reduceIte]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · simp only [alphaStepL, h11, ↓reduceIte]
    exact ⟨h32, h21, h10, h0M, hspan, h9, h10b, not_false, id, id⟩

private theorem alphaStepLR_preserves (M H z0 z1 z2 z3 : Nat) (hM : 8 ≤ M) (hH : 4 ≤ H)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ M) (hspan : z0 ≤ z3 + H)
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : M - z3 ≤ (M - z1) + (M - z2) + 1) :
    let (b0, b1, b2, b3) := alphaStepL z0 z1 z2 z3
    let (a0, a1, a2, a3) := alphaStepR M b0 b1 b2 b3
    (a3 ≤ a2 ∧ a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 ≤ M ∧ a0 ≤ a3 + H ∧
     a0 ≤ a1 + a2 + 1 ∧ M - a3 ≤ (M - a1) + (M - a2) + 1 ∧
     ¬ (a1 = 1 ∧ a2 = 1) ∧ ¬ (M - a1 = 1 ∧ M - a2 = 1)) ∧
    ((z3 = 0 → z1 + z2 ≤ z0 + 1) ∧ (1 < z3 → z0 ≤ z1 + z2) →
      (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) ∧
    ((M - z0 = 0 → (M - z1) + (M - z2) ≤ (M - z3) + 1) ∧ (1 < M - z0 → M - z3 ≤ (M - z1) + (M - z2)) →
      (M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧ (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2))) := by
  have hpL := alphaStepL_preserves M H z0 z1 z2 z3 (by omega) hH h32 h21 h10 h0M hspan h9 h10b
  rcases hstL : alphaStepL z0 z1 z2 z3 with ⟨b0, b1, b2, b3⟩
  rw [hstL] at hpL; dsimp only at hpL ⊢
  obtain ⟨hb32, hb21, hb10, hb0M, hbspan, hb9, hb10b, hbnoL, hbL, hbH⟩ := hpL
  clear h32 h21 h10 h0M hspan h9 h10b hstL
  have hb1M : b1 ≤ M := Nat.le_trans hb10 hb0M
  have hb2M : b2 ≤ M := Nat.le_trans hb21 hb1M
  have hb3M : b3 ≤ M := Nat.le_trans hb32 hb2M
  have hb9' : M - (M - b0) ≤ (M - (M - b2)) + (M - (M - b1)) + 1 := by
    rw [Nat.sub_sub_self hb0M, Nat.sub_sub_self hb2M, Nat.sub_sub_self hb1M]; exact Nat.le_trans hb9 (by rw [Nat.add_comm b1 b2]; exact Nat.le_refl _)
  have hpR := alphaStepL_preserves M H (M - b3) (M - b2) (M - b1) (M - b0) (by omega) hH
    (Nat.sub_le_sub_left hb10 M) (Nat.sub_le_sub_left hb21 M) (Nat.sub_le_sub_left hb32 M) (Nat.sub_le M b3)
    (by clear hbnoL hbL hbH hb9 hb10b hb9'; omega)
    (by rw [Nat.add_comm (M - b2) (M - b1)]; exact hb10b) hb9'
  dsimp only [alphaStepR]
  rcases hstR : alphaStepL (M - b3) (M - b2) (M - b1) (M - b0) with ⟨d0, d1, d2, d3⟩
  rw [hstR] at hpR; dsimp only at hpR ⊢
  obtain ⟨hd32, hd21, hd10, hd0M, hdspan, hd9, hd10b, hdnoL, hdL, hdH⟩ := hpR
  have hd1M : d1 ≤ M := Nat.le_trans hd10 hd0M
  have hd2M : d2 ≤ M := Nat.le_trans hd21 hd1M
  have hd3M : d3 ≤ M := Nat.le_trans hd32 hd2M
  have hnoL : ¬ (M - d2 = 1 ∧ M - d1 = 1) := by
    clear hbspan hb9 hb10b hb9' hbL hbH hd32 hd21 hd10 hd0M hdspan hd9 hd10b hdnoL hdL hdH hd1M hd2M hd3M
    unfold alphaStepL at hstR; split at hstR
    · split at hstR <;> (simp only [Prod.mk.injEq] at hstR; obtain ⟨i0, i1, i2, i3⟩ := hstR; subst i0 i1 i2 i3; omega)
    · simp only [Prod.mk.injEq] at hstR; obtain ⟨i0, i1, i2, i3⟩ := hstR; subst i0 i1 i2 i3; omega
  clear hstR hb32 hb21 hb10 hbspan hb9 hb10b hb9' hbnoL
  have h10b' : M - (M - d0) ≤ (M - (M - d2)) + (M - (M - d1)) + 1 := by
    rw [Nat.sub_sub_self hd0M, Nat.sub_sub_self hd2M, Nat.sub_sub_self hd1M, Nat.add_comm d2 d1]; exact hd9
  have hnoR' : ¬ (M - (M - d2) = 1 ∧ M - (M - d1) = 1) := by
    rw [Nat.sub_sub_self hd2M, Nat.sub_sub_self hd1M]; exact fun ⟨h1, h2⟩ => hdnoL ⟨h2, h1⟩
  refine ⟨⟨Nat.sub_le_sub_left hd10 M, Nat.sub_le_sub_left hd21 M, Nat.sub_le_sub_left hd32 M, Nat.sub_le M d3,
           by clear hbL hbH hdL hdH hd9 hd10b h10b' hnoL hnoR' hdnoL hb0M hb1M hb2M hb3M; omega,
           by rw [Nat.add_comm (M - d2) (M - d1)]; exact hd10b, h10b', hnoL, hnoR'⟩,
          fun hLz => ?_, fun hHz => ?_⟩
  · have hLb := hbL hLz
    have hRd := hdH ⟨fun h => by rw [Nat.sub_sub_self hb3M] at h
                                 rw [Nat.sub_sub_self hb2M, Nat.sub_sub_self hb1M, Nat.sub_sub_self hb0M, Nat.add_comm b2 b1]; exact hLb.1 h,
                     fun h => by rw [Nat.sub_sub_self hb3M] at h
                                 rw [Nat.sub_sub_self hb2M, Nat.sub_sub_self hb1M, Nat.sub_sub_self hb0M, Nat.add_comm b2 b1]; exact hLb.2 h⟩
    exact ⟨fun h => by rw [Nat.add_comm (M - d2) (M - d1)]; exact hRd.1 h,
           fun h => by rw [Nat.add_comm (M - d2) (M - d1)]; exact hRd.2 h⟩
  · have hHb := hbH hHz
    have hRd := hdL ⟨fun h => by rw [Nat.add_comm (M - b2) (M - b1)]; exact hHb.1 h,
                     fun h => by rw [Nat.add_comm (M - b2) (M - b1)]; exact hHb.2 h⟩
    rw [Nat.sub_sub_self hd3M, Nat.sub_sub_self hd2M, Nat.sub_sub_self hd1M, Nat.sub_sub_self hd0M]
    exact ⟨fun h => by rw [Nat.add_comm d2 d1]; exact hRd.1 h,
           fun h => by rw [Nat.add_comm d2 d1]; exact hRd.2 h⟩

private theorem applyCEs_alphaNet_quadInit (n r z0 z1 z2 z3 : Nat) (hr : 3 ≤ r) (hrn : r + 2 ≤ n)
    (h32 : z3 ≤ z2) (h21 : z2 ≤ z1) (h10 : z1 ≤ z0) (h0M : z0 ≤ 2 ^ (n - 2)) (hspan : z0 ≤ z3 + 2 ^ (r - 1))
    (h9 : z0 ≤ z1 + z2 + 1) (h10b : 2 ^ (n - 2) - z3 ≤ (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2) + 1) :
    let (b0, b1, b2, b3) := alphaStepL z0 z1 z2 z3
    let (a0, a1, a2, a3) := alphaStepR (2 ^ (n - 2)) b0 b1 b2 b3
    (∀ w, w < 2 ^ n → applyCEs (alphaNet n r) (quadInit r z0 z1 z2 z3) w = quadInit r a0 a1 a2 a3 w) ∧
    (a3 ≤ a2 ∧ a2 ≤ a1 ∧ a1 ≤ a0 ∧ a0 ≤ 2 ^ (n - 2) ∧ a0 ≤ a3 + 2 ^ (r - 1) ∧
     a0 ≤ a1 + a2 + 1 ∧ 2 ^ (n - 2) - a3 ≤ (2 ^ (n - 2) - a1) + (2 ^ (n - 2) - a2) + 1 ∧
     ¬ (a1 = 1 ∧ a2 = 1) ∧ ¬ (2 ^ (n - 2) - a1 = 1 ∧ 2 ^ (n - 2) - a2 = 1)) ∧
    ((z3 = 0 → z1 + z2 ≤ z0 + 1) ∧ (1 < z3 → z0 ≤ z1 + z2) →
      (a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) ∧
    ((2 ^ (n - 2) - z0 = 0 → (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2) ≤ (2 ^ (n - 2) - z3) + 1) ∧
     (1 < 2 ^ (n - 2) - z0 → 2 ^ (n - 2) - z3 ≤ (2 ^ (n - 2) - z1) + (2 ^ (n - 2) - z2)) →
      (2 ^ (n - 2) - a0 = 0 → (2 ^ (n - 2) - a1) + (2 ^ (n - 2) - a2) ≤ (2 ^ (n - 2) - a3) + 1) ∧
      (1 < 2 ^ (n - 2) - a0 → 2 ^ (n - 2) - a3 ≤ (2 ^ (n - 2) - a1) + (2 ^ (n - 2) - a2))) := by
  have hM : 8 ≤ 2 ^ (n - 2) := by calc 8 = 2 ^ 3 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hH : 4 ≤ 2 ^ (r - 1) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpr := alphaStepLR_preserves (2 ^ (n - 2)) (2 ^ (r - 1)) z0 z1 z2 z3 hM hH h32 h21 h10 h0M hspan h9 h10b
  have hpL := alphaStepL_preserves (2 ^ (n - 2)) (2 ^ (r - 1)) z0 z1 z2 z3 (by omega) hH h32 h21 h10 h0M hspan h9 h10b
  have hL := alphaL_quadInit r z0 z1 z2 z3 hr h32 h21 h10
  rcases hstL : alphaStepL z0 z1 z2 z3 with ⟨b0, b1, b2, b3⟩
  rw [hstL] at hpr hpL hL; dsimp only at hpr hpL hL ⊢
  have hR := alphaR_quadInit n r b0 b1 b2 b3 hr hrn hpL.1 hpL.2.1 hpL.2.2.1 hpL.2.2.2.1
  rcases hstR : alphaStepR (2 ^ (n - 2)) b0 b1 b2 b3 with ⟨a0, a1, a2, a3⟩
  rw [hstR] at hpr hR; dsimp only at hpr hR ⊢
  refine ⟨fun w hw => ?_, hpr.1, hpr.2.1, hpr.2.2⟩
  have hα_eq : alphaNet n r = alphaL r ++ alphaR n r := rfl
  rw [hα_eq, applyCEs_append, funext hL, hR w hw]

private theorem split_after_alpha_lo_qr (q0 q1 q2 q3 r0 r1 r2 r3 : Nat)
    (hr0 : r0 ≤ 1) (hr1 : r1 ≤ 1) (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1)
    (h32 : 2 * q3 + r3 ≤ 2 * q2 + r2) (h21 : 2 * q2 + r2 ≤ 2 * q1 + r1)
    (h10 : 2 * q1 + r1 ≤ 2 * q0 + r0)
    (h9 : 2 * q0 + r0 ≤ 2 * q1 + r1 + (2 * q2 + r2) + 1)
    (hnoL : ¬ (2 * q1 + r1 = 1 ∧ 2 * q2 + r2 = 1)) :
    let U := (q0 + r0) + (q1 + r1) + (q2 + r2) + (q3 + r3)
    let V := q0 + q1 + q2 + q3
    (U + V ≤ 6 → U ≤ V + 2) ∧ (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧
    (((2 * q3 + r3 = 0 → 2 * q1 + r1 + (2 * q2 + r2) ≤ 2 * q0 + r0 + 1) ∧
      (1 < 2 * q3 + r3 → 2 * q0 + r0 ≤ 2 * q1 + r1 + (2 * q2 + r2))) →
      (q3 + r3 = 0 → q1 + r1 + (q2 + r2) ≤ q0 + r0 + 1) ∧
      (1 < q3 + r3 → q0 + r0 ≤ q1 + r1 + (q2 + r2)) ∧
      (U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1))) := by
  dsimp only
  have hnoL' : 2 * q1 + r1 ≠ 1 ∨ 2 * q2 + r2 ≠ 1 := by
    by_cases h1 : 2 * q1 + r1 = 1
    · exact Or.inr fun h2 => hnoL ⟨h1, h2⟩
    · exact Or.inl h1
  have hq32 : q3 ≤ q2 := by omega
  have hq21 : q2 ≤ q1 := by omega
  have hq10 : q1 ≤ q0 := by omega
  refine ⟨fun h6 => ?_, fun h4 ⟨hUo, hVo⟩ => ?_, fun ⟨hL1, hL2⟩ => ⟨fun h0 => by have := hL1 (by omega); omega,
    fun h1 => by have := hL2 (by omega); omega, fun h6 ⟨hUo, hVo⟩ => ?_⟩⟩
  · rcases hnoL' with h | h <;> omega
  · have hqr : q0 + q1 + q2 + q3 = 1 ∧ (r0 + r1 + r2 + r3 = 0 ∨ r0 + r1 + r2 + r3 = 2) := by
      clear h32 h21 h10 h9 hnoL hnoL' hq32 hq21 hq10; omega
    have hq : q0 = 1 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
      clear h32 h21 h10 h9 hnoL hnoL' hUo hVo h4; exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    clear hUo hVo h4 hq32 hq21 hq10 hnoL
    rcases hqr.2 with hr | hr
    · omega
    · rcases hnoL' with h' | h' <;> omega
  · have hqr : (q0 + q1 + q2 + q3 = 3 ∧ r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0) ∨
               (q0 + q1 + q2 + q3 = 1 ∧ r0 = 1 ∧ r1 = 1 ∧ r2 = 1 ∧ r3 = 1) := by
      clear h32 h21 h10 h9 hnoL hnoL' hL1 hL2 hq32 hq21 hq10; omega
    clear hUo hVo h6
    rcases hqr with ⟨hq, rfl, rfl, rfl, rfl⟩ | ⟨hq, rfl, rfl, rfl, rfl⟩
    · have hq3 : q3 = 0 := by clear hL1 hL2 hnoL hnoL'; omega
      have := hL1 (by omega)
      clear hL1 hL2 hnoL hnoL'; omega
    · have hq' : q0 = 1 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
        clear h32 h21 h10 h9 hnoL hnoL' hL1 hL2; exact ⟨by omega, by omega, by omega, by omega⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hq'
      exact hnoL ⟨rfl, rfl⟩

private theorem split_after_alpha_lo (a0 a1 a2 a3 : Nat) (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0)
    (h9 : a0 ≤ a1 + a2 + 1) (hnoL : ¬ (a1 = 1 ∧ a2 = 1)) :
    let U := (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2
    let V := a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2
    (U + V ≤ 6 → U ≤ V + 2) ∧ (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧
    (((a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) →
      (((a3 + 1) / 2 = 0 → (a1 + 1) / 2 + (a2 + 1) / 2 ≤ (a0 + 1) / 2 + 1) ∧
       (1 < (a3 + 1) / 2 → (a0 + 1) / 2 ≤ (a1 + 1) / 2 + (a2 + 1) / 2) ∧
       (U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1)))) := by
  have h := split_after_alpha_lo_qr (a0 / 2) (a1 / 2) (a2 / 2) (a3 / 2) (a0 % 2) (a1 % 2) (a2 % 2) (a3 % 2)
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

/-- Unified post-`alphaNet` split arithmetic: proves BOTH low and high `(U, V)` invariants by duality! -/
private theorem split_after_alpha (M H a0 a1 a2 a3 : Nat) (hMev : M % 2 = 0) (hHev : H % 2 = 0)
    (h32 : a3 ≤ a2) (h21 : a2 ≤ a1) (h10 : a1 ≤ a0) (h0M : a0 ≤ M) (hspan : a0 ≤ a3 + H)
    (h9 : a0 ≤ a1 + a2 + 1) (h10b : M - a3 ≤ (M - a1) + (M - a2) + 1)
    (hnoL : ¬ (a1 = 1 ∧ a2 = 1)) (hnoR : ¬ (M - a1 = 1 ∧ M - a2 = 1)) :
    let u0 := (a0 + 1) / 2; let u1 := (a1 + 1) / 2; let u2 := (a2 + 1) / 2; let u3 := (a3 + 1) / 2
    let w0 := a0 / 2; let w1 := a1 / 2; let w2 := a2 / 2; let w3 := a3 / 2
    let U := u0 + u1 + u2 + u3; let V := w0 + w1 + w2 + w3
    (u3 ≤ u2 ∧ u2 ≤ u1 ∧ u1 ≤ u0 ∧ u0 ≤ M / 2 ∧ u0 ≤ u3 + H / 2 ∧
     u0 ≤ u1 + u2 + 1 ∧ M / 2 - u3 ≤ (M / 2 - u1) + (M / 2 - u2) + 1) ∧
    (w3 ≤ w2 ∧ w2 ≤ w1 ∧ w1 ≤ w0 ∧ w0 ≤ M / 2 ∧ w0 ≤ w3 + H / 2 ∧
     w0 ≤ w1 + w2 + 1 ∧ M / 2 - w3 ≤ (M / 2 - w1) + (M / 2 - w2) + 1) ∧
    (V ≤ U ∧ U ≤ V + 4 ∧ U ≤ 2 * M ∧
     (U + V ≤ 6 → U ≤ V + 2) ∧ (4 * M ≤ U + V + 6 → U ≤ V + 2) ∧
     (U + V ≤ 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) ∧ (4 * M ≤ U + V + 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1))) ∧
    (((a3 = 0 → a1 + a2 ≤ a0 + 1) ∧ (1 < a3 → a0 ≤ a1 + a2)) →
      (u3 = 0 → u1 + u2 ≤ u0 + 1) ∧ (1 < u3 → u0 ≤ u1 + u2) ∧ (U + V = 6 → ¬ (U % 2 = 1 ∧ V % 2 = 1))) ∧
    (((M - a0 = 0 → (M - a1) + (M - a2) ≤ (M - a3) + 1) ∧ (1 < M - a0 → M - a3 ≤ (M - a1) + (M - a2))) →
      (M / 2 - w0 = 0 → (M / 2 - w1) + (M / 2 - w2) ≤ (M / 2 - w3) + 1) ∧
      (1 < M / 2 - w0 → M / 2 - w3 ≤ (M / 2 - w1) + (M / 2 - w2)) ∧
      (U + V + 6 = 4 * M → ¬ (U % 2 = 1 ∧ V % 2 = 1))) := by
  have hu_b : (a3 + 1) / 2 ≤ (a2 + 1) / 2 ∧ (a2 + 1) / 2 ≤ (a1 + 1) / 2 ∧ (a1 + 1) / 2 ≤ (a0 + 1) / 2 ∧
      (a0 + 1) / 2 ≤ M / 2 ∧ (a0 + 1) / 2 ≤ (a3 + 1) / 2 + H / 2 ∧ (a0 + 1) / 2 ≤ (a1 + 1) / 2 + (a2 + 1) / 2 + 1 :=
    ⟨Nat.div_le_div_right (Nat.add_le_add_right h32 1), Nat.div_le_div_right (Nat.add_le_add_right h21 1),
     Nat.div_le_div_right (Nat.add_le_add_right h10 1), by clear h32 h21 h10 hspan h9 h10b hnoL hnoR hHev; omega,
     by clear h32 h21 h10 h0M h9 h10b hnoL hnoR hMev; omega, by clear h32 h21 h10 h0M hspan h10b hnoL hnoR hMev hHev; omega⟩
  have hw_b : a3 / 2 ≤ a2 / 2 ∧ a2 / 2 ≤ a1 / 2 ∧ a1 / 2 ≤ a0 / 2 ∧
      a0 / 2 ≤ M / 2 ∧ a0 / 2 ≤ a3 / 2 + H / 2 ∧ a0 / 2 ≤ a1 / 2 + a2 / 2 + 1 :=
    ⟨Nat.div_le_div_right h32, Nat.div_le_div_right h21, Nat.div_le_div_right h10, Nat.div_le_div_right h0M,
     by clear h32 h21 h10 h0M h9 h10b hnoL hnoR hMev hu_b; omega,
     by clear h32 h21 h10 h0M hspan h10b hnoL hnoR hMev hHev hu_b; omega⟩
  have hUV_le : (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 ≤ 2 * M := by
    have h0 := hu_b.2.2.2.1; have h1 := Nat.le_trans hu_b.2.2.1 h0; have h2 := Nat.le_trans hu_b.2.1 h1; have h3 := Nat.le_trans hu_b.1 h2
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hHev hu_b hw_b; omega
  have hV_le : a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2 ≤ (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right (Nat.le_succ _)) (Nat.div_le_div_right (Nat.le_succ _)))
      (Nat.div_le_div_right (Nat.le_succ _))) (Nat.div_le_div_right (Nat.le_succ _))
  have hUV4 : (a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2 ≤ a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2 + 4 := by
    have hstep : ∀ x, (x + 1) / 2 ≤ x / 2 + 1 := fun _ => by omega
    have := hstep a0; have := hstep a1; have := hstep a2; have := hstep a3
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hMev hHev hu_b hw_b hUV_le hV_le hstep; omega
  have ha1M : a1 ≤ M := Nat.le_trans h10 h0M
  have ha2M : a2 ≤ M := Nat.le_trans h21 ha1M
  have ha3M : a3 ≤ M := Nat.le_trans h32 ha2M
  have hhi := div2_f2n_hi M a1 a2 a3 hMev ha1M ha2M ha3M h10b
  have hlo := split_after_alpha_lo a0 a1 a2 a3 h32 h21 h10 h9 hnoL
  have hdu := split_after_alpha_lo (M - a3) (M - a2) (M - a1) (M - a0)
    (Nat.sub_le_sub_left h10 M) (Nat.sub_le_sub_left h21 M) (Nat.sub_le_sub_left h32 M)
    (by rw [Nat.add_comm (M - a2) (M - a1)]; exact h10b) (fun ⟨h1, h2⟩ => hnoR ⟨h2, h1⟩)
  dsimp only at hlo hdu ⊢
  have hm_u : ∀ x, x ≤ M → (M - x + 1) / 2 = M / 2 - x / 2 := fun _ _ => by
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hHev hu_b hw_b hUV_le hV_le hUV4 hhi hlo hdu ha1M ha2M ha3M; omega
  have hm_w : ∀ x, x ≤ M → (M - x) / 2 = M / 2 - (x + 1) / 2 := fun _ _ => by
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hHev hu_b hw_b hUV_le hV_le hUV4 hhi hlo hdu ha1M ha2M ha3M hm_u; omega
  have hU_du : (M - a3 + 1) / 2 + (M - a2 + 1) / 2 + (M - a1 + 1) / 2 + (M - a0 + 1) / 2 =
      2 * M - (a0 / 2 + a1 / 2 + a2 / 2 + a3 / 2) := by
    rw [hm_u a3 ha3M, hm_u a2 ha2M, hm_u a1 ha1M, hm_u a0 h0M]
    have h0 := hw_b.2.2.2.1; have h1 := Nat.le_trans hw_b.2.2.1 h0; have h2 := Nat.le_trans hw_b.2.1 h1; have h3 := Nat.le_trans hw_b.1 h2
    clear hhi hlo hdu hm_u hm_w h9 h10b hnoL hnoR hspan hHev h32 h21 h10 h0M ha1M ha2M ha3M hu_b hw_b hUV_le hV_le hUV4; omega
  have hV_du : (M - a3) / 2 + (M - a2) / 2 + (M - a1) / 2 + (M - a0) / 2 =
      2 * M - ((a0 + 1) / 2 + (a1 + 1) / 2 + (a2 + 1) / 2 + (a3 + 1) / 2) := by
    rw [hm_w a3 ha3M, hm_w a2 ha2M, hm_w a1 ha1M, hm_w a0 h0M]
    have h0 := hu_b.2.2.2.1; have h1 := Nat.le_trans hu_b.2.2.1 h0; have h2 := Nat.le_trans hu_b.2.1 h1; have h3 := Nat.le_trans hu_b.1 h2
    clear hhi hlo hdu hm_u hm_w h9 h10b hnoL hnoR hspan hHev h32 h21 h10 h0M ha1M ha2M ha3M hu_b hw_b hUV_le hV_le hUV4 hU_du; omega
  rw [hU_du, hV_du] at hdu
  have hdu_wrap : ∀ (U V : Nat), V ≤ U → U ≤ 2 * M →
      (2 * M - V + (2 * M - U) ≤ 6 → 2 * M - V ≤ 2 * M - U + 2) →
      (2 * M - V + (2 * M - U) ≤ 4 → ¬ ((2 * M - V) % 2 = 1 ∧ (2 * M - U) % 2 = 1)) →
      (4 * M ≤ U + V + 6 → U ≤ V + 2) ∧ (4 * M ≤ U + V + 4 → ¬ (U % 2 = 1 ∧ V % 2 = 1)) := by
    intro U V _ _ h1 h2
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hMev hHev hu_b hw_b hUV_le hV_le hUV4 hhi hlo hdu hm_u hm_w hU_du hV_du ha1M ha2M ha3M
    exact ⟨fun h => by have := h1 (by omega); omega, fun h ho => h2 (by omega) (by omega)⟩
  have hdw := hdu_wrap _ _ hV_le hUV_le hdu.1 hdu.2.1
  refine ⟨⟨hu_b.1, hu_b.2.1, hu_b.2.2.1, hu_b.2.2.2.1, hu_b.2.2.2.2.1, hu_b.2.2.2.2.2, hhi.1⟩,
          ⟨hw_b.1, hw_b.2.1, hw_b.2.2.1, hw_b.2.2.2.1, hw_b.2.2.2.2.1, hw_b.2.2.2.2.2, hhi.2⟩,
          ⟨hV_le, hUV4, hUV_le, hlo.1, hdw.1, hlo.2.1, hdw.2⟩,
          hlo.2.2, fun hH => ?_⟩
  have hd := hdu.2.2 ⟨fun h => by rw [Nat.add_comm (M - a2) (M - a1)]; exact hH.1 h,
                      fun h => by rw [Nat.add_comm (M - a2) (M - a1)]; exact hH.2 h⟩
  rw [hm_u a0 h0M, hm_u a1 ha1M, hm_u a2 ha2M, hm_u a3 ha3M] at hd
  have hdu6 : ∀ (U V : Nat), V ≤ U → U ≤ 2 * M →
      (2 * M - V + (2 * M - U) = 6 → ¬ ((2 * M - V) % 2 = 1 ∧ (2 * M - U) % 2 = 1)) →
      U + V + 6 = 4 * M → ¬ (U % 2 = 1 ∧ V % 2 = 1) := by
    intro U V _ _ h1 h6 ho
    clear h32 h21 h10 h0M hspan h9 h10b hnoL hnoR hMev hHev hu_b hw_b hUV_le hV_le hUV4 hhi hlo hdu hm_u hm_w hU_du hV_du hdw hH hd ha1M ha2M ha3M
    exact h1 (by omega) (by omega)
  exact ⟨fun h => by rw [Nat.add_comm (M / 2 - a1 / 2) (M / 2 - a2 / 2)]; exact hd.1 h,
         fun h => by rw [Nat.add_comm (M / 2 - a1 / 2) (M / 2 - a2 / 2)]; exact hd.2.1 h,
         hdu6 _ _ hV_le hUV_le hd.2.2⟩

private theorem alphaNet_valid_gates (n r : Nat) (hr : 3 ≤ r) (hrn : r + 2 ≤ n) :
    ∀ g ∈ alphaNet n r, g.1 < g.2 ∧ g.2 < 2 ^ n := by
  have h2r : 8 ≤ 2 ^ r := by calc 8 = 2 ^ 3 := by decide
                                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h4r : 4 * 2 ^ r ≤ 2 ^ n := by
    have : 2 ^ (r + 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hrn
    rw [Nat.pow_add, Nat.mul_comm] at this; exact this
  intro g hg; unfold alphaNet at hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

/-- **Van Voorhis (1974) Construction 5 (Unified F2B/F2L/F2H/F2N, `r ≥ 4`, `r + 2 ≤ n`):** -/
private theorem vanVoorhis_construction5_core (n r : Nat) (hr : 4 ≤ r) (hrn : r + 2 ≤ n)
    (useL useH : Bool) (ε0 ε1 : List (Nat × Nat))
    (hε0_g : ∀ g ∈ ε0, g.1 < g.2 ∧ g.2 < 2 ^ (n - 1))
    (hε1_g : ∀ g ∈ ε1, g.1 < g.2 ∧ g.2 < 2 ^ (n - 1))
    (hε0_s : ∀ z, IsQuadSorted (n - 1) (r - 1) z → IsCol2Sorted (n - 1) (r - 1) z →
      (if useL then F2CondL (n - 1) (r - 1) z else F2CondN (n - 1) (r - 1) z) →
      IsSorted (2 ^ (n - 1)) (applyCEs ε0 z))
    (hε1_s : ∀ z, IsQuadSorted (n - 1) (r - 1) z → IsCol2Sorted (n - 1) (r - 1) z →
      (if useH then F2CondH (n - 1) (r - 1) z else F2CondN (n - 1) (r - 1) z) →
      IsSorted (2 ^ (n - 1)) (applyCEs ε1 z)) :
    let k := if useL then 6 else 4; let l := if useH then 6 else 4
    let net := alphaNet n r ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n)
    (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
    net.length = ε0.length + ε1.length + (2 ^ n - 5 - (if useL then 1 else 0) - (if useH then 1 else 0)) ∧
    (∀ z, IsQuadSorted n r z → IsCol2Sorted n r z → F2CondN n r z →
      (useL = true → F2CondL n r z) → (useH = true → F2CondH n r z) → IsSorted (2 ^ n) (applyCEs net z)) := by
  let k := if useL then 6 else 4; let l := if useH then 6 else 4
  have hk : k = 4 ∨ k = 6 := by cases useL <;> simp [k]
  have hl : l = 4 ∨ l = 6 := by cases useH <;> simp [l]
  have hvalid : ∀ g ∈ alphaNet n r ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
      g.1 < g.2 ∧ g.2 < 2 ^ n := by
    intro g hg; simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    · exact alphaNet_valid_gates n r (by omega) hrn g h
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i0Map_strictMono _ _ (hε0_g p hp).1, i0Map_lt n _ (by omega) (hε0_g p hp).2⟩
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i1Map_strictMono _ _ (hε1_g p hp).1, i1Map_lt n _ (by omega) (hε1_g p hp).2⟩
    · exact deleteNet_valid_gates (2 ^ n) k l (deltaNet n) (deltaNet_valid_gates n (by omega)) g h
  refine ⟨hvalid, ?_, fun z hQ hC hN hL hH => ?_⟩
  · have hN16 : 16 ≤ 2 ^ n := by calc 16 = 2 ^ 4 := by decide
                                    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    cases useL <;> cases useH <;>
    (simp only [↓reduceIte, Bool.false_eq_true, List.length_append, alphaNet, List.length_cons, List.length_nil, substNet, List.length_map]
     rw [deleteNet_delta_length n _ _ (by omega) (by simp) (by simp)]
     simp only [↓reduceIte, show (4 : Nat) ≠ 6 by decide]; omega)
  · have hcan := quadInit_of_sorted n r (by omega) (by omega) z hQ hC
    dsimp only at hcan; unfold F2CondN quadOnes at hN
    let z0 := quadZeros n r 0 z; let z1 := quadZeros n r 1 z; let z2 := quadZeros n r 2 z; let z3 := quadZeros n r 3 z
    have hα := applyCEs_alphaNet_quadInit n r z0 z1 z2 z3 (by omega) hrn
      hcan.1 hcan.2.1 hcan.2.2.1 hcan.2.2.2.1 hcan.2.2.2.2.1 hN.1 hN.2
    rcases hstL : alphaStepL z0 z1 z2 z3 with ⟨b0, b1, b2, b3⟩
    rcases hstR : alphaStepR (2 ^ (n - 2)) b0 b1 b2 b3 with ⟨a0, a1, a2, a3⟩
    rw [hstL] at hα; dsimp only at hα; rw [hstR] at hα; dsimp only at hα
    have hM2 : 2 ^ (n - 1 - 2) = 2 ^ (n - 2) / 2 := by
      have := two_pow_pred_mul (n - 2) (by omega); rw [show n - 1 - 2 = n - 2 - 1 by omega]; omega
    have hH2 : 2 ^ (r - 1 - 1) = 2 ^ (r - 1) / 2 := by have := two_pow_pred_mul (r - 1) (by omega); omega
    have hMev : 2 ^ (n - 2) % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
    have hHev : 2 ^ (r - 1) % 2 = 0 := by have := two_pow_pred_mul (r - 1) (by omega); omega
    have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
    have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := two_pow_pred_mul (n - 1) (by omega)
    have hr1 : 1 ≤ r - 1 := by omega
    have hrn1 : r - 1 < n - 1 := by omega
    have hr3 : 3 ≤ r := by omega
    have hrn0 : r < n := by omega
    have hn4 : 4 ≤ n := by omega
    have har := split_after_alpha (2 ^ (n - 2)) (2 ^ (r - 1)) a0 a1 a2 a3 hMev hHev
      hα.2.1.1 hα.2.1.2.1 hα.2.1.2.2.1 hα.2.1.2.2.2.1 hα.2.1.2.2.2.2.1 hα.2.1.2.2.2.2.2.1
      hα.2.1.2.2.2.2.2.2.1 hα.2.1.2.2.2.2.2.2.2.1 hα.2.1.2.2.2.2.2.2.2.2
    dsimp only at har
    let u0 := (a0 + 1) / 2; let u1 := (a1 + 1) / 2; let u2 := (a2 + 1) / 2; let u3 := (a3 + 1) / 2
    let w0 := a0 / 2; let w1 := a1 / 2; let w2 := a2 / 2; let w3 := a3 / 2
    have hε0b : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg => ⟨Nat.lt_trans (hε0_g g hg).1 (hε0_g g hg).2, (hε0_g g hg).2⟩
    have hε1b : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg => ⟨Nat.lt_trans (hε1_g g hg).1 (hε1_g g hg).2, (hε1_g g hg).2⟩
    have hqU := quadZeros_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1
      (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hM2]; exact Nat.le_trans har.1.2.2.1 har.1.2.2.2.1)
      (by rw [hM2]; exact Nat.le_trans har.1.2.1 (Nat.le_trans har.1.2.2.1 har.1.2.2.2.1))
      (by rw [hM2]; exact Nat.le_trans har.1.1 (Nat.le_trans har.1.2.1 (Nat.le_trans har.1.2.2.1 har.1.2.2.2.1)))
    have hqV := quadZeros_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1
      (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hM2]; exact Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1)
      (by rw [hM2]; exact Nat.le_trans har.2.1.2.1 (Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1))
      (by rw [hM2]; exact Nat.le_trans har.2.1.1 (Nat.le_trans har.2.1.2.1 (Nat.le_trans har.2.1.2.2.1 har.2.1.2.2.2.1)))
    have hsU : IsSorted (2 ^ (n - 1)) (applyCEs ε0 (quadInit (r - 1) u0 u1 u2 u3)) := by
      refine hε0_s _ (sorted_of_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1 hrn1 har.1.1 har.1.2.1 har.1.2.2.1
          (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hH2]; exact har.1.2.2.2.2.1)).1
        (sorted_of_quadInit (n - 1) (r - 1) u0 u1 u2 u3 hr1 hrn1 har.1.1 har.1.2.1 har.1.2.2.1
          (by rw [hM2]; exact har.1.2.2.2.1) (by rw [hH2]; exact har.1.2.2.2.2.1)).2 ?_
      cases useL with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; unfold F2CondN quadOnes
                 rw [hqU.1, hqU.2.1, hqU.2.2.1, hqU.2.2.2, hM2]; exact ⟨har.1.2.2.2.2.2.1, har.1.2.2.2.2.2.2⟩
      | true => simp only [↓reduceIte]; unfold F2CondL F2CondN quadOnes
                have hLa := hα.2.2.1 (by have := hL rfl; exact ⟨this.2.1, this.2.2⟩)
                have hLu := har.2.2.2.1 hLa
                rw [hqU.1, hqU.2.1, hqU.2.2.1, hqU.2.2.2, hM2]
                exact ⟨⟨har.1.2.2.2.2.2.1, har.1.2.2.2.2.2.2⟩, hLu.1, hLu.2.1⟩
    have hsV : IsSorted (2 ^ (n - 1)) (applyCEs ε1 (quadInit (r - 1) w0 w1 w2 w3)) := by
      refine hε1_s _ (sorted_of_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1 hrn1 har.2.1.1 har.2.1.2.1 har.2.1.2.2.1
          (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hH2]; exact har.2.1.2.2.2.2.1)).1
        (sorted_of_quadInit (n - 1) (r - 1) w0 w1 w2 w3 hr1 hrn1 har.2.1.1 har.2.1.2.1 har.2.1.2.2.1
          (by rw [hM2]; exact har.2.1.2.2.2.1) (by rw [hH2]; exact har.2.1.2.2.2.2.1)).2 ?_
      cases useH with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; unfold F2CondN quadOnes
                 rw [hqV.1, hqV.2.1, hqV.2.2.1, hqV.2.2.2, hM2]; exact ⟨har.2.1.2.2.2.2.2.1, har.2.1.2.2.2.2.2.2⟩
      | true => simp only [↓reduceIte]; unfold F2CondH F2CondN quadOnes
                have hHa := hα.2.2.2 (by have := hH rfl; exact ⟨this.2.1, this.2.2⟩)
                have hHw := har.2.2.2.2 hHa
                rw [hqV.1, hqV.2.1, hqV.2.2.1, hqV.2.2.2, hM2]
                exact ⟨⟨har.2.1.2.2.2.2.2.1, har.2.1.2.2.2.2.2.2⟩, hHw.1, hHw.2.1⟩
    have hczU : countZeros (2 ^ (n - 1)) (applyCEs ε0 (quadInit (r - 1) u0 u1 u2 u3)) = u0 + u1 + u2 + u3 := by
      rw [countZeros_applyCEs (2 ^ (n - 1)) ε0 hε0b, countZeros_eq_sum_quadZeros (n - 1) (r - 1) hr1 hrn1,
          hqU.1, hqU.2.1, hqU.2.2.1, hqU.2.2.2]
    have hczV : countZeros (2 ^ (n - 1)) (applyCEs ε1 (quadInit (r - 1) w0 w1 w2 w3)) = w0 + w1 + w2 + w3 := by
      rw [countZeros_applyCEs (2 ^ (n - 1)) ε1 hε1b, countZeros_eq_sum_quadZeros (n - 1) (r - 1) hr1 hrn1,
          hqV.1, hqV.2.1, hqV.2.2.1, hqV.2.2.2]
    have hstep := applyCEs_i0_i1_quadInit n r a0 a1 a2 a3 hr3 hrn0 ε0 ε1 hε0b hε1b
    have hsort := interleave_UV_deleteDelta n k l (u0 + u1 + u2 + u3) (w0 + w1 + w2 + w3) hn4 hk hl
      ⟨har.2.2.1.1, har.2.2.1.2.1, by rw [← h2m]; exact har.2.2.1.2.2.1, har.2.2.1.2.2.2.1,
       fun h => har.2.2.1.2.2.2.2.1 (by rw [h4]; exact h), har.2.2.1.2.2.2.2.2.1,
       fun h => har.2.2.1.2.2.2.2.2.2 (by rw [h4]; exact h)⟩
      (fun hk6 => by
        have huL : useL = true := by cases useL with | false => simp [k] at hk6 | true => rfl
        exact (har.2.2.2.1 (hα.2.2.1 (by have := hL huL; exact ⟨this.2.1, this.2.2⟩))).2.2)
      (fun hl6 h6 => by
        have huH : useH = true := by cases useH with | false => simp [l] at hl6 | true => rfl
        exact (har.2.2.2.2 (hα.2.2.2 (by have := hH huH; exact ⟨this.2.1, this.2.2⟩))).2.2 (by rw [h4]; exact h6))
      (applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit r a0 a1 a2 a3))
      (fun x hx => by rw [hstep.1 x hx, isSorted_iff_decide_countZeros (2 ^ (n - 1)) _ hsU x hx, hczU])
      (fun x hx => by rw [hstep.2 x hx, isSorted_iff_decide_countZeros (2 ^ (n - 1)) _ hsV x hx, hczV])
    have hfb : ∀ g ∈ alphaNet n r ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
        g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => ⟨Nat.lt_trans (hvalid g hg).1 (hvalid g hg).2, (hvalid g hg).2⟩
    have hrest_b : ∀ g ∈ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
        g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => hfb g (by
      simp only [List.mem_append] at hg ⊢
      rcases hg with (h | h) | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h); exact Or.inr h)
    have hcongr1 := applyCEs_congr (2 ^ n) _ z (quadInit r z0 z1 z2 z3) hfb hcan.2.2.2.2.2
    have hcongr2 := applyCEs_congr (2 ^ n) _ (applyCEs (alphaNet n r) (quadInit r z0 z1 z2 z3)) (quadInit r a0 a1 a2 a3) hrest_b hα.1
    have hassoc : alphaNet n r ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n) =
        alphaNet n r ++ (substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n)) := by simp [List.append_assoc]
    intro i j hij hj hi
    rw [hcongr1 i (Nat.lt_of_le_of_lt hij hj), hassoc, applyCEs_append, hcongr2 i (Nat.lt_of_le_of_lt hij hj), applyCEs_append] at hi
    rw [hcongr1 j hj, hassoc, applyCEs_append, hcongr2 j hj, applyCEs_append]
    exact hsort i j hij hj hi

/-! #### Construction 6 (`r = 3, n ≥ 5`) via `deltaFull12_s3_quadInit2` & Duality -/

private theorem alpha2_deleteDelta_equiv (n k l : Nat) (hn : 4 ≤ n) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6) (v : Nat → Bool) :
    applyCEs (alphaNet n 2 ++ deleteNet (2 ^ n) k l (deltaNet n)) v =
      applyCEs (deltaS1Band 0 (2 ^ (n - 2) - 1) ++ deltaS2Band 0 (2 ^ (n - 2) - 1) ++
        deltaS3Band (if k = 6 then 3 else 2) (2 ^ (n - 1) - (if l = 6 then 4 else 3)) ++
        [(3, 4), (2 ^ n - 5, 2 ^ n - 4)]) v := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  let M := 2 ^ (n - 2); let lo3 := if k = 6 then 3 else 2; let hi3 := 2 ^ (n - 1) - (if l = 6 then 4 else 3)
  have hs1_eq : applyCEs ([(2, 4), (2 ^ n - 6, 2 ^ n - 4)] ++ deltaS1Band 1 (M - 2)) =
      applyCEs (deltaS1Band 0 (M - 1)) := by
    funext u w
    have hdisj1 : DisjointLayer ([(2, 4), (2 ^ n - 6, 2 ^ n - 4)] ++ deltaS1Band 1 (M - 2)) := by
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (rfl | rfl) | h; omega; omega
        rcases List.mem_map.mp h with ⟨m, _, rfl⟩; omega
      · rw [List.cons_append, List.cons_append, List.nil_append, List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun g hg => ?_, fun g hg => ?_, (deltaS1Band_disjoint 1 (M - 2)).2⟩
        · rcases List.mem_cons.mp hg with rfl | h
          · exact ⟨by omega, by omega, by omega, by omega⟩
          · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; exact ⟨by omega, by omega, by omega, by omega⟩
        · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; exact ⟨by omega, by omega, by omega, by omega⟩
    refine applyCEs_disjoint_eq _ _ hdisj1 (deltaS1Band_disjoint 0 (M - 1)) (fun g => ⟨fun hg => ?_, fun hg => ?_⟩) u w
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl) | h
      · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · exact List.mem_map.mpr ⟨M - 2, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨1 + m, List.mem_range.mpr (by omega), by ext <;> omega⟩
    · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hme : m = M - 2
        · subst hme; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact Prod.ext (by omega) (by omega)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          right; exact List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by ext <;> omega⟩
  have hs2_eq : applyCEs ([(3, 5), (2 ^ n - 5, 2 ^ n - 3)] ++ deltaS2Band 1 (M - 2)) =
      applyCEs (deltaS2Band 0 (M - 1)) := by
    funext u w
    have hdisj2 : DisjointLayer ([(3, 5), (2 ^ n - 5, 2 ^ n - 3)] ++ deltaS2Band 1 (M - 2)) := by
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (rfl | rfl) | h; omega; omega
        rcases List.mem_map.mp h with ⟨m, _, rfl⟩; omega
      · rw [List.cons_append, List.cons_append, List.nil_append, List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun g hg => ?_, fun g hg => ?_, (deltaS2Band_disjoint 1 (M - 2)).2⟩
        · rcases List.mem_cons.mp hg with rfl | h
          · exact ⟨by omega, by omega, by omega, by omega⟩
          · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; exact ⟨by omega, by omega, by omega, by omega⟩
        · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; exact ⟨by omega, by omega, by omega, by omega⟩
    refine applyCEs_disjoint_eq _ _ hdisj2 (deltaS2Band_disjoint 0 (M - 1)) (fun g => ⟨fun hg => ?_, fun hg => ?_⟩) u w
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl) | h
      · exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · exact List.mem_map.mpr ⟨M - 2, List.mem_range.mpr (by omega), by ext <;> omega⟩
      · rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨1 + m, List.mem_range.mpr (by omega), by ext <;> omega⟩
    · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hme : m = M - 2
        · subst hme; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          left; right; exact Prod.ext (by omega) (by omega)
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          right; exact List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), by ext <;> omega⟩
  rw [deleteNet_delta_eq n k l hn hk hl]
  have hα2 : alphaNet n 2 = [(2, 4), (3, 5)] ++ [(3, 4)] ++ [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)] ++ [(2 ^ n - 5, 2 ^ n - 4)] := by
    unfold alphaNet; simp [show (2 : Nat) ^ 2 = 4 by decide, Nat.sub_sub]
  rw [hα2]
  have hc1 := applyCEs_comm_disjoint [(3, 4)] [(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)]
    (fun g1 h1 g2 h2 => by simp at h1 h2; subst h1; rcases h2 with rfl | rfl <;> omega)
  have hc2 := applyCEs_comm_disjoint [(3, 4), (2 ^ n - 5, 2 ^ n - 4)]
    (deltaS1Band 1 (M - 2) ++ deltaS2Band 1 (M - 2) ++ deltaS3Band lo3 hi3)
    (fun g1 h1 g2 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with (h | h) | h <;>
        (rcases List.mem_map.mp h with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
         rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [lo3, hi3] at * <;> omega))
  have hc4 := applyCEs_comm_disjoint [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (deltaS1Band 1 (M - 2))
    (fun g1 h1 g2 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases List.mem_map.mp h2 with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      rcases h1 with rfl | rfl <;> omega)
  simp only [List.append_assoc, applyCEs_append] at hc1 hc2 hc4 ⊢
  rw [hc1, ← applyCEs_append [(3, 4)] [(2 ^ n - 5, 2 ^ n - 4)],
      show ([(3, 4)] ++ [(2 ^ n - 5, 2 ^ n - 4)]) = [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] by rfl]
  have hrw2 : ∀ u, applyCEs (deltaS3Band lo3 hi3) (applyCEs (deltaS2Band 1 (M - 2)) (applyCEs (deltaS1Band 1 (M - 2))
      (applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] u))) =
      applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] (applyCEs (deltaS3Band lo3 hi3) (applyCEs (deltaS2Band 1 (M - 2)) (applyCEs (deltaS1Band 1 (M - 2)) u))) := fun u => by
    simpa only [applyCEs_append] using hc2 u
  rw [hrw2]
  have hpref : applyCEs ([(2 ^ n - 6, 2 ^ n - 4), (2 ^ n - 5, 2 ^ n - 3)]) (applyCEs [(2, 4), (3, 5)] v) =
      applyCEs [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (applyCEs [(2, 4), (2 ^ n - 6, 2 ^ n - 4)] v) := by
    simp only [applyCEs]; rw [applyCE_comm 3 5 (2 ^ n - 6) (2 ^ n - 4) (by omega) (by omega) (by omega) (by omega)]
  rw [hpref]
  have hmid : applyCEs (deltaS1Band 1 (M - 2)) (applyCEs [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (applyCEs [(2, 4), (2 ^ n - 6, 2 ^ n - 4)] v)) =
      applyCEs [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (applyCEs (deltaS1Band 0 (M - 1)) v) := by
    rw [hc4 (applyCEs [(2, 4), (2 ^ n - 6, 2 ^ n - 4)] v), ← applyCEs_append [(2, 4), (2 ^ n - 6, 2 ^ n - 4)] (deltaS1Band 1 (M - 2)), hs1_eq]
  rw [hmid, ← applyCEs_append [(3, 5), (2 ^ n - 5, 2 ^ n - 3)] (deltaS2Band 1 (M - 2)), hs2_eq]

private theorem alpha2_deleteDelta_spec (n k l y0 y1 y2 y3 : Nat) (hn : 4 ≤ n)
    (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6)
    (h32 : y3 ≤ y2) (h21 : y2 ≤ y1) (h10 : y1 ≤ y0) (h0M : y0 ≤ 2 ^ (n - 2)) (hspan : y0 ≤ y3 + 2)
    (h9 : y0 ≤ y1 + y2 + 1) (h10b : 2 ^ (n - 2) - y3 ≤ (2 ^ (n - 2) - y1) + (2 ^ (n - 2) - y2) + 1)
    (hL : k = 6 → (y3 = 0 → y1 + y2 ≤ y0 + 1) ∧ (1 < y3 → y0 ≤ y1 + y2))
    (hH : l = 6 → (2 ^ (n - 2) - y0 = 0 → (2 ^ (n - 2) - y1) + (2 ^ (n - 2) - y2) ≤ (2 ^ (n - 2) - y3) + 1) ∧
                  (1 < 2 ^ (n - 2) - y0 → 2 ^ (n - 2) - y3 ≤ (2 ^ (n - 2) - y1) + (2 ^ (n - 2) - y2))) :
    ∀ w, w < 2 ^ n →
      applyCEs (alphaNet n 2 ++ deleteNet (2 ^ n) k l (deltaNet n)) (quadInit 2 y0 y1 y2 y3) w =
        if k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1 then
          if w = 5 then true else if w = 6 then false else decide (6 ≤ w)
        else if l = 6 ∧ y0 = 2 ^ (n - 2) - 1 ∧ y1 = 2 ^ (n - 2) - 1 ∧ y2 = 2 ^ (n - 2) - 1 ∧ y3 = 2 ^ (n - 2) - 3 then
          if w = 2 ^ n - 7 then true else if w = 2 ^ n - 6 then false else decide (2 ^ n - 6 ≤ w)
        else decide (y0 + y1 + y2 + y3 ≤ w) := by
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  have hM : 4 ≤ 2 ^ (n - 2) := by calc 4 = 2 ^ 2 := by decide
                                     _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  let lo3 := if k = 6 then 3 else 2; let hi3 := 2 ^ (n - 1) - (if l = 6 then 4 else 3)
  have hlo3_le : lo3 ≤ hi3 := by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [lo3, hi3] <;> omega
  have hhi3_le : 2 * hi3 + 1 ≤ 2 ^ n := by rcases hl with rfl | rfl <;> simp [hi3] <;> omega
  have hbase := deltaFull12_s3_quadInit2 n lo3 hi3 y0 y1 y2 y3 (by omega) hlo3_le hhi3_le h32 h21 h10 h0M hspan
  let u := applyCEs (deltaS1Band 0 (2 ^ (n - 2) - 1) ++ deltaS2Band 0 (2 ^ (n - 2) - 1) ++ deltaS3Band lo3 hi3)
    (quadInit 2 y0 y1 y2 y3)
  intro w hw
  rw [alpha2_deleteDelta_equiv n k l hn hk hl, applyCEs_append]
  change applyCEs [(3, 4), (2 ^ n - 5, 2 ^ n - 4)] u w = _
  have hB_cases : ¬ (y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3)) ∨
      (y0 + y2 = y1 + y3 + 2 ∧ y1 + y3 = 1) ∨
      (y0 + y2 = y1 + y3 + 2 ∧ y1 + y3 = 2 ^ (n - 1) - 3) ∨
      (k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1) ∨
      (l = 6 ∧ y0 = 2 ^ (n - 2) - 1 ∧ y1 = 2 ^ (n - 2) - 1 ∧ y2 = 2 ^ (n - 2) - 1 ∧ y3 = 2 ^ (n - 2) - 3) := by
    clear hbase u w hw
    by_cases h : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3)
    · right; rcases h with ⟨hAB, hnot⟩
      by_cases hlo : y1 + y3 < lo3
      · have hne0 : y1 + y3 ≠ 0 := by omega
        by_cases h1 : y1 + y3 = 1
        · exact Or.inl ⟨hAB, h1⟩
        · have hk6 : k = 6 := by rcases hk with rfl | rfl; simp [lo3] at hlo; omega; rfl
          have hB2 : y1 + y3 = 2 := by simp [lo3, hk6] at hlo; omega
          have hL6 := hL hk6
          have hy3 : y3 ≠ 0 := fun h0 => by have := hL6.1 h0; omega
          clear hL hH hL6 h10b hnot hlo hlo3_le hhi3_le
          exact Or.inr (Or.inr (Or.inl ⟨hk6, by omega, by omega, by omega, by omega⟩))
      · have hhi : hi3 ≤ y1 + y3 := Nat.le_of_not_lt fun hlt => hnot ⟨Nat.le_of_not_lt hlo, hlt⟩
        have hnehi : y1 + y3 ≠ 2 ^ (n - 1) - 2 := by clear hL hH h9 hnot hlo hhi hlo3_le hhi3_le hk hl; omega
        by_cases h1 : y1 + y3 = 2 ^ (n - 1) - 3
        · exact Or.inr (Or.inl ⟨hAB, h1⟩)
        · have hl6 : l = 6 := by
            rcases hl with rfl | rfl
            · simp only [hi3, show (4 : Nat) ≠ 6 by decide, ↓reduceIte] at hhi
              clear hL hH h9 h10b hnot hlo hlo3_le hhi3_le hk; omega
            · rfl
          have hBhi : y1 + y3 = 2 ^ (n - 1) - 4 := by
            simp only [hi3, hl6, ↓reduceIte] at hhi
            clear hL hH h9 h10b hnot hlo hlo3_le hhi3_le hk hl; omega
          have hH6 := hH hl6
          have hy0 : 2 ^ (n - 2) - y0 ≠ 0 := fun h0 => by have := hH6.1 h0; clear hL hH hH6 h9 hnot hhi hlo hlo3_le hhi3_le hk hl; omega
          clear hL hH hH6 h9 hnot hhi hlo hlo3_le hhi3_le hk hl
          exact Or.inr (Or.inr (Or.inr ⟨hl6, by omega, by omega, by omega, by omega⟩))
    · exact Or.inl h
  clear hL hH h9 h10b hspan h32 h21 h10 h0M
  have hN16 : 16 ≤ 2 ^ n := by omega
  rcases hB_cases with hno | ⟨hAB, hB1⟩ | ⟨hAB, hBhi⟩ | hexL | hexH
  · have hno1 : ¬ (k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1) := fun ⟨hk6, h0, h1, h2', h3⟩ =>
      hno ⟨by omega, fun ⟨hlo', _⟩ => by simp only [lo3, hk6, ↓reduceIte] at hlo'; omega⟩
    have hno2 : ¬ (l = 6 ∧ y0 = 2 ^ (n - 2) - 1 ∧ y1 = 2 ^ (n - 2) - 1 ∧ y2 = 2 ^ (n - 2) - 1 ∧ y3 = 2 ^ (n - 2) - 3) :=
      fun ⟨hl6, h0, h1, h2', h3⟩ => hno ⟨by omega, fun ⟨_, hhi'⟩ => by simp only [hi3, hl6, ↓reduceIte] at hhi'; omega⟩
    simp only [hno1, hno2, ↓reduceIte]
    have hu : ∀ x, x < 2 ^ n → u x = decide (y0 + y1 + y2 + y3 ≤ x) := fun x hx => by
      dsimp only [u]; rw [hbase x hx]; simp only [eq_false hno, ↓reduceIte]
    clear hbase hlo3_le hhi3_le hno hno1 hno2 hk hl
    have hsort : IsSorted (2 ^ n) u := fun i j hij hj hi => by rw [hu i (Nat.lt_of_le_of_lt hij hj)] at hi; rw [hu j hj]; simp only [decide_eq_true_eq] at hi ⊢; omega
    rw [applyCEs_sorted_id (2 ^ n) _ (fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> omega) u hsort, hu w hw]
  · have hno1 : ¬ (k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1) := fun ⟨_, _, h1, _, h3⟩ => by omega
    have hno2 : ¬ (l = 6 ∧ y0 = 2 ^ (n - 2) - 1 ∧ y1 = 2 ^ (n - 2) - 1 ∧ y2 = 2 ^ (n - 2) - 1 ∧ y3 = 2 ^ (n - 2) - 3) :=
      fun ⟨_, _, h1, _, h3⟩ => by omega
    simp only [hno1, hno2, ↓reduceIte]
    have hnot : ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) := fun ⟨h1, _⟩ => by rcases hk with rfl | rfl <;> simp [lo3] at h1 <;> omega
    have hcond : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) := ⟨hAB, hnot⟩
    have hu : ∀ x, x < 2 ^ n → u x = if x = 3 then true else if x = 4 then false else decide (4 ≤ x) := fun x hx => by
      dsimp only [u]; rw [hbase x hx]
      simp only [eq_true hcond, ↓reduceIte, show 2 * (y1 + y3) + 1 = 3 by omega,
                 show 2 * (y1 + y3) + 2 = 4 by omega, show y0 + y1 + y2 + y3 = 4 by omega]
    clear hbase hlo3_le hhi3_le hnot hcond hno1 hno2 hk hl
    have h34 : ∀ x, x < 2 ^ n → applyCE 3 4 u x = decide (4 ≤ x) := fun x hx => by
      unfold applyCE; by_cases h3 : x = 3
      · subst h3; simp [hu 3 (by omega), hu 4 (by omega)]
      · by_cases h4' : x = 4
        · subst h4'; simp [hu 3 (by omega), hu 4 (by omega)]
        · simp only [h3, h4', ↓reduceIte, hu x hx]
    simp only [applyCEs]; rw [applyCE_noop (2 ^ n - 5) (2 ^ n - 4) _ (fun h => by
      rw [h34 _ (by omega)] at h; rw [h34 _ (by omega)]; simp only [decide_eq_true_eq] at h ⊢; omega), h34 w hw]
    exact decide_eq_decide.mpr (by omega)
  · have hno1 : ¬ (k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1) := fun ⟨_, _, h1, _, h3⟩ => by omega
    have hno2 : ¬ (l = 6 ∧ y0 = 2 ^ (n - 2) - 1 ∧ y1 = 2 ^ (n - 2) - 1 ∧ y2 = 2 ^ (n - 2) - 1 ∧ y3 = 2 ^ (n - 2) - 3) :=
      fun ⟨_, _, h1, _, h3⟩ => by omega
    simp only [hno1, hno2, ↓reduceIte]
    have hnot : ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) := fun ⟨_, h2'⟩ => by rcases hl with rfl | rfl <;> simp [hi3] at h2' <;> omega
    have hcond : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) := ⟨hAB, hnot⟩
    have hu : ∀ x, x < 2 ^ n → u x = if x = 2 ^ n - 5 then true else if x = 2 ^ n - 4 then false else decide (2 ^ n - 4 ≤ x) :=
      fun x hx => by dsimp only [u]; rw [hbase x hx]
                     simp only [eq_true hcond, ↓reduceIte, show 2 * (y1 + y3) + 1 = 2 ^ n - 5 by omega,
                       show 2 * (y1 + y3) + 2 = 2 ^ n - 4 by omega, show y0 + y1 + y2 + y3 = 2 ^ n - 4 by omega]
    clear hbase hlo3_le hhi3_le hnot hcond hno1 hno2 hk hl
    simp only [applyCEs]
    rw [applyCE_noop 3 4 u (fun h => by
      rw [hu 3 (by omega)] at h; rw [hu 4 (by omega)]
      simp only [show (3 : Nat) ≠ 2 ^ n - 5 by omega, show (3 : Nat) ≠ 2 ^ n - 4 by omega,
        show (4 : Nat) ≠ 2 ^ n - 5 by omega, show (4 : Nat) ≠ 2 ^ n - 4 by omega, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega)]
    unfold applyCE
    by_cases h1 : w = 2 ^ n - 5
    · subst h1; simp only [↓reduceIte, hu (2 ^ n - 5) (by omega), hu (2 ^ n - 4) (by omega), show 2 ^ n - 4 ≠ 2 ^ n - 5 by omega, Bool.and_false]
      exact (decide_eq_false (by omega)).symm
    · by_cases h2' : w = 2 ^ n - 4
      · subst h2'; simp only [h1, ↓reduceIte, hu (2 ^ n - 5) (by omega), hu (2 ^ n - 4) (by omega), Bool.true_or]
        exact (decide_eq_true (by omega)).symm
      · simp only [h1, h2', ↓reduceIte, hu w hw]; exact decide_eq_decide.mpr (by omega)
  · simp only [eq_true hexL, ↓reduceIte]
    have hu : ∀ x, x < 2 ^ n → u x = if x = 5 then true else if x = 6 then false else decide (6 ≤ x) := fun x hx => by
      dsimp only [u]; rw [hbase x hx]; rcases hexL with ⟨hk6, h0, h1, h2', h3⟩
      have hcond : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) :=
        ⟨by omega, fun ⟨h1', _⟩ => by simp only [lo3, hk6, ↓reduceIte] at h1'; omega⟩
      simp only [eq_true hcond, ↓reduceIte, show 2 * (y1 + y3) + 1 = 5 by omega, show 2 * (y1 + y3) + 2 = 6 by omega, show y0 + y1 + y2 + y3 = 6 by omega]
    clear hbase hlo3_le hhi3_le hexL hk hl
    rw [applyCEs_noop _ u (fun g hg h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [hu 3 (by omega)] at h; simp only [show (3:Nat) ≠ 5 by decide, show (3:Nat) ≠ 6 by decide, ↓reduceIte, decide_eq_true_eq] at h; omega
      · rw [hu (2 ^ n - 5) (by omega)] at h; rw [hu (2 ^ n - 4) (by omega)]
        simp only [show 2 ^ n - 5 ≠ 5 by omega, show 2 ^ n - 5 ≠ 6 by omega, show 2 ^ n - 4 ≠ 5 by omega, show 2 ^ n - 4 ≠ 6 by omega, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega), hu w hw]
  · have hno1 : ¬ (k = 6 ∧ y0 = 3 ∧ y1 = 1 ∧ y2 = 1 ∧ y3 = 1) := fun ⟨_, _, h1, _, _⟩ => by omega
    simp only [eq_false hno1, eq_true hexH, ↓reduceIte]
    have hu : ∀ x, x < 2 ^ n → u x = if x = 2 ^ n - 7 then true else if x = 2 ^ n - 6 then false else decide (2 ^ n - 6 ≤ x) := fun x hx => by
      dsimp only [u]; rw [hbase x hx]; rcases hexH with ⟨hl6, h0, h1, h2', h3⟩
      have hcond : y0 + y2 = y1 + y3 + 2 ∧ ¬ (lo3 ≤ y1 + y3 ∧ y1 + y3 < hi3) :=
        ⟨by omega, fun ⟨_, h2''⟩ => by simp only [hi3, hl6, ↓reduceIte] at h2''; omega⟩
      simp only [eq_true hcond, ↓reduceIte, show 2 * (y1 + y3) + 1 = 2 ^ n - 7 by omega, show 2 * (y1 + y3) + 2 = 2 ^ n - 6 by omega,
                 show y0 + y1 + y2 + y3 = 2 ^ n - 6 by omega]
    clear hbase hlo3_le hhi3_le hexH hno1 hk hl
    rw [applyCEs_noop _ u (fun g hg h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [hu 3 (by omega)] at h; simp only [show (3:Nat) ≠ 2 ^ n - 7 by omega, show (3:Nat) ≠ 2 ^ n - 6 by omega, ↓reduceIte, decide_eq_true_eq] at h; omega
      · rw [hu (2 ^ n - 5) (by omega)] at h; rw [hu (2 ^ n - 4) (by omega)]
        simp only [show 2 ^ n - 5 ≠ 2 ^ n - 7 by omega, show 2 ^ n - 5 ≠ 2 ^ n - 6 by omega,
          show 2 ^ n - 4 ≠ 2 ^ n - 7 by omega, show 2 ^ n - 4 ≠ 2 ^ n - 6 by omega, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega), hu w hw]

/-- Construction 6 repair: `deleteNet (2^n) k l (deltaNet n)` fixes the single low exception `(9↦1, 12↦0)` via `(10,12)` + `(9,10)`. -/
private theorem deleteDelta_sorts_exc_lo (n k l : Nat) (hn : 5 ≤ n) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6)
    (v : Nat → Bool) (hv : ∀ w, w < 2 ^ n → v w = if w = 9 then true else if w = 12 then false else decide (10 ≤ w)) :
    IsSorted (2 ^ n) (applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) v) := by
  have hN32 : 32 ≤ 2 ^ n := by calc 32 = 2 ^ 5 := by decide
                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  let v0 : Nat → Bool := fun w => if w = 9 then true else if w = 12 then false else decide (10 ≤ w)
  have hdb : ∀ g ∈ deleteNet (2 ^ n) k l (deltaNet n), g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg =>
    let h := deleteNet_valid_gates (2 ^ n) k l (deltaNet n) (deltaNet_valid_gates n (by omega)) g hg
    ⟨Nat.lt_trans h.1 h.2, h.2⟩
  have hcongr := applyCEs_congr (2 ^ n) _ v v0 hdb hv
  have hs1 : ∀ w, applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 w =
      if w = 9 then true else if w = 10 then false else decide (10 ≤ w) := fun w => by
    have hd := deltaS1Band_disjoint 1 (2 ^ (n - 2) - 2)
    have hmem : (10, 12) ∈ deltaS1Band 1 (2 ^ (n - 2) - 2) :=
      List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), by ext <;> omega⟩
    by_cases h10 : w = 10
    · subst h10; rw [(applyCEs_disjoint_endpoints _ hd _ _ hmem v0).1]; simp [v0]
    · by_cases h12 : w = 12
      · subst h12; rw [(applyCEs_disjoint_endpoints _ hd _ _ hmem v0).2]; simp [v0]
      · have hfix : applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 w = v0 w := by
          by_cases hin : ∃ m, m < 2 ^ (n - 2) - 2 - 1 ∧ (w = 4 * (1 + m) + 2 ∨ w = 4 * (1 + m) + 4)
          · rcases hin with ⟨m, hm, hcase⟩
            have hm1 : m ≠ 1 := by omega
            have hgm : (4 * (1 + m) + 2, 4 * (1 + m) + 4) ∈ deltaS1Band 1 (2 ^ (n - 2) - 2) :=
              List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
            have hmono : v0 (4 * (1 + m) + 2) = true → v0 (4 * (1 + m) + 4) = true := fun h => by
              simp only [v0, show 4 * (1 + m) + 2 ≠ 9 by omega, show 4 * (1 + m) + 2 ≠ 12 by omega,
                         show 4 * (1 + m) + 4 ≠ 9 by omega, show 4 * (1 + m) + 4 ≠ 12 by omega, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega
            rcases hcase with rfl | rfl
            · rw [(applyCEs_disjoint_endpoints _ hd _ _ hgm v0).1]; cases h : v0 _ <;> simp [hmono, h]
            · rw [(applyCEs_disjoint_endpoints _ hd _ _ hgm v0).2]; cases h : v0 _ <;> simp [hmono, h]
          · exact applyCEs_untouched _ _ w fun g hg => by
              rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩
              exact ⟨fun h => hin ⟨m, List.mem_range.mp hm, Or.inl h.symm⟩, fun h => hin ⟨m, List.mem_range.mp hm, Or.inr h.symm⟩⟩
        rw [hfix]; simp [v0, h10, h12]
  have hs2 : applyCEs (deltaS2Band 1 (2 ^ (n - 2) - 2)) (applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0) =
      applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 := applyCEs_noop _ _ fun g hg h => by
    rcases List.mem_map.mp hg with ⟨m, _, rfl⟩; rw [hs1] at h; rw [hs1]
    simp only [show 4 * (1 + m) + 3 ≠ 9 by omega, show 4 * (1 + m) + 3 ≠ 10 by omega, ↓reduceIte, decide_eq_true_eq] at h
    by_cases hm0 : m = 0
    · omega
    · simp only [show 4 * (1 + m) + 5 ≠ 9 by omega, show 4 * (1 + m) + 5 ≠ 10 by omega, ↓reduceIte, decide_eq_true_eq]; omega
  let lo3 := if k = 6 then 3 else 2; let hi3 := 2 ^ (n - 1) - (if l = 6 then 4 else 3)
  have hs3 : ∀ w, applyCEs (deltaS3Band lo3 hi3) (applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0) w = decide (10 ≤ w) := fun w => by
    have hd := deltaS3Band_disjoint lo3 hi3
    have hmem : (9, 10) ∈ deltaS3Band lo3 hi3 := List.mem_map.mpr ⟨4 - lo3, List.mem_range.mpr (by
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [lo3, hi3] <;> omega), by
      rcases hk with rfl | rfl <;> ext <;> simp [lo3] <;> omega⟩
    by_cases h9 : w = 9
    · subst h9; rw [(applyCEs_disjoint_endpoints _ hd _ _ hmem _).1, hs1, hs1]; simp
    · by_cases h10 : w = 10
      · subst h10; rw [(applyCEs_disjoint_endpoints _ hd _ _ hmem _).2, hs1, hs1]; simp
      · have hfix : applyCEs (deltaS3Band lo3 hi3) (applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0) w =
            applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 w := by
          by_cases hin : ∃ u, u < hi3 - lo3 ∧ (w = 2 * (lo3 + u) + 1 ∨ w = 2 * (lo3 + u) + 2)
          · rcases hin with ⟨u, hu, hcase⟩
            have hne4 : lo3 + u ≠ 4 := by omega
            have hgm : (2 * (lo3 + u) + 1, 2 * (lo3 + u) + 2) ∈ deltaS3Band lo3 hi3 := List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
            have hmono : applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 (2 * (lo3 + u) + 1) = true →
                applyCEs (deltaS1Band 1 (2 ^ (n - 2) - 2)) v0 (2 * (lo3 + u) + 2) = true := fun h => by
              rw [hs1] at h; rw [hs1]
              simp only [show 2 * (lo3 + u) + 1 ≠ 9 by omega, show 2 * (lo3 + u) + 1 ≠ 10 by omega,
                         show 2 * (lo3 + u) + 2 ≠ 9 by omega, show 2 * (lo3 + u) + 2 ≠ 10 by omega, ↓reduceIte, decide_eq_true_eq] at h ⊢; omega
            rcases hcase with rfl | rfl
            · rw [(applyCEs_disjoint_endpoints _ hd _ _ hgm _).1]; cases h : applyCEs _ v0 _ <;> simp [hmono, h]
            · rw [(applyCEs_disjoint_endpoints _ hd _ _ hgm _).2]; cases h : applyCEs _ v0 _ <;> simp [hmono, h]
          · exact applyCEs_untouched _ _ w fun g hg => by
              rcases List.mem_map.mp hg with ⟨u, hu, rfl⟩
              exact ⟨fun h => hin ⟨u, List.mem_range.mp hu, Or.inl h.symm⟩, fun h => hin ⟨u, List.mem_range.mp hu, Or.inr h.symm⟩⟩
        rw [hfix, hs1]; simp [h9, h10]
  intro i j hij hj hi
  rw [hcongr i (by omega), deleteNet_delta_eq n k l (by omega) hk hl, applyCEs_append, applyCEs_append, hs2, hs3] at hi
  rw [hcongr j hj, deleteNet_delta_eq n k l (by omega) hk hl, applyCEs_append, applyCEs_append, hs2, hs3]
  simp only [decide_eq_true_eq] at hi ⊢; omega

/-- Dual repair `deleteDelta_sorts_exc_hi` in 15 lines from `deleteDelta_sorts_exc_lo` by bit-complement duality! -/
private theorem deleteDelta_sorts_exc_hi (n k l : Nat) (hn : 5 ≤ n) (hk : k = 4 ∨ k = 6) (hl : l = 4 ∨ l = 6)
    (v : Nat → Bool)
    (hv : ∀ w, w < 2 ^ n → v w = if w = 2 ^ n - 13 then true else if w = 2 ^ n - 10 then false else decide (2 ^ n - 10 ≤ w)) :
    IsSorted (2 ^ n) (applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) v) := by
  have hN32 : 32 ≤ 2 ^ n := by calc 32 = 2 ^ 5 := by decide
                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  let M := 2 ^ (n - 2)
  have hd_valid : ∀ a b, (a = 4 ∨ a = 6) → (b = 4 ∨ b = 6) →
      ∀ g ∈ deleteNet (2 ^ n) a b (deltaNet n), g.1 < g.2 ∧ g.2 < 2 ^ n := fun a b _ _ =>
    deleteNet_valid_gates (2 ^ n) a b (deltaNet n) (deltaNet_valid_gates n (by omega))
  -- Exact duality: `dualNet (2^n) (deleteNet (2^n) l k (deltaNet n))` has identical effect to `deleteNet (2^n) k l (deltaNet n)`!
  have hdual_eq : ∀ u w, applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) u w =
      applyCEs (dualNet (2 ^ n) (deleteNet (2 ^ n) l k (deltaNet n))) u w := by
    intro u w
    rw [deleteNet_delta_eq n k l (by omega) hk hl, deleteNet_delta_eq n l k (by omega) hl hk]
    have hdm : ∀ a b, dualNet (2 ^ n) (a ++ b) = dualNet (2 ^ n) a ++ dualNet (2 ^ n) b := fun _ _ => List.map_append
    rw [hdm, hdm, applyCEs_append, applyCEs_append, applyCEs_append, applyCEs_append]
    have hs12 : ∀ x, applyCEs (deltaS2Band 1 (M - 2)) (applyCEs (deltaS1Band 1 (M - 2)) x) =
        applyCEs (dualNet (2 ^ n) (deltaS2Band 1 (M - 2))) (applyCEs (dualNet (2 ^ n) (deltaS1Band 1 (M - 2))) x) := fun x => by
      have hcomm := applyCEs_comm_disjoint (deltaS1Band 1 (M - 2)) (deltaS2Band 1 (M - 2))
        (fun g1 h1 g2 h2 => by rcases List.mem_map.mp h1 with ⟨m1, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨m2, _, rfl⟩; omega) x
      simp only [applyCEs_append] at hcomm; rw [hcomm]
      have hd1 : DisjointLayer (dualNet (2 ^ n) (deltaS1Band 1 (M - 2))) := by
        refine ⟨fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega,
          by unfold dualNet deltaS1Band; rw [List.map_map]; exact (disjointLayer_range_map (M - 2 - 1)
            (fun m => (2 ^ n - 1 - (4 * (1 + m) + 4), 2 ^ n - 1 - (4 * (1 + m) + 2)))
            (fun m hm => by omega) (fun i j hij hj => ⟨by omega, by omega, by omega, by omega⟩)).2⟩
      have hd2 : DisjointLayer (dualNet (2 ^ n) (deltaS2Band 1 (M - 2))) := by
        refine ⟨fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm; omega,
          by unfold dualNet deltaS2Band; rw [List.map_map]; exact (disjointLayer_range_map (M - 2 - 1)
            (fun m => (2 ^ n - 1 - (4 * (1 + m) + 5), 2 ^ n - 1 - (4 * (1 + m) + 3)))
            (fun m hm => by omega) (fun i j hij hj => ⟨by omega, by omega, by omega, by omega⟩)).2⟩
      have heq1 : applyCEs (deltaS2Band 1 (M - 2)) x = applyCEs (dualNet (2 ^ n) (deltaS1Band 1 (M - 2))) x :=
        funext fun t => applyCEs_disjoint_eq _ _ (deltaS2Band_disjoint 1 (M - 2)) hd1 (fun g => ⟨fun hg => by
          rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
          exact List.mem_map.mpr ⟨(4 * (1 + (M - 4 - m)) + 2, 4 * (1 + (M - 4 - m)) + 4),
            List.mem_map.mpr ⟨M - 4 - m, List.mem_range.mpr (by omega), rfl⟩, by ext <;> omega⟩,
          fun hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
                       rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
                       exact List.mem_map.mpr ⟨M - 4 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩⟩) x t
      rw [heq1]
      exact funext fun t => applyCEs_disjoint_eq _ _ (deltaS1Band_disjoint 1 (M - 2)) hd2 (fun g => ⟨fun hg => by
        rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
        exact List.mem_map.mpr ⟨(4 * (1 + (M - 4 - m)) + 3, 4 * (1 + (M - 4 - m)) + 5),
          List.mem_map.mpr ⟨M - 4 - m, List.mem_range.mpr (by omega), rfl⟩, by ext <;> omega⟩,
        fun hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
                     rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
                     exact List.mem_map.mpr ⟨M - 4 - m, List.mem_range.mpr (by omega), by ext <;> omega⟩⟩) _ t
    rw [hs12 u]
    have hd3 : DisjointLayer (dualNet (2 ^ n) (deltaS3Band (if l = 6 then 3 else 2) (2 ^ (n - 1) - if k = 6 then 4 else 3))) := by
      refine ⟨fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
                             have := List.mem_range.mp hm; rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp at this ⊢ <;> omega,
        by unfold dualNet deltaS3Band; rw [List.map_map]; exact (disjointLayer_range_map _
          (fun m => (2 ^ n - 1 - (2 * ((if l = 6 then 3 else 2) + m) + 2), 2 ^ n - 1 - (2 * ((if l = 6 then 3 else 2) + m) + 1)))
          (fun m hm => by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp at hm ⊢ <;> omega)
          (fun i j hij hj => by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp at hj ⊢ <;> exact ⟨by omega, by omega, by omega, by omega⟩)).2⟩
    refine applyCEs_disjoint_eq _ _ (deltaS3Band_disjoint _ _) hd3 (fun g => ⟨fun hg => ?_, fun hg => ?_⟩) _ w
    · rcases List.mem_map.mp hg with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      let len := 2 ^ (n - 1) - (if l = 6 then 4 else 3) - (if k = 6 then 3 else 2)
      exact List.mem_map.mpr ⟨(2 * ((if l = 6 then 3 else 2) + (len - 1 - m)) + 1, 2 * ((if l = 6 then 3 else 2) + (len - 1 - m)) + 2),
        List.mem_map.mpr ⟨len - 1 - m, List.mem_range.mpr (by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [len] at this ⊢ <;> omega), rfl⟩,
        by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> ext <;> simp [len] at this ⊢ <;> omega⟩
    · unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; have := List.mem_range.mp hm
      let len := 2 ^ (n - 1) - (if k = 6 then 4 else 3) - (if l = 6 then 3 else 2)
      exact List.mem_map.mpr ⟨len - 1 - m, List.mem_range.mpr (by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [len] at this ⊢ <;> omega),
        by rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> ext <;> simp [len] at this ⊢ <;> omega⟩
  have hlo_sort := deleteDelta_sorts_exc_lo n l k hn hl hk (dualVec (2 ^ n) v) fun w hw => by
    unfold dualVec; rw [hv (2 ^ n - 1 - w) (by omega)]
    by_cases h9 : w = 9
    · subst h9; simp [show 2 ^ n - 1 - 9 = 2 ^ n - 10 by omega, show 2 ^ n - 10 ≠ 2 ^ n - 13 by omega]
    · by_cases h12 : w = 12
      · subst h12; simp [show 2 ^ n - 1 - 12 = 2 ^ n - 13 by omega]
      · simp only [h9, h12, ↓reduceIte, show 2 ^ n - 1 - w ≠ 2 ^ n - 13 by omega, show 2 ^ n - 1 - w ≠ 2 ^ n - 10 by omega]
        exact Bool.eq_iff_iff.mpr (by simp; omega)
  have hdu_sorted : IsSorted (2 ^ n) (dualVec (2 ^ n) (applyCEs (deleteNet (2 ^ n) l k (deltaNet n)) (dualVec (2 ^ n) v))) :=
    (isSorted_dual (2 ^ n) _).mpr hlo_sort
  intro i j hij hj hi
  have heq : ∀ x, x < 2 ^ n → applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) v x =
      dualVec (2 ^ n) (applyCEs (deleteNet (2 ^ n) l k (deltaNet n)) (dualVec (2 ^ n) v)) x := fun x hx => by
    rw [hdual_eq v x, ← applyCEs_dual (2 ^ n) _ (hd_valid l k hl hk) (dualVec (2 ^ n) v) x hx]
    exact applyCEs_congr (2 ^ n) _ v (dualVec (2 ^ n) (dualVec (2 ^ n) v))
      (fun g hg => by unfold dualNet at hg; rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩; have := hd_valid l k hl hk p hp; exact ⟨by omega, by omega⟩)
      (fun t ht => (dualVec_invol (2 ^ n) v t ht).symm) x hx
  rw [heq i (by omega)] at hi; rw [heq j hj]
  exact hdu_sorted i j hij hj hi

private theorem c6_excL_interleave (n : Nat) (hn : 5 ≤ n) (v2 : Nat → Bool)
    (hv0 : ∀ x, x < 2 ^ (n - 1) → v2 (i0Map x) = if x = 5 then true else if x = 6 then false else decide (6 ≤ x))
    (hv1 : ∀ x, x < 2 ^ (n - 1) → v2 (i1Map x) = decide (4 ≤ x)) :
    ∀ w, w < 2 ^ n → v2 w = if w = 9 then true else if w = 12 then false else decide (10 ≤ w) := by
  have h2 := two_pow_pred_mul n (by omega); have h4 := pow2_split_4 n (by omega)
  intro w hw
  by_cases hmod : (w % 4) / 2 = 0
  · let x := 2 * (w / 4) + w % 2
    have hwx : i0Map x = w := by unfold i0Map; omega
    have h1 : v2 w = v2 (i0Map x) := congrArg v2 hwx.symm
    rw [h1, hv0 x (by omega)]
    by_cases hx5 : x = 5
    · simp only [hx5, show w = 9 by omega, ↓reduceIte]
    · by_cases hx6 : x = 6
      · simp only [hx6, show (6 : Nat) ≠ 5 by decide, show w = 12 by omega, show (12 : Nat) ≠ 9 by decide, ↓reduceIte]
      · simp only [hx5, hx6, ↓reduceIte, show w ≠ 9 by omega, show w ≠ 12 by omega]; exact decide_eq_decide.mpr (by omega)
  · let x := 2 * (w / 4) + w % 2
    have hwx : i1Map x = w := by unfold i1Map; omega
    have h1 : v2 w = v2 (i1Map x) := congrArg v2 hwx.symm
    rw [h1, hv1 x (by omega)]
    simp only [show w ≠ 9 by omega, show w ≠ 12 by omega, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)

private theorem c6_excH_interleave (n : Nat) (hn : 5 ≤ n) (v2 : Nat → Bool)
    (hv0 : ∀ x, x < 2 ^ (n - 1) → v2 (i0Map x) = decide (2 ^ (n - 1) - 4 ≤ x))
    (hv1 : ∀ x, x < 2 ^ (n - 1) → v2 (i1Map x) = if x = 2 ^ (n - 1) - 7 then true else if x = 2 ^ (n - 1) - 6 then false else decide (2 ^ (n - 1) - 6 ≤ x)) :
    ∀ w, w < 2 ^ n → v2 w = if w = 2 ^ n - 13 then true else if w = 2 ^ n - 10 then false else decide (2 ^ n - 10 ≤ w) := by
  have h2 := two_pow_pred_mul n (by omega); have h4 := pow2_split_4 n (by omega)
  have hN32 : 32 ≤ 2 ^ n := by calc 32 = 2 ^ 5 := by decide
                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  intro w hw
  by_cases hmod : (w % 4) / 2 = 0
  · let x := 2 * (w / 4) + w % 2
    have hwx : i0Map x = w := by unfold i0Map; omega
    have h1 : v2 w = v2 (i0Map x) := congrArg v2 hwx.symm
    rw [h1, hv0 x (by omega)]
    simp only [show w ≠ 2 ^ n - 13 by omega, show w ≠ 2 ^ n - 10 by omega, ↓reduceIte]; exact decide_eq_decide.mpr (by omega)
  · let x := 2 * (w / 4) + w % 2
    have hwx : i1Map x = w := by unfold i1Map; omega
    have h1 : v2 w = v2 (i1Map x) := congrArg v2 hwx.symm
    rw [h1, hv1 x (by omega)]
    by_cases hx1 : x = 2 ^ (n - 1) - 7
    · simp only [hx1, show w = 2 ^ n - 13 by omega, ↓reduceIte]
    · by_cases hx2 : x = 2 ^ (n - 1) - 6
      · simp only [hx2, show 2 ^ (n - 1) - 6 ≠ 2 ^ (n - 1) - 7 by omega, show w = 2 ^ n - 10 by omega, show 2 ^ n - 10 ≠ 2 ^ n - 13 by omega, ↓reduceIte]
      · simp only [hx1, hx2, ↓reduceIte, show w ≠ 2 ^ n - 13 by omega, show w ≠ 2 ^ n - 10 by omega]; exact decide_eq_decide.mpr (by omega)

/-- **Van Voorhis (1974) Construction 6 (`r = 3`, `n ≥ 5`, Unified F2B/F2L/F2H/F2N):** -/
private theorem vanVoorhis_construction6_core (n : Nat) (hn : 5 ≤ n) (useL useH : Bool) :
    let k := if useL then 6 else 4; let l := if useH then 6 else 4
    let ε0 := alphaNet (n - 1) 2 ++ deleteNet (2 ^ (n - 1)) k 4 (deltaNet (n - 1))
    let ε1 := alphaNet (n - 1) 2 ++ deleteNet (2 ^ (n - 1)) 4 l (deltaNet (n - 1))
    let net := alphaNet n 3 ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n)
    (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ n) ∧
    net.length = 2 * 2 ^ n - 15 - (if useL then 2 else 0) - (if useH then 2 else 0) ∧
    (∀ z, IsQuadSorted n 3 z → IsCol2Sorted n 3 z → F2CondN n 3 z →
      (useL = true → F2CondL n 3 z) → (useH = true → F2CondH n 3 z) → IsSorted (2 ^ n) (applyCEs net z)) := by
  let k := if useL then 6 else 4; let l := if useH then 6 else 4
  have hk : k = 4 ∨ k = 6 := by cases useL <;> simp [k]
  have hl : l = 4 ∨ l = 6 := by cases useH <;> simp [l]
  have hN32 : 32 ≤ 2 ^ n := by calc 32 = 2 ^ 5 := by decide
                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h4 := pow2_split_4 n (by omega); have h2 := two_pow_pred_mul n (by omega)
  let ε0 := alphaNet (n - 1) 2 ++ deleteNet (2 ^ (n - 1)) k 4 (deltaNet (n - 1))
  let ε1 := alphaNet (n - 1) 2 ++ deleteNet (2 ^ (n - 1)) 4 l (deltaNet (n - 1))
  have hε_g : ∀ a b, (a = 4 ∨ a = 6) → (b = 4 ∨ b = 6) →
      ∀ g ∈ alphaNet (n - 1) 2 ++ deleteNet (2 ^ (n - 1)) a b (deltaNet (n - 1)), g.1 < g.2 ∧ g.2 < 2 ^ (n - 1) := by
    intro a b _ _ g hg; rcases List.mem_append.mp hg with h1 | h2'
    · unfold alphaNet at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · exact deleteNet_valid_gates (2 ^ (n - 1)) a b _ (deltaNet_valid_gates (n - 1) (by omega)) g h2'
  have hε0_g := hε_g k 4 hk (Or.inl rfl); have hε1_g := hε_g 4 l (Or.inl rfl) hl
  have hvalid : ∀ g ∈ alphaNet n 3 ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
      g.1 < g.2 ∧ g.2 < 2 ^ n := by
    intro g hg; simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    · exact alphaNet_valid_gates n 3 (by omega) (by omega) g h
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i0Map_strictMono _ _ (hε0_g p hp).1, i0Map_lt n _ (by omega) (hε0_g p hp).2⟩
    · rcases List.mem_map.mp h with ⟨p, hp, rfl⟩; exact ⟨i1Map_strictMono _ _ (hε1_g p hp).1, i1Map_lt n _ (by omega) (hε1_g p hp).2⟩
    · exact deleteNet_valid_gates (2 ^ n) k l (deltaNet n) (deltaNet_valid_gates n (by omega)) g h
  refine ⟨hvalid, ?_, fun z hQ hC hN hL hH => ?_⟩
  · cases useL <;> cases useH <;>
    (simp only [↓reduceIte, Bool.false_eq_true, List.length_append, alphaNet, List.length_cons, List.length_nil, substNet, List.length_map]
     rw [deleteNet_delta_length (n - 1) _ _ (by omega) (by simp) (by simp)]
     try rw [deleteNet_delta_length (n - 1) _ _ (by omega) (by simp) (by simp)]
     rw [deleteNet_delta_length n _ _ (by omega) (by simp) (by simp)]
     simp only [↓reduceIte, show (4 : Nat) ≠ 6 by decide]; omega)
  · have hcan := quadInit_of_sorted n 3 (by omega) (by omega) z hQ hC
    dsimp only at hcan; unfold F2CondN quadOnes at hN
    let z0 := quadZeros n 3 0 z; let z1 := quadZeros n 3 1 z; let z2 := quadZeros n 3 2 z; let z3 := quadZeros n 3 3 z
    have hα := applyCEs_alphaNet_quadInit n 3 z0 z1 z2 z3 (by omega) (by omega)
      hcan.1 hcan.2.1 hcan.2.2.1 hcan.2.2.2.1 hcan.2.2.2.2.1 hN.1 hN.2
    rcases hstL : alphaStepL z0 z1 z2 z3 with ⟨b0, b1, b2, b3⟩
    rcases hstR : alphaStepR (2 ^ (n - 2)) b0 b1 b2 b3 with ⟨a0, a1, a2, a3⟩
    rw [hstL] at hα; dsimp only at hα; rw [hstR] at hα; dsimp only at hα
    have hM2 : 2 ^ (n - 1 - 2) = 2 ^ (n - 2) / 2 := by
      have := two_pow_pred_mul (n - 2) (by omega); rw [show n - 1 - 2 = n - 2 - 1 by omega]; omega
    have hMev : 2 ^ (n - 2) % 2 = 0 := by have := two_pow_pred_mul (n - 2) (by omega); omega
    have h2m : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := two_pow_pred_mul (n - 1) (by omega)
    have hn1_4 : 4 ≤ n - 1 := by omega
    have hn4 : 4 ≤ n := by omega
    have h3lt : 3 < n := by omega
    have h4lt : 4 ≠ 6 := by decide
    have har := split_after_alpha (2 ^ (n - 2)) 4 a0 a1 a2 a3 hMev (by decide)
      hα.2.1.1 hα.2.1.2.1 hα.2.1.2.2.1 hα.2.1.2.2.2.1 (by simpa using hα.2.1.2.2.2.2.1) hα.2.1.2.2.2.2.2.1
      hα.2.1.2.2.2.2.2.2.1 hα.2.1.2.2.2.2.2.2.2.1 hα.2.1.2.2.2.2.2.2.2.2
    dsimp only at har
    let u0 := (a0 + 1) / 2; let u1 := (a1 + 1) / 2; let u2 := (a2 + 1) / 2; let u3 := (a3 + 1) / 2
    let w0 := a0 / 2; let w1 := a1 / 2; let w2 := a2 / 2; let w3 := a3 / 2
    have hε0b : ∀ g ∈ ε0, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg => ⟨Nat.lt_trans (hε0_g g hg).1 (hε0_g g hg).2, (hε0_g g hg).2⟩
    have hε1b : ∀ g ∈ ε1, g.1 < 2 ^ (n - 1) ∧ g.2 < 2 ^ (n - 1) := fun g hg => ⟨Nat.lt_trans (hε1_g g hg).1 (hε1_g g hg).2, (hε1_g g hg).2⟩
    have hstep := applyCEs_i0_i1_quadInit n 3 a0 a1 a2 a3 (Nat.le_refl 3) h3lt ε0 ε1 hε0b hε1b
    have hspec0 := alpha2_deleteDelta_spec (n - 1) k 4 u0 u1 u2 u3 hn1_4 hk (Or.inl rfl)
      har.1.1 har.1.2.1 har.1.2.2.1 (by rw [hM2]; exact har.1.2.2.2.1) har.1.2.2.2.2.1
      har.1.2.2.2.2.2.1 (by rw [hM2]; exact har.1.2.2.2.2.2.2)
      (fun hk6 => by
        have huL : useL = true := by cases useL with | false => simp [k] at hk6 | true => rfl
        have hLu := har.2.2.2.1 (hα.2.2.1 (by have := hL huL; exact ⟨this.2.1, this.2.2⟩))
        exact ⟨hLu.1, hLu.2.1⟩) (fun h => absurd h h4lt)
    have hspec1 := alpha2_deleteDelta_spec (n - 1) 4 l w0 w1 w2 w3 hn1_4 (Or.inl rfl) hl
      har.2.1.1 har.2.1.2.1 har.2.1.2.2.1 (by rw [hM2]; exact har.2.1.2.2.2.1) har.2.1.2.2.2.2.1
      har.2.1.2.2.2.2.2.1 (by rw [hM2]; exact har.2.1.2.2.2.2.2.2)
      (fun h => absurd h h4lt) (fun hl6 => by
        have huH : useH = true := by cases useH with | false => simp [l] at hl6 | true => rfl
        have hHw := har.2.2.2.2 (hα.2.2.2 (by have := hH huH; exact ⟨this.2.1, this.2.2⟩))
        rw [hM2]; exact ⟨hHw.1, hHw.2.1⟩)
    let v2 := applyCEs (substNet i0Map ε0 ++ substNet i1Map ε1) (quadInit 3 a0 a1 a2 a3)
    have hv2_sorts : IsSorted (2 ^ n) (applyCEs (deleteNet (2 ^ n) k l (deltaNet n)) v2) := by
      by_cases hexcL : k = 6 ∧ u0 = 3 ∧ u1 = 1 ∧ u2 = 1 ∧ u3 = 1
      · have huL : useL = true := by cases useL with | false => simp [k] at hexcL | true => rfl
        have hLa := hα.2.2.1 (by have := hL huL; exact ⟨this.2.1, this.2.2⟩)
        have ha_ex : a0 = 5 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 1 := by
          have ha32 := hα.2.1.1; have ha21 := hα.2.1.2.1; have ha10 := hα.2.1.2.2.1
          have h9a := hα.2.1.2.2.2.2.2.1; have hno11 := hα.2.1.2.2.2.2.2.2.2.1; have h1lt := hLa.2
          clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hLa hstL hstR
          dsimp only [u0, u1, u2, u3] at hexcL
          have hno11' : a1 ≠ 1 ∨ a2 ≠ 1 := by by_cases h1 : a1 = 1; exact Or.inr fun h2 => hno11 ⟨h1, h2⟩; exact Or.inl h1
          have h1lt' : a3 ≤ 1 ∨ a0 ≤ a1 + a2 := by by_cases h1 : 1 < a3; exact Or.inr (h1lt h1); exact Or.inl (by omega)
          rcases hno11' with hno | hno <;> rcases h1lt' with h1 | h1 <;> omega
        have hw_ex : w0 = 2 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 0 := by
          clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hLa hstL hstR
          dsimp only [w0, w1, w2, w3]; omega
        have hnoR : ¬ (l = 6 ∧ w0 = 2 ^ (n - 1 - 2) - 1 ∧ w1 = 2 ^ (n - 1 - 2) - 1 ∧ w2 = 2 ^ (n - 1 - 2) - 1 ∧ w3 = 2 ^ (n - 1 - 2) - 3) := by
          clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hLa hstL hstR
          rw [hM2]; omega
        have hnoW : ¬ (4 = 6 ∧ w0 = 3 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1) := fun h => h4lt h.1
        refine deleteDelta_sorts_exc_lo n k l hn hk hl v2 (c6_excL_interleave n hn v2
          (fun x hx => by dsimp only [v2]; rw [hstep.1 x hx, hspec0 x hx]; simp only [eq_true hexcL, ↓reduceIte])
          (fun x hx => by dsimp only [v2]; rw [hstep.2 x hx, hspec1 x hx]; simp only [eq_false hnoW, eq_false hnoR, ↓reduceIte]
                          obtain ⟨hw0, hw1, hw2, hw3⟩ := hw_ex; exact decide_eq_decide.mpr (by clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hLa hstL hstR ha_ex hexcL hnoW hnoR; omega)))
      · by_cases hexcH : l = 6 ∧ w0 = 2 ^ (n - 1 - 2) - 1 ∧ w1 = 2 ^ (n - 1 - 2) - 1 ∧ w2 = 2 ^ (n - 1 - 2) - 1 ∧ w3 = 2 ^ (n - 1 - 2) - 3
        · have huH : useH = true := by cases useH with | false => simp [l] at hexcH | true => rfl
          have hHa := hα.2.2.2 (by have := hH huH; exact ⟨this.2.1, this.2.2⟩)
          have ha_ex : a0 = 2 ^ (n - 2) - 1 ∧ a1 = 2 ^ (n - 2) - 2 ∧ a2 = 2 ^ (n - 2) - 2 ∧ a3 = 2 ^ (n - 2) - 5 := by
            have ha32 := hα.2.1.1; have ha21 := hα.2.1.2.1; have ha10 := hα.2.1.2.2.1; have ha0M := hα.2.1.2.2.2.1
            have h10a := hα.2.1.2.2.2.2.2.2.1; have hnoR := hα.2.1.2.2.2.2.2.2.2.2; have h1lt := hHa.2
            have hM8 : 8 ≤ 2 ^ (n - 2) := by omega
            clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hHa hstL hstR hexcL
            rw [hM2] at hexcH; dsimp only [w0, w1, w2, w3] at hexcH
            clear hn hN32 h4 h2 hM2 h2m hn1_4 hn4 h3lt h4lt hk hl
            generalize 2 ^ (n - 2) = M at *
            have hnoR' : M - a1 ≠ 1 ∨ M - a2 ≠ 1 := by
              by_cases h1 : M - a1 = 1; exact Or.inr fun h2 => hnoR ⟨h1, h2⟩; exact Or.inl h1
            have h1lt' : M - a0 ≤ 1 ∨ M - a3 ≤ (M - a1) + (M - a2) := by
              by_cases h1 : 1 < M - a0; exact Or.inr (h1lt h1); exact Or.inl (by omega)
            rcases hnoR' with hno | hno <;> rcases h1lt' with h1 | h1 <;> omega
          have hu_ex : u0 = 2 ^ (n - 2) / 2 ∧ u1 = 2 ^ (n - 2) / 2 - 1 ∧ u2 = 2 ^ (n - 2) / 2 - 1 ∧ u3 = 2 ^ (n - 2) / 2 - 2 := by
            clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hHa hstL hstR hexcL
            dsimp only [u0, u1, u2, u3]; omega
          have hnoU : ¬ (4 = 6 ∧ u0 = 2 ^ (n - 1 - 2) - 1 ∧ u1 = 2 ^ (n - 1 - 2) - 1 ∧ u2 = 2 ^ (n - 1 - 2) - 1 ∧ u3 = 2 ^ (n - 1 - 2) - 3) :=
            fun h => h4lt h.1
          have hnoW : ¬ (4 = 6 ∧ w0 = 3 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1) := fun h => h4lt h.1
          refine deleteDelta_sorts_exc_hi n k l hn hk hl v2 (c6_excH_interleave n hn v2
            (fun x hx => by dsimp only [v2]; rw [hstep.1 x hx, hspec0 x hx]; simp only [eq_false hexcL, eq_false hnoU, ↓reduceIte]
                            obtain ⟨hu0, hu1, hu2, hu3⟩ := hu_ex; exact decide_eq_decide.mpr (by clear hspec0 hspec1 hstep hε0_g hε1_g hε0b hε1b hvalid hcan hα har hN hL hH hHa hstL hstR ha_ex hexcL hexcH hnoU hnoW; omega))
            (fun x hx => by dsimp only [v2]; rw [hstep.2 x hx, hspec1 x hx]; simp only [eq_false hnoW, eq_true hexcH, ↓reduceIte]))
        · have hnoU : ¬ (4 = 6 ∧ u0 = 2 ^ (n - 1 - 2) - 1 ∧ u1 = 2 ^ (n - 1 - 2) - 1 ∧ u2 = 2 ^ (n - 1 - 2) - 1 ∧ u3 = 2 ^ (n - 1 - 2) - 3) :=
            fun h => h4lt h.1
          have hnoW : ¬ (4 = 6 ∧ w0 = 3 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1) := fun h => h4lt h.1
          refine interleave_UV_deleteDelta n k l (u0 + u1 + u2 + u3) (w0 + w1 + w2 + w3) hn4 hk hl
            ⟨har.2.2.1.1, har.2.2.1.2.1, by rw [← h2m]; exact har.2.2.1.2.2.1, har.2.2.1.2.2.2.1,
             fun h => har.2.2.1.2.2.2.2.1 (by rw [h4]; exact h), har.2.2.1.2.2.2.2.2.1,
             fun h => har.2.2.1.2.2.2.2.2.2 (by rw [h4]; exact h)⟩
            (fun hk6 => by
              have huL : useL = true := by cases useL with | false => simp [k] at hk6 | true => rfl
              exact (har.2.2.2.1 (hα.2.2.1 (by have := hL huL; exact ⟨this.2.1, this.2.2⟩))).2.2)
            (fun hl6 h6 => by
              have huH : useH = true := by cases useH with | false => simp [l] at hl6 | true => rfl
              exact (har.2.2.2.2 (hα.2.2.2 (by have := hH huH; exact ⟨this.2.1, this.2.2⟩))).2.2 (by rw [h4]; exact h6))
            v2
            (fun x hx => by
              dsimp only [v2]; rw [hstep.1 x hx, hspec0 x hx]
              simp only [eq_false hexcL, eq_false hnoU, ↓reduceIte])
            (fun x hx => by
              dsimp only [v2]; rw [hstep.2 x hx, hspec1 x hx]
              simp only [eq_false hnoW, eq_false hexcH, ↓reduceIte])
    have hfb : ∀ g ∈ alphaNet n 3 ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
        g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => ⟨Nat.lt_trans (hvalid g hg).1 (hvalid g hg).2, (hvalid g hg).2⟩
    have hrest_b : ∀ g ∈ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n),
        g.1 < 2 ^ n ∧ g.2 < 2 ^ n := fun g hg => hfb g (by
      simp only [List.mem_append] at hg ⊢
      rcases hg with (h | h) | h; exact Or.inl (Or.inl (Or.inr h)); exact Or.inl (Or.inr h); exact Or.inr h)
    have hcongr1 := applyCEs_congr (2 ^ n) _ z (quadInit 3 z0 z1 z2 z3) hfb hcan.2.2.2.2.2
    have hcongr2 := applyCEs_congr (2 ^ n) _ (applyCEs (alphaNet n 3) (quadInit 3 z0 z1 z2 z3)) (quadInit 3 a0 a1 a2 a3) hrest_b hα.1
    have hassoc : alphaNet n 3 ++ substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n) =
        alphaNet n 3 ++ (substNet i0Map ε0 ++ substNet i1Map ε1 ++ deleteNet (2 ^ n) k l (deltaNet n)) := by simp [List.append_assoc]
    intro i j hij hj hi
    rw [hcongr1 i (Nat.lt_of_le_of_lt hij hj), hassoc, applyCEs_append, hcongr2 i (Nat.lt_of_le_of_lt hij hj), applyCEs_append] at hi
    rw [hcongr1 j hj, hassoc, applyCEs_append, hcongr2 j hj, applyCEs_append]
    exact hv2_sorts i j hij hj hi

/-! ### Section 5: Complete `F2B/L/H/N` Family, Construction 1, and Unconditional `c_VV - 3/256` Bound -/

private theorem exists_f2_family (r : Nat) (hr : 3 ≤ r) :
    ∀ n, r + 2 ≤ n →
      (∃ net, IsF2B n r net ∧ net.length = (r - 1) * 2 ^ n - 5 * 2 ^ (r - 1) - 2 * r + 7) ∧
      (∃ net, IsF2L n r net ∧ net.length = (r - 1) * 2 ^ n - 5 * 2 ^ (r - 1) - r + 6) ∧
      (∃ net, IsF2H n r net ∧ net.length = (r - 1) * 2 ^ n - 5 * 2 ^ (r - 1) - r + 6) ∧
      (∃ net, IsF2N n r net ∧ net.length = (r - 1) * 2 ^ n - 5 * 2 ^ (r - 1) + 5) := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          intro n hn
          have hNge : 32 ≤ 2 ^ n := by calc 32 = 2 ^ 5 := by decide
                                         _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          have hB := vanVoorhis_construction6_core n (by omega) true true
          have hL := vanVoorhis_construction6_core n (by omega) true false
          have hH := vanVoorhis_construction6_core n (by omega) false true
          have hN := vanVoorhis_construction6_core n (by omega) false false
          exact ⟨⟨_, ⟨hB.1, fun z hQ hC hB' => hB.2.2 z hQ hC hB'.1.1 (fun _ => hB'.1) (fun _ => hB'.2)⟩, by rw [hB.2.1]; simp; omega⟩,
                 ⟨_, ⟨hL.1, fun z hQ hC hL' => hL.2.2 z hQ hC hL'.1 (fun _ => hL') (fun h => by cases h)⟩, by rw [hL.2.1]; simp; omega⟩,
                 ⟨_, ⟨hH.1, fun z hQ hC hH' => hH.2.2 z hQ hC hH'.1 (fun h => by cases h) (fun _ => hH')⟩, by rw [hH.2.1]; simp; omega⟩,
                 ⟨_, ⟨hN.1, fun z hQ hC hN' => hN.2.2 z hQ hC hN' (fun h => by cases h) (fun h => by cases h)⟩, by rw [hN.2.1]; simp; omega⟩⟩
        | succ m' =>
          intro n hn
          obtain ⟨_, ⟨eL, heL, hlL⟩, ⟨eH, heH, hlH⟩, ⟨eN, heN, hlN⟩⟩ := ih (by omega) (n - 1) (by omega)
          have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := two_pow_pred_mul n (by omega)
          have h2r : 2 * 2 ^ (m' + 2) = 2 ^ (m' + 3) := by rw [show m' + 3 = (m' + 2) + 1 by omega, Nat.pow_succ 2 (m' + 2), Nat.mul_comm]
          have hpow_le : 4 * 2 ^ (m' + 3) ≤ 2 ^ n := by
            have : 2 ^ (m' + 5) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
            have h1 : 2 ^ (m' + 5) = 4 * 2 ^ (m' + 3) := by rw [show m' + 5 = (m' + 3) + 2 by omega, Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
            omega
          have hge2 : 2 ^ n ≤ (m' + 2) * 2 ^ (n - 1) := by rw [← h2n]; exact Nat.mul_le_mul_right _ (by omega)
          have hlin_all : ∀ t, t + 3 ≤ 2 ^ (t + 2) := fun t => by
            induction t with | zero => decide | succ j ihj => rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ 2 (j + 2)]; omega
          have hlin : m' + 3 ≤ 2 ^ (m' + 2) := hlin_all m'
          have hB := vanVoorhis_construction5_core n (m' + 4) (by omega) (by omega) true true eL eH heL.1 heH.1
            (fun z hQ hC h => heL.2 z hQ hC h) (fun z hQ hC h => heH.2 z hQ hC h)
          have hL := vanVoorhis_construction5_core n (m' + 4) (by omega) (by omega) true false eL eN heL.1 heN.1
            (fun z hQ hC h => heL.2 z hQ hC h) (fun z hQ hC h => heN.2 z hQ hC h)
          have hH := vanVoorhis_construction5_core n (m' + 4) (by omega) (by omega) false true eN eH heN.1 heH.1
            (fun z hQ hC h => heN.2 z hQ hC h) (fun z hQ hC h => heH.2 z hQ hC h)
          have hN := vanVoorhis_construction4_aux n (m' + 4) (by omega) (by omega) eN heN
          have hmul : (m' + 2) * 2 ^ n = 2 * ((m' + 2) * 2 ^ (n - 1)) := by rw [← h2n, Nat.mul_left_comm]
          have hmul2 : (m' + 3) * 2 ^ n = (m' + 2) * 2 ^ n + 2 ^ n := by rw [show m' + 3 = (m' + 2) + 1 by omega, Nat.succ_mul]
          have hs3 : m' + 1 + 1 + 1 = m' + 3 := by omega
          have hs4 : m' + 1 + 1 + 1 + 1 = m' + 4 := by omega
          simp only [hs3, show m' + 3 - 1 = m' + 2 by omega] at hlL hlH hlN
          simp only [hs4, show m' + 4 - 1 = m' + 3 by omega]
          refine ⟨⟨_, ⟨hB.1, fun z hQ hC hB' => hB.2.2 z hQ hC hB'.1.1 (fun _ => hB'.1) (fun _ => hB'.2)⟩, by rw [hB.2.1, hlL, hlH]; simp only [↓reduceIte]; omega⟩,
                  ⟨_, ⟨hL.1, fun z hQ hC hL' => hL.2.2 z hQ hC hL'.1 (fun _ => hL') (fun h => by cases h)⟩, by rw [hL.2.1, hlL, hlN]; simp only [↓reduceIte, Bool.false_eq_true]; omega⟩,
                  ⟨_, ⟨hH.1, fun z hQ hC hH' => hH.2.2 z hQ hC hH'.1 (fun h => by cases h) (fun _ => hH')⟩, by rw [hH.2.1, hlN, hlH]; simp only [↓reduceIte, Bool.false_eq_true]; omega⟩,
                  ⟨_, hN.1, by rw [hN.2, hlN]; omega⟩⟩

/-- **Van Voorhis (1974) Construction 1 (Square-Grid Sorting Network + Gale–Karp Lemma)**
    reusing `YoungCornerSort.mapCopies`. -/
private theorem vanVoorhis_construction1_aux (r : Nat)
    (sortR youngR : List (Nat × Nat))
    (hS : IsSortingNet (2 ^ r) sortR) (hY : IsYoungMerger r youngR) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (4 ^ r) net ∧
      net.length = 2 * 2 ^ r * sortR.length + youngR.length := by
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
      have hpv := hS.1 p hp; unfold rowMap
      have hlt : i * M + M ≤ M * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hi
      exact ⟨by omega, by omega⟩
    · rcases mapCopies_mem M colMap sortR g h2 with ⟨j, hj, p, hp, rfl⟩
      have hpv := hS.1 p hp; unfold colMap
      have hlt1 : p.1 * M + M ≤ p.2 * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hpv.1
      have hlt2 : p.2 * M + M ≤ M * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hpv.2
      exact ⟨by omega, by omega⟩
    · exact hY.1 g h3
  · dsimp only [net]; rw [applyCEs_append, applyCEs_append]
    let v1 := applyCEs (mapCopies M rowMap sortR) v
    let v2 := applyCEs (mapCopies M colMap sortR) v1
    have hv1_row : ∀ i j1 j2, i < M → j1 ≤ j2 → j2 < M → v1 (i * M + j1) = true → v1 (i * M + j2) = true := by
      intro i j1 j2 hi h12 hj2 h1
      have ha := (applyCEs_mapCopies M M rowMap hrow_inj sortR hS_b v).1 i j1 hi (by omega)
      have hb := (applyCEs_mapCopies M M rowMap hrow_inj sortR hS_b v).1 i j2 hi hj2
      dsimp only [v1, rowMap] at ha hb h1 ⊢; rw [ha] at h1; rw [hb]
      exact hS.2 (fun t => v (i * M + t)) j1 j2 h12 hj2 h1
    let mat : Nat → Nat → Bool := fun i j => v2 (i * M + j)
    have hmat_Y : IsYoungDiagram M M mat := fun i1 i2 j1 j2 hi12 hi2 hj12 hj2 h1 => by
      have hcol_le : ∀ i, i < M → mat i j1 = true → mat i j2 = true := fun i hi hm1 => by
        have ha := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j1 i (by omega) hi
        have hb := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j2 i hj2 hi
        dsimp only [mat, v2, colMap] at ha hb hm1 ⊢; rw [ha] at hm1; rw [hb]
        let w1 : Nat → Bool := fun t => if t < M then v1 (t * M + j1) else false
        let w2 : Nat → Bool := fun t => if t < M then v1 (t * M + j2) else false
        rw [applyCEs_congr M sortR _ w1 hS_b (fun t ht => by simp [w1, ht]) i hi] at hm1
        rw [applyCEs_congr M sortR _ w2 hS_b (fun t ht => by simp [w2, ht]) i hi]
        exact applyCEs_monotone sortR (fun t ht1 => by
          by_cases ht : t < M
          · simp only [w1, ht, ↓reduceIte] at ht1; simp only [w2, ht, ↓reduceIte]; exact hv1_row t j1 j2 ht hj12 hj2 ht1
          · simp [w1, ht] at ht1) i hm1
      have hrow_le : ∀ j, j < M → mat i1 j = true → mat i2 j = true := fun j hj hm1 => by
        have ha := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j i1 hj (by omega)
        have hb := (applyCEs_mapCopies M M colMap hcol_inj sortR hS_b v1).1 j i2 hj hi2
        dsimp only [mat, v2, colMap] at ha hb hm1 ⊢; rw [ha] at hm1; rw [hb]
        exact hS.2 (fun t => v1 (t * M + j)) i1 i2 hi12 hi2 hm1
      exact hcol_le i2 hi2 (hrow_le j1 (by omega) h1)
    have hv2_eq : ∀ w, w < 4 ^ r → v2 w = mat (w / M) (w % M) := fun w _ => by
      dsimp only [mat]; have hdiv := Nat.div_add_mod w M; rw [Nat.mul_comm] at hdiv; rw [hdiv]
    have hY_b : ∀ g ∈ youngR, g.1 < 4 ^ r ∧ g.2 < 4 ^ r := fun g hg => ⟨Nat.lt_trans (hY.1 g hg).1 (hY.1 g hg).2, (hY.1 g hg).2⟩
    have hcongr := applyCEs_congr (4 ^ r) youngR v2 (fun w => mat (w / M) (w % M)) hY_b hv2_eq
    have hsort := hY.2 mat hmat_Y
    intro a b hab hb ha
    rw [hcongr a (by omega)] at ha; rw [hcongr b hb]; exact hsort a b hab hb ha
  · simp only [net, List.length_append, mapCopies_length, M]; rw [← Nat.two_mul, Nat.mul_assoc]

/-! ### Public Theorems: Van Voorhis (1974) Constructions 2–6 & Unconditional `c_VV - 3/256` Bound -/

public section

/-- **Van Voorhis (1974) Theorem 3:** After `γ1 ++ γ2`, every `2^r × 2^r` Young diagram (`r ≥ 2`)
    is quadrant-sorted, COL2-sorted, and satisfies all six F2B conditions (9)–(14). -/
theorem vanVoorhis_theorem3 (r : Nat) (hr : 2 ≤ r) (γ : List (Nat × Nat))
    (hγ : IsYoungMerger (r - 1) γ) (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 ^ r) (2 ^ r) M) :
    let z := applyCEs (gamma1 r γ ++ gamma2 r) (fun w => M (w / 2 ^ r) (w % 2 ^ r))
    IsQuadSorted (2 * r) r z ∧ IsCol2Sorted (2 * r) r z ∧ F2CondB (2 * r) r z :=
  vanVoorhis_theorem3_aux r hr γ hγ M hY

/-- **Van Voorhis (1974) Construction 2:** Recursive `[2^r, 2^r]` Young-diagram merger from
    `[2^(r-1), 2^(r-1)]` merger `γ` and `[4^r, 2^r]` F2B-network `εB`. -/
theorem vanVoorhis_construction2 (r : Nat) (hr : 2 ≤ r)
    (γ εB : List (Nat × Nat)) (hγ : IsYoungMerger (r - 1) γ) (hε : IsF2B (2 * r) r εB) :
    IsYoungMerger r (gamma1 r γ ++ gamma2 r ++ εB) ∧
    (gamma1 r γ ++ gamma2 r ++ εB).length = 4 * γ.length + (4 ^ r - 2 ^ r) / 2 + εB.length :=
  vanVoorhis_construction2_aux r hr γ εB hγ hε

/-- **Van Voorhis (1974) Construction 3:** Explicit `[2^n, 4]` F2N-network `δ` of size `2^n - 5` (`n ≥ 3`). -/
theorem vanVoorhis_construction3 (n : Nat) (hn : 3 ≤ n) :
    IsF2N n 2 (deltaNet n) ∧ (deltaNet n).length = 2 ^ n - 5 :=
  vanVoorhis_construction3_aux n hn

/-- **Van Voorhis (1974) Construction 4:** Recursive `[2^n, 2^r]` F2N-network (`3 ≤ r < n`). -/
theorem vanVoorhis_construction4 (n r : Nat) (hr : 3 ≤ r) (hrn : r < n)
    (εN : List (Nat × Nat)) (hε : IsF2N (n - 1) (r - 1) εN) :
    IsF2N n r (substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n) ∧
    (substNet i0Map εN ++ substNet i1Map εN ++ deltaNet n).length = 2 * εN.length + (2 ^ n - 5) :=
  vanVoorhis_construction4_aux n r hr hrn εN hε

/-- **Van Voorhis (1974) Construction 5 (`F2B`):** Recursive `[2^n, 2^r]` F2B-network (`4 ≤ r`, `r + 2 ≤ n`). -/
theorem vanVoorhis_construction5_F2B (n r : Nat) (hr : 4 ≤ r) (hrn : r + 2 ≤ n)
    (εL εH : List (Nat × Nat)) (hL : IsF2L (n - 1) (r - 1) εL) (hH : IsF2H (n - 1) (r - 1) εH) :
    let net := alphaNet n r ++ substNet i0Map εL ++ substNet i1Map εH ++ deleteNet (2 ^ n) 6 6 (deltaNet n)
    IsF2B n r net ∧ net.length = εL.length + εH.length + 2 ^ n - 7 := by
  have hN64 : 64 ≤ 2 ^ n := by calc 64 = 2 ^ 6 := by decide
                                    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h := vanVoorhis_construction5_core n r hr hrn true true εL εH hL.1 hH.1
    (fun z hQ hC h' => hL.2 z hQ hC h') (fun z hQ hC h' => hH.2 z hQ hC h')
  simp only [↓reduceIte] at h
  exact ⟨⟨h.1, fun z hQ hC hB => h.2.2 z hQ hC hB.1.1 (fun _ => hB.1) (fun _ => hB.2)⟩, by rw [h.2.1]; omega⟩

/-- **Van Voorhis (1974) Construction 6 (`F2B`, `r = 3`, `n ≥ 5`):** Explicit `[2^n, 8]` F2B-network
    of size `2 * 2^n - 19` (`109` at `n = 6`). -/
theorem vanVoorhis_construction6_F2B (n : Nat) (hn : 5 ≤ n) :
    ∃ net : List (Nat × Nat), IsF2B n 3 net ∧ net.length = 2 * 2 ^ n - 19 := by
  have h := vanVoorhis_construction6_core n hn true true
  exact ⟨_, ⟨h.1, fun z hQ hC hB => h.2.2 z hQ hC hB.1.1 (fun _ => hB.1) (fun _ => hB.2)⟩, by rw [h.2.1]; simp; omega⟩

/-- **Standard-Form `16 × 16` Young Merger (`f(16, 16) ≤ 1,719`):** Row-major `IsYoungMerger 4`
    certified from `YoungCornerSort.exists_young16_1719` via Knuth's standard-form theorem. -/
theorem exists_young16_rowMajor_1719 :
    ∃ net : List (Nat × Nat), IsYoungMerger 4 net ∧ net.length = 1719 :=
  exists_young16_rowMajor_1719_aux

/-- **Unconditional Infinite Young-Merger Improvement (`r ≥ 4`):**
    Seeding Van Voorhis (1974) Constructions 2–6 with `f(16, 16) ≤ 1,719` yields for every `r ≥ 4`
    an explicit `[2^r, 2^r]` Young-diagram merger strictly beating `fVV r` by `(3 / 64) * 4^r`. -/
theorem exists_young_pow2_beats_vv (r : Nat) (hr : 4 ≤ r) :
    ∃ net : List (Nat × Nat),
      IsYoungMerger r net ∧ 64 * net.length + 3 * 4 ^ r = 64 * fVV r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k = 3
    · subst hk3
      rcases exists_young16_rowMajor_1719_aux with ⟨net, hYM, hlen⟩
      exact ⟨net, hYM, by rw [hlen]; decide⟩
    · rcases ih (by omega) with ⟨γ, hγ, hγlen⟩
      rcases (exists_f2_family (k + 1) (by omega) (2 * (k + 1)) (by omega)).1 with ⟨εB, hεB, hεBlen⟩
      rcases vanVoorhis_construction2_aux (k + 1) (by omega) γ εB hγ hεB with ⟨hYM, hlen⟩
      refine ⟨_, hYM, ?_⟩
      have h4pow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2pow : 2 ^ (2 * (k + 1)) = 4 ^ (k + 1) := (pow4_eq_pow2_two (k + 1)).symm
      have hfvv_step : fVV (k + 1) = 4 * fVV k + (4 ^ (k + 1) - 2 ^ (k + 1)) / 2 +
          (k * 4 ^ (k + 1) - 5 * 2 ^ k - 2 * (k + 1) + 7) := by
        cases k with | zero => omega | succ j => cases j with | zero => omega | succ m => rfl
      rw [hlen, hεBlen, h2pow, hfvv_step]; simp only [Nat.add_sub_cancel]
      generalize (4 ^ (k + 1) - 2 ^ (k + 1)) / 2 = d1
      generalize k * 4 ^ (k + 1) - 5 * 2 ^ k - 2 * (k + 1) + 7 = d2
      rw [h4pow]; omega

/-- **Unconditional Infinite Sorting-Network Breakthrough on `N = 4^(2^k)` (`k ≥ 2`):**
    Seeding Van Voorhis (1974) Constructions 1–6 with `S(16) ≤ 60` and `f(16, 16) ≤ 1,719`
    yields for every `k ≥ 2` an explicit `N`-input sorting network (`N = 4^(2^k)`, `log2 N = 2^(k+1)`)
    beating Van Voorhis's `sVV k` by `((3 / 256) * log2 N - 3 / 64) * N`, unconditionally certifying
    the secondary constant `c = c_VV - 3 / 256 ≈ -0.407086`. -/
theorem exists_sort_4pow2k_beats_vv (k : Nat) (hk : 2 ≤ k) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (4 ^ (2 ^ k)) net ∧
      256 * net.length + (3 * 2 ^ (k + 1) - 12) * 4 ^ (2 ^ k) = 256 * sVV k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rcases YoungCornerSort.exists_sort16_60 with ⟨s16, hs16, hs16len⟩
      rcases exists_young16_rowMajor_1719_aux with ⟨y16, hy16, hy16len⟩
      rcases vanVoorhis_construction1_aux 4 s16 y16 hs16 hy16 with ⟨net, hnet, hlen⟩
      exact ⟨net, hnet, by rw [hlen, hs16len, hy16len]; decide⟩
    · rcases ih (by omega) with ⟨sPrev, hsPrev, hsPrevLen⟩
      rcases exists_young_pow2_beats_vv (2 ^ (m + 1)) (by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)) with ⟨yCur, hyCur, hyCurLen⟩
      have hpow_eq : 2 ^ (2 ^ (m + 1)) = 4 ^ (2 ^ m) := by rw [Nat.pow_succ, Nat.mul_comm, pow4_eq_pow2_two]
      have hsPrev' : IsSortingNet (2 ^ (2 ^ (m + 1))) sPrev := by rwa [hpow_eq]
      rcases vanVoorhis_construction1_aux (2 ^ (m + 1)) sPrev yCur hsPrev' hyCur with ⟨net, hnet, hlen⟩
      refine ⟨net, hnet, ?_⟩
      have hsq : 4 ^ (2 ^ (m + 1)) = 4 ^ (2 ^ m) * 4 ^ (2 ^ m) := by rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
      have hsvv : sVV (m + 1) = 2 * 4 ^ (2 ^ m) * sVV m + fVV (2 ^ (m + 1)) := by
        cases m with | zero => omega | succ t => simp only [sVV, ← hpow_eq]
      have h2m1 : 4 ≤ 2 ^ (m + 1) := by calc 4 = 2 ^ 2 := by decide
                                           _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2m2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : 256 * (2 * 4 ^ (2 ^ m) * sPrev.length) + 2 * (3 * 2 ^ (m + 1) - 12) * 4 ^ (2 ^ (m + 1)) =
          256 * (2 * 4 ^ (2 ^ m) * sVV m) := by
        have hm1' := congrArg (fun x => 2 * 4 ^ (2 ^ m) * x) hsPrevLen
        have hL1 : 2 * 4 ^ (2 ^ m) * (256 * sPrev.length + (3 * 2 ^ (m + 1) - 12) * 4 ^ (2 ^ m)) =
            256 * (2 * 4 ^ (2 ^ m) * sPrev.length) + 2 * (3 * 2 ^ (m + 1) - 12) * 4 ^ (2 ^ (m + 1)) := by
          rw [Nat.mul_add, hsq, Nat.mul_left_comm (2 * 4 ^ (2 ^ m)) 256]
          congr 1; rw [Nat.mul_assoc 2, Nat.mul_left_comm (4 ^ (2 ^ m)), ← Nat.mul_assoc]
        rw [← hL1, ← Nat.mul_left_comm (2 * 4 ^ (2 ^ m)) 256]; exact hm1'
      have hstep2 : 256 * yCur.length + 12 * 4 ^ (2 ^ (m + 1)) = 256 * fVV (2 ^ (m + 1)) := by omega
      have hcoeff : (3 * 2 ^ (m + 2) - 12) * 4 ^ (2 ^ (m + 1)) =
          2 * (3 * 2 ^ (m + 1) - 12) * 4 ^ (2 ^ (m + 1)) + 12 * 4 ^ (2 ^ (m + 1)) := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hlen, hpow_eq, hsvv, hcoeff]; omega

/-- **Concrete Milestone (`k = 3`, `N = 65,536`):** Unconditionally certified `65,536`-input
    sorting network of size `3,864,267` (`-9,216` comparators below Van Voorhis's `3,873,483`). -/
theorem exists_sort_65536_3864267 :
    ∃ net : List (Nat × Nat), IsSortingNet 65536 net ∧ net.length = 3864267 := by
  rcases exists_sort_4pow2k_beats_vv 3 (by omega) with ⟨net, hnet, hlen⟩
  have h44 : (4 : Nat) ^ 4 = 256 := by decide
  have h45 : (4 : Nat) ^ 5 = 1024 := by rw [Nat.pow_succ, h44]
  have h46 : (4 : Nat) ^ 6 = 4096 := by rw [Nat.pow_succ, h45]
  have h47 : (4 : Nat) ^ 7 = 16384 := by rw [Nat.pow_succ, h46]
  have h48 : (4 : Nat) ^ 8 = 65536 := by rw [Nat.pow_succ, h47]
  have hp2 : 2 ^ 2 = 4 ∧ 2 ^ 3 = 8 ∧ 2 ^ 4 = 16 ∧ 2 ^ 5 = 32 ∧ 2 ^ 6 = 64 ∧ 2 ^ 7 = 128 ∧ 2 ^ 8 = 256 := by decide
  have hpow : 4 ^ (2 ^ 3) = 65536 := by rw [hp2.2.1, h48]
  have hf3 : fVV 3 = 221 := by decide
  have hf4 : fVV 4 = 1731 := by change 4 * fVV 3 + (4 ^ 4 - 2 ^ 4) / 2 + (3 * 4 ^ 4 - 5 * 2 ^ 3 - 2 * 4 + 7) = 1731; rw [hf3, h44, hp2.2.2.1, hp2.2.1]
  have hf5 : fVV 5 = 11433 := by change 4 * fVV 4 + (4 ^ 5 - 2 ^ 5) / 2 + (4 * 4 ^ 5 - 5 * 2 ^ 4 - 2 * 5 + 7) = 11433; rw [hf4, h45, hp2.2.2.2.1, hp2.2.2.1]
  have hf6 : fVV 6 = 68063 := by change 4 * fVV 5 + (4 ^ 6 - 2 ^ 6) / 2 + (5 * 4 ^ 6 - 5 * 2 ^ 5 - 2 * 6 + 7) = 68063; rw [hf5, h46, hp2.2.2.2.2.1, hp2.2.2.2.1]
  have hf7 : fVV 7 = 378357 := by change 4 * fVV 6 + (4 ^ 7 - 2 ^ 7) / 2 + (6 * 4 ^ 7 - 5 * 2 ^ 6 - 2 * 7 + 7) = 378357; rw [hf6, h47, hp2.2.2.2.2.2.1, hp2.2.2.2.2.1]
  have hf8 : fVV 8 = 2004171 := by change 4 * fVV 7 + (4 ^ 8 - 2 ^ 8) / 2 + (7 * 4 ^ 8 - 5 * 2 ^ 7 - 2 * 8 + 7) = 2004171; rw [hf7, h48, hp2.2.2.2.2.2.2, hp2.2.2.2.2.2.1]
  have hs1 : sVV 1 = 60 := rfl
  have hs2 : sVV 2 = 3651 := by change 2 * 2 ^ (2 ^ 2) * sVV 1 + fVV (2 ^ 2) = 3651; rw [hs1, hp2.1, hp2.2.2.1, hf4]
  have hsvv3 : sVV 3 = 3873483 := by change 2 * 2 ^ (2 ^ 3) * sVV 2 + fVV (2 ^ 3) = 3873483; rw [hs2, hp2.2.1, hp2.2.2.2.2.2.2, hf8]
  rw [hpow] at hnet hlen; rw [hsvv3, hp2.2.2.1] at hlen
  exact ⟨net, hnet, by omega⟩

end

end VanVoorhis1974

#print axioms VanVoorhis1974.vanVoorhis_theorem3
#print axioms VanVoorhis1974.vanVoorhis_construction2
#print axioms VanVoorhis1974.vanVoorhis_construction3
#print axioms VanVoorhis1974.vanVoorhis_construction4
#print axioms VanVoorhis1974.vanVoorhis_construction5_F2B
#print axioms VanVoorhis1974.vanVoorhis_construction6_F2B
#print axioms VanVoorhis1974.exists_young16_rowMajor_1719
#print axioms VanVoorhis1974.exists_young_pow2_beats_vv
#print axioms VanVoorhis1974.exists_sort_4pow2k_beats_vv
#print axioms VanVoorhis1974.exists_sort_65536_3864267
