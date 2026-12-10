module

import PeriodicMerge
import YoungCornerSort
import VanVoorhis1974

/-!
# `CornerstoneSort`: Constructive Sorting Networks Beating Van Voorhis (1974)

Pure core Lean 4.35.0 Palomar entry module unifying the headline constructive sorting-network
and Young-merger theorems from `YoungCornerSort` and `VanVoorhis1974` behind a minimal,
zero-import trusted statement surface (`proofs/palomar/CornerstoneSort/Challenge.lean`).
-/

@[expose] public section

namespace CornerstoneSort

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

/-- A standard-form `[2^r, 2^r]` Young-diagram merger (`f`-network) on `4^r` row-major wires:
    every gate satisfies `0 ≤ a < b < 4^r`, and the network sorts every `2^r × 2^r` binary
    Young diagram laid out in row-major order `w ↦ M (w / 2^r) (w % 2^r)`. -/
def IsYoungMerger (r : Nat) (net : List (Nat × Nat)) : Prop :=
  (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 4 ^ r) ∧
  ∀ M : Nat → Nat → Bool, IsYoungDiagram (2 ^ r) (2 ^ r) M →
    IsSorted (4 ^ r) (applyCEs net (fun w => M (w / 2 ^ r) (w % 2 ^ r)))

/-- Exact comparator-count recurrence `f_VV(r)` of Van Voorhis (1974) Constructions 2–6
    for `[2^r, 2^r]` Young-diagram mergers (`f_VV(1)=1, f_VV(2)=21, f_VV(3)=221, f_VV(4)=1731`). -/
def fVV : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 21
  | r + 1 => 4 * fVV r + (4 ^ (r + 1) - 2 ^ (r + 1)) / 2 +
      (r * 4 ^ (r + 1) - 5 * 2 ^ r - 2 * (r + 1) + 7)

/-- Exact comparator-count recurrence `sVV k` (`S_VV(4^(2^k))`) of Van Voorhis (1974)
    Constructions 1–6 with recurrence seed `sVV 1 = 60` (`sVV 2 = 3651, sVV 3 = 3873483`). -/
def sVV : Nat → Nat
  | 0 => 5
  | 1 => 60
  | k + 1 => 2 * 2 ^ (2 ^ (k + 1)) * sVV k + fVV (2 ^ (k + 1))

end CornerstoneSort

end

namespace CornerstoneSort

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

private theorem fVV_eq : ∀ r, fVV r = VanVoorhis1974.fVV r
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | r + 3 => by
    simp only [fVV, VanVoorhis1974.fVV, fVV_eq (r + 2)]

private theorem sVV_eq : ∀ k, sVV k = VanVoorhis1974.sVV k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    change 2 * 2 ^ (2 ^ (k + 2)) * sVV (k + 1) + fVV (2 ^ (k + 2)) =
      2 * 2 ^ (2 ^ (k + 2)) * VanVoorhis1974.sVV (k + 1) + VanVoorhis1974.fVV (2 ^ (k + 2))
    rw [sVV_eq (k + 1), fVV_eq]

@[expose] public section

theorem exists_sort16_60 : ∃ net, IsSortingNet 16 net ∧ net.length = 60 := by
  rcases YoungCornerSort.exists_sort16_60 with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of 16 net h, hl⟩

theorem exists_young16_1719 : ∃ net, IsYoungMerger 4 net ∧ net.length = 1719 := by
  rcases VanVoorhis1974.exists_young16_rowMajor_1719 with ⟨net, h, hl⟩
  exact ⟨net, isYoungMerger_of 4 net h, hl⟩

theorem exists_sort256_3639 : ∃ net, IsSortingNet 256 net ∧ net.length = 3639 := by
  rcases YoungCornerSort.exists_sort256_3639 with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of 256 net h, hl⟩

theorem exists_sort_pow16_exact (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (16 ^ k) net ∧
      2304 * net.length + 3702 * k * 16 ^ k + 2816 = 9216 * k ^ 2 * 16 ^ k + 3302 * 16 ^ k := by
  rcases YoungCornerSort.exists_sort_pow16_exact k hk with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of (16 ^ k) net h, hl⟩

theorem exists_sort4096_133581 : ∃ net, IsSortingNet 4096 net ∧ net.length = 133581 := by
  rcases YoungCornerSort.exists_sort4096_133581 with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of 4096 net h, hl⟩

theorem exists_young_pow2_beats_vv (r : Nat) (hr : 4 ≤ r) :
    ∃ net, IsYoungMerger r net ∧ 64 * net.length + 3 * 4 ^ r = 64 * fVV r := by
  rcases VanVoorhis1974.exists_young_pow2_beats_vv r hr with ⟨net, h, hl⟩
  exact ⟨net, isYoungMerger_of r net h, by rw [fVV_eq]; exact hl⟩

theorem exists_sort_4pow2k_beats_vv (k : Nat) (hk : 2 ≤ k) :
    ∃ net, IsSortingNet (4 ^ (2 ^ k)) net ∧
      256 * net.length + (3 * 2 ^ (k + 1) - 12) * 4 ^ (2 ^ k) = 256 * sVV k := by
  rcases VanVoorhis1974.exists_sort_4pow2k_beats_vv k hk with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of (4 ^ (2 ^ k)) net h, by rw [sVV_eq]; exact hl⟩

theorem exists_sort_65536_3864267 :
    ∃ net, IsSortingNet 65536 net ∧ net.length = 3864267 := by
  rcases VanVoorhis1974.exists_sort_65536_3864267 with ⟨net, h, hl⟩
  exact ⟨net, isSortingNet_of 65536 net h, hl⟩

end

#print axioms exists_sort16_60
#print axioms exists_young16_1719
#print axioms exists_sort256_3639
#print axioms exists_sort_pow16_exact
#print axioms exists_sort4096_133581
#print axioms exists_young_pow2_beats_vv
#print axioms exists_sort_4pow2k_beats_vv
#print axioms exists_sort_65536_3864267

end CornerstoneSort
