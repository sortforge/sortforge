module

public import SubtreeBudget
public import ReserveLiftTransfer
public import PolarSweep

/-!
# `SubtreeBudgetSort`: Unconditional `7.324475 N log₂ N + O(N)` Sorting Network Upper Bound

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Wires the unconditional Theorem 1 compression cover (`SubtreeBudget.exists_subtree_budget_delta_cover`),
unconditional Lemma 6 two-sided reserve sweep (`ReserveSweep.exists_two_sided_reserve_sweep`), and
unconditional prescribed-family contractor (`PolarSweep.hasPrescribedFamilyContractor`)
through Theorem `lift` (`ReserveLiftTransfer.exists_conditional_transfer_sort`) to export:

1. `SubtreeBudgetSort.exists_unconditional_7324475_nlogn_sort`:
   Unconditionally, there exists `C : Nat` such that for every `N ≥ 1`, there is a standard
   sorting network on `N` wires with `1000000 * net.length ≤ 7324475 * N * log2Ceil N + C * N`.
2. `SubtreeBudgetSort.exists_7324475_nlogn_sort` (parametric over `HasPrescribedFamilyContractor`).
3. `SubtreeBudgetSort.exists_reserve_lift_7994480` (`paper/reserve_lift.tex` Theorem 2, `a = 6.20`).
4. `SubtreeBudgetSort.exists_reserve_lift_9994498` (`paper/reserve_lift.tex` Theorem 2, `a = 8.20`).
-/

@[expose] public section

namespace SubtreeBudgetSort

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort
open ReserveLiftCover ReserveLiftRate ReserveLiftTransfer

private theorem exists_7324475_aux (hpf : HasPrescribedFamilyContractor) (R : Nat)
    (hR : R = R0) (hR_ge : 177451 ≤ R) :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 7324475 * N * log2Ceil N + C * N := by
  obtain ⟨comp, templates, hgates, hlen, _, htlen, htln, htcov⟩ :=
    exists_subtree_budget_delta_cover hR_ge
  let K := depthOf R + 4 * R
  have hpowK : 2 ^ K = wiresOf R := by
    dsimp only [K, wiresOf, blockSizeOf]; rw [Nat.pow_add]
  have hK_R : R + 18 ≤ K := by dsimp only [K]; omega
  have hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K := fun g hg => by
    rw [hpowK]; exact hgates g hg
  have hcomp_len : 2 * comp.length ≤ depthOf R * 2 ^ K := by
    rw [hlen, hpowK, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left (depthOf R) (Nat.mul_div_le (wiresOf R) 2)
  have hC_pos : 0 < templates.length := by
    rw [htlen]; exact Nat.pow_pos (by decide)
  have hC_ln : ln (templates.length : Rat) ≤
      QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R + 14) : Nat) : Rat)) := by
    rw [htlen, ln_nat_pow 2 (by decide) (2 ^ depthOf R), hpowK]; exact htln
  have hC_cov : ∀ v : Nat → Bool, ∃ w ∈ templates,
      2 ^ (R + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K := fun v => by
    rw [hpowK]; exact htcov v
  have hrate : 1000000 * periodRateNum (depthOf R) 2 ≤ 7324475 * (b0 * periodRateDen 2) := by
    rw [hR]; exact rate_subtree_budget_7324475
  have hK : R0 + 18 ≤ K := by rw [← hR]; exact hK_R
  have hC_ln0 : ln (templates.length : Rat) ≤
      QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)) := by
    rw [← hR]; exact hC_ln
  have hC_cov0 : ∀ v : Nat → Bool, ∃ w ∈ templates,
      2 ^ (R0 + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K := by
    rw [← hR]; exact hC_cov
  obtain ⟨C_tail, hsort⟩ := exists_conditional_transfer_sort hpf hK (by decide : 0 < 2)
    hrate hcomp_val hcomp_len hC_pos hC_ln0 hC_cov0
  exact ⟨1000000 * C_tail, fun N hN => hsort N hN⟩

/-- **Main Headline Theorem (`paper/subtree_budget.tex`, Section 4):**
    Assuming ONLY `HasPrescribedFamilyContractor` (`paper/polar_sweep.tex` Theorem 1),
    there exists a constant `C` such that for every `N ≥ 1`, there exists a standard
    comparator sorting network `net` on `N` wires with
    `net.length ≤ 7.324475 * N * log2Ceil N + O(N)`. -/
theorem exists_7324475_nlogn_sort (hpf : HasPrescribedFamilyContractor) :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 7324475 * N * log2Ceil N + C * N :=
  exists_7324475_aux hpf R0 rfl (by have := R0_ge_const; omega)

/-- **Theorem 2 (`paper/reserve_lift.tex`, `a = 6.20` case):**
    Any dyadic compressor at width `r = 2 ^ K` (`2 ^ 208 + 18 ≤ K`) of size `≤ 6.20 * R0 * r`
    admitting a `Δ`-cover of log-size `≤ r / 2^(R0+14)` and radius `≤ r / 2^(R0+18)` lifts
    (assuming `HasPrescribedFamilyContractor`) to `7.994480 * N * log2Ceil N + O(N)`. -/
theorem exists_reserve_lift_7994480 (hpf : HasPrescribedFamilyContractor)
    {K : Nat} (hK : R0 + 18 ≤ K)
    {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K)
    (hcomp_len : 5 * comp.length ≤ 31 * R0 * 2 ^ K)
    (hC_pos : 0 < C.length)
    (hC_ln : ln (C.length : Rat) ≤ QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hC_cov : ∀ v : Nat → Bool, ∃ w ∈ C, 2 ^ (R0 + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K) :
    ∃ C_tail : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 7994480 * N * log2Ceil N + C_tail * N := by
  obtain ⟨C_t, hsort⟩ := exists_conditional_transfer_sort hpf hK (by decide : 0 < 5)
    rate_reserve_lift_7994480 hcomp_val hcomp_len hC_pos hC_ln hC_cov
  exact ⟨1000000 * C_t, fun N hN => hsort N hN⟩

/-- **Theorem 2 (`paper/reserve_lift.tex`, `a = 8.20` case):**
    Any dyadic compressor at width `r = 2 ^ K` (`2 ^ 208 + 18 ≤ K`) of size `≤ 8.20 * R0 * r`
    admitting a `Δ`-cover of log-size `≤ r / 2^(R0+14)` and radius `≤ r / 2^(R0+18)` lifts
    (assuming `HasPrescribedFamilyContractor`) to `9.994498 * N * log2Ceil N + O(N)`. -/
theorem exists_reserve_lift_9994498 (hpf : HasPrescribedFamilyContractor)
    {K : Nat} (hK : R0 + 18 ≤ K)
    {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K)
    (hcomp_len : 5 * comp.length ≤ 41 * R0 * 2 ^ K)
    (hC_pos : 0 < C.length)
    (hC_ln : ln (C.length : Rat) ≤ QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hC_cov : ∀ v : Nat → Bool, ∃ w ∈ C, 2 ^ (R0 + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K) :
    ∃ C_tail : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 9994498 * N * log2Ceil N + C_tail * N := by
  obtain ⟨C_t, hsort⟩ := exists_conditional_transfer_sort hpf hK (by decide : 0 < 5)
    rate_reserve_lift_9994498 hcomp_val hcomp_len hC_pos hC_ln hC_cov
  exact ⟨1000000 * C_t, fun N hN => hsort N hN⟩

/-- **Unconditional Headline Theorem (`paper/subtree_budget.tex` + `paper/polar_sweep.tex`):**
    There exists a constant `C` such that for every `N ≥ 1`, there exists a standard
    comparator sorting network `net` on `N` wires with
    `net.length ≤ 7.324475 * N * log2Ceil N + O(N)` (zero unproven hypotheses). -/
theorem exists_unconditional_7324475_nlogn_sort :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 7324475 * N * log2Ceil N + C * N :=
  exists_7324475_nlogn_sort PolarSweep.hasPrescribedFamilyContractor

#print axioms exists_unconditional_7324475_nlogn_sort
#print axioms exists_7324475_nlogn_sort
#print axioms exists_reserve_lift_7994480
#print axioms exists_reserve_lift_9994498

end SubtreeBudgetSort

end
