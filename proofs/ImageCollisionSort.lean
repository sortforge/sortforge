module

public import ImageCollision
public import ReserveLiftTransfer
public import PolarSweep

/-!
# `ImageCollisionSort`: Unconditional `6.927805 N log₂ N + O(N)` Sorting Network Upper Bound

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Wires the unconditional Depth-1 image-collision compression cover
(`ImageCollision.exists_image_collision_delta_cover`), the unconditional two-sided
reserve sweep (`ReserveSweep.exists_two_sided_reserve_sweep`), and the unconditional
prescribed-family contractor (`PolarSweep.hasPrescribedFamilyContractor`) through
`ReserveLiftTransfer.exists_conditional_transfer_sort` to export:

1. `ImageCollisionSort.exists_unconditional_lt7_nlogn_sort`:
   Unconditionally, there exists `C : Nat` such that for every `N ≥ 1`, there is a standard
   sorting network on `N` wires with `1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N`.
2. `ImageCollisionSort.exists_6927805_nlogn_sort` (parametric over `HasPrescribedFamilyContractor`).
-/

@[expose] public section

namespace ImageCollisionSort

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort
open ReserveLiftCover ReserveLiftRate ReserveLiftTransfer
open ImageCollision

/-- Exact per-period transfer-rate check for Depth-1 image-collision (`D = ⌈154(R0 + 32)/15⌉`):
    `periodRateNum (depthIC R0) 2 / (b0 * periodRateDen 2) ≤ 6.927805`. -/
theorem rate_image_collision_6927805 :
    1000000 * periodRateNum (depthIC R0) 2 ≤ 6927805 * (b0 * periodRateDen 2) := by
  unfold periodRateNum periodRateDen depthIC tSweep0 b0 J0
  have hR : 1099511627776 ≤ R0 := R0_ge_const
  omega

private theorem exists_6927805_aux (hpf : HasPrescribedFamilyContractor) (R : Nat)
    (hR : R = R0) (hR_ge : 400 ≤ R) :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N := by
  obtain ⟨comp, templates, hgates, hlen, htlen, htln, htcov⟩ :=
    exists_image_collision_delta_cover hR_ge
  let K := depthIC R + 6 * R
  have hpowK : 2 ^ K = wiresIC R := by
    dsimp only [K, wiresIC, blockSizeIC]; rw [Nat.pow_add]
  have hK_R : R + 18 ≤ K := by dsimp only [K]; omega
  have hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K := fun g hg => by
    rw [hpowK]; exact hgates g hg
  have hcomp_len : 2 * comp.length ≤ depthIC R * 2 ^ K := by
    rw [hlen, hpowK, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left (depthIC R) (Nat.mul_div_le (wiresIC R) 2)
  have hC_pos : 0 < templates.length := by
    rw [htlen]; exact Nat.pow_pos (by decide)
  have hC_ln : ln (templates.length : Rat) ≤
      QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R + 14) : Nat) : Rat)) := by
    rw [htlen, ln_nat_pow 2 (by decide) (2 ^ depthIC R), hpowK]; exact htln
  have hC_cov : ∀ v : Nat → Bool, ∃ w ∈ templates,
      2 ^ (R + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K := fun v => by
    rw [hpowK]; exact htcov v
  have hrate : 1000000 * periodRateNum (depthIC R) 2 ≤ 6927805 * (b0 * periodRateDen 2) := by
    rw [hR]; exact rate_image_collision_6927805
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

/-- **Parametric `6.927805 N log₂ N + O(N)` Sorting Network Theorem:**
    Assuming ONLY `HasPrescribedFamilyContractor`, there exists `C : Nat` such that for every
    `N ≥ 1`, there exists a standard comparator sorting network `net` on `N` wires with
    `1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N`. -/
theorem exists_6927805_nlogn_sort (hpf : HasPrescribedFamilyContractor) :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N :=
  exists_6927805_aux hpf R0 rfl (by have := R0_ge_const; omega)

/-- **Unconditional Sub-7 Sorting Network Theorem (`6.927805 N log₂ N + O(N)`):**
    Unconditionally (zero unproven hypotheses), there exists `C : Nat` such that for every
    `N ≥ 1`, there exists a standard comparator sorting network `net` on `N` wires with
    `1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N`. -/
theorem exists_unconditional_lt7_nlogn_sort :
    ∃ C : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        1000000 * net.length ≤ 6927805 * N * log2Ceil N + C * N :=
  exists_6927805_nlogn_sort PolarSweep.hasPrescribedFamilyContractor

#print axioms exists_unconditional_lt7_nlogn_sort
#print axioms exists_6927805_nlogn_sort

end ImageCollisionSort

end
