module

public import ReserveLiftIter
public import ReserveLiftPeriod

/-!
# `ReserveLiftTransfer`: Theorem `lift` (Conditional Transfer of `reserve_lift.tex`)

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Wires the single-period contraction (`ReserveLiftPeriod.exists_period_contraction`) into
the period-iteration and exact-finish driver (`ReserveLiftIter.iterate_period_contractor`)
to export **Theorem `lift` (`exists_conditional_transfer_sort`)**.
-/

@[expose] public section

namespace ReserveLiftTransfer

open DarbouxLog SubtreeBudget SubtreeBudgetNet SubQuadraticSort
open ReserveLiftCore ReserveLiftCover ReserveLiftRate ReserveLiftPeriod ReserveLiftIter

/-- **Theorem `lift` (Conditional Transfer, `paper/reserve_lift.tex` Section 1 &
    `paper/subtree_budget.tex` Section 4):**
    Assuming `HasPrescribedFamilyContractor` (`paper/polar_sweep.tex` Theorem 1), any dyadic
    standard compressor network `comp` on `r = 2^K` wires (`2^208 + 18 ≤ K`) of size
    `P_den * comp.length ≤ P_num * r` admitting a `Δ`-cover `C` of size `ln |C| ≤ r / 2^(2^208+14)`
    and radius `≤ r / 2^(2^208+18)` lifts to an unconditional family of standard sorting networks
    for all `N ≥ 1` with asymptotic slope `c_num / c_den` whenever
    `c_den * periodRateNum P_num P_den ≤ c_num * (b0 * periodRateDen P_den)`. -/
theorem exists_conditional_transfer_sort (hpf : HasPrescribedFamilyContractor)
    {K P_num P_den c_num c_den : Nat}
    (hK : R0 + 18 ≤ K) (hPden : 0 < P_den)
    (hrate : c_den * periodRateNum P_num P_den ≤ c_num * (b0 * periodRateDen P_den))
    {comp : List (Nat × Nat)} {C : List (Nat → Bool)}
    (hcomp_val : ∀ g ∈ comp, g.1 < g.2 ∧ g.2 < 2 ^ K)
    (hcomp_len : P_den * comp.length ≤ P_num * 2 ^ K)
    (hC_pos : 0 < C.length)
    (hC_ln : ln (C.length : Rat) ≤ QReal.ofRat (((2 ^ K : Nat) : Rat) / ((2 ^ (R0 + 14) : Nat) : Rat)))
    (hC_cov : ∀ v : Nat → Bool, ∃ w ∈ C, 2 ^ (R0 + 18) * deltaDisagree (2 ^ K) (applyCEs comp v) w ≤ 2 ^ K) :
    ∃ C_tail : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        IsSortingNet N net ∧
        c_den * net.length ≤ c_num * N * log2Ceil N + c_den * C_tail * N := by
  have hb0_eq : b0 + 80 = R0 := by have := R0_ge_const; unfold b0; omega
  have hKb : b0 < K := by omega
  have hrd : 0 < periodRateDen P_den :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by decide : 0 < J0)) hPden
  exact iterate_period_contractor (b := b0) (K := K) (J := J0)
    (rate_num := periodRateNum P_num P_den) (rate_den := periodRateDen P_den)
    (c_num := c_num) (c_den := c_den)
    b0_ge_one hKb (by decide : 1 ≤ J0) hrd hrate
    (exists_period_contraction hpf hK hcomp_val hcomp_len hC_pos hC_ln hC_cov)

#print axioms exists_conditional_transfer_sort

end ReserveLiftTransfer

end
