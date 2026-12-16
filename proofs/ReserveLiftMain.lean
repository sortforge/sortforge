module

public import ReserveLiftMainCert

/-!
# `ReserveLiftMain`: Headline Unconditional & Period-12 Sorting Network Theorems

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Exports:
1. `exists_unconditional_batcher_crossover_pow20`: unconditional Batcher crossover at `2 ^ 20`.
2. `exists_unconditional_sub8_pow44`: unconditional `≤ 7.938921 * N * log₂ N` for all `1 ≤ N ≤ 2 ^ 44`.
3. `exists_unconditional_sub8_pow45`: unconditional `≤ 8 * N * log₂ N` for all `1 ≤ N ≤ 2 ^ 45`.
4. `exists_unconditional_sub10_finite`: unconditional `≤ 10 * N * log₂ N` for all `1 ≤ N ≤ 2 ^ 77`.
5. `exists_unconditional_sub12133736_pow124`: unconditional `≤ 12.133736 * N * log₂ N` for `1 ≤ N ≤ 2 ^ 124`.
6. `exists_reserve_lift_sub10_pow80`: `≤ 9.983046 * N * log₂ N` for all `1 ≤ N ≤ 2 ^ 80`
   assuming `HasCrossingPeriod12 rlPNum rlPDen`.
7. `exists_reserve_lift_all_n_12133736`: `≤ 12.133736 * N * log₂ N` for all `N ≥ 1`
   assuming `HasCrossingPeriod12 rlPNum rlPDen`.
8. `exists_reserve_lift_theorem1`: exact 3-part bundle matching `paper/reserve_lift.tex` Theorem 1.
-/

@[expose] public section

namespace ReserveLiftMain

open DarbouxLog SubtreeBudgetLog SubQuadraticSort ReserveLiftBaseSort
open ReserveLiftPeriod12 ReserveLiftAccountCore ReserveLiftAccount
open ReserveLiftUnboundedHelp ReserveLiftUnbounded ReserveLiftMainCert

private theorem vUncond_valid : DyadicTableValid vUncond :=
  dyadicTable_valid_of_check (fun h => by cases h) stepsUncond cert_vUncond_sz cert_vUncond_base cert_vUncond_steps

private theorem vPer_valid (hper : HasCrossingPeriod12 rlPNum rlPDen) : DyadicTableValid vPer :=
  dyadicTable_valid_of_check (fun _ => hper) stepsPer cert_vPer_sz cert_vPer_base cert_vPer_steps

theorem exists_unconditional_batcher_crossover_pow20 :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ 20) net ∧ net.length < 100663295 :=
  ReserveLiftBaseSort.exists_unconditional_batcher_crossover_pow20

theorem exists_unconditional_sub8_pow44 :
    ∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 44 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((7938921 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1 hN44
  by_cases h29 : N ≤ 2 ^ 29
  · exact exists_small_n_batcher hN1 h29
  · exact exists_sort_of_intervalCover vUncond_valid (fun h => by cases h)
      (2 ^ 29) (2 ^ 44) cov44 cert_cov44 N (Nat.le_of_lt (Nat.lt_of_not_ge h29)) hN44

theorem exists_unconditional_sub8_pow45 :
    ∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 45 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((net.length : Nat) : Rat) • ln 2 ≤ ((8 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1 hN45
  by_cases h44 : N ≤ 2 ^ 44
  · obtain ⟨net, hsort, hrate⟩ := exists_unconditional_sub8_pow44 N hN1 h44
    refine ⟨net, hsort, ?_⟩
    have hsc := ratio_bound_of_scale hrate (cNum' := 8) (cDen' := 1) (by decide) (by decide) hN1
    simpa [Nat.one_mul] using hsc
  · obtain ⟨net, hsort, hrate⟩ := exists_sort_of_intervalCover vUncond_valid (fun h => by cases h)
      (2 ^ 44) (2 ^ 45) cov45 cert_cov45 N (Nat.le_of_lt (Nat.lt_of_not_ge h44)) hN45
    exact ⟨net, hsort, by simpa [Nat.one_mul] using hrate⟩

theorem exists_unconditional_sub10_finite :
    ∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 77 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((net.length : Nat) : Rat) • ln 2 ≤ ((10 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1 hN77
  by_cases h45 : N ≤ 2 ^ 45
  · obtain ⟨net, hsort, hrate⟩ := exists_unconditional_sub8_pow45 N hN1 h45
    refine ⟨net, hsort, ?_⟩
    have hsc := ratio_bound_of_scale (cNum := 8) (cDen := 1) (by simpa [Nat.one_mul] using hrate)
      (cNum' := 10) (cDen' := 1) (by decide) (by decide) hN1
    simpa [Nat.one_mul] using hsc
  · obtain ⟨net, hsort, hrate⟩ := exists_sort_of_intervalCover vUncond_valid (fun h => by cases h)
      (2 ^ 45) (2 ^ 77) cov77 cert_cov77 N (Nat.le_of_lt (Nat.lt_of_not_ge h45)) hN77
    exact ⟨net, hsort, by simpa [Nat.one_mul] using hrate⟩

theorem exists_unconditional_sub12133736_pow124 :
    ∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 124 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((12133736 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1 hN124
  by_cases h77 : N ≤ 2 ^ 77
  · obtain ⟨net, hsort, hrate⟩ := exists_unconditional_sub10_finite N hN1 h77
    refine ⟨net, hsort, ?_⟩
    exact ratio_bound_of_scale (cNum := 10) (cDen := 1) (by simpa [Nat.one_mul] using hrate)
      (cNum' := 12133736) (cDen' := 1000000) (by decide) (by decide) hN1
  · exact exists_sort_of_intervalCover vUncond_valid (fun h => by cases h)
      (2 ^ 77) (2 ^ 124) cov124 cert_cov124 N (Nat.le_of_lt (Nat.lt_of_not_ge h77)) hN124

theorem exists_reserve_lift_sub10_pow80 (hper : HasCrossingPeriod12 rlPNum rlPDen) :
    ∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 80 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((9983046 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1 hN80
  by_cases h44 : N ≤ 2 ^ 44
  · obtain ⟨net, hsort, hrate⟩ := exists_unconditional_sub8_pow44 N hN1 h44
    exact ⟨net, hsort, ratio_bound_of_scale hrate (cNum' := 9983046) (cDen' := 1000000) (by decide) (by decide) hN1⟩
  · exact exists_sort_of_intervalCover (vPer_valid hper) (fun _ => hper)
      (2 ^ 44) (2 ^ 80) cov80Per cert_cov80Per N (Nat.le_of_lt (Nat.lt_of_not_ge h44)) hN80

theorem exists_reserve_lift_all_n_12133736 (hper : HasCrossingPeriod12 rlPNum rlPDen) :
    ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((12133736 * N : Nat) : Rat) • ln (N : Rat) := by
  intro N hN1
  by_cases h80 : N ≤ 2 ^ 80
  · obtain ⟨net, hsort, hrate⟩ := exists_reserve_lift_sub10_pow80 hper N hN1 h80
    exact ⟨net, hsort, ratio_bound_of_scale hrate (cNum' := 12133736) (cDen' := 1000000) (by decide) (by decide) hN1⟩
  · exact exists_unbounded_sort_of_check (vPer_valid hper) hper unbInit cert_unbInit N (Nat.lt_of_not_ge h80)

theorem exists_reserve_lift_theorem1 (hper : HasCrossingPeriod12 rlPNum rlPDen) :
    (∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 43 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((7938921 * N : Nat) : Rat) • ln (N : Rat)) ∧
    (∀ N : Nat, 1 ≤ N → N ≤ 2 ^ 80 →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((9983046 * N : Nat) : Rat) • ln (N : Rat)) ∧
    (∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((12133736 * N : Nat) : Rat) • ln (N : Rat)) :=
  ⟨fun N h1 h43 => exists_unconditional_sub8_pow44 N h1 (Nat.le_trans h43 (Nat.pow_le_pow_right (by omega) (by omega))),
   exists_reserve_lift_sub10_pow80 hper,
   exists_reserve_lift_all_n_12133736 hper⟩

end ReserveLiftMain

end
