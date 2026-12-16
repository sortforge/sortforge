module

public import ReserveLiftBaseSort
public import ReserveLiftLog44

/-!
# `ReserveLiftPeriod12`: 12-Bit Dyadic-Block Period Interface, Iteration, and Small-`N` Batcher

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
1. `rlPNum`, `rlPDen`, and `HasCrossingPeriod12`: single clean interface for the 12-bit
   dyadic-block contraction period (`paper/crossing.tex` Sec. 3 & `paper/reserve_lift.tex` Sec. 5).
2. `iterate_crossing_period12` and `iterate_crossing_unbounded`: exact cost and error tracking
   over `t` periods, including the geometric `4096 / 4095` tail bound for `k ≥ 81`.
3. `exists_small_n_batcher`: unconditional `≤ 7.938921 * N * log₂ N` for all `1 ≤ N ≤ 2 ^ 29`
   via `ReserveLiftOddEven.batcherSortPruned`.
-/

@[expose] public section

namespace ReserveLiftPeriod12

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftOddEven ReserveLiftBaseSort ReserveLiftLog44

/-! ### Section 1: 12-Bit Dyadic-Block Period Interface -/

def rlPNum : Nat := 7444849500758745199
def rlPDen : Nat := 51130511917056000

def HasCrossingPeriod12 (p_num p_den : Nat) : Prop :=
  ∀ (N m : Nat), 1 ≤ N → 50 ≤ m →
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      p_den * net.length ≤ p_num * N + p_den * 22 * 2 ^ m ∧
      ∀ v : Nat → Bool,
        2560 * cutError N v ≤ 23 * 2 ^ m →
        2560 * cutError N (applyCEs net v) ≤ 23 * 2 ^ (m - 12)

/-! ### Section 2: Iterated Period-12 Contraction -/

def periodEndM : Nat → Nat → Nat
  | 0, m => m
  | t + 1, m => periodEndM t (max m 50 - 12)

def periodSumPow : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, m => 2 ^ max m 50 + periodSumPow t (max m 50 - 12)

theorem iterate_crossing_period12 {p_num p_den : Nat} (hper : HasCrossingPeriod12 p_num p_den)
    {N : Nat} (hN : 1 ≤ N) :
    ∀ (t m0 : Nat),
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
        p_den * net.length ≤ t * p_num * N + p_den * 22 * periodSumPow t m0 ∧
        ∀ v : Nat → Bool,
          2560 * cutError N v ≤ 23 * 2 ^ m0 →
          2560 * cutError N (applyCEs net v) ≤ 23 * 2 ^ periodEndM t m0
  | 0, m0 =>
    ⟨[], fun _ h => (by cases h), by simp [periodSumPow], fun v hv => by simpa [applyCEs, periodEndM] using hv⟩
  | t + 1, m0 => by
    let m1 := max m0 50
    obtain ⟨net1, hval1, hlen1, herr1⟩ := hper N m1 hN (Nat.le_max_right m0 50)
    obtain ⟨net2, hval2, hlen2, herr2⟩ := iterate_crossing_period12 hper hN t (m1 - 12)
    refine ⟨net1 ++ net2,
      fun g hg => (List.mem_append.mp hg).elim (hval1 g) (hval2 g), ?_, ?_⟩
    · rw [List.length_append, Nat.mul_add]
      unfold periodSumPow
      have h1 : (t + 1) * p_num * N = p_num * N + t * p_num * N := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
      have h2 : p_den * 22 * (2 ^ m1 + periodSumPow t (m1 - 12)) =
          p_den * 22 * 2 ^ m1 + p_den * 22 * periodSumPow t (m1 - 12) := Nat.mul_add _ _ _
      dsimp only [m1] at hlen1 hlen2 h2 ⊢
      omega
    · intro v hv
      rw [applyCEs_append]
      have hpow : 2 ^ m0 ≤ 2 ^ m1 := Nat.pow_le_pow_right (by omega) (Nat.le_max_left m0 50)
      have hv1 : 2560 * cutError N v ≤ 23 * 2 ^ m1 := Nat.le_trans hv (Nat.mul_le_mul_left 23 hpow)
      exact herr2 _ (herr1 v hv1)

theorem periodEndM_of_ge : ∀ (t m : Nat), 38 + 12 * t ≤ m →
    periodEndM t m = m - 12 * t
  | 0, m, _ => by simp [periodEndM]
  | t + 1, m, hm => by
    unfold periodEndM
    have h50 : 50 ≤ m := by omega
    rw [Nat.max_eq_left h50, periodEndM_of_ge t (m - 12) (by omega)]
    omega

theorem periodSumPow_geom_le : ∀ (t m : Nat), 38 + 12 * t ≤ m →
    4095 * periodSumPow t m ≤ 4096 * 2 ^ m
  | 0, m, _ => by simp [periodSumPow]
  | t + 1, m, hm => by
    unfold periodSumPow
    have h50 : 50 ≤ m := by omega
    rw [Nat.max_eq_left h50]
    have hih := periodSumPow_geom_le t (m - 12) (by omega)
    have hpow : 4096 * 2 ^ (m - 12) = 2 ^ m := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add, show 12 + (m - 12) = m by omega]
    rw [hpow] at hih
    rw [Nat.mul_add]
    omega

theorem cutError_le_pow_of_rho {N ell : Nat} {v : Nat → Bool} (hell : 6 ≤ ell)
    (h : 2560 * cutError N v ≤ 23 * 2 ^ ell) :
    cutError N v ≤ 2 ^ (ell - 6) := by
  have hpow : 2 ^ ell = 64 * 2 ^ (ell - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (ell - 6) = ell by omega]
  rw [hpow] at h
  omega

theorem iterate_crossing_unbounded {p_num p_den : Nat} (hper : HasCrossingPeriod12 p_num p_den)
    {N k : Nat} (hN : 1 ≤ N) (hk : 81 ≤ k) :
    let t := (k - 39) / 12
    let ell := k - 1 - 12 * t
    38 ≤ ell ∧ ell ≤ 49 ∧ 12 * t + ell = k - 1 ∧
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
      4095 * p_den * net.length ≤ 4095 * t * p_num * N + 4096 * p_den * 22 * 2 ^ (k - 1) ∧
      ∀ v : Nat → Bool,
        2560 * cutError N v ≤ 23 * 2 ^ (k - 1) →
        cutError N (applyCEs net v) ≤ 2 ^ (ell - 6) := by
  intro t ell
  have hdiv := Nat.div_add_mod (k - 39) 12
  have hmod := Nat.mod_lt (k - 39) (by omega : 0 < 12)
  have hge : 38 + 12 * t ≤ k - 1 := by dsimp only [t]; omega
  have hell38 : 38 ≤ ell := by dsimp only [ell, t]; omega
  have hell49 : ell ≤ 49 := by dsimp only [ell, t]; omega
  have hsum : 12 * t + ell = k - 1 := by dsimp only [ell, t]; omega
  obtain ⟨net, hval, hlen, herr⟩ := iterate_crossing_period12 hper hN t (k - 1)
  refine ⟨hell38, hell49, hsum, net, hval, ?_, ?_⟩
  · have hgeom := periodSumPow_geom_le t (k - 1) hge
    have hmul := Nat.mul_le_mul_left 4095 hlen
    have h1 : 4095 * (p_den * net.length) = 4095 * p_den * net.length := by rw [Nat.mul_assoc]
    have h2 : 4095 * (t * p_num * N + p_den * 22 * periodSumPow t (k - 1)) =
        4095 * t * p_num * N + p_den * 22 * (4095 * periodSumPow t (k - 1)) := by
      rw [Nat.mul_add]; congr 1
      · ac_rfl
      · ac_rfl
    have h3 := Nat.mul_le_mul_left (p_den * 22) hgeom
    have h4 : p_den * 22 * (4096 * 2 ^ (k - 1)) = 4096 * p_den * 22 * 2 ^ (k - 1) := by ac_rfl
    omega
  · intro v hv
    have hv' := herr v hv
    rw [periodEndM_of_ge t (k - 1) hge] at hv'
    exact cutError_le_pow_of_rho (by omega) hv'

/-! ### Section 3: Unconditional Small-`N` Bound (`1 ≤ N ≤ 2 ^ 29`) via Pruned Batcher -/

theorem ln2_nonneg : (0 : QReal) ≤ ln 2 := by
  rw [← ln_one]; exact ln_mono (by decide) (by decide)

theorem ratio_bound_of_scale {N len cNum cDen : Nat}
    (h1 : ((cDen * len : Nat) : Rat) • ln 2 ≤ ((cNum * N : Nat) : Rat) • ln (N : Rat))
    {cNum' cDen' : Nat} (hc : cNum * cDen' ≤ cNum' * cDen) (hDen : 0 < cDen) (hN : 1 ≤ N) :
    ((cDen' * len : Nat) : Rat) • ln 2 ≤ ((cNum' * N : Nat) : Rat) • ln (N : Rat) := by
  have hlnN : (0 : QReal) ≤ ln (N : Rat) := by
    rw [← ln_one]; exact ln_mono (by decide) (Rat.natCast_le_natCast.mpr hN)
  have h1' := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg cDen') h1
  rw [QReal.smul_smul, QReal.smul_smul] at h1'
  have h2 : ((cDen' : Rat) * ((cNum * N : Nat) : Rat)) • ln (N : Rat) ≤
      ((cDen : Rat) * ((cNum' * N : Nat) : Rat)) • ln (N : Rat) := by
    have hnat : cDen' * (cNum * N) ≤ cDen * (cNum' * N) := by
      have := Nat.mul_le_mul_right N hc
      rw [Nat.mul_comm cDen' (cNum * N), Nat.mul_comm cDen (cNum' * N),
          Nat.mul_right_comm cNum N cDen', Nat.mul_right_comm cNum' N cDen]
      exact this
    have hrat : (cDen' : Rat) * ((cNum * N : Nat) : Rat) ≤ (cDen : Rat) * ((cNum' * N : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr hnat
    have hdiff := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ (cDen : Rat) * ((cNum' * N : Nat) : Rat) - (cDen' : Rat) * ((cNum * N : Nat) : Rat)) hlnN
    rw [QReal.smul_zero, show ((cDen : Rat) * ((cNum' * N : Nat) : Rat) - (cDen' : Rat) * ((cNum * N : Nat) : Rat)) • ln (N : Rat) =
        ((cDen : Rat) * ((cNum' * N : Nat) : Rat)) • ln (N : Rat) - ((cDen' : Rat) * ((cNum * N : Nat) : Rat)) • ln (N : Rat) by
      rw [QReal.sub_smul]] at hdiff
    exact qreal_sub_nonneg_iff.mp hdiff
  have h3 := QReal.le_trans h1' h2
  have hinv := QReal.smul_le_smul_of_nonneg (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos hDen))) h3
  rw [QReal.smul_smul, QReal.smul_smul] at hinv
  have hd0 : (cDen : Rat) ≠ 0 := by have := rat_natCast_pos hDen; grind
  have hlhs : (cDen : Rat)⁻¹ * ((cDen' : Rat) * ((cDen * len : Nat) : Rat)) = ((cDen' * len : Nat) : Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_mul]
    calc (cDen : Rat)⁻¹ * ((cDen' : Rat) * ((cDen : Rat) * (len : Rat)))
        = ((cDen : Rat)⁻¹ * (cDen : Rat)) * ((cDen' : Rat) * (len : Rat)) := by grind
      _ = 1 * ((cDen' : Rat) * (len : Rat)) := by rw [Rat.inv_mul_cancel _ hd0]
      _ = (cDen' : Rat) * (len : Rat) := Rat.one_mul _
  have hrhs : (cDen : Rat)⁻¹ * ((cDen : Rat) * ((cNum' * N : Nat) : Rat)) = ((cNum' * N : Nat) : Rat) := by
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hd0, Rat.one_mul]
  rwa [hlhs, hrhs] at hinv

theorem exists_small_n_batcher {N : Nat} (hN1 : 1 ≤ N) (hN29 : N ≤ 2 ^ 29) :
    ∃ net : List (Nat × Nat), IsSortingNet N net ∧
      ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((7938921 * N : Nat) : Rat) • ln (N : Rat) := by
  by_cases h1 : N = 1
  · subst h1
    refine ⟨[], ⟨fun _ h => (by cases h), fun _ a b hab hb ha => by rwa [show a = b by omega] at ha⟩, ?_⟩
    simp [ln_one, QReal.zero_smul, QReal.smul_zero]; exact QReal.le_refl 0
  · by_cases h2 : N = 2
    · subst h2
      obtain ⟨net, hsort, hlen⟩ := exists_sort2_1
      refine ⟨net, hsort, ?_⟩
      rw [hlen]
      have hrat : ((1000000 * 1 : Nat) : Rat) ≤ ((7938921 * 2 : Nat) : Rat) := by decide
      have hdiff := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((7938921 * 2 : Nat) : Rat) - ((1000000 * 1 : Nat) : Rat)) ln2_nonneg
      rw [QReal.smul_zero, QReal.sub_smul] at hdiff
      exact qreal_sub_nonneg_iff.mp hdiff
    · let k := (N - 1).log2 + 1
      have hNm1 : N - 1 ≠ 0 := by omega
      have hpow_le : 2 ^ (k - 1) ≤ N - 1 := by
        dsimp only [k]; rw [Nat.add_sub_cancel]; exact Nat.log2_self_le hNm1
      have hN_le : N ≤ 2 ^ k := by
        have := Nat.lt_log2_self (n := N - 1); dsimp only [k]; omega
      have hk2 : 2 ≤ k := by
        have h1log : 1 ≤ (N - 1).log2 := by
          by_cases hlt : 1 ≤ (N - 1).log2
          · exact hlt
          · have hz : (N - 1).log2 = 0 := by omega
            have hlt2 := Nat.lt_log2_self (n := N - 1)
            rw [hz] at hlt2
            change N - 1 < 2 at hlt2
            omega
        dsimp only [k]; omega
      have hk29 : k ≤ 29 := by
        by_cases hle : k ≤ 29
        · exact hle
        · have h30 : 29 ≤ k - 1 := by omega
          have h2p : 2 ^ 29 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) h30
          omega
      refine ⟨batcherSortPruned N k, batcherSortPruned_sorts hN_le, ?_⟩
      have hlen := batcherSortPruned_length N k
      have hquad : 1000000 * (k * (k + 1)) ≤ 4 * 7938921 * (k - 1) := by
        have hall : (List.range 30).all (fun m => decide (m < 2 ∨ 1000000 * (m * (m + 1)) ≤ 4 * 7938921 * (m - 1))) = true := by decide
        have hm := decide_eq_true_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr (by omega)))
        omega
      have hcoeff : 1000000 * (batcherSortPruned N k).length ≤ 7938921 * N * (k - 1) := by
        have hmul1 : 4 * (1000000 * (batcherSortPruned N k).length) = 1000000 * (4 * (batcherSortPruned N k).length) := by omega
        have hmul2 := Nat.mul_le_mul_left 1000000 hlen
        have hmul3 := Nat.mul_le_mul_right N hquad
        have hre1 : 1000000 * (k * (k + 1) * N) = 1000000 * (k * (k + 1)) * N := by ac_rfl
        have hre2 : 4 * 7938921 * (k - 1) * N = 4 * (7938921 * N * (k - 1)) := by ac_rfl
        omega
      have hln_le : ((k - 1 : Nat) : Rat) • ln 2 ≤ ln (N : Rat) := by
        rw [← ln_pow (by decide : (0 : Rat) < 2) (k - 1),
            show (2 : Rat) ^ (k - 1) = ((2 ^ (k - 1) : Nat) : Rat) by rw [Rat.natCast_pow]; rfl]
        exact ln_mono (rat_natCast_pos (Nat.pow_pos (by omega))) (Rat.natCast_le_natCast.mpr (by omega))
      have hstep1 : ((1000000 * (batcherSortPruned N k).length : Nat) : Rat) • ln 2 ≤
          ((7938921 * N * (k - 1) : Nat) : Rat) • ln 2 := by
        have hr := Rat.natCast_le_natCast.mpr hcoeff
        have hd := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((7938921 * N * (k - 1) : Nat) : Rat) - ((1000000 * (batcherSortPruned N k).length : Nat) : Rat)) ln2_nonneg
        rw [QReal.smul_zero, QReal.sub_smul] at hd
        exact qreal_sub_nonneg_iff.mp hd
      have hstep2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (7938921 * N)) hln_le
      rw [QReal.smul_smul, ← Rat.natCast_mul] at hstep2
      exact QReal.le_trans hstep1 hstep2

end ReserveLiftPeriod12

end
