module

public import ReserveLiftGlobal
public import ReserveLiftLogBridge
public import ReserveLiftPeriod12

/-!
# `ReserveLiftAccountCore`: Scaled Dyadic Table & Interval-Uniform Global Contraction

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides `V_SCALE` (`10^9`), `DyadicTableValid`, `GlobalStepParams`, `checkGlobalConds`,
and `exists_global_sort_interval_raw` wiring `ReserveLiftGlobal.exists_global_sort_of_le`
uniformly across any interval `[L, U]`.
-/

@[expose] public section

namespace ReserveLiftAccountCore

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftOpenMeanCert ReserveLiftOpeningWords ReserveLiftAuxLane
open ReserveLiftLaneTable ReserveLiftLaneCert ReserveLiftLaneBridge
open ReserveLiftBaseSort ReserveLiftLog44 ReserveLiftGlobal ReserveLiftLogBridge ReserveLiftPeriod12

/-! ### Section 1: Scaled Dyadic Table & Small Sorters -/

def V_SCALE : Nat := 1000000000

def DyadicTableValid (V : Array Nat) : Prop :=
  ∀ k, k < V.size → ∃ net : List (Nat × Nat),
    IsSortingNet (2 ^ k) net ∧ V_SCALE * net.length ≤ V[k]! * 2 ^ k

def smallSortCost : Nat → Nat
  | 4 => 5 | 8 => 19 | 16 => 60 | 32 => 185 | 64 => 521 | _ => 0

def smallCostScaled (g : Nat) : Nat := (V_SCALE / g) * smallSortCost g

theorem smallCostScaled_mul {g : Nat} (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64) :
    g * smallCostScaled g = V_SCALE * smallSortCost g := by
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

theorem exists_smallSort {g : Nat} (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64) :
    ∃ sg : List (Nat × Nat), IsSortingNet g sg ∧ sg.length ≤ smallSortCost g := by
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · rcases exists_sort4_5 with ⟨s, hs, hl⟩; exact ⟨s, hs, by simp [smallSortCost, hl]⟩
  · rcases exists_sort8_19 with ⟨s, hs, hl⟩; exact ⟨s, hs, by simp [smallSortCost, hl]⟩
  · rcases exists_sort16_60 with ⟨s, hs, hl⟩; exact ⟨s, hs, by simp [smallSortCost, hl]⟩
  · rcases exists_sort32_185 with ⟨s, hs, hl⟩; exact ⟨s, hs, by simp [smallSortCost, hl]⟩
  · rcases exists_sort64_521 with ⟨s, hs, hl⟩; exact ⟨s, hs, by simp [smallSortCost, hl]⟩

/-! ### Section 2: Global Step Parameters & Checker -/

structure GlobalStepParams where
  i : Nat
  g : Nat
  d : Nat
  q : Nat
  sNum : Nat
  sDen : Nat
  dNum : Nat
  dDen : Nat
  tPer : Nat
  m0 : Nat
  b : Nat
  h : Nat
  a : Nat

def isValidG (g : Nat) : Bool :=
  g == 4 || g == 8 || g == 16 || g == 32 || g == 64

def paddedRuns (U i : Nat) : Nat :=
  ((U + 2 ^ i - 1) / 2 ^ i) * 2 ^ i

def baseScaled (V : Array Nat) (p : GlobalStepParams) : Nat :=
  V[p.i]! + smallCostScaled p.g + 2 * (p.q + p.d) * V_SCALE

def checkGlobalConds (L U : Nat) (p : GlobalStepParams) : Bool :=
  isValidG p.g && decide (6 ≤ p.i) && decide (1 ≤ p.d) && decide (p.d ≤ 25) &&
  decide (0 < p.sNum) && decide (0 < p.sDen) && decide (0 < p.dNum) && decide (0 < p.dDen) &&
  let P_U := paddedRuns U p.i
  let powI := 2 ^ p.i
  let I_hi : Int := (logRatio44 (powI + 1) 1).2
  let I_den : Int := (U44 * powI : Nat)
  let lnO : Int := (logRatio44 (4 * (P_U + 1)) 1).2
  let openRate : Int := 8 * (p.dNum : Int) * (p.dNum : Int) * I_den - I_hi * (p.dDen : Int) * (p.dDen : Int)
  let openOk : Bool := decide (0 < openRate) &&
    decide (lnO * (p.dDen : Int) * (p.dDen : Int) * (powI : Int) < (L : Int) * openRate)
  let Ad := laneAd p.d
  let mb1 := laneMaxB1 p.d
  let muN := muBoundNum p.g
  let b0Ok : Bool := decide (((muN * p.dDen + p.dNum * 1000000) * 613 ^ p.q) * p.sDen * D50 ≤
    p.sNum * Ad * 1000000 * p.dDen * 1000 ^ p.q)
  let auxOk : Bool :=
    if p.q == 0 then true
    else
      let lnA : Int := (logRatio44 (4 * max 1 p.q) 1).2
      let auxRate : Int := 31 * (p.sNum : Int) * (Ad : Int) * I_den -
        I_hi * 100000 * (p.sDen : Int) * (D50 : Int)
      decide (10000 * p.sDen * D50 ≤ p.sNum * L * Ad) &&
      decide (0 < auxRate) &&
      decide (lnA * 100000 * (p.sDen : Int) * (D50 : Int) * (powI : Int) < (L : Int) * auxRate)
  let lnT : Int := (logRatio44 (315 * 8 * p.sNum * P_U * mb1) (p.sDen * D50)).2
  let tblRate : Int := (p.sNum : Int) * (laneH : Int) * I_den - I_hi * (p.sDen : Int) * (D50 : Int)
  let tblOk : Bool := decide (0 < tblRate) &&
    decide ((p.d : Int) * (lnT + 24 * (U44 : Int)) * (p.sDen : Int) * (D50 : Int) * (powI : Int) < (L : Int) * tblRate)
  openOk && b0Ok && auxOk && tblOk

/-! ### Section 3: Algebraic Helpers for `B0` and `B_min` -/

theorem pow_cancel_613 (q : Nat) : ((1000 / 613 : Rat) ^ q) * ((613 / 1000 : Rat) ^ q) = 1 := by
  induction q with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have h1 : (1000 / 613 : Rat) * (613 / 1000 : Rat) = 1 := by
      rw [Rat.div_def, Rat.div_def]
      calc (1000 : Rat) * 613⁻¹ * (613 * 1000⁻¹) = (1000 * 1000⁻¹) * (613⁻¹ * 613) := by grind
        _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ (by grind), Rat.inv_mul_cancel _ (by grind)]
        _ = 1 := Rat.one_mul 1
    calc ((1000 / 613 : Rat) ^ k * (1000 / 613 : Rat)) * ((613 / 1000 : Rat) ^ k * (613 / 1000 : Rat))
        = ((1000 / 613 : Rat) ^ k * (613 / 1000 : Rat) ^ k) * ((1000 / 613 : Rat) * (613 / 1000 : Rat)) := by grind
      _ = 1 * 1 := by rw [ih, h1]
      _ = 1 := Rat.one_mul 1

private theorem pow_613_div (q : Nat) : (613 / 1000 : Rat) ^ q = ((613 : Rat) ^ q) / ((1000 : Rat) ^ q) := by
  induction q with
  | zero => simp [Rat.pow_zero, rat_div_one]
  | succ k ih =>
    have h1000 : (1000 : Rat) ^ k ≠ 0 := by have := rat_pow_pos (by grind : (0 : Rat) < 1000) k; grind
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def,
        rat_inv_mul_pair h1000 (by grind : (1000 : Rat) ≠ 0)]; grind

theorem global_b0_le {P g d q sNum sDen dNum dDen : Nat} (hsDen : 0 < sDen) (hdDen : 0 < dDen)
    (hB0nat : ((muBoundNum g * dDen + dNum * 1000000) * 613 ^ q) * sDen * D50 ≤
      sNum * laneAd d * 1000000 * dDen * 1000 ^ q) :
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    (P : Rat) * (muBound g + (dNum : Rat) / (dDen : Rat)) ≤ σ * (laneAd d : Rat) * (1000 / 613 : Rat) ^ q := by
  intro σ
  have hD50 : 0 < D50 := by decide
  have hd0 : (dDen : Rat) ≠ 0 := by have := rat_natCast_pos hdDen; grind
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  have h1000_pos : (0 : Rat) < (1000 : Rat) ^ q := rat_pow_pos (by grind) q
  have hden_pos : (0 : Rat) < (1000000 : Rat) * (dDen : Rat) * ((1000 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat) :=
    rat_mul_pos (rat_mul_pos (rat_mul_pos (rat_mul_pos (by grind) (rat_natCast_pos hdDen)) h1000_pos) (rat_natCast_pos hsDen)) (rat_natCast_pos hD50)
  have hmu_eq : muBound g + (dNum : Rat) / (dDen : Rat) =
      ((muBoundNum g : Rat) * (dDen : Rat) + (dNum : Rat) * 1000000) / (1000000 * (dDen : Rat)) := by
    unfold muBound; rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hm : ((muBoundNum g : Rat) * (1000000 : Rat)⁻¹ + (dNum : Rat) * (dDen : Rat)⁻¹) * (1000000 * (dDen : Rat)) =
        (muBoundNum g : Rat) * (dDen : Rat) + (dNum : Rat) * 1000000 := by
      have ha : ((muBoundNum g : Rat) * (1000000 : Rat)⁻¹ + (dNum : Rat) * (dDen : Rat)⁻¹) * (1000000 * (dDen : Rat)) =
          (muBoundNum g : Rat) * (dDen : Rat) * ((1000000 : Rat)⁻¹ * 1000000) +
          (dNum : Rat) * 1000000 * ((dDen : Rat)⁻¹ * (dDen : Rat)) := by grind
      rw [ha, Rat.inv_mul_cancel _ (by grind), Rat.inv_mul_cancel _ hd0, Rat.mul_one, Rat.mul_one]
    have := congrArg (fun x => x * (1000000 * (dDen : Rat))⁻¹) hm
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one] at this; exact this
  have h1 : (muBound g + (dNum : Rat) / (dDen : Rat)) * (613 / 1000 : Rat) ^ q ≤
      ((sNum : Rat) / (sDen : Rat)) * (laneAd d : Rat) / (D50 : Rat) := by
    have hL : ((muBound g + (dNum : Rat) / (dDen : Rat)) * (613 / 1000 : Rat) ^ q) *
        ((1000000 : Rat) * (dDen : Rat) * ((1000 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat)) =
        (((muBoundNum g : Rat) * (dDen : Rat) + (dNum : Rat) * 1000000) * (613 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat) := by
      rw [hmu_eq, pow_613_div q, Rat.div_def, Rat.div_def]
      calc _ = (((muBoundNum g : Rat) * (dDen : Rat) + (dNum : Rat) * 1000000) * (613 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat) *
            ((1000000 * (dDen : Rat))⁻¹ * (1000000 * (dDen : Rat))) * (((1000 : Rat) ^ q)⁻¹ * (1000 : Rat) ^ q) := by grind
        _ = _ := by rw [Rat.inv_mul_cancel _ (by grind), Rat.inv_mul_cancel _ (by grind), Rat.mul_one, Rat.mul_one]
    have hR : (((sNum : Rat) / (sDen : Rat)) * (laneAd d : Rat) / (D50 : Rat)) *
        ((1000000 : Rat) * (dDen : Rat) * ((1000 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat)) =
        (sNum : Rat) * (laneAd d : Rat) * 1000000 * (dDen : Rat) * (1000 : Rat) ^ q := by
      rw [Rat.div_def, Rat.div_def]
      calc _ = (sNum : Rat) * (laneAd d : Rat) * 1000000 * (dDen : Rat) * (1000 : Rat) ^ q *
            ((sDen : Rat)⁻¹ * (sDen : Rat)) * ((D50 : Rat)⁻¹ * (D50 : Rat)) := by grind
        _ = _ := by rw [Rat.inv_mul_cancel _ hs0, Rat.inv_mul_cancel _ hD0, Rat.mul_one, Rat.mul_one]
    have hcast : (((muBoundNum g : Rat) * (dDen : Rat) + (dNum : Rat) * 1000000) * (613 : Rat) ^ q) * (sDen : Rat) * (D50 : Rat) ≤
        (sNum : Rat) * (laneAd d : Rat) * 1000000 * (dDen : Rat) * (1000 : Rat) ^ q := by
      simpa [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hB0nat
    have hmul := rat_div_le_div_of_pos_right (hL.symm ▸ hR.symm ▸ hcast) hden_pos
    rwa [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at hmul
  have h1000_613 : (0 : Rat) ≤ 1000 / 613 := rat_div_nonneg (by grind) (by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (rat_mul_le_mul_of_nonneg_right h1 (rat_pow_nonneg h1000_613 q)) (rat_natCast_nonneg P)
  have hL2 : (P : Rat) * ((muBound g + (dNum : Rat) / (dDen : Rat)) * (613 / 1000 : Rat) ^ q * (1000 / 613 : Rat) ^ q) =
      (P : Rat) * (muBound g + (dNum : Rat) / (dDen : Rat)) := by
    calc _ = (P : Rat) * (muBound g + (dNum : Rat) / (dDen : Rat)) * (((1000 / 613 : Rat) ^ q) * ((613 / 1000 : Rat) ^ q)) := by grind
      _ = _ := by rw [pow_cancel_613 q, Rat.mul_one]
  have hR2 : (P : Rat) * (((sNum : Rat) / (sDen : Rat)) * (laneAd d : Rat) / (D50 : Rat) * (1000 / 613 : Rat) ^ q) =
      σ * (laneAd d : Rat) * (1000 / 613 : Rat) ^ q := by
    dsimp only [σ]; rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rwa [hL2, hR2] at h2

theorem global_bmin_ge {L P d sNum sDen : Nat} (hLP : L ≤ P) (hsDen : 0 < sDen)
    (hmin : 10000 * sDen * D50 ≤ sNum * L * laneAd d) :
    (10000 : Rat) ≤ (((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)) * (laneAd d : Rat) := by
  have hD50 : 0 < D50 := by decide
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  have h1 : 10000 * sDen * D50 ≤ sNum * P * laneAd d :=
    Nat.le_trans hmin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLP))
  have hden : (0 : Rat) < (sDen : Rat) * (D50 : Rat) := rat_mul_pos (rat_natCast_pos hsDen) (rat_natCast_pos hD50)
  have h3 := rat_div_le_div_of_pos_right (Rat.natCast_le_natCast.mpr h1) hden
  simp only [Rat.natCast_mul] at h3
  rw [Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0] at h3
  rw [Rat.div_def, Rat.div_def]
  have hL3 : (10000 : Rat) * (sDen : Rat) * (D50 : Rat) * ((sDen : Rat)⁻¹ * (D50 : Rat)⁻¹) = 10000 := by
    calc _ = 10000 * ((sDen : Rat) * (sDen : Rat)⁻¹) * ((D50 : Rat) * (D50 : Rat)⁻¹) := by grind
      _ = 10000 := by rw [Rat.mul_inv_cancel _ hs0, Rat.mul_inv_cancel _ hD0, Rat.mul_one, Rat.mul_one]
  rw [show ((10000 : Nat) : Rat) = 10000 from rfl, hL3] at h3; grind

/-! ### Section 4: Interval-Uniform Global Contraction Assembly -/

theorem padded_runs_spec {N i g : Nat} (hN1 : 1 ≤ N) (hi6 : 6 ≤ i)
    (hg : g = 4 ∨ g = 8 ∨ g = 16 ∨ g = 32 ∨ g = 64) :
    let numRuns := (N + 2 ^ i - 1) / 2 ^ i
    let m := numRuns * (2 ^ i / g)
    0 < m ∧ m * g = numRuns * 2 ^ i ∧ N ≤ numRuns * 2 ^ i := by
  intro numRuns m
  have h2i_pos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hNP : N ≤ numRuns * 2 ^ i := by
    have hdiv := Nat.div_add_mod (N + 2 ^ i - 1) (2 ^ i)
    have hmod := Nat.mod_lt (N + 2 ^ i - 1) h2i_pos
    dsimp only [numRuns]; rw [Nat.mul_comm] at hdiv; omega
  have h64_div : 2 ^ i = 64 * 2 ^ (i - 6) := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
  have hg_div : (2 ^ i / g) * g = 2 ^ i := by
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [h64_div] <;> omega
  have hnr : 0 < numRuns := by
    dsimp only [numRuns]
    have h1 := Nat.div_le_div_right (c := 2 ^ i) (show 1 * 2 ^ i ≤ N + 2 ^ i - 1 by omega)
    rwa [Nat.mul_div_cancel _ h2i_pos] at h1
  have hq : 0 < 2 ^ i / g := by
    have : g ≤ 2 ^ i := by
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [h64_div] <;>
        have := Nat.pow_pos (a := 2) (n := i - 6) (by omega) <;> omega
    exact Nat.div_pos this (by rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨Nat.mul_pos hnr hq, by dsimp only [m]; rw [Nat.mul_assoc, hg_div], hNP⟩

theorem exists_global_sort_interval_raw {V : Array Nat} (hV : DyadicTableValid V)
    {L U N C_fin : Nat} (p : GlobalStepParams)
    (hL1 : 1 ≤ L) (hLN : L ≤ N) (hNU : N ≤ U) (hiV : p.i < V.size)
    (hchk : checkGlobalConds L U p = true)
    (hfin : let P := ((N + 2 ^ p.i - 1) / 2 ^ p.i) * 2 ^ p.i
            let σ : Rat := ((p.sNum : Rat) / (p.sDen : Rat)) * (P : Rat) / (D50 : Rat)
            ∃ finNet, (∀ e ∈ finNet, e.1 < e.2 ∧ e.2 < P) ∧ finNet.length ≤ C_fin ∧
              ∀ u, (cutError P u : Rat) < σ * (laneT : Rat) → IsSorted P (applyCEs finNet u)) :
    let P := ((N + 2 ^ p.i - 1) / 2 ^ p.i) * 2 ^ p.i
    ∃ net : List (Nat × Nat), IsSortingNet N net ∧
      V_SCALE * net.length ≤ baseScaled V p * P + V_SCALE * C_fin := by
  unfold checkGlobalConds at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hgB, hi6⟩, hd1⟩, hd25⟩, hsNum⟩, hsDen⟩, hdNum⟩, hdDen⟩,
    ⟨⟨⟨⟨hOpenRate, hOpenCond⟩, hB0nat⟩, hAuxB⟩, ⟨hTblRate, hTblCond⟩⟩⟩
  have hg : p.g = 4 ∨ p.g = 8 ∨ p.g = 16 ∨ p.g = 32 ∨ p.g = 64 := by
    unfold isValidG at hgB; simp only [Bool.or_eq_true, beq_iff_eq] at hgB; grind
  let numRuns := (N + 2 ^ p.i - 1) / 2 ^ p.i
  let P := numRuns * 2 ^ p.i
  let m := numRuns * (2 ^ p.i / p.g)
  have ⟨hm_pos, hP_eq, hNP⟩ := padded_runs_spec (by omega : 1 ≤ N) hi6 hg
  have hPPU : P ≤ paddedRuns U p.i := Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
  have hLP : L ≤ P := Nat.le_trans hLN hNP
  let σ : Rat := ((p.sNum : Rat) / (p.sDen : Rat)) * (P : Rat) / (D50 : Rat)
  let δ : Rat := (p.dNum : Rat) / (p.dDen : Rat)
  have hD50 : 0 < D50 := by decide
  have hσ_pos : 0 < σ := rat_div_pos (rat_mul_pos (rat_div_pos (rat_natCast_pos hsNum) (rat_natCast_pos hsDen)) (rat_natCast_pos (by omega))) (rat_natCast_pos hD50)
  have hδ_pos : 0 < δ := rat_div_pos (rat_natCast_pos hdNum) (rat_natCast_pos hdDen)
  let B0 : Rat := σ * (laneAd p.d : Rat) * (1000 / 613 : Rat) ^ p.q
  let B_min : Rat := σ * (laneAd p.d : Rat)
  have hmb1_pos : 0 < laneMaxB1 p.d := by
    have h := (lane_row_sound (p.d - 1) (by omega)).2.2.2.2.1 0 (by decide)
    have hle := laneRow_head_le_maxB1 (r := p.d - 1) (d := p.d) (by omega) hd25; omega
  have haux_to_tbl : auxBound B0 p.q ≤ σ * ((topRow laneM laneT (lanePrefix p.d).reverse)[laneM - 1]! : Rat) := by
    rw [topRow_lanePrefix_last p.d hd1 hd25]; unfold auxBound; dsimp only [B0]
    rw [Rat.mul_assoc, pow_cancel_613 p.q, Rat.mul_one]; exact Rat.le_refl
  have haux_ok : p.q = 0 ∨ (10000 ≤ B_min ∧ (∀ t, t < p.q → B_min ≤ auxBound B0 t) ∧
      ¬ (QReal.ofRat ((31 / 100000 : Rat) * B_min) ≤ ((m * p.g : Nat) : Rat) • runEntropy p.i + ln ((4 * max 1 p.q : Nat) : Rat))) := by
    by_cases hq0 : p.q = 0
    · exact Or.inl hq0
    · simp only [show (p.q == 0) = false from beq_false_of_ne hq0, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hAuxB
      refine Or.inr ⟨global_bmin_ge hLP hsDen hAuxB.1.1, fun t ht => ?_, ?_⟩
      · have hB0_nn : 0 ≤ B0 := rat_mul_nonneg (rat_mul_nonneg (Rat.le_of_lt hσ_pos) (rat_natCast_nonneg (laneAd p.d)))
          (rat_pow_nonneg (rat_div_nonneg (by grind) (by grind)) p.q)
        have hge := auxBound_antitone hB0_nn (Nat.le_of_lt ht)
        have heq : auxBound B0 p.q = B_min := by unfold auxBound; dsimp only [B0, B_min]; rw [Rat.mul_assoc, pow_cancel_613 p.q, Rat.mul_one]
        rwa [heq] at hge
      · rw [hP_eq]; exact global_aux_cond hLP hsDen hAuxB.1.2 hAuxB.2
  obtain ⟨rNet, hrNet, hrLen⟩ := hV p.i hiV
  obtain ⟨net, hsort, hlen⟩ := exists_global_sort_of_le (C_i := rNet.length) (C_g := smallSortCost p.g)
    (C_fin := C_fin) (N := N) hm_pos hg hP_eq (by decide : 0 < laneM) (by decide : 0 < laneT)
    ⟨rNet, hrNet, Nat.le_refl _⟩ (exists_smallSort hg)
    (lanePrefix p.d) (lanePrefix_valid p.d hd1 hd25)
    hσ_pos hδ_pos (by rw [hP_eq]; exact global_b0_le hsDen hdDen hB0nat) haux_ok haux_to_tbl
    (by rw [hP_eq]; exact global_open_cond hLP hPPU hdDen hOpenRate hOpenCond)
    (by rw [hP_eq, lanePrefix_length]; exact global_tbl_cond hLP hPPU hsNum hsDen (by omega) hmb1_pos hTblRate hTblCond)
    (by rw [hP_eq]; exact hfin) (by omega) (by rw [hP_eq]; exact hNP)
  refine ⟨net, hsort, ?_⟩
  rw [lanePrefix_length, hP_eq] at hlen
  have h1 : V_SCALE * (numRuns * rNet.length) ≤ V[p.i]! * P := by
    have := Nat.mul_le_mul_left numRuns hrLen
    have ha : V_SCALE * (numRuns * rNet.length) = numRuns * (V_SCALE * rNet.length) := by ac_rfl
    have hb : numRuns * (V[p.i]! * 2 ^ p.i) = V[p.i]! * P := by dsimp only [P]; ac_rfl
    omega
  have h2 : V_SCALE * (m * smallSortCost p.g) = smallCostScaled p.g * P := by
    calc V_SCALE * (m * smallSortCost p.g) = m * (V_SCALE * smallSortCost p.g) := by ac_rfl
      _ = m * (p.g * smallCostScaled p.g) := by rw [smallCostScaled_mul hg]
      _ = smallCostScaled p.g * (m * p.g) := by ac_rfl
      _ = smallCostScaled p.g * P := by rw [hP_eq]
  have h3 : V_SCALE * (2 * (p.q + p.d) * P) = 2 * (p.q + p.d) * V_SCALE * P := by ac_rfl
  have hmul := Nat.mul_le_mul_left V_SCALE hlen
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul; unfold baseScaled; simp only [Nat.add_mul]
  dsimp only [P, numRuns, m] at h1 h2 h3 ⊢; omega

end ReserveLiftAccountCore

end
