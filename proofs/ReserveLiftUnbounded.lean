module

public import ReserveLiftUnboundedHelp

/-!
# `ReserveLiftUnbounded`: Unbounded-Width (`N > 2 ^ 80`) `12.133736 * N * log₂ N` Theorem

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Wires `ReserveLiftUnboundedHelp`, `ReserveLiftGlobal.exists_global_sort_of_le`, and
`ReserveLiftPeriod12.iterate_crossing_unbounded` to prove `≤ 12.133736 * N * log₂ N`
for every integer `N > 2 ^ 80`.
-/

@[expose] public section

namespace ReserveLiftUnbounded

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftOpenMeanCert ReserveLiftAuxLane ReserveLiftLaneTable ReserveLiftLaneCert ReserveLiftLaneBridge
open ReserveLiftBaseSort ReserveLiftFinish ReserveLiftLog44 ReserveLiftLogBridge
open ReserveLiftPeriod12 ReserveLiftGlobal ReserveLiftAccountCore ReserveLiftAccountFinish
open ReserveLiftUnboundedHelp

def checkUnboundedInit (V : Array Nat) (p : GlobalStepParams) : Bool :=
  isValidG p.g && decide (6 ≤ p.i) && decide (p.i ≤ 20) && decide (p.i < V.size) &&
  decide (1 ≤ p.d) && decide (p.d ≤ 25) && decide (p.q = 0) && decide (44 ≤ V.size) &&
  decide (0 < p.sNum) && decide (0 < p.sDen) && decide (0 < p.dNum) && decide (0 < p.dDen) &&
  let powI := 2 ^ p.i
  let I_hi1 : Int := (logRatio44 (powI + 1) 1).2 + 1
  let I_den : Int := (U44 * powI : Nat)
  let lnO : Int := (logRatio44 (8 * L80) 1).2
  let openRate : Int := 8 * (p.dNum : Int) * (p.dNum : Int) * I_den - I_hi1 * (p.dDen : Int) * (p.dDen : Int)
  let openOk : Bool := decide (0 < openRate) &&
    decide (lnO * (p.dDen : Int) * (p.dDen : Int) * (powI : Int) < (L80 : Int) * openRate)
  let Ad := laneAd p.d
  let mb1 := laneMaxB1 p.d
  let muN := muBoundNum p.g
  let b0Ok : Bool := decide ((muN * p.dDen + p.dNum * 1000000) * p.sDen * D50 ≤ p.sNum * Ad * 1000000 * p.dDen)
  let lnT : Int := (logRatio44 (315 * 8 * p.sNum * L80 * mb1) (p.sDen * D50)).2
  let tblRate : Int := (p.sNum : Int) * (laneH : Int) * I_den - I_hi1 * (p.sDen : Int) * (D50 : Int)
  let tblOk : Bool := decide (0 < tblRate) &&
    decide ((p.d : Int) * (lnT + 24 * (U44 : Int)) * (p.sDen : Int) * (D50 : Int) * (powI : Int) < (L80 : Int) * tblRate)
  let loadOk : Bool := decide (2560 * 5 * p.sNum * laneT ≤ 2 * 23 * p.sDen * D50)
  let cInit := (baseScaled V p * (2 ^ 60 + 1) + 2 ^ 60 - 1) / 2 ^ 60
  let cTail := (4096 * 22 * V_SCALE + 4094) / 4095 + 1
  let resOk : Bool := (List.range 12).all fun r =>
    let ell := 38 + r
    let fb := fin0RateScaled V (ell - 6)
    let cFin := (fb * (2 ^ 36 + 1) + 2 ^ 36 - 1) / 2 ^ 36
    decide (12 * rlPDen * (cInit + cTail + cFin) ≤ ell * rlPNum * V_SCALE)
  openOk && b0Ok && tblOk && loadOk && resOk

private theorem exists_unbounded_fin {V : Array Nat} (hV : DyadicTableValid V)
    (hper : HasCrossingPeriod12 rlPNum rlPDen) {N k P sNum sDen : Nat}
    (hN80 : L80 < N) (hpowL : 2 ^ (k - 1) < N) (hpowU : N ≤ 2 ^ k) (hk81 : 81 ≤ k)
    (hNP : N ≤ P) (hP_le : P ≤ N + 2 ^ 20) (hV44 : 44 ≤ V.size)
    (hsDen : 0 < sDen) (hload : 2560 * 5 * sNum * laneT ≤ 2 * 23 * sDen * D50) :
    let t := (k - 39) / 12
    let ell := k - 1 - 12 * t
    let cTail := (4096 * 22 * V_SCALE + 4094) / 4095 + 1
    let cFin := (fin0RateScaled V (ell - 6) * (2 ^ 36 + 1) + 2 ^ 36 - 1) / 2 ^ 36
    let σ : Rat := ((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)
    38 ≤ ell ∧ ell ≤ 49 ∧ 12 * t + ell = k - 1 ∧
    ∃ finNet : List (Nat × Nat),
      (∀ e ∈ finNet, e.1 < e.2 ∧ e.2 < P) ∧
      rlPDen * (V_SCALE * finNet.length) ≤
        (t * rlPNum * V_SCALE + rlPDen * (cTail + cFin)) * N ∧
      ∀ u, (cutError P u : Rat) < σ * (laneT : Rat) → IsSorted P (applyCEs finNet u) := by
  intro t ell cTail cFin σ
  have ⟨h38, h49, hsum, pNet, hpVal, hpLen, hpErr⟩ := iterate_crossing_unbounded hper (N := P) (k := k) (by omega) hk81
  let b := ell - 6
  obtain ⟨sB, hsB, hsB_len⟩ := hV b (by omega)
  obtain ⟨fNet, hfVal, hfLen, hfSort⟩ := exists_exactFinish_F0 (b := b) (N := P) (C_b := sB.length)
    ⟨sB, hsB, Nat.le_refl _⟩
  refine ⟨h38, h49, hsum, pNet ++ fNet, fun e he => (List.mem_append.mp he).elim (hpVal e) (hfVal e), ?_, ?_⟩
  · have hp_lin := unbounded_pnet_cost hpowL hk81 hP_le rfl hpLen
    have hf_lin := unbounded_fnet_cost hN80 hP_le (by omega : b ≤ 43) hsB_len hfLen
    rw [List.length_append, Nat.mul_add, Nat.mul_add]
    have hmul := Nat.mul_le_mul_left rlPDen hf_lin
    have heq : (t * rlPNum * V_SCALE + rlPDen * cTail) * N + rlPDen * (cFin * N) =
        (t * rlPNum * V_SCALE + rlPDen * (cTail + cFin)) * N := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_assoc, ← Nat.mul_add]
    dsimp only [t, ell, cTail, cFin, b] at hp_lin hmul heq ⊢; omega
  · intro u hu; rw [applyCEs_append]
    have h2P5 : 2 * P ≤ 5 * 2 ^ (k - 1) := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv => lhs; rw [show k = (k - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      have h221 : 2 * 2 ^ 20 ≤ 2 ^ (k - 1) := by
        have h1 : 2 * 2 ^ 20 = 2 ^ 21 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h2N : 2 * N ≤ 4 * 2 ^ (k - 1) := by
        have := Nat.mul_le_mul_left 2 hpowU
        rw [h2k, ← Nat.mul_assoc] at this; exact this
      calc 2 * P ≤ 2 * (N + 2 ^ 20) := Nat.mul_le_mul_left 2 hP_le
        _ = 2 * N + 2 * 2 ^ 20 := Nat.mul_add 2 N (2 ^ 20)
        _ ≤ 4 * 2 ^ (k - 1) + 2 ^ (k - 1) := Nat.add_le_add h2N h221
        _ = 5 * 2 ^ (k - 1) := by rw [← Nat.succ_mul]
    have hD50 : 0 < D50 := by decide
    have hsig := sigma_laneT_le_ratio (sNum := sNum) (Nat.le_refl P) hsDen
    have hlt : (cutError P u : Rat) < ((sNum * laneT * P : Nat) : Rat) / ((sDen * D50 : Nat) : Rat) := by grind
    have h2560 : 2560 * cutError P u ≤ 23 * 2 ^ (k - 1) := by
      have hprod : 2 * (2560 * (sNum * laneT * P)) ≤ 2 * (23 * 2 ^ (k - 1) * (sDen * D50)) :=
        calc 2 * (2560 * (sNum * laneT * P))
            = 2560 * sNum * laneT * (2 * P) := by ac_rfl
          _ ≤ 2560 * sNum * laneT * (5 * 2 ^ (k - 1)) := Nat.mul_le_mul_left _ h2P5
          _ = 2560 * 5 * sNum * laneT * 2 ^ (k - 1) := by ac_rfl
          _ ≤ 2 * 23 * sDen * D50 * 2 ^ (k - 1) := Nat.mul_le_mul_right _ hload
          _ = 2 * (23 * 2 ^ (k - 1) * (sDen * D50)) := by ac_rfl
      exact mul_nat_le_of_rat_lt_ratio (Nat.mul_pos hsDen hD50) hlt (Nat.le_of_mul_le_mul_left hprod (by omega))
    exact hfSort _ (hpErr u h2560)

private theorem unbounded_init_cost {V : Array Nat} {N P numRuns m rLen : Nat} (p : GlobalStepParams)
    (hg : p.g = 4 ∨ p.g = 8 ∨ p.g = 16 ∨ p.g = 32 ∨ p.g = 64)
    (hP_def : P = numRuns * 2 ^ p.i) (hP_eq : m * p.g = numRuns * 2 ^ p.i)
    (hN80 : L80 < N) (hP_le : P ≤ N + 2 ^ 20) (hrLen : V_SCALE * rLen ≤ V[p.i]! * 2 ^ p.i) :
    let cInit := (baseScaled V p * (2 ^ 60 + 1) + 2 ^ 60 - 1) / 2 ^ 60
    V_SCALE * (numRuns * rLen + m * smallSortCost p.g + 2 * (p.q + p.d) * P) ≤ cInit * N := by
  intro cInit
  have h1 : V_SCALE * (numRuns * rLen) ≤ V[p.i]! * P :=
    calc V_SCALE * (numRuns * rLen) = numRuns * (V_SCALE * rLen) := by ac_rfl
      _ ≤ numRuns * (V[p.i]! * 2 ^ p.i) := Nat.mul_le_mul_left numRuns hrLen
      _ = V[p.i]! * P := by rw [hP_def]; ac_rfl
  have h2 : V_SCALE * (m * smallSortCost p.g) = smallCostScaled p.g * P :=
    calc V_SCALE * (m * smallSortCost p.g) = m * (V_SCALE * smallSortCost p.g) := by ac_rfl
      _ = m * (p.g * smallCostScaled p.g) := by rw [smallCostScaled_mul hg]
      _ = smallCostScaled p.g * (m * p.g) := by ac_rfl
      _ = smallCostScaled p.g * P := by rw [hP_eq, ← hP_def]
  have h3 : V_SCALE * (2 * (p.q + p.d) * P) = 2 * (p.q + p.d) * V_SCALE * P := by ac_rfl
  have hbaseP : V_SCALE * (numRuns * rLen + m * smallSortCost p.g + 2 * (p.q + p.d) * P) ≤ baseScaled V p * P := by
    rw [Nat.mul_add, Nat.mul_add, h2, h3]; unfold baseScaled; simp only [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
  have hP60 : 2 ^ 60 * P ≤ (2 ^ 60 + 1) * N := by
    have h1' := Nat.mul_le_mul_left (2 ^ 60) hP_le; rw [Nat.mul_add] at h1'
    have h2' : 2 ^ 60 * 2 ^ 20 = L80 := by unfold L80; rw [← Nat.pow_add]
    rw [h2'] at h1'; rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans h1' (Nat.add_le_add_left (Nat.le_of_lt hN80) _)
  have h260 : 0 < 2 ^ 60 := Nat.pow_pos (by omega)
  have hcI := ceil_div_mul_ge (baseScaled V p * (2 ^ 60 + 1)) (2 ^ 60) h260
  have h60 : 2 ^ 60 * (V_SCALE * (numRuns * rLen + m * smallSortCost p.g + 2 * (p.q + p.d) * P)) ≤ 2 ^ 60 * (cInit * N) :=
    calc 2 ^ 60 * (V_SCALE * (numRuns * rLen + m * smallSortCost p.g + 2 * (p.q + p.d) * P))
        ≤ 2 ^ 60 * (baseScaled V p * P) := Nat.mul_le_mul_left _ hbaseP
      _ = baseScaled V p * (2 ^ 60 * P) := by ac_rfl
      _ ≤ baseScaled V p * ((2 ^ 60 + 1) * N) := Nat.mul_le_mul_left _ hP60
      _ = baseScaled V p * (2 ^ 60 + 1) * N := by ac_rfl
      _ ≤ cInit * 2 ^ 60 * N := Nat.mul_le_mul_right N hcI
      _ = 2 ^ 60 * (cInit * N) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h60 h260

private theorem finish_ratio_12133736 {N k len : Nat} (hpowL : 2 ^ (k - 1) < N)
    (h12 : 12 * rlPDen * len ≤ (k - 1) * rlPNum * N) :
    ((1000000 * len : Nat) : Rat) • ln 2 ≤ ((12133736 * N : Nat) : Rat) • ln (N : Rat) := by
  have h1213 : 1000000 * rlPNum ≤ 12133736 * (12 * rlPDen) := by decide
  have hcoeff : 1000000 * len ≤ 12133736 * N * (k - 1) := by
    have h1 : 12 * rlPDen * (1000000 * len) ≤ 12 * rlPDen * (12133736 * N * (k - 1)) :=
      calc 12 * rlPDen * (1000000 * len) = 1000000 * (12 * rlPDen * len) := by ac_rfl
        _ ≤ 1000000 * ((k - 1) * rlPNum * N) := Nat.mul_le_mul_left 1000000 h12
        _ = (1000000 * rlPNum) * (N * (k - 1)) := by ac_rfl
        _ ≤ 12133736 * (12 * rlPDen) * (N * (k - 1)) := Nat.mul_le_mul_right _ h1213
        _ = 12 * rlPDen * (12133736 * N * (k - 1)) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos (by decide) (by decide))
  have hln_le : ((k - 1 : Nat) : Rat) • ln 2 ≤ ln (N : Rat) := by
    rw [← ln_pow (by decide : (0 : Rat) < 2) (k - 1),
        show (2 : Rat) ^ (k - 1) = ((2 ^ (k - 1) : Nat) : Rat) by rw [Rat.natCast_pow]; rfl]
    exact ln_mono (rat_natCast_pos (Nat.pow_pos (by omega))) (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hpowL))
  have hstep1 : ((1000000 * len : Nat) : Rat) • ln 2 ≤ ((12133736 * N * (k - 1) : Nat) : Rat) • ln 2 := by
    have hr := Rat.natCast_le_natCast.mpr hcoeff
    have hd := QReal.smul_le_smul_of_nonneg (by grind : 0 ≤ ((12133736 * N * (k - 1) : Nat) : Rat) - ((1000000 * len : Nat) : Rat)) ln2_nonneg
    rw [QReal.smul_zero, QReal.sub_smul] at hd; exact qreal_sub_nonneg_iff.mp hd
  have hstep2 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg (12133736 * N)) hln_le
  rw [QReal.smul_smul, ← Rat.natCast_mul] at hstep2
  exact QReal.le_trans hstep1 hstep2

private theorem unbounded_combine_cost {N k t ell len initLen finLen cInit cTail cFin : Nat}
    (hsum : 12 * t + ell = k - 1)
    (hlen : len ≤ initLen + finLen)
    (hinit : V_SCALE * initLen ≤ cInit * N)
    (hfin : rlPDen * (V_SCALE * finLen) ≤ (t * rlPNum * V_SCALE + rlPDen * (cTail + cFin)) * N)
    (hres : 12 * rlPDen * (cInit + cTail + cFin) ≤ ell * rlPNum * V_SCALE) :
    12 * rlPDen * len ≤ (k - 1) * rlPNum * N := by
  have htot : rlPDen * (V_SCALE * len) ≤ (t * rlPNum * V_SCALE + rlPDen * (cInit + cTail + cFin)) * N := by
    have hm1 := Nat.mul_le_mul_left rlPDen (Nat.mul_le_mul_left V_SCALE hlen)
    rw [Nat.mul_add, Nat.mul_add] at hm1
    have hadd := Nat.add_le_add (Nat.mul_le_mul_left rlPDen hinit) hfin
    have heq : rlPDen * (cInit * N) + (t * rlPNum * V_SCALE + rlPDen * (cTail + cFin)) * N =
        (t * rlPNum * V_SCALE + rlPDen * (cInit + cTail + cFin)) * N := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm (rlPDen * cInit), Nat.add_assoc, ← Nat.mul_add,
          Nat.add_comm (cTail + cFin), ← Nat.add_assoc]
    exact Nat.le_trans hm1 (heq ▸ hadd)
  have h12V : V_SCALE * (12 * rlPDen * len) ≤ V_SCALE * ((k - 1) * rlPNum * N) :=
    calc V_SCALE * (12 * rlPDen * len)
        = 12 * (rlPDen * (V_SCALE * len)) := by ac_rfl
      _ ≤ 12 * ((t * rlPNum * V_SCALE + rlPDen * (cInit + cTail + cFin)) * N) := Nat.mul_le_mul_left 12 htot
      _ = 12 * t * rlPNum * V_SCALE * N + 12 * rlPDen * (cInit + cTail + cFin) * N := by
          rw [← Nat.mul_assoc, Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
      _ ≤ 12 * t * rlPNum * V_SCALE * N + ell * rlPNum * V_SCALE * N := Nat.add_le_add_left (Nat.mul_le_mul_right N hres) _
      _ = V_SCALE * ((k - 1) * rlPNum * N) := by
          rw [← Nat.add_mul, ← Nat.add_mul, show 12 * t * rlPNum + ell * rlPNum = (12 * t + ell) * rlPNum by rw [Nat.add_mul], hsum]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h12V (by decide : 0 < V_SCALE)

theorem exists_unbounded_sort_of_check {V : Array Nat} (hV : DyadicTableValid V)
    (hper : HasCrossingPeriod12 rlPNum rlPDen) (p : GlobalStepParams)
    (hchk : checkUnboundedInit V p = true) :
    ∀ N : Nat, L80 < N →
      ∃ net : List (Nat × Nat), IsSortingNet N net ∧
        ((1000000 * net.length : Nat) : Rat) • ln 2 ≤ ((12133736 * N : Nat) : Rat) • ln (N : Rat) := by
  unfold checkUnboundedInit at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgB, hi6⟩, hi20⟩, hiV⟩, hd1⟩, hd25⟩, hq0⟩, hV44⟩,
    hsNum⟩, hsDen⟩, hdNum⟩, hdDen⟩,
    ⟨⟨⟨⟨⟨hOpenRate, hOpenCond⟩, hB0nat⟩, ⟨hTblRate, hTblCond⟩⟩, hLoad⟩, hResAll⟩⟩
  have hg : p.g = 4 ∨ p.g = 8 ∨ p.g = 16 ∨ p.g = 32 ∨ p.g = 64 := by
    unfold isValidG at hgB; simp only [Bool.or_eq_true, beq_iff_eq] at hgB; grind
  intro N hN80
  have hN2 : 2 ≤ N := Nat.le_trans (Nat.succ_le_succ (Nat.pow_pos (by omega : 0 < 2))) hN80
  let k := (N - 1).log2 + 1
  have hpowL : 2 ^ (k - 1) < N := by
    have := Nat.log2_self_le (n := N - 1) (by omega); dsimp only [k]; rw [Nat.add_sub_cancel]; omega
  have hpowU : N ≤ 2 ^ k := by have := Nat.lt_log2_self (n := N - 1); dsimp only [k]; omega
  have hk81 : 81 ≤ k := by
    by_cases h : 81 ≤ k; · exact h
    · have hk80 : 2 ^ k ≤ L80 := Nat.pow_le_pow_right (by omega) (by omega)
      exact absurd (Nat.lt_of_lt_of_le hN80 (Nat.le_trans hpowU hk80)) (Nat.lt_irrefl _)
  let numRuns := (N + 2 ^ p.i - 1) / 2 ^ p.i
  let P := numRuns * 2 ^ p.i
  let m := numRuns * (2 ^ p.i / p.g)
  have ⟨hm_pos, hP_eq, hNP⟩ := padded_runs_spec (by omega : 1 ≤ N) hi6 hg
  have hP80 : L80 ≤ P := Nat.le_trans (Nat.le_of_lt hN80) hNP
  have hP_le : P ≤ N + 2 ^ 20 := by
    have hd := Nat.div_mul_le_self (N + 2 ^ p.i - 1) (2 ^ p.i)
    have h20 : 2 ^ p.i ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) hi20
    dsimp only [P, numRuns]; omega
  have ⟨h38, h49, hsum, fNet, hfVal, hfLen, hfSort⟩ :=
    exists_unbounded_fin hV hper hN80 hpowL hpowU hk81 hNP hP_le hV44 hsDen hLoad
  have hmb1_pos : 0 < laneMaxB1 p.d := by
    have h := (lane_row_sound (p.d - 1) (by omega)).2.2.2.2.1 0 (by decide)
    have hle := laneRow_head_le_maxB1 (r := p.d - 1) (d := p.d) (by omega) hd25; omega
  let σ : Rat := ((p.sNum : Rat) / (p.sDen : Rat)) * (P : Rat) / (D50 : Rat)
  let δ : Rat := (p.dNum : Rat) / (p.dDen : Rat)
  have hPpos : 0 < P := Nat.lt_of_lt_of_le (by omega) hNP
  have hσ_pos : 0 < σ := rat_div_pos (rat_mul_pos (rat_div_pos (rat_natCast_pos hsNum) (rat_natCast_pos hsDen)) (rat_natCast_pos hPpos)) (rat_natCast_pos (by decide))
  have hδ_pos : 0 < δ := rat_div_pos (rat_natCast_pos hdNum) (rat_natCast_pos hdDen)
  obtain ⟨rNet, hrNet, hrLen⟩ := hV p.i hiV
  obtain ⟨net, hsort, hlen⟩ := exists_global_sort_of_le (C_i := rNet.length) (C_g := smallSortCost p.g)
    (C_fin := fNet.length) (N := N) (B0 := σ * (laneAd p.d : Rat)) (B_min := 0)
    hm_pos hg hP_eq (by decide : 0 < laneM) (by decide : 0 < laneT)
    ⟨rNet, hrNet, Nat.le_refl _⟩ (exists_smallSort hg) (lanePrefix p.d) (lanePrefix_valid p.d hd1 hd25)
    hσ_pos hδ_pos (by rw [hP_eq]; have h := global_b0_le (P := P) (q := 0) hsDen hdDen (by simpa using hB0nat); dsimp only at h; rw [Rat.pow_zero, Rat.mul_one] at h; exact h)
    (Or.inl hq0) (by rw [topRow_lanePrefix_last p.d hd1 hd25, hq0]; unfold auxBound; simp [Rat.pow_zero, Rat.mul_one])
    (by rw [hP_eq]; exact unbounded_open_cond hP80 hi20 hdDen hOpenRate hOpenCond)
    (by rw [hP_eq, lanePrefix_length]; exact unbounded_tbl_cond hP80 hi20 hd25 hsNum hsDen hmb1_pos hTblRate hTblCond)
    (by rw [hP_eq]; exact ⟨fNet, hfVal, Nat.le_refl _, hfSort⟩) (by omega) (by rw [hP_eq]; exact hNP)
  refine ⟨net, hsort, finish_ratio_12133736 hpowL ?_⟩
  let t := (k - 39) / 12; let ell := k - 1 - 12 * t
  have hres := decide_eq_true_eq.mp (List.all_eq_true.mp hResAll (ell - 38) (List.mem_range.mpr (by omega)))
  rw [show 38 + (ell - 38) = ell by omega] at hres
  have hbase_N := unbounded_init_cost p hg rfl hP_eq hN80 hP_le hrLen
  rw [lanePrefix_length, hP_eq] at hlen
  exact unbounded_combine_cost hsum hlen hbase_N hfLen hres

end ReserveLiftUnbounded

end
