module

public import ReserveLiftAccountCore

/-!
# `ReserveLiftAccountFinish`: Finish & Optional Period-12 Assembly

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Combines `ReserveLiftFinish` (`F(b, 0)` and Lemma `strip` `F_g(b, h)`) with optional
12-bit dyadic-block periods (`ReserveLiftPeriod12.iterate_crossing_period12`) into
`exists_finish_with_periods` with exact `V_SCALE`-scaled gate bounds.
-/

@[expose] public section

namespace ReserveLiftAccountFinish

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftLaneCert ReserveLiftBaseSort ReserveLiftFinish
open ReserveLiftLog44 ReserveLiftLogBridge ReserveLiftPeriod12 ReserveLiftAccountCore

def perRateScaled (tPer : Nat) : Nat :=
  if tPer == 0 then 0 else (tPer * rlPNum * V_SCALE + rlPDen - 1) / rlPDen

def finRateScaled (V : Array Nat) (p : GlobalStepParams) : Nat :=
  let L_blk := 2 ^ (p.b + p.h)
  let blockScaled :=
    if p.h == 0 then
      V[p.b]! * L_blk + V_SCALE * (2 * (p.b * L_blk + 1))
    else
      V[p.b + p.h]! * L_blk +
        V_SCALE * (2 * (2 * p.a * (p.b + 1) + 1) + ((p.b + 1) * (L_blk / 2) + (L_blk - 2 * p.a)))
  (blockScaled + L_blk - 1) / L_blk

def checkFinishLoad (V : Array Nat) (U : Nat) (p : GlobalStepParams) (allowPer : Bool) : Bool :=
  decide (p.b + p.h < V.size) && decide (p.h = 0 ∨ 2 ≤ p.h) &&
  decide (p.tPer = 0 ∨ allowPer = true) &&
  (if p.h == 0 then true else decide (1 ≤ p.a) && decide (p.a ≤ 2 ^ p.b)) &&
  let P_U := paddedRuns U p.i
  let target := if p.h == 0 then 2 ^ p.b else p.a
  if p.tPer == 0 then
    decide (p.sNum * laneT * P_U ≤ p.sDen * D50 * target)
  else
    decide (2560 * p.sNum * laneT * P_U ≤ 23 * 2 ^ p.m0 * p.sDen * D50) &&
    decide (23 * 2 ^ periodEndM p.tPer p.m0 ≤ 2560 * target)

theorem nat_le_of_rat_lt_ratio {x a b t : Nat} (hb : 0 < b)
    (hlt : (x : Rat) < (a : Rat) / (b : Rat)) (hle : a ≤ b * t) : x ≤ t := by
  have hbR : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have h1 : (a : Rat) / (b : Rat) ≤ (t : Rat) := by
    rw [rat_div_le_iff hbR, ← Rat.natCast_mul]; rw [Nat.mul_comm] at hle
    exact Rat.natCast_le_natCast.mpr hle
  have hlt2 : (x : Rat) < (t : Rat) := by grind
  have hltN : x < t := Rat.natCast_lt_natCast.mp hlt2
  omega

theorem mul_nat_le_of_rat_lt_ratio {x k a b t : Nat} (hb : 0 < b)
    (hlt : (x : Rat) < (a : Rat) / (b : Rat)) (hle : k * a ≤ t * b) : k * x ≤ t := by
  have hbR : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have h1 : (k : Rat) * (x : Rat) ≤ (k : Rat) * ((a : Rat) / (b : Rat)) :=
    Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt) (rat_natCast_nonneg k)
  have h2 : (k : Rat) * ((a : Rat) / (b : Rat)) ≤ (t : Rat) := by
    rw [← rat_mul_div_assoc, rat_div_le_iff hbR, ← Rat.natCast_mul, ← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr hle
  have h3 : ((k * x : Nat) : Rat) ≤ (t : Rat) := by rw [Rat.natCast_mul]; grind
  exact Rat.natCast_le_natCast.mp h3

theorem sigma_laneT_le_ratio {P P_U sNum sDen : Nat} (hPU : P ≤ P_U) (hsDen : 0 < sDen) :
    (((sNum : Rat) / (sDen : Rat)) * (P : Rat) / (D50 : Rat)) * (laneT : Rat) ≤
      ((sNum * laneT * P_U : Nat) : Rat) / ((sDen * D50 : Nat) : Rat) := by
  have hD50 : 0 < D50 := by decide
  have hs0 : (sDen : Rat) ≠ 0 := by have := rat_natCast_pos hsDen; grind
  have hD0 : (D50 : Rat) ≠ 0 := by have := rat_natCast_pos hD50; grind
  simp only [Rat.natCast_mul]; rw [Rat.div_def, Rat.div_def, Rat.div_def, rat_inv_mul_pair hs0 hD0]
  have hnn1 : 0 ≤ (sNum : Rat) * (laneT : Rat) := rat_mul_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
  have hnn2 : 0 ≤ (sDen : Rat)⁻¹ * (D50 : Rat)⁻¹ :=
    rat_mul_nonneg (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos hsDen))) (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos hD50)))
  have hnn : 0 ≤ (sNum : Rat) * (sDen : Rat)⁻¹ * (D50 : Rat)⁻¹ * (laneT : Rat) := by
    have := rat_mul_nonneg hnn1 hnn2; grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hPU) hnn; grind

theorem ceil_div_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at hdiv; omega

private theorem exists_pure_finish {V : Array Nat} (hV : DyadicTableValid V)
    {P : Nat} (p : GlobalStepParams)
    (hbV : p.b + p.h < V.size) (hh : p.h = 0 ∨ 2 ≤ p.h)
    (haOk : p.h = 0 ∨ (1 ≤ p.a ∧ p.a ≤ 2 ^ p.b)) :
    let L_blk := 2 ^ (p.b + p.h)
    let B_pad := ((P + L_blk - 1) / L_blk) * L_blk
    let target := if p.h = 0 then 2 ^ p.b else p.a
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < P) ∧
      V_SCALE * net.length ≤ finRateScaled V p * B_pad ∧
      ∀ v : Nat → Bool, cutError P v ≤ target → IsSorted P (applyCEs net v) := by
  intro L_blk B_pad target
  have hLpos : 0 < L_blk := Nat.pow_pos (by omega)
  obtain ⟨sL, hsL, hsL_len⟩ := hV (p.b + p.h) hbV
  rcases hh with hh0 | hh2
  · have hb_eq : p.b + p.h = p.b := by omega
    obtain ⟨net, hval, hlen, hsort⟩ := exists_exactFinish_F0 (b := p.b) (N := P) (C_b := sL.length)
      ⟨sL, by rwa [← hb_eq], Nat.le_refl _⟩
    refine ⟨net, hval, ?_, fun v hv => hsort v (by simpa [target, hh0] using hv)⟩
    have hmul := Nat.mul_le_mul_left V_SCALE hlen
    have hblk : V_SCALE * (sL.length + 2 * (p.b * 2 ^ p.b + 1)) ≤
        V[p.b]! * 2 ^ p.b + V_SCALE * (2 * (p.b * 2 ^ p.b + 1)) := by
      rw [Nat.mul_add, ← hb_eq]; omega
    have hceil := ceil_div_mul_ge (V[p.b]! * L_blk + V_SCALE * (2 * (p.b * L_blk + 1))) L_blk hLpos
    have hfin_eq : finRateScaled V p = (V[p.b]! * L_blk + V_SCALE * (2 * (p.b * L_blk + 1)) + L_blk - 1) / L_blk := by
      unfold finRateScaled; simp [hh0, L_blk]
    have hstep1 : V_SCALE * (((P + 2 ^ p.b - 1) / 2 ^ p.b) * (sL.length + 2 * (p.b * 2 ^ p.b + 1))) ≤
        ((P + L_blk - 1) / L_blk) * (finRateScaled V p * L_blk) := by
      have heq : 2 ^ p.b = L_blk := by dsimp only [L_blk]; rw [hb_eq]
      rw [heq] at hblk ⊢; rw [hfin_eq]
      have h1 : V_SCALE * (((P + L_blk - 1) / L_blk) * (sL.length + 2 * (p.b * L_blk + 1))) =
          ((P + L_blk - 1) / L_blk) * (V_SCALE * (sL.length + 2 * (p.b * L_blk + 1))) := by ac_rfl
      rw [h1]; exact Nat.mul_le_mul_left _ (Nat.le_trans hblk hceil)
    have hre : ((P + L_blk - 1) / L_blk) * (finRateScaled V p * L_blk) = finRateScaled V p * B_pad := by
      dsimp only [B_pad]; ac_rfl
    omega
  · have hne0 : p.h ≠ 0 := by omega
    have ⟨ha1, hab⟩ : 1 ≤ p.a ∧ p.a ≤ 2 ^ p.b := haOk.elim (fun h => absurd h hne0) id
    obtain ⟨net, hval, hlen, hsort⟩ := exists_stripFinish_Fg (b := p.b) (h := p.h) (a := p.a) (N := P)
      (C_L := sL.length) hh2 ha1 hab ⟨sL, hsL, Nat.le_refl _⟩
    refine ⟨net, hval, ?_, fun v hv => hsort v (by simpa [target, hne0] using hv)⟩
    let extra := 2 * (2 * p.a * (p.b + 1) + 1) + ((p.b + 1) * (L_blk / 2) + (L_blk - 2 * p.a))
    have hmul := Nat.mul_le_mul_left V_SCALE hlen
    have hblk : V_SCALE * (sL.length + extra) ≤ V[p.b + p.h]! * L_blk + V_SCALE * extra := by
      rw [Nat.mul_add]; exact Nat.add_le_add_right hsL_len _
    have hceil := ceil_div_mul_ge (V[p.b + p.h]! * L_blk + V_SCALE * extra) L_blk hLpos
    have hfin_eq : finRateScaled V p = (V[p.b + p.h]! * L_blk + V_SCALE * extra + L_blk - 1) / L_blk := by
      unfold finRateScaled; simp [show (p.h == 0) = false from beq_false_of_ne hne0, L_blk, extra]
    have hstep1 : V_SCALE * (((P + L_blk - 1) / L_blk) * (sL.length + extra)) ≤
        ((P + L_blk - 1) / L_blk) * (finRateScaled V p * L_blk) := by
      rw [hfin_eq]
      have h1 : V_SCALE * (((P + L_blk - 1) / L_blk) * (sL.length + extra)) =
          ((P + L_blk - 1) / L_blk) * (V_SCALE * (sL.length + extra)) := by ac_rfl
      rw [h1]; exact Nat.mul_le_mul_left _ (Nat.le_trans hblk hceil)
    have hre : ((P + L_blk - 1) / L_blk) * (finRateScaled V p * L_blk) = finRateScaled V p * B_pad := by
      dsimp only [B_pad]; ac_rfl
    have hmul' : V_SCALE * net.length ≤ V_SCALE * (((P + L_blk - 1) / L_blk) * (sL.length + extra)) := by
      dsimp only [L_blk, extra]; simpa [Nat.add_assoc] using hmul
    omega

theorem exists_finish_with_periods {V : Array Nat} (hV : DyadicTableValid V)
    {allowPer : Bool} (hper_opt : allowPer = true → HasCrossingPeriod12 rlPNum rlPDen)
    {U P : Nat} (p : GlobalStepParams) (hP1 : 1 ≤ P) (hPU : P ≤ paddedRuns U p.i)
    (hsDen : 0 < p.sDen) (hchk : checkFinishLoad V U p allowPer = true) :
    let L_blk := 2 ^ (p.b + p.h)
    let B_pad := ((P + L_blk - 1) / L_blk) * L_blk
    let σ : Rat := ((p.sNum : Rat) / (p.sDen : Rat)) * (P : Rat) / (D50 : Rat)
    ∃ finNet : List (Nat × Nat),
      (∀ e ∈ finNet, e.1 < e.2 ∧ e.2 < P) ∧
      V_SCALE * finNet.length ≤ perRateScaled p.tPer * P + V_SCALE * 22 * periodSumPow p.tPer p.m0 +
        finRateScaled V p * B_pad ∧
      ∀ u, (cutError P u : Rat) < σ * (laneT : Rat) → IsSorted P (applyCEs finNet u) := by
  unfold checkFinishLoad at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hbV, hh⟩, hperB⟩, haB⟩, hload⟩
  have haOk : p.h = 0 ∨ (1 ≤ p.a ∧ p.a ≤ 2 ^ p.b) := by
    by_cases hh0 : p.h = 0
    · exact Or.inl hh0
    · simp only [show (p.h == 0) = false from beq_false_of_ne hh0, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at haB; exact Or.inr haB
  obtain ⟨fNet, hfVal, hfLen, hfSort⟩ := exists_pure_finish hV (P := P) p hbV hh haOk
  have hD50 : 0 < D50 := by decide
  have htgt_eq : (if (p.h == 0) = true then 2 ^ p.b else p.a) = (if p.h = 0 then 2 ^ p.b else p.a) := by
    by_cases h : p.h = 0 <;> simp [h]
  by_cases ht0 : p.tPer = 0
  · simp only [show (p.tPer == 0) = true from beq_iff_eq.mpr ht0, ↓reduceIte, decide_eq_true_eq, htgt_eq] at hload
    refine ⟨fNet, hfVal, by simp [ht0, perRateScaled, periodSumPow]; exact hfLen, fun u hu => ?_⟩
    have hlt : (cutError P u : Rat) < ((p.sNum * laneT * paddedRuns U p.i : Nat) : Rat) / ((p.sDen * D50 : Nat) : Rat) := by
      have := sigma_laneT_le_ratio (sNum := p.sNum) hPU hsDen; grind
    exact hfSort u (nat_le_of_rat_lt_ratio (Nat.mul_pos hsDen hD50) hlt hload)
  · simp only [show (p.tPer == 0) = false from beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, htgt_eq] at hload
    have hall : allowPer = true := hperB.elim (fun h => absurd h ht0) id
    obtain ⟨pNet, hpVal, hpLen, hpErr⟩ := iterate_crossing_period12 (hper_opt hall) hP1 p.tPer p.m0
    refine ⟨pNet ++ fNet, fun e he => (List.mem_append.mp he).elim (hpVal e) (hfVal e), ?_, ?_⟩
    · rw [List.length_append, Nat.mul_add]
      have hrlD : 0 < rlPDen := by decide
      have hceil := ceil_div_mul_ge (p.tPer * rlPNum * V_SCALE) rlPDen hrlD
      have hpr_eq : perRateScaled p.tPer = (p.tPer * rlPNum * V_SCALE + rlPDen - 1) / rlPDen := by
        unfold perRateScaled; simp [show (p.tPer == 0) = false from beq_false_of_ne ht0]
      have hpV : V_SCALE * pNet.length ≤ perRateScaled p.tPer * P + V_SCALE * 22 * periodSumPow p.tPer p.m0 := by
        have h1 := Nat.mul_le_mul_left V_SCALE hpLen
        have h2 : rlPDen * (V_SCALE * pNet.length) ≤
            rlPDen * (perRateScaled p.tPer * P + V_SCALE * 22 * periodSumPow p.tPer p.m0) := by
          have ha : rlPDen * (V_SCALE * pNet.length) = V_SCALE * (rlPDen * pNet.length) := by ac_rfl
          have hb : V_SCALE * (p.tPer * rlPNum * P + rlPDen * 22 * periodSumPow p.tPer p.m0) =
              (p.tPer * rlPNum * V_SCALE) * P + rlPDen * (V_SCALE * 22 * periodSumPow p.tPer p.m0) := by
            rw [Nat.mul_add]; congr 1 <;> ac_rfl
          have hc : (p.tPer * rlPNum * V_SCALE) * P ≤ (perRateScaled p.tPer * rlPDen) * P := by
            rw [hpr_eq]; exact Nat.mul_le_mul_right P hceil
          have hd : (perRateScaled p.tPer * rlPDen) * P + rlPDen * (V_SCALE * 22 * periodSumPow p.tPer p.m0) =
              rlPDen * (perRateScaled p.tPer * P + V_SCALE * 22 * periodSumPow p.tPer p.m0) := by
            rw [Nat.mul_add]; congr 1; ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left h2 hrlD
      omega
    · intro u hu; rw [applyCEs_append]
      have hlt : (cutError P u : Rat) < ((p.sNum * laneT * paddedRuns U p.i : Nat) : Rat) / ((p.sDen * D50 : Nat) : Rat) := by
        have := sigma_laneT_le_ratio (sNum := p.sNum) hPU hsDen; grind
      have h1 : 2560 * cutError P u ≤ 23 * 2 ^ p.m0 :=
        mul_nat_le_of_rat_lt_ratio (Nat.mul_pos hsDen hD50) hlt (by
          have : 2560 * (p.sNum * laneT * paddedRuns U p.i) = 2560 * p.sNum * laneT * paddedRuns U p.i := by ac_rfl
          have : (23 * 2 ^ p.m0) * (p.sDen * D50) = 23 * 2 ^ p.m0 * p.sDen * D50 := by ac_rfl
          omega)
      have h2 := Nat.le_trans (hpErr u h1) hload.2
      exact hfSort _ (by omega)

end ReserveLiftAccountFinish

end
