module

public import ReserveLiftAccountFinish

/-!
# `ReserveLiftAccount`: Executable Dyadic Table and Interval Coverage Verifiers

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Provides:
1. Executable dyadic table checker (`checkBasePrefix`, `checkDyadicStep`, `checkDyadicSteps`)
   and soundness (`dyadicTable_valid_of_check`).
2. Executable interval coverage checker (`IntervalWitness`, `checkIntervalStep`, `checkIntervalCover`)
   and soundness (`exists_sort_of_intervalCover`).
-/

@[expose] public section

namespace ReserveLiftAccount

open DarbouxLog SubtreeBudgetLog SubtreeBudgetNet SubQuadraticSort ReserveSweepBase
open ReserveLiftCore ReserveLiftLaneCert ReserveLiftBaseSort ReserveLiftFinish
open ReserveLiftLog44 ReserveLiftLogBridge ReserveLiftPeriod12
open ReserveLiftAccountCore ReserveLiftAccountFinish

/-! ### Section 1: Dyadic Table Checker & Soundness -/

def checkBasePrefix (V : Array Nat) (kMax : Nat) : Bool :=
  decide (kMax ≤ V.size) &&
  (List.range kMax).all fun k => decide (V_SCALE * tcSortCost k ≤ V[k]! * 2 ^ k)

def checkDyadicStep (V : Array Nat) (allowPer : Bool) (k : Nat) (p : GlobalStepParams) : Bool :=
  decide (p.i < k) && decide (p.b + p.h < k) && decide (k < V.size) &&
  checkGlobalConds (2 ^ k) (2 ^ k) p &&
  checkFinishLoad V (2 ^ k) p allowPer &&
  decide ((baseScaled V p + perRateScaled p.tPer + finRateScaled V p) * 2 ^ k +
    V_SCALE * 22 * periodSumPow p.tPer p.m0 ≤ V[k]! * 2 ^ k)

def checkDyadicSteps (V : Array Nat) (allowPer : Bool) : Nat → List GlobalStepParams → Bool
  | _, [] => true
  | k, p :: ps => checkDyadicStep V allowPer k p && checkDyadicSteps V allowPer (k + 1) ps

private theorem padded_pow2_eq {k j : Nat} (hjk : j ≤ k) :
    ((2 ^ k + 2 ^ j - 1) / 2 ^ j) * 2 ^ j = 2 ^ k := by
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel hjk]
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hdiv : (2 ^ k + 2 ^ j - 1) / 2 ^ j = 2 ^ (k - j) := by
    rw [hpow, show 2 ^ (k - j) * 2 ^ j + 2 ^ j - 1 = (2 ^ j - 1) + 2 ^ (k - j) * 2 ^ j by omega,
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j), Nat.zero_add]
  rw [hdiv, ← hpow]

private theorem dyadicStep_sound {V : Array Nat} {k : Nat} {allowPer : Bool}
    (hprev : ∀ j, j < k → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ j) net ∧ V_SCALE * net.length ≤ V[j]! * 2 ^ j)
    (hper_opt : allowPer = true → HasCrossingPeriod12 rlPNum rlPDen)
    (p : GlobalStepParams) (hchk : checkDyadicStep V allowPer k p = true) :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ k) net ∧ V_SCALE * net.length ≤ V[k]! * 2 ^ k := by
  unfold checkDyadicStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hik, hbhk⟩, hkV⟩, hglob⟩, hfinC⟩, hcost⟩
  let Vpref : Array Nat := V.extract 0 k
  have hVpref_sz : Vpref.size = k := by simp [Vpref, Array.size_extract]; omega
  have hVpref_get : ∀ j, j < k → Vpref[j]! = V[j]! := fun j hj => by
    have hj1 : j < Vpref.size := by omega
    have hj2 : j < V.size := by omega
    rw [getElem!_pos Vpref j hj1, getElem!_pos V j hj2]; simp [Vpref, Array.getElem_extract]
  have hVpref : DyadicTableValid Vpref := fun j hj => by
    rw [hVpref_sz] at hj; rw [hVpref_get j hj]; exact hprev j hj
  have hsDen : 0 < p.sDen := by
    unfold checkGlobalConds at hglob; dsimp only at hglob
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hglob; exact hglob.1.1.1.2
  have hfinC' : checkFinishLoad Vpref (2 ^ k) p allowPer = true := by
    unfold checkFinishLoad at hfinC ⊢; simp only [hVpref_sz, hbhk, decide_true, Bool.true_and]
    simp only [show p.b + p.h < V.size by omega, decide_true, Bool.true_and] at hfinC; exact hfinC
  have hP_eq : ((2 ^ k + 2 ^ p.i - 1) / 2 ^ p.i) * 2 ^ p.i = 2 ^ k := padded_pow2_eq (Nat.le_of_lt hik)
  have hB_eq : ((2 ^ k + 2 ^ (p.b + p.h) - 1) / 2 ^ (p.b + p.h)) * 2 ^ (p.b + p.h) = 2 ^ k :=
    padded_pow2_eq (Nat.le_of_lt hbhk)
  obtain ⟨fNet, hfVal, hfLen, hfSort⟩ := exists_finish_with_periods hVpref hper_opt (U := 2 ^ k) (P := 2 ^ k) p
    (Nat.pow_pos (by omega)) (by unfold paddedRuns; rw [hP_eq]; exact Nat.le_refl _) hsDen hfinC'
  obtain ⟨net, hsort, hlen⟩ := exists_global_sort_interval_raw hVpref (L := 2 ^ k) (U := 2 ^ k) (N := 2 ^ k)
    (C_fin := fNet.length) p (Nat.pow_pos (by omega)) (Nat.le_refl _) (Nat.le_refl _) (by omega) hglob
    ⟨fNet, by simpa [hP_eq] using hfVal, Nat.le_refl _, by simpa [hP_eq] using hfSort⟩
  refine ⟨net, hsort, ?_⟩
  rw [hP_eq] at hlen; rw [hB_eq] at hfLen
  have hbase_eq : baseScaled Vpref p = baseScaled V p := by
    unfold baseScaled; rw [hVpref_get p.i hik]
  have hfinR_eq : finRateScaled Vpref p = finRateScaled V p := by
    unfold finRateScaled; rw [hVpref_get p.b (by omega), hVpref_get (p.b + p.h) hbhk]
  rw [hbase_eq] at hlen; rw [hfinR_eq] at hfLen
  simp only [Nat.add_mul] at hcost; omega

theorem dyadicTable_valid_of_check {V : Array Nat} {kMax : Nat} {allowPer : Bool}
    (hper_opt : allowPer = true → HasCrossingPeriod12 rlPNum rlPDen)
    (steps : List GlobalStepParams)
    (hsz : kMax + steps.length = V.size)
    (hbase : checkBasePrefix V kMax = true)
    (hsteps : checkDyadicSteps V allowPer kMax steps = true) :
    DyadicTableValid V := by
  unfold checkBasePrefix at hbase; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
  have hstep_at : ∀ idx (hidx : idx < steps.length), checkDyadicStep V allowPer (kMax + idx) steps[idx] = true := by
    clear hsz hbase
    induction steps generalizing kMax with
    | nil => intro idx h; simp at h
    | cons p ps ih =>
      intro idx hidx; unfold checkDyadicSteps at hsteps; simp only [Bool.and_eq_true] at hsteps
      cases idx with
      | zero => simpa using hsteps.1
      | succ j =>
        have := ih (kMax := kMax + 1) hsteps.2 j (by simp at hidx; omega)
        simpa [show kMax + 1 + j = kMax + (j + 1) by omega] using this
  intro k hk
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < kMax
    · have htc := decide_eq_true_eq.mp (List.all_eq_true.mp hbase.2 n (List.mem_range.mpr hlt))
      obtain ⟨net, hsort, hlen⟩ := exists_tcSort n
      exact ⟨net, hsort, Nat.le_trans (Nat.mul_le_mul_left V_SCALE hlen) htc⟩
    · have hidx : n - kMax < steps.length := by omega
      have hchk := hstep_at (n - kMax) hidx
      rw [show kMax + (n - kMax) = n by omega] at hchk
      exact dyadicStep_sound (fun j hj => ih j hj (by omega)) hper_opt steps[n - kMax] hchk

/-! ### Section 2: Interval Coverage Checker & Soundness -/

structure IntervalWitness where
  L : Nat
  U : Nat
  p : GlobalStepParams

def checkIntervalStep (V : Array Nat) (cNum cDen : Nat) (allowPer : Bool) (w : IntervalWitness) : Bool :=
  decide (2 ≤ w.L) && decide (w.L ≤ w.U) && decide (w.p.i < V.size) &&
  checkGlobalConds w.L w.U w.p &&
  checkFinishLoad V w.U w.p allowPer &&
  let L_blk := 2 ^ (w.p.b + w.p.h)
  let rateNum := (baseScaled V w.p + perRateScaled w.p.tPer) * (w.L + 2 ^ w.p.i) +
    finRateScaled V w.p * (w.L + 2 ^ w.p.i + L_blk) +
    V_SCALE * 22 * periodSumPow w.p.tPer w.p.m0
  let rateDen := w.L * V_SCALE
  decide (((cDen * rateNum : Nat) : Int) * (ln2_44.2 : Int) ≤
    ((cNum * rateDen : Nat) : Int) * (logRatio44 w.L 1).1)

def checkIntervalCover (V : Array Nat) (cNum cDen : Nat) (allowPer : Bool) :
    Nat → Nat → List IntervalWitness → Bool
  | cur, target, [] => decide (target < cur)
  | cur, target, w :: ws =>
    decide (w.L ≤ cur) && decide (cur ≤ w.U) &&
    checkIntervalStep V cNum cDen allowPer w &&
    checkIntervalCover V cNum cDen allowPer (w.U + 1) target ws

private theorem intervalStep_sound {V : Array Nat} (hV : DyadicTableValid V)
    {cNum cDen N : Nat} {allowPer : Bool}
    (hper_opt : allowPer = true → HasCrossingPeriod12 rlPNum rlPDen)
    (w : IntervalWitness) (hLN : w.L ≤ N) (hNU : N ≤ w.U)
    (hchk : checkIntervalStep V cNum cDen allowPer w = true) :
    ∃ net : List (Nat × Nat), IsSortingNet N net ∧
      ((cDen * net.length : Nat) : Rat) • ln 2 ≤ ((cNum * N : Nat) : Rat) • ln (N : Rat) := by
  unfold checkIntervalStep at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hL2, hLU⟩, hiV⟩, hglob⟩, hfinC⟩, hratio⟩
  have hsDen : 0 < w.p.sDen := by
    unfold checkGlobalConds at hglob; dsimp only at hglob
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hglob; exact hglob.1.1.1.2
  let P := ((N + 2 ^ w.p.i - 1) / 2 ^ w.p.i) * 2 ^ w.p.i
  have h2i : 0 < 2 ^ w.p.i := Nat.pow_pos (by omega)
  have hNP : N ≤ P := by
    have hd := Nat.div_add_mod (N + 2 ^ w.p.i - 1) (2 ^ w.p.i); have hm := Nat.mod_lt (N + 2 ^ w.p.i - 1) h2i
    dsimp only [P]; rw [Nat.mul_comm] at hd; omega
  have hP_le : P ≤ N + 2 ^ w.p.i := by
    have hd := Nat.div_mul_le_self (N + 2 ^ w.p.i - 1) (2 ^ w.p.i); dsimp only [P]; omega
  have hPPU : P ≤ paddedRuns w.U w.p.i := Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
  obtain ⟨fNet, hfVal, hfLen, hfSort⟩ := exists_finish_with_periods hV hper_opt (U := w.U) (P := P) w.p
    (by omega) hPPU hsDen hfinC
  obtain ⟨net, hsort, hlen⟩ := exists_global_sort_interval_raw hV (L := w.L) (U := w.U) (N := N)
    (C_fin := fNet.length) w.p (by omega) hLN hNU hiV hglob ⟨fNet, hfVal, Nat.le_refl _, hfSort⟩
  refine ⟨net, hsort, ratio_bound_of_logRatio44 hL2 hLN (Nat.mul_pos (by omega) (by decide : 0 < V_SCALE)) ?_ hratio⟩
  let L_blk := 2 ^ (w.p.b + w.p.h)
  let B_pad := ((P + L_blk - 1) / L_blk) * L_blk
  have hB_le : B_pad ≤ N + 2 ^ w.p.i + L_blk := by
    have hLpos : 0 < L_blk := Nat.pow_pos (by omega)
    have hd := Nat.div_mul_le_self (P + L_blk - 1) L_blk
    dsimp only [B_pad]; omega
  have hLP : w.L * P ≤ (w.L + 2 ^ w.p.i) * N := by
    have h1 := Nat.mul_le_mul_left w.L hP_le; rw [Nat.mul_add] at h1
    have h2 := Nat.mul_le_mul_right (2 ^ w.p.i) hLN
    rw [Nat.add_mul, Nat.mul_comm (2 ^ w.p.i) N]; omega
  have hLB : w.L * B_pad ≤ (w.L + 2 ^ w.p.i + L_blk) * N := by
    have h1 := Nat.mul_le_mul_left w.L hB_le; rw [Nat.mul_add, Nat.mul_add] at h1
    have h2 := Nat.mul_le_mul_right (2 ^ w.p.i) hLN
    have h3 := Nat.mul_le_mul_right L_blk hLN
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 ^ w.p.i) N, Nat.mul_comm L_blk N]; omega
  have htot : V_SCALE * net.length ≤ (baseScaled V w.p + perRateScaled w.p.tPer) * P +
      finRateScaled V w.p * B_pad + V_SCALE * 22 * periodSumPow w.p.tPer w.p.m0 := by
    rw [Nat.add_mul]; dsimp only [P, B_pad, L_blk] at hlen hfLen ⊢; omega
  have hmulL := Nat.mul_le_mul_left w.L htot
  rw [Nat.mul_add, Nat.mul_add] at hmulL
  have ht1 : w.L * ((baseScaled V w.p + perRateScaled w.p.tPer) * P) ≤
      (baseScaled V w.p + perRateScaled w.p.tPer) * (w.L + 2 ^ w.p.i) * N := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hLP
  have ht2 : w.L * (finRateScaled V w.p * B_pad) ≤
      finRateScaled V w.p * (w.L + 2 ^ w.p.i + L_blk) * N := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hLB
  have ht3 : w.L * (V_SCALE * 22 * periodSumPow w.p.tPer w.p.m0) ≤
      (V_SCALE * 22 * periodSumPow w.p.tPer w.p.m0) * N := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hLN
  have hL_assoc : w.L * V_SCALE * net.length = w.L * (V_SCALE * net.length) := by ac_rfl
  rw [hL_assoc, Nat.add_mul, Nat.add_mul]; dsimp only [L_blk] at ht2; omega

theorem exists_sort_of_intervalCover {V : Array Nat} (hV : DyadicTableValid V)
    {cNum cDen : Nat} {allowPer : Bool}
    (hper_opt : allowPer = true → HasCrossingPeriod12 rlPNum rlPDen) :
    ∀ (cur target : Nat) (ws : List IntervalWitness),
      checkIntervalCover V cNum cDen allowPer cur target ws = true →
      ∀ N, cur ≤ N → N ≤ target →
        ∃ net : List (Nat × Nat), IsSortingNet N net ∧
          ((cDen * net.length : Nat) : Rat) • ln 2 ≤ ((cNum * N : Nat) : Rat) • ln (N : Rat)
  | cur, target, [], hchk, N, h1, h2 => by
    unfold checkIntervalCover at hchk; simp only [decide_eq_true_eq] at hchk; omega
  | cur, target, w :: ws, hchk, N, h1, h2 => by
    unfold checkIntervalCover at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hwL, hwU⟩, hstep⟩, hrest⟩
    by_cases hNU : N ≤ w.U
    · exact intervalStep_sound hV hper_opt w (by omega) hNU hstep
    · exact exists_sort_of_intervalCover hV hper_opt (w.U + 1) target ws hrest N (by omega) h2

end ReserveLiftAccount

end
