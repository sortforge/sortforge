module

/-
  PackMonoSound.lean — Soundness of recursive SWAR monotone-profile packers
  (`packMonoCols` for `ValidPeriodic 8 8 f8_8_59`, and `packYoung8` for `Y8`/`Y128`).
-/

public import BitSim
public import CornerLiftCert
public import TerminalCapsLeavesCert
public import PeriodicMerge

@[expose] public section

namespace PackMonoSound

open BitSim PeriodicMerge

private theorem testBit_shift1_sub1 (n i : Nat) : Nat.testBit ((1 <<< n) - 1) i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

private theorem getD_replicate_zero (n w : Nat) : (List.replicate n 0).getD w 0 = 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ m ih => cases w with | zero => rfl | succ w' => exact ih w'

private theorem zipOrShift_eq (sh : Nat) : ∀ xs ys,
    TerminalCapsLeavesCert.zipOrShift sh xs ys = CornerLiftCert.zipOrShift sh xs ys := by
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons x xs' ih => intro ys; cases ys with | nil => rfl | cons y ys' => simp [TerminalCapsLeavesCert.zipOrShift, CornerLiftCert.zipOrShift, ih ys']

private theorem zipOrShift_spec (sh : Nat) : ∀ (n : Nat) (xs ys : List Nat),
    xs.length = n → ys.length = n →
    (CornerLiftCert.zipOrShift sh xs ys).length = n ∧
    ∀ i, i < n → (CornerLiftCert.zipOrShift sh xs ys).getD i 0 = (xs.getD i 0 ||| (ys.getD i 0 <<< sh)) := by
  intro n; induction n with
  | zero =>
    intro xs ys hxs hys; cases xs <;> cases ys <;> try (simp at hxs hys)
    exact ⟨rfl, fun _ hi => by omega⟩
  | succ m ih =>
    intro xs ys hxs hys
    cases xs with | nil => cases hxs | cons x xs' =>
      cases ys with | nil => cases hys | cons y ys' =>
        have h' := ih xs' ys' (by simpa using hxs) (by simpa using hys)
        refine ⟨by simp [CornerLiftCert.zipOrShift, h'.1], fun i hi => ?_⟩
        cases i with | zero => rfl | succ i' => exact h'.2 i' (by omega)

/-- Generic one-step packing lemma parameterized by coordinate selectors `(idxF, valF)`. -/
private theorem packStep_props (idxF valF : Nat → Nat) (target v cnt subCnt : Nat) (acc subMasks : List Nat)
    (hlen : acc.length = 64)
    (hhi : ∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false)
    (hsubhi : ∀ w, w < 64 → ∀ m, subCnt ≤ m → Nat.testBit (subMasks.getD w 0) m = false) :
    let filled := (List.range 64).map fun w =>
      if idxF w == target then (if v ≤ valF w then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0
    let newAcc := if cnt == 0 then filled else CornerLiftCert.zipOrShift cnt acc filled
    newAcc.length = 64 ∧
    (∀ w, w < 64 → ∀ m, cnt + subCnt ≤ m → Nat.testBit (newAcc.getD w 0) m = false) ∧
    (∀ idx, idx < cnt → ∀ w, w < 64 → Nat.testBit (newAcc.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
    (∀ sIdx, sIdx < subCnt → ∀ w, w < 64 →
      Nat.testBit (newAcc.getD w 0) (cnt + sIdx) =
        if idxF w == target then decide (v ≤ valF w) else Nat.testBit (subMasks.getD w 0) sIdx) := by
  intro filled newAcc
  have hfl : filled.length = 64 := by simp [filled]
  have hfg : ∀ w, w < 64 → filled.getD w 0 =
      if idxF w == target then (if v ≤ valF w then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0 := fun w hw => by
    simp [filled, List.getD_eq_getElem?_getD, hw]
  have hfhi : ∀ w, w < 64 → ∀ m, subCnt ≤ m → Nat.testBit (filled.getD w 0) m = false := by
    intro w hw m hm; rw [hfg w hw]; split
    · split; { rw [CornerLiftCert.runMask, testBit_shift1_sub1]; simp [show ¬ (m < subCnt) by omega] }; { simp }
    · exact hsubhi w hw m hm
  have hzs := zipOrShift_spec cnt 64 acc filled hlen hfl
  refine ⟨by dsimp [newAcc]; split; { exact hfl }; { exact hzs.1 }, ?_, ?_, ?_⟩
  · intro w hw m hm; dsimp [newAcc]; split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; exact hfhi w hw m (by omega)
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft, hhi w hw m (by omega)]
      simp only [show cnt ≤ m by omega, decide_true, Bool.true_and, Bool.false_or]
      exact hfhi w hw (m - cnt) (by omega)
  · intro idx hidx w hw; dsimp [newAcc]; split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; omega
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp only [show ¬ (cnt ≤ idx) by omega, decide_false, Bool.false_and, Bool.or_false]
  · intro sIdx hsLt w hw
    have hft : Nat.testBit (filled.getD w 0) sIdx =
        if idxF w == target then decide (v ≤ valF w) else Nat.testBit (subMasks.getD w 0) sIdx := by
      rw [hfg w hw]; split
      · by_cases hv : v ≤ valF w <;> simp [hv, CornerLiftCert.runMask, testBit_shift1_sub1, hsLt]
      · rfl
    dsimp [newAcc]; split
    · next h0 => have hc0 : cnt = 0 := beq_iff_eq.mp h0; subst hc0; simpa using hft
    · rw [hzs.2 w hw, Nat.testBit_or, Nat.testBit_shiftLeft, hhi w hw (cnt + sIdx) (by omega)]
      simp only [Nat.le_add_right, decide_true, Bool.true_and, Bool.false_or, Nat.add_sub_cancel_left]
      exact hft

/-! ### 1. `packMonoCols` Soundness and `ValidPeriodic 8 8 f8_8_59` -/

private theorem packMonoLoop_zero (cols : Nat) (packSub : Nat → Nat × List Nat) (cnt : Nat) (acc : List Nat) :
    CornerLiftCert.packMonoLoop cols packSub 0 cnt acc =
      let (subCnt, subMasks) := packSub 0
      let filled := (List.range 64).map fun w =>
        if w % 8 == 6 - cols then (if 0 ≤ w / 8 then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0
      (cnt + subCnt, if cnt == 0 then filled else CornerLiftCert.zipOrShift cnt acc filled) := rfl

private theorem packMonoLoop_succ (cols : Nat) (packSub : Nat → Nat × List Nat) (v' cnt : Nat) (acc : List Nat) :
    CornerLiftCert.packMonoLoop cols packSub (v' + 1) cnt acc =
      let (subCnt, subMasks) := packSub (v' + 1)
      let filled := (List.range 64).map fun w =>
        if w % 8 == 6 - cols then (if v' + 1 ≤ w / 8 then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0
      CornerLiftCert.packMonoLoop cols packSub v' (cnt + subCnt)
        (if cnt == 0 then filled else CornerLiftCert.zipOrShift cnt acc filled) := rfl

private theorem packMonoLoop_spec (cols : Nat) (hcols : cols ≤ 6) (packSub : Nat → Nat × List Nat)
    (hsub : ∀ mv, (packSub mv).2.length = 64 ∧
      (∀ w, w < 64 → ∀ m, (packSub mv).1 ≤ m → Nat.testBit ((packSub mv).2.getD w 0) m = false) ∧
      ∀ z : Nat → Nat,
        (∀ c1 c2, 7 - cols ≤ c1 → c1 ≤ c2 → c2 < 7 → z c2 ≤ z c1) →
        (∀ c, 7 - cols ≤ c → c < 7 → z c ≤ mv) →
        ∃ idx, idx < (packSub mv).1 ∧ ∀ w, w < 64 → 7 - cols ≤ w % 8 → w % 8 < 7 →
          Nat.testBit ((packSub mv).2.getD w 0) idx = decide (z (w % 8) ≤ w / 8)) :
    ∀ v cnt acc, acc.length = 64 →
      (∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false) →
      (CornerLiftCert.packMonoLoop cols packSub v cnt acc).2.length = 64 ∧
      cnt ≤ (CornerLiftCert.packMonoLoop cols packSub v cnt acc).1 ∧
      (∀ w, w < 64 → ∀ m, (CornerLiftCert.packMonoLoop cols packSub v cnt acc).1 ≤ m →
        Nat.testBit ((CornerLiftCert.packMonoLoop cols packSub v cnt acc).2.getD w 0) m = false) ∧
      (∀ idx, idx < cnt → ∀ w, w < 64 →
        Nat.testBit ((CornerLiftCert.packMonoLoop cols packSub v cnt acc).2.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
      ∀ z : Nat → Nat,
        (∀ c1 c2, 6 - cols ≤ c1 → c1 ≤ c2 → c2 < 7 → z c2 ≤ z c1) →
        z (6 - cols) ≤ v →
        ∃ idx, cnt ≤ idx ∧ idx < (CornerLiftCert.packMonoLoop cols packSub v cnt acc).1 ∧
          ∀ w, w < 64 → 6 - cols ≤ w % 8 → w % 8 < 7 →
            Nat.testBit ((CornerLiftCert.packMonoLoop cols packSub v cnt acc).2.getD w 0) idx = decide (z (w % 8) ≤ w / 8) := by
  intro v; induction v with
  | zero =>
    intro cnt acc hlen hhi; rw [packMonoLoop_zero]; dsimp only
    have hs := packStep_props (· % 8) (· / 8) (6 - cols) 0 cnt (packSub 0).1 acc (packSub 0).2 hlen hhi (hsub 0).2.1
    refine ⟨hs.1, by omega, hs.2.1, hs.2.2.1, fun z hzm hz0 => ?_⟩
    rcases (hsub 0).2.2 z (fun c1 c2 h1 h12 h2 => hzm c1 c2 (by omega) h12 h2)
      (fun c _ hc2 => Nat.le_trans (hzm (6 - cols) c (Nat.le_refl _) (by omega) hc2) hz0) with ⟨sIdx, hsLt, hsEq⟩
    refine ⟨cnt + sIdx, by omega, by omega, fun w hw hw1 hw2 => ?_⟩
    rw [hs.2.2.2 sIdx hsLt w hw]
    by_cases hc : w % 8 = 6 - cols
    · simp [hc, show z (6 - cols) = 0 by omega]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]; exact hsEq w hw (by omega) hw2
  | succ v' ih =>
    intro cnt acc hlen hhi; rw [packMonoLoop_succ]; dsimp only
    have hs := packStep_props (· % 8) (· / 8) (6 - cols) (v' + 1) cnt (packSub (v' + 1)).1 acc (packSub (v' + 1)).2 hlen hhi (hsub (v' + 1)).2.1
    have hrec := ih (cnt + (packSub (v' + 1)).1) _ hs.1 hs.2.1
    refine ⟨hrec.1, by omega, hrec.2.2.1, fun idx hidx w hw => by rw [hrec.2.2.2.1 idx (by omega) w hw, hs.2.2.1 idx hidx w hw], ?_⟩
    intro z hzm hzv
    by_cases hzv' : z (6 - cols) ≤ v'
    · rcases hrec.2.2.2.2 z hzm hzv' with ⟨idx, hi1, hi2, hiEq⟩; exact ⟨idx, by omega, hi2, hiEq⟩
    · have hzeq : z (6 - cols) = v' + 1 := by omega
      rcases (hsub (v' + 1)).2.2 z (fun c1 c2 h1 h12 h2 => hzm c1 c2 (by omega) h12 h2)
        (fun c _ hc2 => Nat.le_trans (hzm (6 - cols) c (Nat.le_refl _) (by omega) hc2) (by omega)) with ⟨sIdx, hsLt, hsEq⟩
      refine ⟨cnt + sIdx, by omega, by omega, fun w hw hw1 hw2 => ?_⟩
      rw [hrec.2.2.2.1 (cnt + sIdx) (by omega) w hw, hs.2.2.2 sIdx hsLt w hw]
      by_cases hc : w % 8 = 6 - cols
      · simp [hc, hzeq]
      · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]; exact hsEq w hw (by omega) hw2

theorem packMonoCols_spec : ∀ cols, cols ≤ 7 → ∀ mv,
    (CornerLiftCert.packMonoCols cols mv).2.length = 64 ∧
    (∀ w, w < 64 → ∀ m, (CornerLiftCert.packMonoCols cols mv).1 ≤ m →
      Nat.testBit ((CornerLiftCert.packMonoCols cols mv).2.getD w 0) m = false) ∧
    ∀ z : Nat → Nat,
      (∀ c1 c2, 7 - cols ≤ c1 → c1 ≤ c2 → c2 < 7 → z c2 ≤ z c1) →
      (∀ c, 7 - cols ≤ c → c < 7 → z c ≤ mv) →
      ∃ idx, idx < (CornerLiftCert.packMonoCols cols mv).1 ∧ ∀ w, w < 64 → 7 - cols ≤ w % 8 → w % 8 < 7 →
        Nat.testBit ((CornerLiftCert.packMonoCols cols mv).2.getD w 0) idx = decide (z (w % 8) ≤ w / 8) := by
  intro cols; induction cols with
  | zero =>
    intro _ mv
    refine ⟨by simp [CornerLiftCert.packMonoCols], fun w _ m _ => by
      change Nat.testBit ((List.replicate 64 0).getD w 0) m = false; rw [getD_replicate_zero]; exact Nat.zero_testBit m, ?_⟩
    intro _ _ _; exact ⟨0, by simp [CornerLiftCert.packMonoCols], fun w _ h1 h2 => by omega⟩
  | succ k ih =>
    intro hk mv
    have hlp := packMonoLoop_spec k (by omega) (CornerLiftCert.packMonoCols k) (ih (by omega)) mv 0 (List.replicate 64 0)
      (by simp) (fun w _ m _ => by rw [getD_replicate_zero]; exact Nat.zero_testBit m)
    refine ⟨hlp.1, hlp.2.2.1, fun z hzm hzb => ?_⟩
    rcases hlp.2.2.2.2 z (fun c1 c2 h1 h12 h2 => hzm c1 c2 (by omega) h12 h2) (hzb (6 - k) (by omega) (by omega)) with ⟨idx, _, hi2, hiEq⟩
    exact ⟨idx, hi2, fun w hw h1 h2 => hiEq w hw (by omega) h2⟩

theorem f8_8_59_wf : ∀ gt ∈ f8_8_59, gt.WellFormed 8 := by
  have hall : f8_8_59.all (fun gt => decide (gt.u < 8 ∧ 0 < gt.s)) = true := by decide
  intro gt hgt; unfold PGate.WellFormed; exact of_decide_eq_true (List.all_eq_true.mp hall gt hgt)

private theorem countZeros_profileInit (g R : Nat) (hg : 0 < g) (z : Nat → Nat) (hz : ∀ c, c < g → z c ≤ R) :
    YoungCornerSort.countZeros (g * R) (ProfileInit g z) = sumRange z g := by
  have hrec : ∀ m, m ≤ R → YoungCornerSort.countZeros (g * m) (ProfileInit g z) = sumRange (fun c => min (z c) m) g := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Nat.mul_zero, Nat.min_zero]
      change 0 = sumRange (fun _ => 0) g; rw [sumRange_const, Nat.mul_zero]
    | succ r ih =>
      intro hr
      have hstep : ∀ k, k ≤ g → YoungCornerSort.countZeros (g * r + k) (ProfileInit g z) =
          YoungCornerSort.countZeros (g * r) (ProfileInit g z) + sumRange (fun c => if r < z c then 1 else 0) k := by
        intro k; induction k with
        | zero => intro _; simp [sumRange]
        | succ c ihc =>
          intro hc; rw [← Nat.add_assoc]; unfold YoungCornerSort.countZeros countZeros1D
          simp only [sumRange]; have h1 := ihc (by omega); unfold YoungCornerSort.countZeros countZeros1D at h1; rw [h1]
          have hp : ProfileInit g z (g * r + c) = decide (z c ≤ r) := by
            unfold ProfileInit
            rw [Nat.mul_add_div hg, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero]
          rw [hp]; by_cases hcr : z c ≤ r <;> simp [hcr, show (r < z c) ↔ ¬ (z c ≤ r) by omega] <;> omega
      rw [Nat.mul_succ, hstep g (Nat.le_refl g), ih (by omega), ← sumRange_add]
      exact sumRange_congr fun c _ => by by_cases hcr : r < z c <;> simp [hcr] <;> omega
  rw [hrec R (Nat.le_refl R)]; exact sumRange_congr fun c hc => Nat.min_eq_left (hz c hc)

theorem f8_8_59_valid : ValidPeriodic 8 8 f8_8_59 := by
  refine validPeriodic_of_bounded 8 8 (by omega) f8_8_59 f8_8_59_wf ?_
  intro z hz hz7
  have hspec := packMonoCols_spec 7 (Nat.le_refl 7) 8
  have hzb : ∀ c, c < 8 → z c ≤ 8 := fun c hc => Nat.le_trans (hz.1 0 c (Nat.zero_le c) hc) (hz.2.1 (by omega))
  rcases hspec.2.2 z (fun c1 c2 _ h12 h2 => hz.1 c1 c2 h12 (by omega)) (fun c _ hc => hzb c (by omega)) with ⟨idx, hidxLt, hidxEq⟩
  have hcert := CornerLiftCert.f8_8_59_cert; unfold CornerLiftCert.checkF8_8_59 at hcert
  generalize hpm : CornerLiftCert.packMonoCols 7 8 = pm at hcert hidxLt hidxEq
  have hwf_inst : ∀ g ∈ instantiate 8 8 f8_8_59, g.1 < g.2 ∧ g.2 < 2 ^ 6 := fun g hg => by
    rcases List.mem_flatMap.mp hg with ⟨gt, hgt, hmem⟩
    rw [instantiateOne_eq_map 8 8 (by omega) gt] at hmem
    rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
    have hlt := (gate_lt_rows_iff 8 8 k (by omega) gt).mpr (by have := List.mem_range.mp hk; omega)
    have hgtwf := f8_8_59_wf gt hgt; unfold PGate.WellFormed at hgtwf
    exact ⟨by omega, by omega⟩
  have hinit : ∀ w, w < 2 ^ 6 →
      Nat.testBit (Tree.get 6 (buildTree (fun w => if w % 8 == 7 then CornerLiftCert.runMask pm.1
        else pm.2.getD w 0) 6 0) w) idx = ProfileInit 8 z w := fun w hw => by
    rw [buildTree_get _ 6 0 w hw, Nat.zero_add]; unfold ProfileInit
    by_cases h7 : w % 8 = 7
    · simp [h7, CornerLiftCert.runMask, testBit_shift1_sub1, hidxLt, hz7]
    · simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
      exact hidxEq w (by omega) (Nat.zero_le _) (by omega)
  have hev := testBit_applyGatesT 6 (instantiate 8 8 f8_8_59) hwf_inst _ (buildTree_full _ 6 0) (ProfileInit 8 z) idx hinit
  have hst := isSorted_of_checkSortedT 6 64 _ idx hcert
  have hce : ∀ net v w, PeriodicMerge.applyCEs net v w = YoungCornerSort.applyCEs net v w := by
    intro net; induction net with | nil => intro _ _; rfl | cons g rest ih => intro v w; exact ih (PeriodicMerge.applyCE g.1 g.2 v) w
  have hsort : YoungCornerSort.IsSorted 64 (applyPNet 8 8 f8_8_59 (ProfileInit 8 z)) := by
    intro i j hij hj hi; unfold applyPNet at hi ⊢; rw [hce] at hi ⊢
    rw [← hev j (by omega)]; rw [← hev i (by omega)] at hi; exact hst i j hij hj hi
  have hcz := YoungCornerSort.countZeros_applyCEs 64 (instantiate 8 8 f8_8_59)
    (fun g hg => ⟨Nat.lt_trans (hwf_inst g hg).1 (hwf_inst g hg).2, (hwf_inst g hg).2⟩) (ProfileInit 8 z)
  rw [countZeros_profileInit 8 8 (by omega) z hzb] at hcz
  refine ⟨by have := sumRange_mono z (fun _ => 8) 8 hzb; rwa [sumRange_const] at this, fun w hw => ?_⟩
  have hdec := YoungCornerSort.isSorted_iff_decide_countZeros 64 _ hsort w hw
  have hcz' : YoungCornerSort.countZeros 64 (applyPNet 8 8 f8_8_59 (ProfileInit 8 z)) = sumRange z 8 := by
    unfold applyPNet; rw [show PeriodicMerge.applyCEs (instantiate 8 8 f8_8_59) (ProfileInit 8 z) =
      YoungCornerSort.applyCEs (instantiate 8 8 f8_8_59) (ProfileInit 8 z) from funext (hce _ _), hcz]
  rw [hdec, hcz']

/-! ### 2. `packYoung8` Soundness (for `Y8` and `Y128` certificates) -/

private theorem packYoung8Loop_zero (rows : Nat) (packSub : Nat → Nat × List Nat) (cnt : Nat) (acc : List Nat) :
    TerminalCapsLeavesCert.packYoung8Loop rows packSub 0 cnt acc =
      let (subCnt, subMasks) := packSub 0
      let filled := (List.range 64).map fun w =>
        if w / 8 == 7 - rows then (if 0 ≤ w % 8 then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0
      (cnt + subCnt, if cnt == 0 then filled else CornerLiftCert.zipOrShift cnt acc filled) := by
  unfold TerminalCapsLeavesCert.packYoung8Loop; simp only [zipOrShift_eq]; rfl

private theorem packYoung8Loop_succ (rows : Nat) (packSub : Nat → Nat × List Nat) (v' cnt : Nat) (acc : List Nat) :
    TerminalCapsLeavesCert.packYoung8Loop rows packSub (v' + 1) cnt acc =
      let (subCnt, subMasks) := packSub (v' + 1)
      let filled := (List.range 64).map fun w =>
        if w / 8 == 7 - rows then (if v' + 1 ≤ w % 8 then CornerLiftCert.runMask subCnt else 0) else subMasks.getD w 0
      TerminalCapsLeavesCert.packYoung8Loop rows packSub v' (cnt + subCnt)
        (if cnt == 0 then filled else CornerLiftCert.zipOrShift cnt acc filled) := by
  conv => lhs; unfold TerminalCapsLeavesCert.packYoung8Loop
  simp only [zipOrShift_eq]; rfl

private theorem packYoung8Loop_spec (rows : Nat) (hrows : rows ≤ 7) (packSub : Nat → Nat × List Nat)
    (hsub : ∀ mv, (packSub mv).2.length = 64 ∧
      (∀ w, w < 64 → ∀ m, (packSub mv).1 ≤ m → Nat.testBit ((packSub mv).2.getD w 0) m = false) ∧
      ∀ z : Nat → Nat,
        (∀ r1 r2, 8 - rows ≤ r1 → r1 ≤ r2 → r2 < 8 → z r2 ≤ z r1) →
        (∀ r, 8 - rows ≤ r → r < 8 → z r ≤ mv) →
        ∃ idx, idx < (packSub mv).1 ∧ ∀ w, w < 64 → 8 - rows ≤ w / 8 → w / 8 < 8 →
          Nat.testBit ((packSub mv).2.getD w 0) idx = decide (z (w / 8) ≤ w % 8)) :
    ∀ v cnt acc, acc.length = 64 →
      (∀ w, w < 64 → ∀ m, cnt ≤ m → Nat.testBit (acc.getD w 0) m = false) →
      (TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).2.length = 64 ∧
      cnt ≤ (TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).1 ∧
      (∀ w, w < 64 → ∀ m, (TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).1 ≤ m →
        Nat.testBit ((TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).2.getD w 0) m = false) ∧
      (∀ idx, idx < cnt → ∀ w, w < 64 →
        Nat.testBit ((TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).2.getD w 0) idx = Nat.testBit (acc.getD w 0) idx) ∧
      ∀ z : Nat → Nat,
        (∀ r1 r2, 7 - rows ≤ r1 → r1 ≤ r2 → r2 < 8 → z r2 ≤ z r1) →
        z (7 - rows) ≤ v →
        ∃ idx, cnt ≤ idx ∧ idx < (TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).1 ∧
          ∀ w, w < 64 → 7 - rows ≤ w / 8 → w / 8 < 8 →
            Nat.testBit ((TerminalCapsLeavesCert.packYoung8Loop rows packSub v cnt acc).2.getD w 0) idx = decide (z (w / 8) ≤ w % 8) := by
  intro v; induction v with
  | zero =>
    intro cnt acc hlen hhi; rw [packYoung8Loop_zero]; dsimp only
    have hs := packStep_props (· / 8) (· % 8) (7 - rows) 0 cnt (packSub 0).1 acc (packSub 0).2 hlen hhi (hsub 0).2.1
    refine ⟨hs.1, by omega, hs.2.1, hs.2.2.1, fun z hzm hz0 => ?_⟩
    rcases (hsub 0).2.2 z (fun r1 r2 h1 h12 h2 => hzm r1 r2 (by omega) h12 h2)
      (fun r _ hr2 => Nat.le_trans (hzm (7 - rows) r (Nat.le_refl _) (by omega) hr2) hz0) with ⟨sIdx, hsLt, hsEq⟩
    refine ⟨cnt + sIdx, by omega, by omega, fun w hw hw1 hw2 => ?_⟩
    rw [hs.2.2.2 sIdx hsLt w hw]
    by_cases hr : w / 8 = 7 - rows
    · simp [hr, show z (7 - rows) = 0 by omega]
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; exact hsEq w hw (by omega) hw2
  | succ v' ih =>
    intro cnt acc hlen hhi; rw [packYoung8Loop_succ]; dsimp only
    have hs := packStep_props (· / 8) (· % 8) (7 - rows) (v' + 1) cnt (packSub (v' + 1)).1 acc (packSub (v' + 1)).2 hlen hhi (hsub (v' + 1)).2.1
    have hrec := ih (cnt + (packSub (v' + 1)).1) _ hs.1 hs.2.1
    refine ⟨hrec.1, by omega, hrec.2.2.1, fun idx hidx w hw => by rw [hrec.2.2.2.1 idx (by omega) w hw, hs.2.2.1 idx hidx w hw], ?_⟩
    intro z hzm hzv
    by_cases hzv' : z (7 - rows) ≤ v'
    · rcases hrec.2.2.2.2 z hzm hzv' with ⟨idx, hi1, hi2, hiEq⟩; exact ⟨idx, by omega, hi2, hiEq⟩
    · have hzeq : z (7 - rows) = v' + 1 := by omega
      rcases (hsub (v' + 1)).2.2 z (fun r1 r2 h1 h12 h2 => hzm r1 r2 (by omega) h12 h2)
        (fun r _ hr2 => Nat.le_trans (hzm (7 - rows) r (Nat.le_refl _) (by omega) hr2) (by omega)) with ⟨sIdx, hsLt, hsEq⟩
      refine ⟨cnt + sIdx, by omega, by omega, fun w hw hw1 hw2 => ?_⟩
      rw [hrec.2.2.2.1 (cnt + sIdx) (by omega) w hw, hs.2.2.2 sIdx hsLt w hw]
      by_cases hr : w / 8 = 7 - rows
      · simp [hr, hzeq]
      · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]; exact hsEq w hw (by omega) hw2

theorem packYoung8_spec : ∀ rows, rows ≤ 8 → ∀ mv,
    (TerminalCapsLeavesCert.packYoung8 rows mv).2.length = 64 ∧
    (∀ w, w < 64 → ∀ m, (TerminalCapsLeavesCert.packYoung8 rows mv).1 ≤ m →
      Nat.testBit ((TerminalCapsLeavesCert.packYoung8 rows mv).2.getD w 0) m = false) ∧
    ∀ z : Nat → Nat,
      (∀ r1 r2, 8 - rows ≤ r1 → r1 ≤ r2 → r2 < 8 → z r2 ≤ z r1) →
      (∀ r, 8 - rows ≤ r → r < 8 → z r ≤ mv) →
      ∃ idx, idx < (TerminalCapsLeavesCert.packYoung8 rows mv).1 ∧ ∀ w, w < 64 → 8 - rows ≤ w / 8 → w / 8 < 8 →
        Nat.testBit ((TerminalCapsLeavesCert.packYoung8 rows mv).2.getD w 0) idx = decide (z (w / 8) ≤ w % 8) := by
  intro rows; induction rows with
  | zero =>
    intro _ mv
    refine ⟨by simp [TerminalCapsLeavesCert.packYoung8], fun w _ m _ => by
      change Nat.testBit ((List.replicate 64 0).getD w 0) m = false; rw [getD_replicate_zero]; exact Nat.zero_testBit m, ?_⟩
    intro _ _ _; exact ⟨0, by simp [TerminalCapsLeavesCert.packYoung8], fun w _ h1 h2 => by omega⟩
  | succ k ih =>
    intro hk mv
    have hlp := packYoung8Loop_spec k (by omega) (TerminalCapsLeavesCert.packYoung8 k) (ih (by omega)) mv 0 (List.replicate 64 0)
      (by simp) (fun w _ m _ => by rw [getD_replicate_zero]; exact Nat.zero_testBit m)
    refine ⟨hlp.1, hlp.2.2.1, fun z hzm hzb => ?_⟩
    rcases hlp.2.2.2.2 z (fun r1 r2 h1 h12 h2 => hzm r1 r2 (by omega) h12 h2) (hzb (7 - k) (by omega) (by omega)) with ⟨idx, _, hi2, hiEq⟩
    exact ⟨idx, hi2, fun w hw h1 h2 => hiEq w hw (by omega) h2⟩

end PackMonoSound
