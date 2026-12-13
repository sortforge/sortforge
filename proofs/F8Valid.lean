module

/-
  F8Valid.lean — Kernel-verified `ValidPeriodic 8 4 promotedF8_4` and `ValidPeriodic 8 256`
  (`liftRowStride 8 4 (promotedF8Pow8 2) ++ promotedF8_4`, 96 gates/row, `sigma = 2,149`),
  plus `countZeros_profileInit` bridge.
-/

public import LeafYoungBits
public import PackMonoSound
public import PeriodicMerge
public import TerminalCapsLeavesCert
public import YoungCornerSort

@[expose] public section

namespace F8Valid

open LeafYoungBits PackMonoSound PeriodicMerge TerminalCapsLeavesCert YoungCornerSort

private theorem applyCEs_pm_eq (net : List (Nat × Nat)) (v : Nat → Bool) (w : Nat) :
    PeriodicMerge.applyCEs net v w = YoungCornerSort.applyCEs net v w := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (PeriodicMerge.applyCE g.1 g.2 v)

theorem promotedF8_4_wf : ∀ gt ∈ promotedF8_4, gt.WellFormed 8 := by
  have hall : promotedF8_4.all (fun gt => decide (gt.u < 8 ∧ 0 < gt.s)) = true := by decide
  intro gt hgt; unfold PGate.WellFormed; exact of_decide_eq_true (List.all_eq_true.mp hall gt hgt)

def monoList : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | mv, k + 1 => (List.range (mv + 1)).flatMap fun v => (monoList v k).map (v :: ·)

def checkF8_4 : Bool :=
  let inst := instantiate 8 4 promotedF8_4
  (monoList 4 7).all fun zs =>
    let x := (List.range 32).foldl (fun acc w =>
      let z := if w % 8 < 7 then zs.getD (w % 8) 0 else 0
      if z ≤ w / 8 then acc ||| (1 <<< w) else acc) 0
    let y := evalNet64 inst x
    (List.range 31).all fun i => !Nat.testBit y i || Nat.testBit y (i + 1)

theorem checkF8_4_cert : checkF8_4 = true := by decide +kernel

private theorem mem_monoList : ∀ k mv (f : Nat → Nat),
    (∀ i j, i ≤ j → j < k → f j ≤ f i) → (∀ i, i < k → f i ≤ mv) →
    (List.range k).map f ∈ monoList mv k := by
  intro k; induction k with
  | zero => intro _ _ _ _; simp [monoList]
  | succ m ih =>
    intro mv f hm hb
    have hsp : ∀ n (g : Nat → Nat), (List.range (n + 1)).map g = g 0 :: (List.range n).map (fun i => g (i + 1)) := by
      intro n; induction n with | zero => intro _; simp | succ r ihr =>
        intro g; rw [List.range_succ, List.map_append, ihr g, List.range_succ, List.map_append]; simp
    rw [hsp m f]; unfold monoList
    refine List.mem_flatMap.mpr ⟨f 0, List.mem_range.mpr (by have := hb 0 (by omega); omega), ?_⟩
    exact List.mem_map.mpr ⟨_, ih (f 0) (fun i => f (i + 1))
      (fun i j h12 h2 => hm (i + 1) (j + 1) (by omega) (by omega))
      (fun i hi => hm 0 (i + 1) (by omega) (by omega)), rfl⟩

private theorem countZeros_profileInit8 (R : Nat) (z : Nat → Nat) (hz : ∀ c, c < 8 → z c ≤ R) :
    countZeros (8 * R) (ProfileInit 8 z) = sumRange z 8 := by
  have hrec : ∀ m, m ≤ R → countZeros (8 * m) (ProfileInit 8 z) = sumRange (fun c => min (z c) m) 8 := by
    intro m; induction m with
    | zero => intro _; simp [countZeros, countZeros1D, sumRange]
    | succ r ih =>
      intro hr
      have hs : ∀ k, k ≤ 8 → countZeros (8 * r + k) (ProfileInit 8 z) =
          countZeros (8 * r) (ProfileInit 8 z) + sumRange (fun c => if r < z c then 1 else 0) k := by
        intro k; induction k with | zero => intro _; simp [sumRange] | succ c ihc =>
          intro hc; rw [← Nat.add_assoc]; unfold countZeros countZeros1D; simp only [sumRange]
          have h' := ihc (by omega); unfold countZeros countZeros1D at h'; rw [h']
          have hp : ProfileInit 8 z (8 * r + c) = decide (z c ≤ r) := by
            unfold ProfileInit; rw [show (8 * r + c) / 8 = r by omega, show (8 * r + c) % 8 = c by omega]
          rw [hp]; by_cases hcr : z c ≤ r <;> simp [hcr, show (r < z c) ↔ ¬ (z c ≤ r) by omega] <;> omega
      rw [Nat.mul_succ, hs 8 (Nat.le_refl 8), ih (by omega), ← sumRange_add]
      exact sumRange_congr fun c _ => by by_cases hcr : r < z c <;> simp [hcr] <;> omega
  rw [hrec R (Nat.le_refl R)]; exact sumRange_congr fun c hc => Nat.min_eq_left (hz c hc)

theorem promotedF8_4_valid : ValidPeriodic 8 4 promotedF8_4 := by
  refine validPeriodic_of_bounded 8 4 (by omega) promotedF8_4 promotedF8_4_wf ?_
  intro z hz hz7
  have hzb : ∀ c, c < 8 → z c ≤ 4 := fun c hc => Nat.le_trans (hz.1 0 c (Nat.zero_le c) hc) (hz.2.1 (by omega))
  have hzs_mem : (List.range 7).map z ∈ monoList 4 7 :=
    mem_monoList 7 4 z (fun i j h12 h2 => hz.1 i j h12 (by omega)) (fun i hi => hzb i (by omega))
  have hok := List.all_eq_true.mp checkF8_4_cert ((List.range 7).map z) hzs_mem
  let step := fun acc w =>
    let zv := if w % 8 < 7 then ((List.range 7).map z).getD (w % 8) 0 else 0
    if zv ≤ w / 8 then acc ||| (1 <<< w) else acc
  have hrec : ∀ n, (∀ k, n ≤ k → Nat.testBit ((List.range n).foldl step 0) k = false) ∧
      (∀ w, w < n → Nat.testBit ((List.range n).foldl step 0) w = ProfileInit 8 z w) := by
    intro n; induction n with
    | zero => exact ⟨fun _ _ => Nat.zero_testBit _, fun _ h => by omega⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      have hsdef : ∀ a w, step a w = if (if w % 8 < 7 then ((List.range 7).map z).getD (w % 8) 0 else 0) ≤ w / 8
          then a ||| (1 <<< w) else a := fun _ _ => rfl
      refine ⟨fun k hk => ?_, fun w hw => ?_⟩
      · rw [hsdef]; by_cases hle : (if r % 8 < 7 then ((List.range 7).map z).getD (r % 8) 0 else 0) ≤ r / 8
        · simp only [hle, ↓reduceIte]
          rw [Nat.testBit_or, ih.1 k (by omega), Nat.testBit_shiftLeft,
              show Nat.testBit 1 (k - r) = decide (0 = k - r) from @Nat.testBit_two_pow 0 (k - r)]
          simp [show 0 ≠ k - r by omega]
        · simp only [hle, ↓reduceIte]; exact ih.1 k (by omega)
      · by_cases hwr : w < r
        · rw [hsdef]; by_cases hle : (if r % 8 < 7 then ((List.range 7).map z).getD (r % 8) 0 else 0) ≤ r / 8
          · simp only [hle, ↓reduceIte]
            rw [Nat.testBit_or, ih.2 w hwr, Nat.testBit_shiftLeft]; simp [show ¬ (r ≤ w) by omega]
          · simp only [hle, ↓reduceIte]; exact ih.2 w hwr
        · have hweq : w = r := by omega
          subst hweq; rw [hsdef]
          have hzv : (if w % 8 < 7 then ((List.range 7).map z).getD (w % 8) 0 else 0) = z (w % 8) := by
            by_cases h7 : w % 8 < 7
            · simp [h7, List.getD_eq_getElem?_getD]
            · have : w % 8 = 7 := by omega
              simp [this, hz7]
          unfold ProfileInit; rw [hzv]; by_cases hle : z (w % 8) ≤ w / 8
          · simp only [hle, ↓reduceIte]
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
            have : Nat.testBit 1 0 = true := rfl
            rw [this, Bool.or_true]
          · simp only [hle, ↓reduceIte]; rw [ih.1 w (Nat.le_refl w)]; rfl
  have hinst_wf : ∀ g ∈ instantiate 8 4 promotedF8_4, g.1 < 32 ∧ g.2 < 32 := fun g hg => by
    rcases List.mem_flatMap.mp hg with ⟨gt, hgt, hm⟩; rw [instantiateOne_eq_map 8 4 (by omega) gt] at hm
    rcases List.mem_map.mp hm with ⟨k, hk, rfl⟩
    have hlt := (gate_lt_rows_iff 8 4 k (by omega) gt).mpr (by have := List.mem_range.mp hk; omega); exact ⟨by omega, hlt⟩
  have heval : ∀ w, w < 32 → Nat.testBit (evalNet64 (instantiate 8 4 promotedF8_4) ((List.range 32).foldl step 0)) w =
      applyPNet 8 4 promotedF8_4 (ProfileInit 8 z) w := fun w hw => by
    rw [testBit_evalNet64, YoungCornerSort.applyCEs_congr 32 _ _ _ hinst_wf (hrec 32).2 w hw]
    unfold applyPNet; exact (applyCEs_pm_eq _ _ _).symm
  have hsort : IsSorted 32 (applyPNet 8 4 promotedF8_4 (ProfileInit 8 z)) := by
    have hstep : ∀ i, i < 31 → applyPNet 8 4 promotedF8_4 (ProfileInit 8 z) i = true →
        applyPNet 8 4 promotedF8_4 (ProfileInit 8 z) (i + 1) = true := fun i hi hv => by
      have h1 : (!Nat.testBit (evalNet64 (instantiate 8 4 promotedF8_4) ((List.range 32).foldl step 0)) i ||
          Nat.testBit (evalNet64 (instantiate 8 4 promotedF8_4) ((List.range 32).foldl step 0)) (i + 1)) = true :=
        List.all_eq_true.mp hok i (List.mem_range.mpr hi)
      rw [← heval i (by omega)] at hv; rw [← heval (i + 1) (by omega)]
      rw [hv] at h1; exact h1
    intro i j hij hj hi
    have hr : ∀ d, i + d < 32 → applyPNet 8 4 promotedF8_4 (ProfileInit 8 z) (i + d) = true := by
      intro d; induction d with | zero => intro _; exact hi | succ m ihm => intro hm; exact hstep (i + m) (by omega) (ihm (by omega))
    have h := hr (j - i) (by omega); rwa [show i + (j - i) = j by omega] at h
  have hcz : countZeros 32 (applyPNet 8 4 promotedF8_4 (ProfileInit 8 z)) = sumRange z 8 := by
    unfold applyPNet; rw [show PeriodicMerge.applyCEs (instantiate 8 4 promotedF8_4) (ProfileInit 8 z) =
      YoungCornerSort.applyCEs (instantiate 8 4 promotedF8_4) (ProfileInit 8 z) from funext (applyCEs_pm_eq _ _),
      countZeros_applyCEs 32 _ hinst_wf, countZeros_profileInit8 4 z hzb]
  refine ⟨by have := sumRange_mono z (fun _ => 4) 8 hzb; rwa [sumRange_const] at this, fun w hw => ?_⟩
  rw [isSorted_iff_decide_countZeros 32 _ hsort w hw, hcz]

def f8_256 : List PGate := liftRowStride 8 4 (promotedF8Pow8 2) ++ promotedF8_4

theorem f8_256_wf : ∀ gt ∈ f8_256, gt.WellFormed 8 := fun gt hgt => by
  rcases List.mem_append.mp hgt with h1 | h2
  · exact liftRowStride_wf 8 4 (by omega) _ (promotedF8Pow8_wf 2) gt h1
  · exact promotedF8_4_wf gt h2

theorem f8_256_valid : ValidPeriodic 8 256 f8_256 :=
  rowStrideCompose_valid 8 64 4 (by omega) (by omega) (promotedF8Pow8 2) promotedF8_4
    (promotedF8Pow8_wf 2) (promotedF8Pow8_valid f8_8_59_valid 2) promotedF8_4_valid

theorem f8_256_length : f8_256.length = 96 := by decide

theorem f8_256_sigma : sigma 8 f8_256 = 2149 := by
  unfold f8_256
  rw [rowStrideCompose_sigma 8 4 (by omega) (by omega) _ _ (promotedF8Pow8_wf 2), cor_f8_4_sigma]
  have := promotedF8Pow8_sigma 2; omega

end F8Valid
