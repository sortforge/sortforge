module

/-
  TerminalCapsRectBase.lean — Rectangular `16k × 16` layout `rectCell`, reflection
  duality (`reflectNet_rectYoungMerger`), Young-diagram row-class count bounds
  (`z_0 ≥ z_1 ≥ ... ≥ z_{k-1} ≥ B + D`, `z_0 ≤ z_{k-1} + 16`), and soundness of
  `checkEqOnTree` / `packTuple2Word` / `packTuple4Word`.
-/

public import BitSim
public import CornerLiftCore
public import CornerLiftYoung
public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import TerminalCapsAlgebra
public import TerminalCapsCert
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsRect

open BitSim CornerLift CornerLiftYoung GridSort NetAlgebra PeriodicMerge TerminalCapsAlgebra TerminalCapsCert YoungCornerSort

/-! ### 1. Rectangular `16k × 16` Layout & Reflection Duality -/

def rectCell (k i j : Nat) : Nat := k * cell 4 (i / k) j + i % k

theorem rectCell_gridBijection (k : Nat) (hk : 0 < k) :
    IsGridBijection (16 * k) 16 (rectCell k) := by
  have hc4 := cell_gridBijection 4 (by omega)
  have hdivlt : ∀ i, i < 16 * k → i / k < 16 := fun i hi =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  refine ⟨fun i j hi hj => ?_, fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq => ?_,
          fun w hw => ?_, fun i1 i2 j h12 h2 hj => ?_, fun i j1 j2 hi h12 h2 => ?_⟩
  · have hlt := hc4.1 (i / k) j (hdivlt i hi) hj
    unfold rectCell
    have h1 := Nat.mul_le_mul_left k (show cell 4 (i / k) j + 1 ≤ 256 by omega)
    have h2 : i % k < k := Nat.mod_lt i hk
    rw [Nat.mul_succ] at h1; omega
  · unfold rectCell at heq
    have hmod : i1 % k = i2 % k := by
      have h1 := congrArg (· % k) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt i1 hk), Nat.mod_eq_of_lt (Nat.mod_lt i2 hk)] at h1; exact h1
    have hcell : cell 4 (i1 / k) j1 = cell 4 (i2 / k) j2 :=
      Nat.eq_of_mul_eq_mul_left hk (by omega)
    have ⟨hd, hj⟩ := hc4.2.1 (i1 / k) j1 (i2 / k) j2 (hdivlt i1 hi1) hj1 (hdivlt i2 hi2) hj2 hcell
    have hdm1 := Nat.div_add_mod i1 k; have hdm2 := Nat.div_add_mod i2 k
    exact ⟨by rw [← hdm1, ← hdm2, hd, hmod], hj⟩
  · have hq : w / k < 256 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    rcases hc4.2.2.1 (w / k) hq with ⟨q, j, hql, hjl, hcq⟩
    refine ⟨q * k + w % k, j, ?_, hjl, ?_⟩
    · have h1 := Nat.mul_le_mul_right k (show q + 1 ≤ 16 by omega)
      have h2 := Nat.mod_lt w hk; rw [Nat.succ_mul] at h1; omega
    · unfold rectCell
      have hd : (q * k + w % k) / k = q := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt w hk), Nat.zero_add]
      have hm : (q * k + w % k) % k = w % k := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt w hk)]
      rw [hd, hm, hcq]; exact Nat.div_add_mod w k
  · unfold rectCell
    by_cases heq : i1 / k = i2 / k
    · have hdm1 := Nat.div_add_mod i1 k; have hdm2 := Nat.div_add_mod i2 k
      rw [heq] at hdm1 ⊢; omega
    · have hqlt : i1 / k < i2 / k := by
        have := Nat.div_le_div_right (c := k) (Nat.le_of_lt h12); omega
      have hclt := hc4.2.2.2.1 (i1 / k) (i2 / k) j hqlt (hdivlt i2 h2) hj
      have h1 := Nat.mul_le_mul_left k hclt; rw [Nat.mul_succ] at h1
      have hm1 := Nat.mod_lt i1 hk; omega
  · unfold rectCell
    have hclt := hc4.2.2.2.2 (i / k) j1 j2 (hdivlt i hi) h12 h2
    have h1 := Nat.mul_le_mul_left k hclt; rw [Nat.mul_succ] at h1; omega

theorem rectCell_reflect (k i j : Nat) (hk : 0 < k) (hi : i < 16 * k) (hj : j < 16) :
    rectCell k (16 * k - 1 - i) (15 - j) = 256 * k - 1 - rectCell k i j := by
  unfold rectCell
  have hq : i / k < 16 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hm : i % k < k := Nat.mod_lt i hk
  have h1 : 16 * k - 1 - i = (k - 1 - i % k) + k * (15 - i / k) := by
    have hdm := Nat.div_add_mod i k
    have hmul : k * (15 - i / k) + k * (i / k) = 15 * k := by
      rw [← Nat.mul_add, show 15 - i / k + i / k = 15 by omega, Nat.mul_comm]
    omega
  have hdiv : (16 * k - 1 - i) / k = 15 - i / k := by
    rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : (16 * k - 1 - i) % k = k - 1 - i % k := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcr := cell_reflect 4 (by omega) (i / k) j hq hj
  have hc4lt := (cell_gridBijection 4 (by omega)).1 (i / k) j hq hj
  rw [hdiv, hmod, show 15 - i / k = 2 ^ 4 - 1 - i / k by rfl, show 15 - j = 2 ^ 4 - 1 - j by rfl, hcr]
  have hsub : k * (4 ^ 4 - 1 - cell 4 (i / k) j) + k * cell 4 (i / k) j = k * 255 := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

theorem reflectNet_rectYoungMerger (k : Nat) (hk : 0 < k) (net : List (Nat × Nat))
    (hY : IsYoungMerger (16 * k) 16 (rectCell k) net) :
    IsYoungMerger (16 * k) 16 (rectCell k) (reflectNet (256 * k) net) := by
  have hN : 16 * k * 16 = 256 * k := by omega
  refine ⟨fun g hg => ?_, fun v hv => ?_⟩
  · unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
    have he' := hY.1 e he; rw [hN] at he' ⊢; dsimp only; omega
  · rw [hN]
    let v' : Nat → Bool := fun w => !(v (256 * k - 1 - w))
    have hv' : IsYoung (16 * k) 16 (rectCell k) v' := by
      refine ⟨fun i j1 j2 hi h12 h2 h1 => ?_, fun i1 i2 j h12 h2 hj h1 => ?_⟩
      · dsimp only [v'] at h1 ⊢
        cases hf : v (256 * k - 1 - rectCell k i j2)
        · rfl
        · rw [← rectCell_reflect k i j2 hk hi h2] at hf
          have hrow := hv.1 (16 * k - 1 - i) (15 - j2) (15 - j1) (by omega) (by omega) (by omega) hf
          rw [rectCell_reflect k i j1 hk hi (by omega)] at hrow; rw [hrow] at h1; cases h1
      · dsimp only [v'] at h1 ⊢
        cases hf : v (256 * k - 1 - rectCell k i2 j)
        · rfl
        · rw [← rectCell_reflect k i2 j hk h2 hj] at hf
          have hcol := hv.2 (16 * k - 1 - i2) (16 * k - 1 - i1) (15 - j) (by omega) (by omega) (by omega) hf
          rw [rectCell_reflect k i1 j hk (by omega) hj] at hcol; rw [hcol] at h1; cases h1
    have hsort' := hY.2 v' hv'; rw [hN] at hsort'
    have hnet_wf : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < 256 * k := fun g hg => by have := hY.1 g hg; rw [hN] at this; exact this
    have href := applyCEs_reflectNet (256 * k) net hnet_wf v'
    have hinv : ∀ w, w < 256 * k → (fun i => !(v' (256 * k - 1 - i))) w = v w := fun w hw => by
      dsimp only [v']; rw [show 256 * k - 1 - (256 * k - 1 - w) = w by omega, Bool.not_not]
    have hcongr := YoungCornerSort.applyCEs_congr (256 * k) (reflectNet (256 * k) net) _ v
      (fun g hg => by
        unfold reflectNet at hg; rcases List.mem_map.mp hg with ⟨e, he, rfl⟩
        have := hnet_wf e he; dsimp only; omega) hinv
    intro i j hij hj hi
    rw [← hcongr i (by omega), href i (by omega)] at hi
    rw [← hcongr j hj, href j hj]
    cases hu : YoungCornerSort.applyCEs net v' (256 * k - 1 - j)
    · rfl
    · have ht := hsort' (256 * k - 1 - j) (256 * k - 1 - i) (by omega) (by omega) hu
      rw [ht] at hi; cases hi

/-! ### 2. Young-Diagram Class-Count Inequalities (`z_0 ≥ ... ≥ z_{k-1} ≥ B+D`, `z_0 ≤ z_{k-1} + 16`) -/

private theorem rectCell_mod (k q r j : Nat) (hr : r < k) :
    rectCell k (k * q + r) j = k * cell 4 q j + r := by
  unfold rectCell
  have hk : 0 < k := by omega
  have hd : (k * q + r) / k = q := by rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : (k * q + r) % k = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hd, hm]

theorem young_rect_class_props (k : Nat) (hk : 0 < k) (v : Nat → Bool)
    (hv : IsYoung (16 * k) 16 (rectCell k) v) :
    let z := fun r => countZeros 256 (fun a => v (k * a + r))
    let A := countZeros 64 (fun a => v (k * (4 * a)))
    let B := countZeros 64 (fun a => v (k * (4 * a + 1)))
    let C := countZeros 64 (fun a => v (k * (4 * a + 2)))
    let D := countZeros 64 (fun a => v (k * (4 * a + 3)))
    (∀ r, r < k → IsYoung 16 16 (cell 4) (fun a => v (k * a + r))) ∧
    InQ 8 64 A B C D ∧
    z 0 = A + B + C + D ∧
    (∀ r1 r2, r1 ≤ r2 → r2 < k → z r2 ≤ z r1) ∧
    B + D ≤ z (k - 1) ∧
    z 0 ≤ z (k - 1) + 16 ∧
    countZeros (256 * k) v = sumRange z k := by
  have hsubY : ∀ r, r < k → IsYoung 16 16 (cell 4) (fun a => v (k * a + r)) := fun r hr =>
    ⟨fun i j1 j2 hi h12 h2 h => by
      dsimp only at h ⊢; rw [← rectCell_mod k i r j1 hr] at h; rw [← rectCell_mod k i r j2 hr]
      have hlt : k * i + r < 16 * k := by have := Nat.mul_le_mul_left k (show i + 1 ≤ 16 by omega); rw [Nat.mul_succ] at this; omega
      exact hv.1 (k * i + r) j1 j2 hlt h12 h2 h,
     fun i1 i2 j h12 h2 hj h => by
      dsimp only at h ⊢; rw [← rectCell_mod k i1 r j hr] at h; rw [← rectCell_mod k i2 r j hr]
      have hlt : k * i2 + r < 16 * k := by have := Nat.mul_le_mul_left k (show i2 + 1 ≤ 16 by omega); rw [Nat.mul_succ] at this; omega
      have hle : k * i1 + r ≤ k * i2 + r := Nat.add_le_add_right (Nat.mul_le_mul_left k h12) r
      exact hv.2 (k * i1 + r) (k * i2 + r) j hle hlt hj h⟩
  have hq0 := young_cell_quarter_inQ 3 (by omega) (fun a => v (k * a)) (by simpa using hsubY 0 hk)
  let rowZ : Nat → Nat := fun i => sumRange (fun j => if v (rectCell k i j) = false then 1 else 0) 16
  have hrowZ_mono : ∀ i1 i2, i1 ≤ i2 → i2 < 16 * k → rowZ i2 ≤ rowZ i1 := fun i1 i2 h12 h2 =>
    sumRange_mono _ _ 16 fun j hj => by
      cases h1 : v (rectCell k i1 j)
      · simp only [↓reduceIte]; split <;> omega
      · have := hv.2 i1 i2 j h12 h2 hj h1; rw [this]; simp
  have hrowZ_le16 : ∀ i, rowZ i ≤ 16 := fun i => by
    have := sumRange_mono (fun j => if v (rectCell k i j) = false then 1 else 0) (fun _ => 1) 16 (fun j _ => by split <;> omega)
    rwa [sumRange_const, Nat.mul_one] at this
  have hzr : ∀ r, r < k → countZeros 256 (fun a => v (k * a + r)) = sumRange (fun q => rowZ (k * q + r)) 16 := fun r hr => by
    have h1 := countZeros_grid_eq_sumRows 16 16 (cell 4) (cell_gridBijection 4 (by omega)) (fun a => v (k * a + r))
    rw [show 16 * 16 = 256 by decide] at h1; rw [h1]
    exact sumRange_congr fun q _ => sumRange_congr fun j _ => by rw [rectCell_mod k q r j hr]
  have hz0_eq : countZeros 256 (fun a => v (k * a)) =
      countZeros 64 (fun a => v (k * (4 * a))) + countZeros 64 (fun a => v (k * (4 * a + 1))) +
      countZeros 64 (fun a => v (k * (4 * a + 2))) + countZeros 64 (fun a => v (k * (4 * a + 3))) := by
    have hsplit : ∀ n, countZeros (4 * n) (fun a => v (k * a)) =
        countZeros n (fun a => v (k * (4 * a))) + countZeros n (fun a => v (k * (4 * a + 1))) +
        countZeros n (fun a => v (k * (4 * a + 2))) + countZeros n (fun a => v (k * (4 * a + 3))) := by
      intro n; induction n with
      | zero => simp [countZeros, countZeros1D, sumRange]
      | succ m ih =>
        unfold countZeros countZeros1D at ih ⊢
        rw [show 4 * (m + 1) = 4 * m + 3 + 1 by omega]; simp only [sumRange]
        dsimp only at ih ⊢; omega
    exact hsplit 64
  have hBD_eq : countZeros 64 (fun a => v (k * (4 * a + 1))) + countZeros 64 (fun a => v (k * (4 * a + 3))) =
      sumRange (fun m => rowZ (k * (2 * m + 1))) 8 := by
    have hc1 := countZeros_grid_eq_sumRows 8 8 (cell 3) (cell_gridBijection 3 (by omega)) (fun a => v (k * (4 * a + 1)))
    have hc3 := countZeros_grid_eq_sumRows 8 8 (cell 3) (cell_gridBijection 3 (by omega)) (fun a => v (k * (4 * a + 3)))
    rw [show 8 * 8 = 64 by decide] at hc1 hc3; rw [hc1, hc3, ← sumRange_add]
    refine sumRange_congr fun m hm => ?_
    have hcell4 : ∀ c r0, r0 < 2 → cell 4 (2 * m + 1) (2 * c + r0) = 4 * cell 3 m c + 2 * r0 + 1 := fun c r0 hr0 => by
      change 4 * cell 3 ((2 * m + 1) / 2) ((2 * c + r0) / 2) + 2 * ((2 * c + r0) % 2) + (2 * m + 1) % 2 = _
      rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
          show (2 * c + r0) / 2 = c by omega, show (2 * c + r0) % 2 = r0 by omega]
    have hrow : ∀ n, sumRange (fun j => if v (rectCell k (k * (2 * m + 1)) j) = false then 1 else 0) (2 * n) =
        sumRange (fun c => if v (k * (4 * cell 3 m c + 1)) = false then 1 else 0) n +
        sumRange (fun c => if v (k * (4 * cell 3 m c + 3)) = false then 1 else 0) n := by
      intro n; induction n with
      | zero => simp [sumRange]
      | succ p ihp =>
        rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]; simp only [sumRange]
        have hm1 : rectCell k (k * (2 * m + 1)) (2 * p) = k * cell 4 (2 * m + 1) (2 * p) := by
          have := rectCell_mod k (2 * m + 1) 0 (2 * p) hk; simpa using this
        have hm2 : rectCell k (k * (2 * m + 1)) (2 * p + 1) = k * cell 4 (2 * m + 1) (2 * p + 1) := by
          have := rectCell_mod k (2 * m + 1) 0 (2 * p + 1) hk; simpa using this
        rw [hm1, hm2, show cell 4 (2 * m + 1) (2 * p) = 4 * cell 3 m p + 1 by simpa using hcell4 p 0 (by omega),
            show cell 4 (2 * m + 1) (2 * p + 1) = 4 * cell 3 m p + 3 by have := hcell4 p 1 (by omega); omega]
        omega
    exact (hrow 8).symm
  have hBD_le : sumRange (fun m => rowZ (k * (2 * m + 1))) 8 ≤ sumRange (fun q => rowZ (k * q + (k - 1))) 16 := by
    have hpair : ∀ n, n ≤ 8 → sumRange (fun m => rowZ (k * (2 * m + 1))) n ≤ sumRange (fun q => rowZ (k * q + (k - 1))) (2 * n) := by
      intro n; induction n with
      | zero => intro _; simp [sumRange]
      | succ p ihp =>
        intro hp; rw [Nat.mul_succ]; simp only [sumRange]
        have hlt : k * (2 * p + 1) < 16 * k := by
          have := Nat.mul_le_mul_left k (show 2 * p + 2 ≤ 16 by omega); rw [Nat.mul_succ] at this; omega
        have hm := hrowZ_mono (k * (2 * p) + (k - 1)) (k * (2 * p + 1)) (by rw [Nat.mul_succ]; omega) hlt
        have := ihp (by omega); omega
    exact hpair 8 (Nat.le_refl 8)
  have hdiff16 : sumRange (fun q => rowZ (k * q + 0)) 16 ≤ sumRange (fun q => rowZ (k * q + (k - 1))) 16 + 16 := by
    have hshift : ∀ n, n < 16 → sumRange (fun q => rowZ (k * q + 0)) (n + 1) ≤ sumRange (fun q => rowZ (k * q + (k - 1))) n + 16 := by
      intro n; induction n with
      | zero => intro _; simp only [sumRange, Nat.zero_add, Nat.mul_zero, Nat.add_zero]; exact hrowZ_le16 0
      | succ p ihp =>
        intro hp
        have hlt : k * (p + 1) + 0 < 16 * k := by
          have := Nat.mul_le_mul_left k (show p + 2 ≤ 16 by omega); rw [Nat.mul_succ] at this; omega
        have hm := hrowZ_mono (k * p + (k - 1)) (k * (p + 1) + 0) (by rw [Nat.mul_succ]; omega) hlt
        have hih := ihp (by omega)
        change sumRange (fun q => rowZ (k * q + 0)) (p + 1) + rowZ (k * (p + 1) + 0) ≤
          sumRange (fun q => rowZ (k * q + (k - 1))) p + rowZ (k * p + (k - 1)) + 16
        omega
    have h15 : sumRange (fun q => rowZ (k * q + 0)) 16 ≤ sumRange (fun q => rowZ (k * q + (k - 1))) 15 + 16 := hshift 15 (by omega)
    have h16 : sumRange (fun q => rowZ (k * q + (k - 1))) 15 ≤ sumRange (fun q => rowZ (k * q + (k - 1))) 16 := by
      simp only [sumRange]; omega
    omega
  have htot : countZeros (256 * k) v = sumRange (fun r => countZeros 256 (fun a => v (k * a + r))) k := by
    have h1 : ∀ n, countZeros (n * k) v = sumRange (fun r => countZeros n (fun a => v (k * a + r))) k := by
      intro n; induction n with
      | zero => simp only [Nat.zero_mul, countZeros, countZeros1D, sumRange]; rw [sumRange_const, Nat.mul_zero]
      | succ m ihm =>
        rw [Nat.succ_mul]
        have hadd : ∀ d, countZeros (m * k + d) v = countZeros (m * k) v + sumRange (fun r => if v (m * k + r) = false then 1 else 0) d := by
          intro d; induction d with
          | zero => simp [sumRange]
          | succ p ihp => rw [← Nat.add_assoc]; unfold countZeros countZeros1D at ihp ⊢; simp only [sumRange]; omega
        rw [hadd k, ihm, ← sumRange_add]
        exact sumRange_congr fun r _ => by
          unfold countZeros countZeros1D; simp only [sumRange, Nat.mul_comm k m]
    exact h1 256
  refine ⟨hsubY, hq0.2, by simpa using hz0_eq, fun r1 r2 h12 h2 => ?_, ?_, ?_, htot⟩
  · dsimp only; rw [hzr r1 (by omega), hzr r2 h2]
    exact sumRange_mono _ _ 16 fun q hq => hrowZ_mono _ _ (by omega) (by
      have := Nat.mul_le_mul_left k (show q + 1 ≤ 16 by omega); rw [Nat.mul_succ] at this; omega)
  · dsimp only; rw [hzr (k - 1) (by omega), hBD_eq]; exact hBD_le
  · dsimp only; rw [hzr 0 hk, hzr (k - 1) (by omega)]; exact hdiff16

/-! ### 3. Soundness of `checkEqOnTree` & `checkOuterPair` -/

private theorem applyGatesT_full (d : Nat) :
    ∀ net : List (Nat × Nat), ∀ t : Tree Nat, Tree.full d t → Tree.full d (applyGatesT d net t) := by
  intro net; induction net with
  | nil => intro _ h; exact h
  | cons g rest ih =>
    intro t hf; exact ih _ (tree_set_full d _ (tree_set_full d t hf g.1 _) g.2 _)

theorem checkMaskedEq_sound (d hi wCheck : Nat) (initFn : Nat → Nat) (validMask : Nat)
    (bodyHi tail cap : List (Nat × Nat))
    (hhi : hi ≤ 2 ^ d) (hwc : wCheck ≤ hi)
    (hcert : checkMaskedEq d hi wCheck initFn validMask bodyHi tail cap = true)
    (hbh : ∀ g ∈ bodyHi, g.1 < g.2 ∧ g.2 < hi)
    (htail : ∀ g ∈ tail, g.1 < g.2 ∧ g.2 < hi) (hcap : ∀ g ∈ cap, g.1 < g.2 ∧ g.2 < hi)
    (idx : Nat) (hval : Nat.testBit validMask idx = true) :
    let v : Nat → Bool := fun w => if w < hi then Nat.testBit (initFn w) idx else true
    ∀ w, w < wCheck → YoungCornerSort.applyCEs cap (YoungCornerSort.applyCEs bodyHi v) w =
      YoungCornerSort.applyCEs tail (YoungCornerSort.applyCEs bodyHi v) w := by
  intro v w hw
  unfold checkMaskedEq at hcert
  have hbe := beq_iff_eq.mp (List.all_eq_true.mp hcert w (List.mem_range.mpr hw))
  have hzero := congrArg (fun x => Nat.testBit x idx) hbe
  rw [Nat.testBit_and, Nat.testBit_xor, hval, Bool.and_true, Nat.zero_testBit] at hzero
  have hcongr : Nat.testBit (Tree.get d (applyGatesT d tail (applyGatesT d bodyHi (buildTree (fun w => if w < hi then initFn w else 0) d 0))) w) idx =
      Nat.testBit (Tree.get d (applyGatesT d cap (applyGatesT d bodyHi (buildTree (fun w => if w < hi then initFn w else 0) d 0))) w) idx := by
    cases ha : Nat.testBit (Tree.get d (applyGatesT d tail (applyGatesT d bodyHi (buildTree (fun w => if w < hi then initFn w else 0) d 0))) w) idx <;>
    cases hb : Nat.testBit (Tree.get d (applyGatesT d cap (applyGatesT d bodyHi (buildTree (fun w => if w < hi then initFn w else 0) d 0))) w) idx <;>
    simp_all
  have hbh_lt : ∀ g ∈ bodyHi, g.1 < g.2 ∧ g.2 < 2 ^ d := fun g hg => ⟨(hbh g hg).1, Nat.lt_of_lt_of_le (hbh g hg).2 hhi⟩
  have htail_lt : ∀ g ∈ tail, g.1 < g.2 ∧ g.2 < 2 ^ d := fun g hg => ⟨(htail g hg).1, Nat.lt_of_lt_of_le (htail g hg).2 hhi⟩
  have hcap_lt : ∀ g ∈ cap, g.1 < g.2 ∧ g.2 < 2 ^ d := fun g hg => ⟨(hcap g hg).1, Nat.lt_of_lt_of_le (hcap g hg).2 hhi⟩
  let t0 := buildTree (fun w => if w < hi then initFn w else 0) d 0
  let tb := applyGatesT d bodyHi t0
  have hf0 : Tree.full d t0 := buildTree_full _ d 0
  have hfb : Tree.full d tb := applyGatesT_full d bodyHi t0 hf0
  let v0 : Nat → Bool := fun x => Nat.testBit (if x < hi then initFn x else 0) idx
  have hinit0 : ∀ u, u < 2 ^ d → Nat.testBit (Tree.get d t0 u) idx = v0 u := fun u hu => by
    rw [buildTree_get _ d 0 u hu, Nat.zero_add]
  have htb0 := testBit_applyGatesT d bodyHi hbh_lt t0 hf0 v0 idx hinit0
  have h1 := testBit_applyGatesT d tail htail_lt tb hfb (YoungCornerSort.applyCEs bodyHi v0) idx htb0 w (by omega)
  have h2 := testBit_applyGatesT d cap hcap_lt tb hfb (YoungCornerSort.applyCEs bodyHi v0) idx htb0 w (by omega)
  rw [h1, h2] at hcongr
  have hv_eq : ∀ u, u < hi → v0 u = v u := fun u hu => by simp [v0, v, hu]
  have hbc : ∀ u, u < hi → YoungCornerSort.applyCEs bodyHi v0 u = YoungCornerSort.applyCEs bodyHi v u :=
    YoungCornerSort.applyCEs_congr hi bodyHi v0 v
      (fun g hg => ⟨Nat.lt_trans (hbh g hg).1 (hbh g hg).2, (hbh g hg).2⟩) hv_eq
  rw [YoungCornerSort.applyCEs_congr hi tail _ _ (fun g hg => ⟨Nat.lt_trans (htail g hg).1 (htail g hg).2, (htail g hg).2⟩) hbc w (by omega),
      YoungCornerSort.applyCEs_congr hi cap _ _ (fun g hg => ⟨Nat.lt_trans (hcap g hg).1 (hcap g hg).2, (hcap g hg).2⟩) hbc w (by omega)] at hcongr
  exact hcongr.symm

theorem checkOuterPair_sound (d hi k : Nat) (oldNet newNet : List (Nat × Nat))
    (hhi : hi ≤ 2 ^ d) (hcert : checkOuterPair d hi k oldNet newNet = true)
    (hold : ∀ g ∈ oldNet, g.1 < g.2 ∧ g.2 < hi) (hnew : ∀ g ∈ newNet, g.1 < g.2 ∧ g.2 < hi)
    (idx : Nat) :
    let v : Nat → Bool := fun w => if w < hi then Nat.testBit (row0InitWord k w) idx else true
    ∀ w, w < hi → YoungCornerSort.applyCEs newNet v w = YoungCornerSort.applyCEs oldNet v w := by
  intro v w hw
  unfold checkOuterPair at hcert
  have hbe := beq_iff_eq.mp (List.all_eq_true.mp hcert w (List.mem_range.mpr hw))
  have hcongr := congrArg (fun x => Nat.testBit x idx) hbe
  let t0 := buildTree (row0InitWord k) d 0
  have hf0 : Tree.full d t0 := buildTree_full _ d 0
  let v0 : Nat → Bool := fun x => Nat.testBit (row0InitWord k x) idx
  have hinit0 : ∀ u, u < 2 ^ d → Nat.testBit (Tree.get d t0 u) idx = v0 u := fun u hu => by
    rw [buildTree_get _ d 0 u hu, Nat.zero_add]
  have h1 := testBit_applyGatesT d oldNet (fun g hg => ⟨(hold g hg).1, Nat.lt_of_lt_of_le (hold g hg).2 hhi⟩) t0 hf0 v0 idx hinit0 w (by omega)
  have h2 := testBit_applyGatesT d newNet (fun g hg => ⟨(hnew g hg).1, Nat.lt_of_lt_of_le (hnew g hg).2 hhi⟩) t0 hf0 v0 idx hinit0 w (by omega)
  rw [h1, h2] at hcongr
  have hv_eq : ∀ u, u < hi → v0 u = v u := fun u hu => by simp [v0, v, hu]
  rw [YoungCornerSort.applyCEs_congr hi oldNet v0 v (fun g hg => ⟨Nat.lt_trans (hold g hg).1 (hold g hg).2, (hold g hg).2⟩) hv_eq w hw,
      YoungCornerSort.applyCEs_congr hi newNet v0 v (fun g hg => ⟨Nat.lt_trans (hnew g hg).1 (hnew g hg).2, (hnew g hg).2⟩) hv_eq w hw] at hcongr
  exact hcongr.symm

end TerminalCapsRect
