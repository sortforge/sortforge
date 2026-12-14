module

public import SubtreeBudgetLog

/-!
# `PolarSweepTreeVar`: Discrete `K`-Bin Tree & Two-Step Variance Potential (`polar_sweep.tex` Lemma 1)

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines the exact-rational `K`-bin CDF transition (`childCDF`), stopping rule (`stopPred`),
stopped-tree expectation (`treeExpectStopped`), and proves the two-step variance telescope:
1. `sum_var_active_le`: `∑_{t < D} E[1_{active ∧ max u ≤ 31/32} ∑ u_i²] ≤ 2^17`.
2. `sum_medium_active_le`: `∑_{t < D} Pr[active ∧ 1/2 < max u ≤ 31/32] ≤ 2^19`.
-/

@[expose] public section

namespace PolarSweepTreeVar

open DarbouxLog SubtreeBudgetLog

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x; · exact rat_mul_nonneg hx hx
  · have := rat_mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

private theorem rat_sq_ge {x c : Rat} (hc : 0 ≤ c) (h : c ≤ x ∨ c ≤ -x) : c * c ≤ x * x := by
  rcases h with h | h
  · have := rat_mul_le_mul_of_nonneg_right h hc; have := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ x); grind
  · have := rat_mul_le_mul_of_nonneg_right h hc; have := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ -x); grind

private theorem rat_sq_le {x c : Rat} (hc : 0 ≤ c) (h1 : -c ≤ x) (h2 : x ≤ c) : x * x ≤ c * c := by
  by_cases hx : 0 ≤ x
  · have := rat_mul_le_mul_of_nonneg_right h2 hx; have := rat_mul_le_mul_of_nonneg_right h2 hc; grind
  · have := rat_mul_le_mul_of_nonneg_right (show -x ≤ c by grind) (show 0 ≤ -x by grind)
    have := rat_mul_le_mul_of_nonneg_right (show -x ≤ c by grind) hc; grind

/-! ### Section 1: Discrete `K`-Bin CDFs & Tree Transition -/

def IsCDF (K : Nat) (F : Nat → Rat) : Prop :=
  F 0 = 0 ∧ F K = 1 ∧ ∀ i, i < K → F i ≤ F (i + 1)

def binMass (F : Nat → Rat) (i : Nat) : Rat := F (i + 1) - F i

def childCDF (side : Bool) (F : Nat → Rat) : Nat → Rat :=
  fun i => if side then F i * F i else 2 * F i - F i * F i

theorem isCDF_bounds {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) :
    ∀ i, i ≤ K → 0 ≤ F i ∧ F i ≤ 1 := by
  have hmono : ∀ a b, a ≤ b → b ≤ K → F a ≤ F b := fun a b hab hbK => by
    induction b with
    | zero => rw [show a = 0 by omega]; exact Rat.le_refl
    | succ k ih => by_cases hak : a = k + 1; · rw [hak]; exact Rat.le_refl
                   · exact Rat.le_trans (ih (by omega) (by omega)) (hF.2.2 k (by omega))
  intro i hi; exact ⟨hF.1 ▸ hmono 0 i (Nat.zero_le i) hi, hF.2.1 ▸ hmono i K hi (Nat.le_refl K)⟩

theorem isCDF_child {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) (side : Bool) :
    IsCDF K (childCDF side F) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · unfold childCDF; rw [hF.1]; cases side <;> simp <;> grind
  · unfold childCDF; rw [hF.2.1]; cases side <;> simp <;> grind
  · have ⟨ha0, ha1⟩ := isCDF_bounds hF i (by omega); have ⟨hb0, hb1⟩ := isCDF_bounds hF (i + 1) (by omega)
    have hab := hF.2.2 i hi; unfold childCDF; cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := rat_mul_nonneg (show 0 ≤ F (i + 1) - F i by grind) (show 0 ≤ 2 - F (i + 1) - F i by grind); grind
    · simp only [↓reduceIte]
      have := rat_mul_nonneg (show 0 ≤ F (i + 1) - F i by grind) (show 0 ≤ F (i + 1) + F i by grind); grind

theorem binMass_nonneg {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) {i : Nat} (hi : i < K) : 0 ≤ binMass F i := by
  have := hF.2.2 i hi; unfold binMass; grind

theorem binMass_sum {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) : sumRange K (binMass F) = 1 := by
  rw [show sumRange K (binMass F) = F K - F 0 from sumRange_telescope K F, hF.2.1, hF.1]; grind

theorem binMass_le_one {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) {i : Nat} (hi : i < K) : binMass F i ≤ 1 := by
  have ⟨ha0, _⟩ := isCDF_bounds hF i (by omega); have ⟨_, hb1⟩ := isCDF_bounds hF (i + 1) (by omega); unfold binMass; grind

/-! ### Section 2: Stopping Rule & Tree Expectation -/

def stopPred (K : Nat) (F : Nat → Rat) : Bool :=
  (List.range K).any fun j => decide (F j ≤ 1 / (K : Rat) ∧ 1 - F (j + 1) ≤ 1 / (K : Rat))

def hasBigBin (K : Nat) (F : Nat → Rat) : Bool :=
  (List.range K).any fun j => decide ((31 / 32 : Rat) < binMass F j)

def hasMedBin (K : Nat) (F : Nat → Rat) : Bool :=
  (List.range K).any fun j => decide ((1 / 2 : Rat) < binMass F j)

def treeExpectStopped (K : Nat) : Nat → Bool → (Nat → Rat) → (Bool → (Nat → Rat) → Rat) → Rat
  | 0, st, F, f => f (st || stopPred K F) F
  | t + 1, st, F, f =>
    let st' := st || stopPred K F
    (treeExpectStopped K t st' (childCDF false F) f + treeExpectStopped K t st' (childCDF true F) f) / 2

theorem treeExpectStopped_mono (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → Rat),
      IsCDF K F → (∀ s G, IsCDF K G → f s G ≤ g s G) →
      treeExpectStopped K t st F f ≤ treeExpectStopped K t st F g
  | 0, st, F, _, _, hF, hfg => hfg _ F hF
  | t + 1, st, F, f, g, hF, hfg => by
    simp only [treeExpectStopped]
    have h0 := treeExpectStopped_mono K t (st || stopPred K F) (childCDF false F) f g (isCDF_child hF false) hfg
    have h1 := treeExpectStopped_mono K t (st || stopPred K F) (childCDF true F) f g (isCDF_child hF true) hfg
    grind

theorem treeExpectStopped_add (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f g : Bool → (Nat → Rat) → Rat),
      treeExpectStopped K t st F (fun s G => f s G + g s G) =
      treeExpectStopped K t st F f + treeExpectStopped K t st F g
  | 0, _, _, _, _ => rfl
  | t + 1, st, F, f, g => by simp only [treeExpectStopped, treeExpectStopped_add K t]; grind

theorem treeExpectStopped_smul (K : Nat) (c : Rat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f : Bool → (Nat → Rat) → Rat),
      treeExpectStopped K t st F (fun s G => c * f s G) = c * treeExpectStopped K t st F f
  | 0, _, _, _ => rfl
  | t + 1, st, F, f => by simp only [treeExpectStopped, treeExpectStopped_smul K c t]; grind

theorem treeExpectStopped_succ_right (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat) (f : Bool → (Nat → Rat) → Rat),
      treeExpectStopped K (t + 1) st F f =
      treeExpectStopped K t st F (fun s G => (f (s || stopPred K (childCDF false G)) (childCDF false G) +
        f (s || stopPred K (childCDF true G)) (childCDF true G)) / 2)
  | 0, _, _, _ => rfl
  | t + 1, st, F, f => by
    change (treeExpectStopped K (t + 1) (st || stopPred K F) (childCDF false F) f +
      treeExpectStopped K (t + 1) (st || stopPred K F) (childCDF true F) f) / 2 =
      (treeExpectStopped K t (st || stopPred K F) (childCDF false F) _ +
      treeExpectStopped K t (st || stopPred K F) (childCDF true F) _) / 2
    rw [treeExpectStopped_succ_right K t (st || stopPred K F) (childCDF false F) f,
        treeExpectStopped_succ_right K t (st || stopPred K F) (childCDF true F) f]

theorem treeExpectStopped_active_mono (K : Nat) :
    ∀ (t : Nat) (st : Bool) (F : Nat → Rat),
      treeExpectStopped K (t + 1) st F (fun s _ => if s then (0 : Rat) else 1) ≤
      treeExpectStopped K t st F (fun s _ => if s then (0 : Rat) else 1)
  | 0, st, F => by
    simp only [treeExpectStopped]
    cases st <;> cases stopPred K F <;> cases stopPred K (childCDF false F) <;> cases stopPred K (childCDF true F) <;> simp <;> grind
  | t + 1, st, F => by
    change (treeExpectStopped K (t + 1) (st || stopPred K F) (childCDF false F) _ +
      treeExpectStopped K (t + 1) (st || stopPred K F) (childCDF true F) _) / 2 ≤
      (treeExpectStopped K t (st || stopPred K F) (childCDF false F) _ +
      treeExpectStopped K t (st || stopPred K F) (childCDF true F) _) / 2
    have h0 := treeExpectStopped_active_mono K t (st || stopPred K F) (childCDF false F)
    have h1 := treeExpectStopped_active_mono K t (st || stopPred K F) (childCDF true F); grind

/-! ### Section 3: Two-Step Variance Potential & Telescoping -/

def varPot (K : Nat) (F : Nat → Rat) : Rat := sumRange K (fun i => binMass F i * binMass F i)

theorem varPot_bounds {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) : 0 ≤ varPot K F ∧ varPot K F ≤ 1 := by
  constructor
  · rw [← show sumRange K (fun _ => (0 : Rat)) = 0 by rw [sumRange_const]; grind]
    exact sumRange_mono K _ _ fun i hi => rat_sq_nonneg (binMass F i)
  · rw [← binMass_sum hF]
    exact sumRange_mono K _ _ fun i hi => by have := rat_mul_le_mul_of_nonneg_right (binMass_le_one hF hi) (binMass_nonneg hF hi); grind

private theorem bin_two_step_sq {a b : Rat} (_ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) (hu : b - a ≤ 31 / 32) :
    let u := b - a; let a0 := 2 * a - a * a; let b0 := 2 * b - b * b; let a1 := a * a; let b1 := b * b
    let u00 := (2 * b0 - b0 * b0) - (2 * a0 - a0 * a0); let u01 := b0 * b0 - a0 * a0
    let u10 := (2 * b1 - b1 * b1) - (2 * a1 - a1 * a1); let u11 := b1 * b1 - a1 * a1
    (1 / 65536 : Rat) * (u * u) ≤ (u00 * u00 + u01 * u01 + u10 * u10 + u11 * u11) / 4 - u * u := by
  dsimp only
  let u := b - a; let d := a + b - 1; let a0 := 2 * a - a * a; let b0 := 2 * b - b * b
  let a1 := a * a; let b1 := b * b; let u0 := b0 - a0; let u1 := b1 - a1
  let d0 := a0 + b0 - 1; let d1 := a1 + b1 - 1
  have hu2_nn : 0 ≤ u * u := rat_sq_nonneg u
  have hd0_eq : d0 = d + (1 - d * d - u * u) / 2 := by dsimp only [d0, d, u, a0, b0]; grind
  have hd1_eq : d1 = d - (1 - d * d - u * u) / 2 := by dsimp only [d1, d, u, a1, b1]; grind
  have hu0_eq : u0 = u * (1 - d) := by dsimp only [u0, u, d, a0, b0]; grind
  have hu1_eq : u1 = u * (1 + d) := by dsimp only [u1, u, d, a1, b1]; grind
  have h1 : (u0 * u0 + u1 * u1) / 2 = u * u * (1 + d * d) := by dsimp only [u0, u1, u, d, a0, b0, a1, b1]; grind
  have htot : (((2 * b0 - b0 * b0) - (2 * a0 - a0 * a0)) * ((2 * b0 - b0 * b0) - (2 * a0 - a0 * a0)) +
      (b0 * b0 - a0 * a0) * (b0 * b0 - a0 * a0) +
      ((2 * b1 - b1 * b1) - (2 * a1 - a1 * a1)) * ((2 * b1 - b1 * b1) - (2 * a1 - a1 * a1)) +
      (b1 * b1 - a1 * a1) * (b1 * b1 - a1 * a1)) / 4 - u * u =
      u * u * (d * d) + (u0 * u0 * (d0 * d0) + u1 * u1 * (d1 * d1)) / 2 := by
    have h0 : (((2 * b0 - b0 * b0) - (2 * a0 - a0 * a0)) * ((2 * b0 - b0 * b0) - (2 * a0 - a0 * a0)) +
      (b0 * b0 - a0 * a0) * (b0 * b0 - a0 * a0)) / 2 = u0 * u0 * (1 + d0 * d0) := by dsimp only [u0, d0]; grind
    have h2 : (((2 * b1 - b1 * b1) - (2 * a1 - a1 * a1)) * ((2 * b1 - b1 * b1) - (2 * a1 - a1 * a1)) +
      (b1 * b1 - a1 * a1) * (b1 * b1 - a1 * a1)) / 2 = u1 * u1 * (1 + d1 * d1) := by dsimp only [u1, d1]; grind
    grind
  rw [htot]
  have hnn2 : 0 ≤ (u0 * u0 * (d0 * d0) + u1 * u1 * (d1 * d1)) / 2 := by
    have := rat_mul_nonneg (rat_sq_nonneg u0) (rat_sq_nonneg d0)
    have := rat_mul_nonneg (rat_sq_nonneg u1) (rat_sq_nonneg d1); grind
  by_cases hd : 1 / 256 ≤ d ∨ 1 / 256 ≤ -d
  · have hd2 : (1 / 65536 : Rat) ≤ d * d := by have := rat_sq_ge (c := 1 / 256) (by grind) hd; grind
    have := rat_mul_le_mul_of_nonneg_right hd2 hu2_nn; grind
  · have hd2_le : d * d ≤ 1 / 65536 := by have := rat_sq_le (x := d) (c := 1 / 256) (by grind) (by grind) (by grind); grind
    have hu2_le : u * u ≤ 961 / 1024 := by have := rat_sq_le (x := u) (c := 31 / 32) (by grind) (by grind) hu; grind
    have hd02 : (1 / 4096 : Rat) ≤ d0 * d0 := by have := rat_sq_ge (x := d0) (c := 1 / 64) (by grind) (Or.inl (by rw [hd0_eq]; grind)); grind
    have hd12 : (1 / 4096 : Rat) ≤ d1 * d1 := by have := rat_sq_ge (x := d1) (c := 1 / 64) (by grind) (Or.inr (by rw [hd1_eq]; grind)); grind
    have hu02 : (1 / 4 : Rat) * (u * u) ≤ u0 * u0 := by
      have := rat_sq_ge (x := 1 - d) (c := 1 / 2) (by grind) (Or.inl (by grind))
      have := rat_mul_le_mul_of_nonneg_right this hu2_nn; rw [hu0_eq]; grind
    have hu12 : (1 / 4 : Rat) * (u * u) ≤ u1 * u1 := by
      have := rat_sq_ge (x := 1 + d) (c := 1 / 2) (by grind) (Or.inl (by grind))
      have := rat_mul_le_mul_of_nonneg_right this hu2_nn; rw [hu1_eq]; grind
    have ht0 : (1 / 16384 : Rat) * (u * u) ≤ u0 * u0 * (d0 * d0) := by
      have := rat_mul_le_mul_of_nonneg_right hu02 (show (0 : Rat) ≤ 1 / 4096 by grind)
      have := rat_mul_le_mul_of_nonneg_right hd02 (rat_sq_nonneg u0); grind
    have ht1 : (1 / 16384 : Rat) * (u * u) ≤ u1 * u1 * (d1 * d1) := by
      have := rat_mul_le_mul_of_nonneg_right hu12 (show (0 : Rat) ≤ 1 / 4096 by grind)
      have := rat_mul_le_mul_of_nonneg_right hd12 (rat_sq_nonneg u1); grind
    have := rat_mul_nonneg hu2_nn (rat_sq_nonneg d); grind

theorem varPot_one_step_le {K : Nat} {F : Nat → Rat} :
    varPot K F ≤ (varPot K (childCDF false F) + varPot K (childCDF true F)) / 2 := by
  unfold varPot
  have h1 : (sumRange K (fun i => binMass (childCDF false F) i * binMass (childCDF false F) i) +
      sumRange K (fun i => binMass (childCDF true F) i * binMass (childCDF true F) i)) / 2 =
      sumRange K (fun i => (binMass (childCDF false F) i * binMass (childCDF false F) i +
        binMass (childCDF true F) i * binMass (childCDF true F) i) / 2) := by
    rw [← sumRange_add, Rat.div_def, Rat.mul_comm, ← sumRange_smul]
    exact sumRange_congr K _ _ fun i _ => by rw [Rat.div_def, Rat.mul_comm]
  rw [h1]; refine sumRange_mono K _ _ fun i _ => ?_
  unfold binMass childCDF; simp only [Bool.false_eq_true, ↓reduceIte]
  have := rat_mul_nonneg (rat_sq_nonneg (F (i + 1) - F i)) (rat_sq_nonneg (F i + F (i + 1) - 1)); grind

theorem varPot_two_step_le {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) :
    (if hasBigBin K F then (0 : Rat) else (1 / 65536 : Rat) * varPot K F) ≤
      treeExpectStopped K 2 false F (fun _ G => varPot K G) - varPot K F := by
  have h4 : treeExpectStopped K 2 false F (fun _ G => varPot K G) =
      sumRange K (fun i =>
        (binMass (childCDF false (childCDF false F)) i * binMass (childCDF false (childCDF false F)) i +
         binMass (childCDF true (childCDF false F)) i * binMass (childCDF true (childCDF false F)) i +
         binMass (childCDF false (childCDF true F)) i * binMass (childCDF false (childCDF true F)) i +
         binMass (childCDF true (childCDF true F)) i * binMass (childCDF true (childCDF true F)) i) / 4) := by
    simp only [treeExpectStopped, varPot]
    rw [← sumRange_add, ← sumRange_add, rat_div_add_div, ← sumRange_add,
        rat_div_div (by grind) (by grind), show (2 * 2 : Rat) = 4 by grind,
        Rat.div_def, Rat.mul_comm, ← sumRange_smul]
    exact sumRange_congr K _ _ fun i _ => by rw [Rat.div_def, Rat.mul_comm]; grind
  cases hb : hasBigBin K F
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h4, varPot, ← sumRange_sub, ← sumRange_smul]
    refine sumRange_mono K _ _ fun i hi => ?_
    have hle : binMass F i ≤ 31 / 32 := by
      have hfalse := List.any_eq_false.mp hb i (List.mem_range.mpr hi); simp only [decide_eq_true_eq] at hfalse; grind
    have ⟨ha0, _⟩ := isCDF_bounds hF i (by omega); have ⟨_, hb1⟩ := isCDF_bounds hF (i + 1) (by omega)
    exact bin_two_step_sq ha0 (hF.2.2 i hi) hb1 hle
  · simp only [↓reduceIte]
    have h1 := varPot_one_step_le (K := K) (F := F)
    have h2 := varPot_one_step_le (K := K) (F := childCDF false F)
    have h3 := varPot_one_step_le (K := K) (F := childCDF true F)
    simp only [treeExpectStopped]; grind

theorem sum_var_active_le {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) (D : Nat) :
    sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then varPot K G else 0)) ≤ 131072 := by
  let v : Nat → Rat := fun t => treeExpectStopped K t false F (fun _ G => varPot K G)
  let a : Nat → Rat := fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then varPot K G else 0)
  have hstep : ∀ t, (1 / 65536 : Rat) * a t ≤ v (t + 2) - v t := fun t => by
    dsimp only [v, a]
    have hv2 : treeExpectStopped K (t + 2) false F (fun _ G => varPot K G) =
        treeExpectStopped K t false F (fun _ G => treeExpectStopped K 2 false G (fun _ H => varPot K H)) := by
      rw [treeExpectStopped_succ_right, treeExpectStopped_succ_right]; simp only [treeExpectStopped]
    rw [hv2, ← treeExpectStopped_smul]
    have hsub : treeExpectStopped K t false F (fun _ G => treeExpectStopped K 2 false G (fun _ H => varPot K H)) -
        treeExpectStopped K t false F (fun _ G => varPot K G) =
        treeExpectStopped K t false F (fun _ G => treeExpectStopped K 2 false G (fun _ H => varPot K H) - varPot K G) := by
      have hadd := treeExpectStopped_add K t false F
        (fun _ G => treeExpectStopped K 2 false G (fun _ H => varPot K H) - varPot K G) (fun _ G => varPot K G)
      have hcon : (fun (s : Bool) (G : Nat → Rat) => (treeExpectStopped K 2 false G (fun _ H => varPot K H) - varPot K G) + varPot K G) =
          fun _ G => treeExpectStopped K 2 false G (fun _ H => varPot K H) := by funext _ G; grind
      rw [hcon] at hadd; grind
    rw [hsub]; refine treeExpectStopped_mono K t false F _ _ hF fun s G hG => ?_
    have h2 := varPot_two_step_le hG
    cases s <;> cases hb : hasBigBin K G <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero] at h2 ⊢
    · exact h2
    · exact h2
    · exact Rat.le_trans (by have := (varPot_bounds hG).1; grind) h2
    · exact h2
  have hv_bd : ∀ t, 0 ≤ v t ∧ v t ≤ 1 := fun t => by
    have hconst : ∀ (c : Rat) (n : Nat) (st : Bool) (G : Nat → Rat), treeExpectStopped K n st G (fun _ _ => c) = c := fun c n => by
      induction n with | zero => intros; rfl | succ k ih => intro st G; simp only [treeExpectStopped, ih]; grind
    exact ⟨(hconst 0 t false F) ▸ treeExpectStopped_mono K t false F _ _ hF fun _ G hG => (varPot_bounds hG).1,
           (hconst 1 t false F) ▸ treeExpectStopped_mono K t false F _ _ hF fun _ G hG => (varPot_bounds hG).2⟩
  have htele : ∀ n, (1 / 65536 : Rat) * sumRange n a ≤ (v n + v (n + 1)) - (v 0 + v 1) := fun n => by
    induction n with
    | zero => simp [sumRange]; grind
    | succ k ih => rw [sumRange, Rat.mul_add]; have := hstep k; grind
  have hD := htele D; have ⟨_, hDn⟩ := hv_bd D; have ⟨_, hDn1⟩ := hv_bd (D + 1)
  have ⟨h0_0, _⟩ := hv_bd 0; have ⟨h1_0, _⟩ := hv_bd 1
  change sumRange D a ≤ 131072; grind

theorem sum_medium_active_le {K : Nat} {F : Nat → Rat} (hF : IsCDF K F) (D : Nat) :
    sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G && hasMedBin K G then (1 : Rat) else 0)) ≤ 524288 := by
  have hpt : ∀ (s : Bool) (G : Nat → Rat), IsCDF K G →
      (if !s && !hasBigBin K G && hasMedBin K G then (1 : Rat) else 0) ≤
      4 * (if !s && !hasBigBin K G then varPot K G else 0) := fun s G hG => by
    cases s
    · cases hb : hasBigBin K G
      · cases hm : hasMedBin K G
        · simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; have := (varPot_bounds hG).1; grind
        · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
          rcases List.any_eq_true.mp hm with ⟨j, hj, hmj⟩
          rw [List.mem_range] at hj; simp only [decide_eq_true_eq] at hmj
          have hsq : (1 / 4 : Rat) ≤ binMass G j * binMass G j := by
            have := rat_sq_ge (x := binMass G j) (c := 1 / 2) (by grind) (Or.inl (by grind)); grind
          have hmem : ∀ (m : Nat) (f : Nat → Rat), (∀ i, i < m → 0 ≤ f i) → j < m → f j ≤ sumRange m f := fun m f hnn hjm => by
            induction m with | zero => omega | succ k ih =>
              rw [sumRange]; by_cases hjk : j = k
              · subst hjk; have : 0 ≤ sumRange j f := by
                  rw [← show sumRange j (fun _ => (0 : Rat)) = 0 by rw [sumRange_const]; grind]
                  exact sumRange_mono j _ _ fun i hi => hnn i (by omega)
                grind
              · have := ih (fun i hi => hnn i (by omega)) (by omega); have := hnn k (by omega); grind
          have hge := Rat.le_trans hsq (hmem K (fun i => binMass G i * binMass G i) (fun i _ => rat_sq_nonneg _) hj)
          change (1 : Rat) ≤ 4 * varPot K G; unfold varPot; grind
      · simp
    · simp
  have hsum : sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G && hasMedBin K G then (1 : Rat) else 0)) ≤
      4 * sumRange D (fun t => treeExpectStopped K t false F (fun st G => if !st && !hasBigBin K G then varPot K G else 0)) := by
    rw [← sumRange_smul]
    exact sumRange_mono D _ _ fun t _ => by rw [← treeExpectStopped_smul]; exact treeExpectStopped_mono K t false F _ _ hF hpt
  have hvar := sum_var_active_le hF D; grind

end PolarSweepTreeVar

end
