module

public import SplitPriceStepDispatch
public import SplitPricePinning

/-!
# `SplitPriceRun`: Full-Network Telescoping and Output Potential–Variance Bound

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Folds `stepGate` across any sorting network `net : Net n` (with seed space `S := net.length`),
extracts the terminal monotone sorted binary distribution `y_end`, proves the exact
telescoping inequality, and bounds `(∑ h(p_w))² ≤ 8192 * Var(countOnes y_end)`.
-/

@[expose] public section

namespace SplitPriceRun

open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplitPricePinning SplitPriceSplineCore SplitPriceRules SplitPriceCoupledEval SplitPriceStepCore SplitPriceStepDispatch
open SplinePotential (rat_mul_nonneg rat_div_nonneg rat_mul_right_cancel)

/-! ### Part 1: Network Append & Fin-Sum Helpers -/

theorem applyNet_snoc {n : Nat} (net : Net n) (c : CE n) (x : Fin n → Bool) :
    applyNet (net ++ [c]) x = c.applyBool (applyNet net x) := by
  induction net generalizing x with
  | nil => rfl
  | cons a as ih => exact ih (a.applyBool x)

theorem collisions_snoc {n : Nat} (net : Net n) (c : CE n) (x : Fin n → Bool) :
    collisions (net ++ [c]) x =
      collisions net x + (if (applyNet net x) c.lo ≠ (applyNet net x) c.hi then 1 else 0) := by
  induction net generalizing x with
  | nil => by_cases h : x c.lo = x c.hi <;> simp [collisions, applyNet, h]
  | cons a as ih =>
    simp only [List.cons_append, collisions, applyNet]
    rw [ih, Nat.add_assoc]
    by_cases h1 : x a.lo = x a.hi <;> by_cases h2 : applyNet as (a.applyBool x) c.lo = applyNet as (a.applyBool x) c.hi <;> simp [h1, h2]

private theorem countOnes_single {n : Nat} (w : Fin n) :
    countOnes (fun i => decide (i = w)) = 1 := by
  have hrat : (countOnes (fun i => decide (i = w)) : Rat) = (1 : Rat) := by
    rw [countOnes_eq_sumFinRat, sumFinRat_split_one w]
    have hrest : sumFinRat (fun i => if i = w then (0 : Rat) else indBool (decide (i = w))) = 0 := by
      rw [sumFinRat_congr _ (fun _ => (0 : Rat)) (fun i => by by_cases h : i = w <;> simp [h, indBool]), sumFinRat_const]; grind
    rw [hrest]; simp [indBool]; grind
  exact Rat.natCast_inj.mp hrat

private theorem countOnes_compl_single {n : Nat} (w : Fin n) :
    countOnes (fun i => decide (i ≠ w)) = n - 1 := by
  have hpos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) w.isLt
  have hrat : (countOnes (fun i => decide (i ≠ w)) : Rat) = ((n - 1 : Nat) : Rat) := by
    rw [countOnes_eq_sumFinRat, sumFinRat_split_one w]
    have hrest : sumFinRat (fun i => if i = w then (0 : Rat) else indBool (decide (i ≠ w))) = (n : Rat) - 1 := by
      have h1 : sumFinRat (fun i : Fin n => if i = w then (0 : Rat) else indBool (decide (i ≠ w))) + 1 =
          sumFinRat (fun _ : Fin n => (1 : Rat)) := by
        rw [sumFinRat_split_one w (fun _ : Fin n => (1 : Rat))]
        have heq : sumFinRat (fun i : Fin n => if i = w then (0 : Rat) else indBool (decide (i ≠ w))) =
            sumFinRat (fun i : Fin n => if i = w then (0 : Rat) else (1 : Rat)) :=
          sumFinRat_congr _ _ (fun i => by by_cases h : i = w <;> simp [h, indBool])
        rw [heq]; grind
      rw [sumFinRat_const] at h1; grind
    rw [hrest, rat_natCast_sub hpos]; simp [indBool]; grind
  exact Rat.natCast_inj.mp hrat

private theorem sumFinRat_single_pin {S : Nat} (pinned : Fin S → Bool) (idx : Fin S) :
    sumFinRat (fun s => ((if s = idx then 1 else 0 : Nat) : Rat) * pinInd pinned s) = pinInd pinned idx := by
  rw [sumFinRat_split_one idx]
  have hrest : sumFinRat (fun s => if s = idx then (0 : Rat) else ((if s = idx then 1 else 0 : Nat) : Rat) * pinInd pinned s) = 0 := by
    rw [sumFinRat_congr _ (fun _ => (0 : Rat)) (fun s => by by_cases h : s = idx <;> simp [h]), sumFinRat_const]; grind
  simp [hrest]; grind

private theorem sumFinRat_opt_pin {S : Nat} (pinned : Fin S → Bool) (f : Option (Fin S)) :
    sumFinRat (fun s => ((if f = some s then 1 else 0 : Nat) : Rat) * pinInd pinned s) = pinIndOpt pinned f := by
  cases f with
  | none =>
    simp only [pinIndOpt, reduceCtorEq, ↓reduceIte]
    rw [sumFinRat_congr _ (fun _ => (0 : Rat)) (fun _ => by grind), sumFinRat_const]; grind
  | some u =>
    simp only [pinIndOpt, Option.some.injEq]
    have hcongr : sumFinRat (fun s => ((if u = s then 1 else 0 : Nat) : Rat) * pinInd pinned s) =
        sumFinRat (fun s => ((if s = u then 1 else 0 : Nat) : Rat) * pinInd pinned s) :=
      sumFinRat_congr _ _ (fun s => by by_cases h : s = u <;> simp [h, Ne.symm])
    rw [hcongr, sumFinRat_single_pin]; rfl

private theorem sumFinRat_pinInd_eq {S : Nat} (pinned : Fin S → Bool) :
    sumFinRat (fun s => pinInd pinned s) = (countPins pinned : Rat) := by
  unfold sumFinRat countPins
  suffices ∀ l : List (Fin S),
      sumListRat (fun s => pinInd pinned s) l =
      ((l.foldr (fun s acc => (if pinned s then 1 else 0) + acc) 0 : Nat) : Rat) from this (List.finRange S)
  intro l; induction l with
  | nil => simp [sumListRat]
  | cons a as ih =>
    simp only [sumListRat, List.foldr_cons, Rat.natCast_add]; rw [ih]
    cases hp : pinned a <;> simp [pinInd, indBool, hp]

private theorem sumFinRat_expProd {M S n : Nat} (μ : Fin S → Fin M → Rat)
    (F : Fin n → (Fin S → Fin M) → Rat) :
    sumFinRat (fun w => expProd μ (F w)) = expProd μ (fun ω => sumFinRat (fun w => F w ω)) := by
  unfold sumFinRat; generalize List.finRange n = l
  induction l with
  | nil => simp [sumListRat, expProd_zero]
  | cons a as ih => simp only [sumListRat, expProd_add, ih]

/-! ### Part 2: Inductive Fold of `stepGate` Across a Network -/

structure RunState (n S : Nat) (pref : Net n) (k : Nat) where
  st : Fin n → WireState n S
  valid : StateValid k st
  ext : ExtremeInv pref st
  bookedSum : (Fin S → Fin 1000) → Rat
  activeCount : Nat
  fgUses : Fin S → Nat
  backward : ∀ ω y', Admissible st ω y' →
    ∃ x, applyNet pref x = y' ∧ bookedSum ω ≤ (collisions pref x : Rat) - totalUnbooked st y'
  fuel_inv : totalFuel st + activeCount ≤ 10 * n
  fg_inv : ∀ s : Fin S, totalFgBudget st s + fgUses s ≤ (if s.val < k then 8 else 0)
  credit_inv : ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ pinned : Fin S → Bool,
    V * (n : Rat) ≤
      expProd (seedLaw t pinned) bookedSum + totalCredit (seedLaw t pinned) st +
      1992 * (activeCount : Rat) * t + 150 * sumFinRat (fun s => (fgUses s : Rat) * pinInd pinned s)

private def initRunState (n S : Nat) : RunState n S [] 0 where
  st := fun _ => .F
  valid := ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => trivial), (fun _ => trivial)⟩
  ext := fun w => ⟨⟨fun i => decide (i = w), countOnes_single w, by simp [applyNet]⟩,
                   ⟨fun i => decide (i ≠ w), countOnes_compl_single w, by simp [applyNet]⟩⟩
  bookedSum := fun _ => 0
  activeCount := 0
  fgUses := fun _ => 0
  backward := fun _ y' _ => ⟨y', rfl, by
    have h0 : totalUnbooked (fun _ : Fin n => (WireState.F : WireState n S)) y' = 0 := by
      unfold totalUnbooked; dsimp only [wireUnbooked]; rw [sumFinRat_const]; grind
    simp only [collisions, h0]; grind⟩
  fuel_inv := by
    have hf : totalFuel (fun _ : Fin n => (WireState.F : WireState n S)) = 10 * n := by
      unfold totalFuel
      have hgo : ∀ l : List (Fin n), l.foldr (fun _ acc => 10 + acc) 0 = 10 * l.length := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, List.length_cons, ih]; omega
      simpa [wireFuel, List.length_finRange] using hgo (List.finRange n)
    omega
  fg_inv := fun s => by
    have h0 : totalFgBudget (fun _ : Fin n => (WireState.F : WireState n S)) s = 0 := by
      unfold totalFgBudget
      have hgo : ∀ l : List (Fin n), l.foldr (fun _ acc => 0 + acc) 0 = 0 := fun l => by
        induction l with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons]; omega
      simpa [wireFgBudget] using hgo (List.finRange n)
    simp [h0]
  credit_inv := fun {t} _ _ pinned => by
    have htc : totalCredit (seedLaw t pinned) (fun _ : Fin n => (WireState.F : WireState n S)) = V * (n : Rat) := by
      unfold totalCredit; dsimp only [wireCredit]; rw [sumFinRat_const]; grind
    have h0 : sumFinRat (fun s : Fin S => ((0 : Nat) : Rat) * pinInd pinned s) = 0 := by
      rw [sumFinRat_congr _ (fun _ => (0 : Rat)) (fun _ => by grind), sumFinRat_const]; grind
    rw [expProd_zero, htc, h0]; grind

private def stepRunState {n S : Nat} {pref : Net n} {k : Nat}
    (rs : RunState n S pref k) (c : CE n) (hk : k < S) :
    RunState n S (pref ++ [c]) (k + 1) :=
  let idx : Fin S := ⟨k, hk⟩
  let out := stepGate pref c idx rs.st rs.valid rs.ext
  { st := out.st', valid := out.valid', ext := out.ext'
    bookedSum := fun ω => rs.bookedSum ω + out.booked ω
    activeCount := rs.activeCount + (if out.active then 1 else 0)
    fgUses := fun s => rs.fgUses s +
      (if out.active then (if s = idx then 1 else 0) + (if out.f1 = some s then 1 else 0) + (if out.f2 = some s then 1 else 0) else 0)
    backward := fun ω y' hadm => by
      obtain ⟨y, hy_adm, hy_app, hbk⟩ := out.backward ω y' hadm
      obtain ⟨x, hx_app, hbk0⟩ := rs.backward ω y hy_adm
      refine ⟨x, by rw [applyNet_snoc, hx_app, hy_app], ?_⟩
      rw [collisions_snoc, hx_app, Rat.natCast_add]
      by_cases hc : y c.lo = y c.hi <;> simp only [hc, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hbk ⊢ <;> grind
    fuel_inv := by have := out.fuel_drop; have := rs.fuel_inv; omega
    fg_inv := fun s => by
      have h1 := out.fg_drop s; have h2 := rs.fg_inv s
      by_cases hsi : s = idx
      · subst hsi
        have hlt1 : ¬(idx.val < k) := by simp [idx]
        have hlt2 : idx.val < k + 1 := by simp [idx]
        simp only [↓reduceIte, hlt1, hlt2] at h1 h2 ⊢
        cases out.active <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
      · have hne : s.val ≠ k := fun h => hsi (Fin.ext h)
        have hiff : (s.val < k + 1) ↔ (s.val < k) := by omega
        by_cases hlt : s.val < k
        · have hlt' : s.val < k + 1 := hiff.mpr hlt
          simp only [hsi, hlt, hlt', ↓reduceIte] at h1 h2 ⊢
          cases out.active <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
        · have hlt' : ¬(s.val < k + 1) := fun h => hlt (hiff.mp h)
          simp only [hsi, hlt, hlt', ↓reduceIte] at h1 h2 ⊢
          cases out.active <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega
    credit_inv := fun {t} ht0 ht1 pinned => by
      have hprev := rs.credit_inv ht0 ht1 pinned
      have hstep := out.credit_step ht0 ht1 pinned
      rw [expProd_add]
      have hpin_delta :
          sumFinRat (fun s => ((rs.fgUses s + (if out.active then (if s = idx then 1 else 0) + (if out.f1 = some s then 1 else 0) + (if out.f2 = some s then 1 else 0) else 0) : Nat) : Rat) * pinInd pinned s) =
          sumFinRat (fun s => (rs.fgUses s : Rat) * pinInd pinned s) +
            (if out.active then pinInd pinned idx + pinIndOpt pinned out.f1 + pinIndOpt pinned out.f2 else 0) := by
        cases hact : out.active with
        | false => simp; grind
        | true =>
          simp only [↓reduceIte, Rat.natCast_add, Rat.add_mul, sumFinRat_add,
            sumFinRat_single_pin, sumFinRat_opt_pin]
      rw [hpin_delta]
      cases hact : out.active with
      | false => simp only [hact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep ⊢; grind
      | true => simp only [hact, ↓reduceIte, Rat.natCast_add] at hstep ⊢; grind }

private def runLoop {n S : Nat} : ∀ (rest : Net n) (pref : Net n) (k : Nat),
    k + rest.length = S → RunState n S pref k → RunState n S (pref ++ rest) S
  | [], pref, k, hk, rs => by
    have hk' : k = S := by simp at hk; exact hk
    subst hk'; simpa using rs
  | c :: cs, pref, k, hk, rs => by
    have hklt : k < S := by simp at hk; omega
    have rs' := stepRunState rs c hklt
    have hlen : (k + 1) + cs.length = S := by simp at hk; omega
    have hres := runLoop cs (pref ++ [c]) (k + 1) hlen rs'
    simpa [List.append_assoc] using hres

/-- Full-network telescoping bound: produces a monotone sorted binary output `y_end`
    realized by `x_of` such that collisions + terminal spline potential + tilt/pin loss ≥ `V * n`. -/
theorem network_telescope_bound {n : Nat} (net : Net n) (hsort : Sorts n net) :
    let S := net.length
    ∃ (y_end : (Fin S → Fin 1000) → (Fin n → Bool)) (x_of : (Fin S → Fin 1000) → (Fin n → Bool)),
      (∀ ω, IsSorted (y_end ω)) ∧
      (∀ ω, applyNet net (x_of ω) = y_end ω) ∧
      (∀ w, MonoObs (fun ω => y_end ω w)) ∧
      ∀ {t : Rat}, 0 ≤ t → t ≤ 1 / 1000 → ∀ pinned : Fin S → Bool,
        V * (n : Rat) ≤
          expProd (seedLaw t pinned) (fun ω => (collisions net (x_of ω) : Rat)) +
          sumFinRat (fun w => h (expProd (seedLaw t pinned) (fun ω => indBool (y_end ω w)))) +
          19920 * (n : Rat) * t + 1200 * (countPins pinned : Rat) + 74 := by
  intro S
  let rs : RunState n S net S := by simpa using runLoop net [] 0 (by simp [S]) (initRunState n S)
  let y_end : (Fin S → Fin 1000) → (Fin n → Bool) := fun ω w => terminalBit rs.st w ω
  have hback : ∀ ω, ∃ x, applyNet net x = y_end ω ∧
      rs.bookedSum ω ≤ (collisions net x : Rat) - totalUnbooked rs.st (y_end ω) :=
    fun ω => rs.backward ω (y_end ω) (terminalBit_admissible rs.valid ω)
  let x_of : (Fin S → Fin 1000) → (Fin n → Bool) := fun ω => Classical.choose (hback ω)
  have hx_spec : ∀ ω, applyNet net (x_of ω) = y_end ω ∧
      rs.bookedSum ω ≤ (collisions net (x_of ω) : Rat) - totalUnbooked rs.st (y_end ω) :=
    fun ω => Classical.choose_spec (hback ω)
  refine ⟨y_end, x_of,
    fun ω => by rw [← (hx_spec ω).1]; exact hsort (x_of ω),
    fun ω => (hx_spec ω).1,
    fun w => terminalBit_mono rs.valid w, ?_⟩
  intro t ht0 ht1 pinned
  have hprob := seedLaw_isProb ht0 (by grind) pinned
  have hcred := rs.credit_inv ht0 ht1 pinned
  have hterm := terminal_credit_bound hsort rs.ext hprob
  have hact_le : (rs.activeCount : Rat) ≤ 10 * (n : Rat) := by
    have hnat : rs.activeCount ≤ 10 * n := by have := rs.fuel_inv; omega
    have hrat := Rat.natCast_le_natCast.mpr hnat; simpa [Rat.natCast_mul] using hrat
  have hact_t : 1992 * (rs.activeCount : Rat) * t ≤ 19920 * (n : Rat) * t := by
    have := rat_mul_nonneg (show 0 ≤ 10 * (n : Rat) - (rs.activeCount : Rat) by grind) ht0; grind
  have hpin_le : sumFinRat (fun s => (rs.fgUses s : Rat) * pinInd pinned s) ≤ 8 * (countPins pinned : Rat) := by
    rw [← sumFinRat_pinInd_eq, ← sumFinRat_mul_left]
    refine sumFinRat_mono _ _ fun s => ?_
    have hfg : rs.fgUses s ≤ 8 := by have := rs.fg_inv s; simp [s.isLt] at this; omega
    have hfg_r : (rs.fgUses s : Rat) ≤ 8 := Rat.natCast_le_natCast.mpr hfg
    have hpnn : 0 ≤ pinInd pinned s := by unfold pinInd; cases pinned s <;> decide
    have := rat_mul_nonneg (show 0 ≤ 8 - (rs.fgUses s : Rat) by grind) hpnn; grind
  have hbk_le : expProd (seedLaw t pinned) rs.bookedSum +
      expProd (seedLaw t pinned) (fun ω => totalUnbooked rs.st (y_end ω)) ≤
      expProd (seedLaw t pinned) (fun ω => (collisions net (x_of ω) : Rat)) := by
    rw [← expProd_add]
    exact expProd_mono _ (fun j => (hprob j).1) _ _ (fun ω => by have := (hx_spec ω).2; grind)
  grind

/-! ### Part 3: Output Potential Bounded by Variance of `countOnes` -/

private theorem two_copy_hamming_wire {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (b : (Fin S → Fin M) → Bool) :
    let p := expProd μ (fun ω => indBool (b ω))
    2 * p * (1 - p) = expProd μ (fun ω1 => expProd μ (fun ω2 => indBool (b ω1 != b ω2))) := by
  intro p
  have hinner : ∀ ω1, expProd μ (fun ω2 => indBool (b ω1 != b ω2)) =
      (1 - p) * indBool (b ω1) + p * (1 - indBool (b ω1)) := fun ω1 => by
    have hpt : ∀ ω2, indBool (b ω1 != b ω2) =
        indBool (b ω1) * (1 - indBool (b ω2)) + (1 - indBool (b ω1)) * indBool (b ω2) := fun ω2 => by
      cases b ω1 <;> cases b ω2 <;> simp [indBool] <;> grind
    simp only [hpt, expProd_add, expProd_mul_left, expProd_sub, expProd_const _ hμ 1]; dsimp only [p]; grind
  simp only [hinner, expProd_add, expProd_mul_left, expProd_sub, expProd_const _ hμ 1]
  dsimp only [p]; grind

private theorem two_copy_diff_sq {M S : Nat} {μ : Fin S → Fin M → Rat} (hμ : ∀ j, IsProb (μ j))
    (K : (Fin S → Fin M) → Rat) :
    expProd μ (fun ω1 => expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2))) =
      2 * (expProd μ (fun ω => K ω * K ω) - expProd μ K * expProd μ K) := by
  have hinner : ∀ ω1, expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2)) =
      K ω1 * K ω1 - 2 * K ω1 * expProd μ K + expProd μ (fun ω2 => K ω2 * K ω2) := fun ω1 => by
    have hpt : ∀ ω2, (K ω1 - K ω2) * (K ω1 - K ω2) = K ω1 * K ω1 + (-(2 * K ω1)) * K ω2 + K ω2 * K ω2 := fun ω2 => by grind
    simp only [hpt, expProd_add, expProd_const _ hμ, expProd_mul_left]; grind
  simp only [hinner, expProd_add, expProd_sub, expProd_const _ hμ]
  have hmid : expProd μ (fun ω1 => 2 * K ω1 * expProd μ K) = 2 * expProd μ K * expProd μ K := by
    rw [show (fun ω1 => 2 * K ω1 * expProd μ K) = (fun ω1 => (2 * expProd μ K) * K ω1) by funext ω1; grind, expProd_mul_left]
  rw [hmid]; grind

/-- Output spline potential bounded by the variance of total ones `K(ω) = countOnes (y ω)`:
    `0 ≤ H` and `H² ≤ 8192 * Var(K)`. -/
theorem output_h_sum_sq_le {S n : Nat} {μ : Fin S → Fin 1000 → Rat} (hμ : ∀ j, IsProb (μ j))
    (y : (Fin S → Fin 1000) → (Fin n → Bool)) (hsorted : ∀ ω, IsSorted (y ω)) :
    let H := sumFinRat (fun w => h (expProd μ (fun ω => indBool (y ω w))))
    let K : (Fin S → Fin 1000) → Rat := fun ω => (countOnes (y ω) : Rat)
    0 ≤ H ∧ H * H ≤ 8192 * (expProd μ (fun ω => K ω * K ω) - expProd μ K * expProd μ K) := by
  intro H K
  let pw : Fin n → Rat := fun w => expProd μ (fun ω => indBool (y ω w))
  have hp01 : ∀ w, 0 ≤ pw w ∧ pw w ≤ 1 := fun w => expProd_indBool_bounds hμ (fun ω => y ω w)
  have hH_nn : 0 ≤ H := sumFinRat_nonneg _ (fun w => h_nonneg (hp01 w).1 (hp01 w).2)
  let Sp := sumFinRat (fun w => pw w * (1 - pw w))
  have hH_le : H ≤ 128 * Sp := by
    have hmul : sumFinRat (fun w => 128 * (pw w * (1 - pw w))) = 128 * Sp :=
      sumFinRat_mul_left 128 (fun w => pw w * (1 - pw w))
    rw [← hmul]
    exact sumListRat_mono (fun w => h (pw w)) (fun w => 128 * (pw w * (1 - pw w))) (List.finRange n)
      (fun w _ => by
        have he := h_env (hp01 w).1 (hp01 w).2
        have ha : 128 * pw w * (1 - pw w) = 128 * (pw w * (1 - pw w)) := by grind
        exact ha ▸ he)
  have h2Sp : 2 * Sp = expProd μ (fun ω1 => expProd μ (fun ω2 => sumFinRat (fun w => indBool (y ω1 w != y ω2 w)))) := by
    have hmul : sumFinRat (fun w => 2 * (pw w * (1 - pw w))) = 2 * Sp :=
      sumFinRat_mul_left 2 (fun w => pw w * (1 - pw w))
    rw [← hmul]
    have h1 : sumFinRat (fun w => 2 * (pw w * (1 - pw w))) =
        sumFinRat (fun w => expProd μ (fun ω1 => expProd μ (fun ω2 => indBool (y ω1 w != y ω2 w)))) :=
      sumFinRat_congr _ _ (fun w => by have := two_copy_hamming_wire hμ (fun ω => y ω w); dsimp only [pw]; grind)
    rw [h1, sumFinRat_expProd]
    exact expProd_congr μ _ _ (fun ω1 => sumFinRat_expProd μ (fun w ω2 => indBool (y ω1 w != y ω2 w)))
  let D := fun ω1 ω2 => sumFinRat (fun w => indBool (y ω1 w != y ω2 w))
  have hjen1 : (2 * Sp) * (2 * Sp) ≤ expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2) * expProd μ (fun ω2 => D ω1 ω2)) := by
    rw [h2Sp]; exact expProd_sq_le μ hμ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2))
  have hjen2 : expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2) * expProd μ (fun ω2 => D ω1 ω2)) ≤
      expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2 * D ω1 ω2)) :=
    expProd_mono μ (fun j => (hμ j).1) _ _ (fun ω1 => expProd_sq_le μ hμ (fun ω2 => D ω1 ω2))
  have hham : expProd μ (fun ω1 => expProd μ (fun ω2 => D ω1 ω2 * D ω1 ω2)) =
      expProd μ (fun ω1 => expProd μ (fun ω2 => (K ω1 - K ω2) * (K ω1 - K ω2))) :=
    expProd_congr μ _ _ (fun ω1 => expProd_congr μ _ _ (fun ω2 => sorted_hamming_sq (hsorted ω1) (hsorted ω2)))
  have hvar := two_copy_diff_sq hμ K
  have hSp_nn : 0 ≤ Sp := sumFinRat_nonneg _ (fun w => rat_mul_nonneg (hp01 w).1 (by have := (hp01 w).2; grind))
  have hsq : H * H ≤ (128 * Sp) * (128 * Sp) := by
    have := rat_mul_nonneg (show 0 ≤ 128 * Sp - H by grind) (show 0 ≤ 128 * Sp + H by grind); grind
  refine ⟨hH_nn, ?_⟩; rw [hham, hvar] at hjen2; grind

end SplitPriceRun
