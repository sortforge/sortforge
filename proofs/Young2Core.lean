module

public import PeriodicMerge

/-!
# Young 2-Core Exact IFF Characterization & Analytic Dead-Gate Pruning Theorems

Pure core Lean 4.35.0 formalization (zero external dependencies, zero `sorry`,
zero `native_decide`) establishing:
1. `youngQuarterSplit_diagBound`: Diagonal chain bound `z00 ≤ z11 + (r + c - 1)`
   for every `2r × 2c` Young diagram (`r, c ≥ 1`).
2. `youngQuarterSplit_reachable_iff`: Exact necessary and sufficient characterization
   of all reachable quadrant zero-count 4-tuples `R(2r, 2c)` for all `r, c ≥ 1`.
3. `youngQuarterSplit_linearCorner`: 2-core linear corner inequalities
   `z00 ≤ z01 + z10 + 1` and `r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1`.
4. `diagClampNetPruned_sorts_corner`, `diagClampNetPruned_sorts_young`,
   `diagClampNetPruned_length_even`, `diagClampNetPruned_length_odd`,
   `diagClampNetPruned_savings_even`, `diagClampNetPruned_savings_odd`:
   Analytic infinite dead-gate pruning for `diagClampNet d (promotedF4Pow4 m)` and
   `diagClampNet d (promotedF4Odd m)` across every power of two `d = 2^k` (`k ≥ 1`),
   removing `2*(d - 1)/3` (even `k`) and `(2*d + 2)/3` (odd `k`) provably dead
   comparators and achieving total savings of `(4*d - 4)/3` and `(4*d - 2)/3`
   over the classical two-step `2 F(2, d) + F(2, 2d)` bound `4*d - 3`.
-/

@[expose] public section

namespace Young2Core

open PeriodicMerge

/-! ### Part 1: Private `sumRange` & 2D Young-Diagram Helpers -/

private theorem sumRange_le_add_one (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i + 1) : sumRange f n ≤ sumRange g n + n := by
  have h1 := sumRange_mono f (fun i => g i + 1) n h
  rwa [sumRange_add, sumRange_const, Nat.mul_one] at h1

private theorem sumRange_eq_add_one_forall (f g : Nat → Nat) (n : Nat)
    (hle : ∀ i, i < n → f i ≤ g i + 1) (heq : sumRange f n = sumRange g n + n) :
    ∀ i, i < n → f i = g i + 1 := by
  induction n with
  | zero => intro _ hi; nomatch hi
  | succ m ih =>
    have hprev := sumRange_le_add_one f g m fun i hi => hle i (by omega)
    have hlast := hle m (by omega)
    simp only [sumRange] at heq
    have hm_eq : sumRange f m = sumRange g m + m := by omega
    have hlast_eq : f m = g m + 1 := by omega
    intro i hi
    by_cases him : i < m
    · exact ih (fun j hj => hle j (by omega)) hm_eq i him
    · have : i = m := by omega
      subst this; exact hlast_eq

private theorem sumRange_zero_of_all (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = 0) : sumRange f n = 0 := by
  rw [sumRange_congr h, sumRange_const, Nat.mul_zero]

private theorem sumRange_tri (n : Nat) : 2 * sumRange (fun i => i) n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    cases m with
    | zero => simp [sumRange]
    | succ k =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have : 2 * (sumRange (fun i => i) (k + 1) + (k + 1)) = (k + 1) * k + 2 * (k + 1) := by omega
      rw [this, show (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) by
        simp [Nat.mul_add, Nat.add_mul]; omega]

private theorem mul_pred_even (d : Nat) : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
  have h := (sumRange_tri d).symm
  rw [h, Nat.mul_div_right _ (by omega)]

private theorem two_mul_le_mul_pred_add_two (d : Nat) : 2 * d ≤ d * (d - 1) + 2 := by
  cases d with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      have : 0 ≤ m * m := Nat.zero_le _
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul]; omega

/-! ### Part 2: Diagonal Chain Bound & Linear Corner Law -/

/-- **Diagonal Chain Bound:** For every `2r × 2c` binary Young diagram (`r, c ≥ 1`),
    `z00 ≤ z11 + (r + c - 1)` (the strict corner `(z00 - z01 = r ∧ z01 - z11 = c)` is impossible). -/
theorem youngQuarterSplit_diagBound (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    countZeros2D r c (fun i j => M (2 * i) (2 * j)) ≤
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) + (r + c - 1) := by
  obtain ⟨_, _, _, _, ⟨_, h01_hi⟩, ⟨_, h11_hi⟩, ⟨_, h10_hi⟩, ⟨_, h11c_hi⟩, _⟩ :=
    youngQuarterSplit_skew r c M hY
  refine Nat.le_of_not_lt fun hgt => ?_
  have h10_eq : countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) =
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) + r := by omega
  have h00_eq : countZeros2D r c (fun i j => M (2 * i) (2 * j)) =
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) + c := by omega
  have hlast_row := sumRange_eq_add_one_forall
    (fun i => countZeros1D c (fun j => M (2 * i + 1) (2 * j)))
    (fun i => countZeros1D c (fun j => M (2 * i + 1) (2 * j + 1))) r
    (fun i hi => (countZeros1D_parity_bounds c (M (2 * i + 1))
      fun a b hab hb => hY _ _ a b (Nat.le_refl _) (by omega) hab hb).2)
    h10_eq (r - 1) (by omega)
  have hm_bot : M (2 * (r - 1) + 1) 0 = false := by
    cases h : M (2 * (r - 1) + 1) 0
    · rfl
    · have hzero : countZeros1D c (fun j => M (2 * (r - 1) + 1) (2 * j)) = 0 :=
        sumRange_zero_of_all _ c fun j hj => by
          have ht := hY _ _ 0 (2 * j) (Nat.le_refl _) (by omega) (Nat.zero_le _) (by omega) h
          simp [ht]
      omega
  have hall_col0 : ∀ i, i < 2 * r → M i 0 = false := by
    intro i hi
    cases h : M i 0
    · rfl
    · have ht := hY i (2 * (r - 1) + 1) 0 0 (by omega) (by omega) (Nat.le_refl _) (by omega) h
      rw [hm_bot] at ht; cases ht
  rw [countZeros2D_swap r c (fun i j => M (2 * i) (2 * j)),
      countZeros2D_swap r c (fun i j => M (2 * i + 1) (2 * j))] at h00_eq
  have hcol0 := sumRange_eq_add_one_forall
    (fun j => countZeros1D r (fun i => M (2 * i) (2 * j)))
    (fun j => countZeros1D r (fun i => M (2 * i + 1) (2 * j))) c
    (fun j hj => (countZeros1D_parity_bounds r (fun i => M i (2 * j))
      fun a b hab hb => hY a b _ _ hab hb (Nat.le_refl _) (by omega)).2)
    h00_eq 0 (by omega)
  have hc0_ev : countZeros1D r (fun i => M (2 * i) 0) = r :=
    countZeros1D_eq_self r _ fun i hi => hall_col0 (2 * i) (by omega)
  have hc0_od : countZeros1D r (fun i => M (2 * i + 1) 0) = r :=
    countZeros1D_eq_self r _ fun i hi => hall_col0 (2 * i + 1) (by omega)
  simp only [Nat.mul_zero] at hcol0
  omega

/-- **2-Core Linear Corner Law:** Immediate linear corollary of `youngQuarterSplit_parityCorner`:
    `z00 ≤ z01 + z10 + 1` and `r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1`. -/
theorem youngQuarterSplit_linearCorner (r c : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
    let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
    let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
    let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    z00 ≤ z01 + z10 + 1 ∧ r * c - z11 ≤ (r * c - z01) + (r * c - z10) + 1 := by
  have hpc := youngQuarterSplit_parityCorner r c M hY
  have h00_le := countZeros2D_le r c (fun i j => M (2 * i) (2 * j))
  obtain ⟨_, _, _, _, ⟨h01_lo, _⟩, ⟨h11_lo, _⟩, ⟨h10_lo, _⟩, ⟨h11c_lo, _⟩, _⟩ :=
    youngQuarterSplit_skew r c M hY
  dsimp only at hpc ⊢
  let z00 := countZeros2D r c (fun i j => M (2 * i) (2 * j))
  let z01 := countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
  let z10 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
  let z11 := countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
  let d := if z00 + z11 ≥ z01 + z10 then z00 + z11 - (z01 + z10) else z01 + z10 - (z00 + z11)
  have hd2 := two_mul_le_mul_pred_add_two d
  have hle1 : d * (d - 1) ≤ 2 * z11 := hpc.1
  have hle2 : d * (d - 1) ≤ 2 * (r * c - z00) := hpc.2
  by_cases hge : z00 + z11 ≥ z01 + z10
  · have hdeq : d = z00 + z11 - (z01 + z10) := by simp [d, hge]
    rw [hdeq] at hd2 hle1 hle2; omega
  · have hdeq : d = z01 + z10 - (z00 + z11) := by simp [d, hge]
    rw [hdeq] at hd2 hle1 hle2; omega

/-! ### Part 3: Exact IFF Characterization of Reachable Quadrant 4-Tuples `R(2r, 2c)` -/

/-- Necessary and sufficient arithmetic conditions for a quadrant zero-count 4-tuple
    `(z00, z01, z10, z11)` to be realized by a `2r × 2c` binary Young diagram. -/
def IsValidQuadTuple (r c z00 z01 z10 z11 : Nat) : Prop :=
  z11 ≤ z01 ∧ z11 ≤ z10 ∧ z01 ≤ z00 ∧ z10 ≤ z00 ∧ z00 ≤ r * c ∧
  z00 ≤ z01 + r ∧ z10 ≤ z11 + r ∧ z00 ≤ z10 + c ∧ z01 ≤ z11 + c ∧
  z00 ≤ z11 + (r + c - 1) ∧
  let d := if z00 + z11 ≥ z01 + z10 then z00 + z11 - (z01 + z10) else z01 + z10 - (z00 + z11)
  d * (d - 1) ≤ 2 * z11 ∧ d * (d - 1) ≤ 2 * (r * c - z00)

/-- Construct a `2r × 2c` Young diagram from row-length decomposition `λ k = 2 * x k + e k`. -/
private theorem exists_young_of_xe (r c : Nat) (x e : Nat → Nat)
    (he : ∀ k, k < 2 * r → e k ≤ 1)
    (hcap : ∀ k, k < 2 * r → x k + e k ≤ c)
    (hmono : ∀ k, k + 1 < 2 * r → 2 * x (k + 1) + e (k + 1) ≤ 2 * x k + e k) :
    ∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = sumRange (fun i => x (2 * i)) r + sumRange (fun i => e (2 * i)) r ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = sumRange (fun i => x (2 * i)) r ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = sumRange (fun i => x (2 * i + 1)) r + sumRange (fun i => e (2 * i + 1)) r ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = sumRange (fun i => x (2 * i + 1)) r := by
  let lam (k : Nat) : Nat := 2 * x k + e k
  let M (i j : Nat) : Bool := decide (lam i ≤ j)
  have hlam_mono : ∀ r1 r2, r1 ≤ r2 → r2 < 2 * r → lam r2 ≤ lam r1 := by
    intro r1 r2 h12 hr2
    have hstep : ∀ d, r1 + d < 2 * r → lam (r1 + d) ≤ lam r1 := by
      intro d; induction d with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih =>
        intro hk
        exact Nat.le_trans (hmono (r1 + k) (by omega)) (ih (by omega))
    have heq : r1 + (r2 - r1) = r2 := by omega
    rw [← heq]; exact hstep (r2 - r1) (by omega)
  have hY : IsYoungDiagram (2 * r) (2 * c) M := fun r1 r2 c1 c2 hr hr2 hc _ h1 => by
    simp only [M, decide_eq_true_eq] at h1 ⊢
    exact Nat.le_trans (hlam_mono r1 r2 hr hr2) (Nat.le_trans h1 hc)
  have hrow_ev : ∀ k, k < 2 * r → countZeros1D c (fun j => M k (2 * j)) = x k + e k := fun k hk => by
    have hek := he k hk; have hck := hcap k hk
    unfold countZeros1D
    rw [sumRange_congr (f2 := fun j => if j < x k + e k then 1 else 0) fun j _ => by
      simp only [M, lam]; by_cases hj : j < x k + e k <;> simp [hj, show (2 * x k + e k ≤ 2 * j) ↔ ¬ (j < x k + e k) by omega]]
    exact sumRange_lt c (x k + e k) hck
  have hrow_od : ∀ k, k < 2 * r → countZeros1D c (fun j => M k (2 * j + 1)) = x k := fun k hk => by
    have hek := he k hk; have hck := hcap k hk
    unfold countZeros1D
    rw [sumRange_congr (f2 := fun j => if j < x k then 1 else 0) fun j _ => by
      simp only [M, lam]; by_cases hj : j < x k <;> simp [hj, show (2 * x k + e k ≤ 2 * j + 1) ↔ ¬ (j < x k) by omega]]
    exact sumRange_lt c (x k) (by omega)
  refine ⟨M, hY, ?_, ?_, ?_, ?_⟩
  · unfold countZeros2D; rw [sumRange_congr fun i hi => hrow_ev (2 * i) (by omega), sumRange_add]
  · unfold countZeros2D; exact sumRange_congr fun i hi => hrow_od (2 * i) (by omega)
  · unfold countZeros2D; rw [sumRange_congr fun i hi => hrow_ev (2 * i + 1) (by omega), sumRange_add]
  · unfold countZeros2D; exact sumRange_congr fun i hi => hrow_od (2 * i + 1) (by omega)

/-- Monotone packing lemma: given `r ≥ 1`, headroom `H`, drop sum `qy ≤ H`, and
    odd sum `sy` with `sy + qy ≤ r * H`, there exists a non-increasing sequence
    `y : Nat → Nat` on `[0, 2r)` bounded by `H` with `Σ y(2i+1) = sy` and
    `Σ y(2i) = sy + qy`. -/
private theorem exists_monotone_y (r H qy sy : Nat) (hr : 1 ≤ r) (hq : qy ≤ H)
    (hs : sy + qy ≤ r * H) :
    ∃ y : Nat → Nat,
      y 0 ≤ H ∧
      (∀ k, k + 1 < 2 * r → y (k + 1) ≤ y k) ∧
      sumRange (fun i => y (2 * i)) r = sy + qy ∧
      sumRange (fun i => y (2 * i + 1)) r = sy := by
  let v (i : Nat) : Nat := min H (sy - i * H)
  have hv_sum : ∀ k, sumRange v k = min sy (k * H) := by
    intro k; induction k with
    | zero => simp [sumRange]
    | succ m ih =>
      simp only [sumRange, ih, v, Nat.succ_mul]; omega
  have hv_r : sumRange v r = sy := by rw [hv_sum r]; omega
  have hv_mono : ∀ i j, i ≤ j → v j ≤ v i := fun i j hij => by
    have hmul : i * H ≤ j * H := Nat.mul_le_mul_right H hij
    simp only [v]; omega
  have hv_last : v (r - 1) ≤ H - qy := by
    have hmul : r * H = (r - 1) * H + H := by
      calc r * H = (r - 1 + 1) * H := by rw [Nat.sub_add_cancel hr]
        _ = (r - 1) * H + H := Nat.succ_mul _ _
    simp only [v]; omega
  let capU (i : Nat) : Nat := if i = 0 then H else v (i - 1)
  let w (i : Nat) : Nat := capU i - v i
  have hw_sum : ∀ k, 1 ≤ k → sumRange w k = H - v (k - 1) := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [sumRange, w, capU, v]
      | succ j =>
        have hprev := ih (by omega)
        have hle1 : v (j + 1) ≤ v j := hv_mono j (j + 1) (by omega)
        have hle2 : v j ≤ H := by simp only [v]; omega
        rw [sumRange, hprev]
        simp only [w, capU, show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
        omega
  let d (i : Nat) : Nat := min (w i) (qy - sumRange w i)
  have hd_sum : ∀ k, sumRange d k = min qy (sumRange w k) := by
    intro k; induction k with
    | zero => simp [sumRange]
    | succ m ih => simp only [sumRange, ih, d]; omega
  have hd_r : sumRange d r = qy := by
    rw [hd_sum r, hw_sum r hr]; omega
  let y (k : Nat) : Nat := if k % 2 = 0 then v (k / 2) + d (k / 2) else v (k / 2)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · simp only [y, Nat.zero_mod, ↓reduceIte, Nat.zero_div, d, w, capU, v]; omega
  · intro k hk
    by_cases hev : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      simp only [y, hev, h1, ↓reduceIte, h2]; omega
    · have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
      have hle := hv_mono (k / 2) (k / 2 + 1) (by omega)
      simp only [y, hev, h1, ↓reduceIte, h2, d, w, capU]
      simp only [show k / 2 + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]; omega
  · have heq : sumRange (fun i => y (2 * i)) r = sumRange (fun i => v i + d i) r :=
      sumRange_congr fun i _ => by
        simp only [y, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega, ↓reduceIte]
    rw [heq, sumRange_add, hv_r, hd_r]
  · have heq : sumRange (fun i => y (2 * i + 1)) r = sumRange v r :=
      sumRange_congr fun i _ => by
        simp only [y, show (2 * i + 1) % 2 ≠ 0 by omega, show (2 * i + 1) / 2 = i by omega, ↓reduceIte]
    rw [heq, hv_r]

/-! #### Pair-List Transition Algebra for Parity Strings `e` -/

private def firstBit : List (Nat × Nat) → Nat
  | [] => 0
  | (u, _) :: _ => u

private def lastBit : List (Nat × Nat) → Nat
  | [] => 1
  | [(_, v)] => v
  | _ :: rest => lastBit rest

private def trans01 (a b : Nat) : Nat := if a = 0 ∧ b = 1 then 1 else 0

private def transCount : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => trans01 u v + trans01 v (firstBit rest) + transCount rest

private def sumIntTrans : List (Nat × Nat) → Nat
  | [] => 0
  | (u, v) :: rest => trans01 u v + sumIntTrans rest

private def sumOddMinX : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: rest => (trans01 v (firstBit rest) + transCount rest) + sumOddMinX rest

private def sumFst : List (Nat × Nat) → Nat
  | [] => 0
  | (u, _) :: rest => u + sumFst rest

private def sumSnd : List (Nat × Nat) → Nat
  | [] => 0
  | (_, v) :: rest => v + sumSnd rest

private theorem firstBit_append (a b : List (Nat × Nat)) :
    firstBit (a ++ b) = if a = [] then firstBit b else firstBit a := by
  cases a <;> rfl

private theorem lastBit_append (a b : List (Nat × Nat)) :
    lastBit (a ++ b) = if b = [] then lastBit a else lastBit b := by
  induction a with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases xs with
    | nil => cases b <;> rfl
    | cons y ys =>
      simp only [List.cons_append, lastBit]
      exact ih

private theorem transCount_append (a b : List (Nat × Nat)) :
    transCount (a ++ b) = transCount a + trans01 (lastBit a) (firstBit b) + transCount b := by
  induction a with
  | nil => simp [transCount, lastBit, trans01]
  | cons x xs ih =>
    rcases x with ⟨u, v⟩
    cases xs with
    | nil =>
      cases b with
      | nil => simp [transCount, firstBit, lastBit, trans01]
      | cons y ys => rcases y with ⟨u', v'⟩; simp [transCount, firstBit, lastBit, trans01]; rfl
    | cons y ys =>
      simp only [List.cons_append, transCount, firstBit, lastBit] at ih ⊢
      omega

private theorem sumIntTrans_append (a b : List (Nat × Nat)) :
    sumIntTrans (a ++ b) = sumIntTrans a + sumIntTrans b := by
  induction a with
  | nil => simp [sumIntTrans]
  | cons x xs ih => rcases x with ⟨u, v⟩; simp only [List.cons_append, sumIntTrans, ih]; omega

private theorem sumOddMinX_append (a b : List (Nat × Nat)) :
    sumOddMinX (a ++ b) =
      sumOddMinX a + a.length * (trans01 (lastBit a) (firstBit b) + transCount b) + sumOddMinX b := by
  induction a with
  | nil => simp [sumOddMinX]
  | cons x xs ih =>
    rcases x with ⟨u, v⟩
    cases xs with
    | nil =>
      cases b with
      | nil => simp [sumOddMinX, transCount, firstBit, lastBit, trans01]
      | cons y ys => rcases y with ⟨u', v'⟩; simp [sumOddMinX, transCount, firstBit, lastBit, trans01]; rfl
    | cons y ys =>
      have htc := transCount_append (y :: ys) b
      simp only [List.cons_append] at htc ih
      change (trans01 v (firstBit (y :: (ys ++ b))) + transCount (y :: (ys ++ b))) + sumOddMinX (y :: (ys ++ b)) =
        ((trans01 v (firstBit (y :: ys)) + transCount (y :: ys)) + sumOddMinX (y :: ys)) +
        ((y :: ys).length + 1) * (trans01 (lastBit (y :: ys)) (firstBit b) + transCount b) + sumOddMinX b
      rw [htc, ih, Nat.succ_mul]
      have hfb : firstBit (y :: (ys ++ b)) = firstBit (y :: ys) := rfl
      rw [hfb]; omega

private theorem sumFst_append (a b : List (Nat × Nat)) : sumFst (a ++ b) = sumFst a + sumFst b := by
  induction a with | nil => simp [sumFst] | cons x xs ih => rcases x with ⟨u, v⟩; simp [sumFst, ih, Nat.add_assoc]

private theorem sumSnd_append (a b : List (Nat × Nat)) : sumSnd (a ++ b) = sumSnd a + sumSnd b := by
  induction a with | nil => simp [sumSnd] | cons x xs ih => rcases x with ⟨u, v⟩; simp [sumSnd, ih, Nat.add_assoc]

private theorem replicate_props (p : Nat × Nat) (n : Nat) (h01 : p.1 = p.2) :
    firstBit (List.replicate n p) = (if n = 0 then 0 else p.1) ∧
    lastBit (List.replicate n p) = (if n = 0 then 1 else p.2) ∧
    transCount (List.replicate n p) = 0 ∧
    sumIntTrans (List.replicate n p) = 0 ∧
    sumOddMinX (List.replicate n p) = 0 ∧
    sumFst (List.replicate n p) = n * p.1 ∧
    sumSnd (List.replicate n p) = n * p.2 := by
  induction n with
  | zero => simp [firstBit, lastBit, transCount, sumIntTrans, sumOddMinX, sumFst, sumSnd]
  | succ k ih =>
    obtain ⟨hf, hl, htc, hit, hso, hsf, hss⟩ := ih
    rcases p with ⟨u, v⟩; dsimp only at h01 hf hl hsf hss ⊢
    subst h01
    have htr : trans01 u u = 0 := by unfold trans01; split <;> omega
    cases k with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, firstBit, lastBit, transCount,
        sumIntTrans, sumOddMinX, sumFst, sumSnd, htr, Nat.add_zero]
      simp [trans01]
    | succ j =>
      have hne : j + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hf hl
      have hrep : List.replicate (j + 1 + 1) (u, u) = (u, u) :: List.replicate (j + 1) (u, u) := rfl
      have hfb : firstBit (List.replicate (j + 1) (u, u)) = u := hf
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrep]; change lastBit ((u, u) :: (u, u) :: List.replicate j (u, u)) = u; exact hl
      · rw [hrep, transCount, hfb, htr, htc]
      · rw [hrep, sumIntTrans, htr, hit]
      · rw [hrep, sumOddMinX, hfb, htr, htc, hso]
      · rw [hrep, sumFst, hsf, Nat.succ_mul (j + 1) u]; omega
      · rw [hrep, sumSnd, hss, Nat.succ_mul (j + 1) u]; omega

/-- Extract `x, e : Nat → Nat` and a `2r × 2c` Young diagram directly from any valid pair list `ps`
    whose transitions leave enough headroom for `(q, z11)`. -/
private theorem exists_young_of_pairs (r c q z11 : Nat) (hr : 1 ≤ r)
    (ps : List (Nat × Nat))
    (hlen : ps.length = r)
    (hbits : ∀ p ∈ ps, p.1 ≤ 1 ∧ p.2 ≤ 1)
    (hhead : firstBit ps + transCount ps ≤ c)
    (hq_lo : sumIntTrans ps ≤ q)
    (hq_hi : q - sumIntTrans ps ≤ c - firstBit ps - transCount ps)
    (hs_lo : sumOddMinX ps ≤ z11)
    (hs_hi : (z11 - sumOddMinX ps) + (q - sumIntTrans ps) ≤ r * (c - firstBit ps - transCount ps)) :
    ∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z11 + q + sumFst ps ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z11 + q ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z11 + sumSnd ps ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11 := by
  let H := c - firstBit ps - transCount ps
  let qy := q - sumIntTrans ps
  let sy := z11 - sumOddMinX ps
  obtain ⟨y, hy0, hymono, hy_ev, hy_od⟩ := exists_monotone_y r H qy sy hr hq_hi hs_hi
  let e (k : Nat) : Nat :=
    let p := ps.getD (k / 2) (0, 0)
    if k % 2 = 0 then p.1 else p.2
  let minX (k : Nat) : Nat :=
    if k % 2 = 0 then transCount (ps.drop (k / 2))
    else
      match ps.drop (k / 2) with
      | [] => 0
      | (_, v) :: rest => trans01 v (firstBit rest) + transCount rest
  let x (k : Nat) : Nat := minX k + y k
  have hgetD : ∀ i (hi : i < ps.length), ps.getD i (0, 0) = ps[i]'hi := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hdrop_get : ∀ i, i < ps.length → ps.drop i = ps.getD i (0, 0) :: ps.drop (i + 1) := by
    intro i hi
    have h1 := List.drop_eq_getElem_cons hi
    rw [hgetD i hi]; exact h1
  have he_le : ∀ k, k < 2 * r → e k ≤ 1 := by
    intro k hk
    have hi : k / 2 < ps.length := by omega
    have hmem : ps.getD (k / 2) (0, 0) ∈ ps := by
      rw [hgetD (k / 2) hi]; exact List.getElem_mem hi
    have hb := hbits _ hmem
    simp only [e]; split <;> omega
  have hminX_step : ∀ k, k + 1 < 2 * r → minX k = trans01 (e k) (e (k + 1)) + minX (k + 1) := by
    intro k hk
    by_cases hev : k % 2 = 0
    · have hi : k / 2 < ps.length := by omega
      have h1 : (k + 1) % 2 ≠ 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      simp only [minX, e, hev, h1, h2, ↓reduceIte]
      rw [hdrop_get (k / 2) hi]
      cases hpair : ps.getD (k / 2) (0, 0) with
      | mk u v => simp only [transCount]; omega
    · have hi : k / 2 < ps.length := by omega
      have hi1 : k / 2 + 1 < ps.length := by omega
      have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [minX, e, hev, h1, h2, ↓reduceIte]
      rw [hdrop_get (k / 2) hi, hdrop_get (k / 2 + 1) hi1]
      cases hpair : ps.getD (k / 2) (0, 0) with
      | mk u v =>
        cases hpair2 : ps.getD (k / 2 + 1) (0, 0) with
        | mk u2 v2 => simp only [firstBit]
  have hx_mono : ∀ k, k + 1 < 2 * r → 2 * x (k + 1) + e (k + 1) ≤ 2 * x k + e k := by
    intro k hk
    have hst := hminX_step k hk
    have hym := hymono k hk
    have he1 := he_le k (by omega)
    have he2 := he_le (k + 1) (by omega)
    simp only [x, hst, trans01]
    split <;> omega
  have hcap0 : x 0 + e 0 ≤ c := by
    have h0 : 0 < ps.length := by omega
    have hd0 : ps.drop 0 = ps := List.drop_zero
    have he0 : e 0 = firstBit ps := by
      simp only [e, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
      cases ps with
      | nil => simp at h0
      | cons p rest => rfl
    have hm0 : minX 0 = transCount ps := by
      simp only [minX, Nat.zero_mod, ↓reduceIte, Nat.zero_div, hd0]
    simp only [x, hm0, he0]; omega
  have hcap : ∀ k, k < 2 * r → x k + e k ≤ c := by
    intro k hk
    have hle : 2 * x k + e k ≤ 2 * x 0 + e 0 := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans (hx_mono j (by omega)) (ih (by omega))
    have hek := he_le k hk
    omega
  -- Sum identities over `ps`
  have hsums_gen : ∀ l : List (Nat × Nat),
      sumRange (fun i => (l.getD i (0, 0)).1) l.length = sumFst l ∧
      sumRange (fun i => (l.getD i (0, 0)).2) l.length = sumSnd l ∧
      sumRange (fun i =>
        match l.drop i with
        | [] => 0
        | (_, v) :: rest => trans01 v (firstBit rest) + transCount rest) l.length = sumOddMinX l ∧
      sumRange (fun i => transCount (l.drop i)) l.length = sumOddMinX l + sumIntTrans l := by
    intro l; induction l with
    | nil => simp [sumRange, sumFst, sumSnd, sumOddMinX, sumIntTrans]
    | cons p rest ih =>
      rcases p with ⟨u, v⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [List.length_cons, sumFst, sumSnd, sumOddMinX, sumIntTrans]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [sumRange_succ_zero]; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
      · rw [sumRange_succ_zero]; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
      · rw [sumRange_succ_zero]; simp only [List.drop_zero, List.drop_succ_cons]; omega
      · rw [sumRange_succ_zero]; simp only [List.drop_zero, List.drop_succ_cons, transCount]; omega
  obtain ⟨hfst, hsnd, hodd, heven⟩ := hsums_gen ps
  rw [hlen] at hfst hsnd hodd heven
  obtain ⟨M, hY, h00, h01, h10, h11⟩ := exists_young_of_xe r c x e he_le hcap hx_mono
  have he_ev : sumRange (fun i => e (2 * i)) r = sumFst ps := by
    rw [← hfst]; exact sumRange_congr fun i _ => by
      simp only [e, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega, ↓reduceIte]
  have he_od : sumRange (fun i => e (2 * i + 1)) r = sumSnd ps := by
    rw [← hsnd]; exact sumRange_congr fun i _ => by
      simp only [e, show (2 * i + 1) % 2 ≠ 0 by omega, show (2 * i + 1) / 2 = i by omega, ↓reduceIte]
  have hm_ev : sumRange (fun i => minX (2 * i)) r = sumOddMinX ps + sumIntTrans ps := by
    rw [← heven]; exact sumRange_congr fun i _ => by
      simp only [minX, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega, ↓reduceIte]
  have hm_od : sumRange (fun i => minX (2 * i + 1)) r = sumOddMinX ps := by
    rw [← hodd]; exact sumRange_congr fun i _ => by
      simp only [minX, show (2 * i + 1) % 2 ≠ 0 by omega, show (2 * i + 1) / 2 = i by omega, ↓reduceIte]
  have hx_ev : sumRange (fun i => x (2 * i)) r = z11 + q := by
    simp only [x]; rw [sumRange_add, hm_ev, hy_ev]; omega
  have hx_od : sumRange (fun i => x (2 * i + 1)) r = z11 := by
    simp only [x]; rw [sumRange_add, hm_od, hy_od]; omega
  refine ⟨M, hY, ?_, ?_, ?_, ?_⟩ <;> omega

/-! #### Explicit Pair-List Blocks for `Δ ≥ 1` -/

private def buildBlocks (c0 c1 : Nat → Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 =>
    List.replicate (c1 m) (1, 1) ++ [(1, 0)] ++ List.replicate (c0 m) (0, 0) ++ buildBlocks c0 c1 m

private def block10 (n1 n0 : Nat) : List (Nat × Nat) :=
  List.replicate n1 (1, 1) ++ [(1, 0)] ++ List.replicate n0 (0, 0)

private theorem block10_props (n1 n0 : Nat) :
    (block10 n1 n0).length = n1 + 1 + n0 ∧
    (∀ p ∈ block10 n1 n0, p.1 ≤ 1 ∧ p.2 ≤ 1) ∧
    firstBit (block10 n1 n0) = 1 ∧ lastBit (block10 n1 n0) = 0 ∧
    transCount (block10 n1 n0) = 0 ∧ sumIntTrans (block10 n1 n0) = 0 ∧
    sumFst (block10 n1 n0) = n1 + 1 ∧ sumSnd (block10 n1 n0) = n1 ∧ sumOddMinX (block10 n1 n0) = 0 := by
  have hr1 := replicate_props (1, 1) n1 rfl
  have hr0 := replicate_props (0, 0) n0 rfl
  have hlast1 : lastBit (List.replicate n1 (1, 1) ++ [(1, 0)]) = 0 := by rw [lastBit_append]; simp [lastBit]
  have htr1 : trans01 (lastBit (List.replicate n1 (1, 1))) (firstBit [(1, 0)]) = 0 := by
    rw [hr1.2.1]; split <;> simp [firstBit, trans01]
  have htr2 : trans01 0 (firstBit (List.replicate n0 (0, 0))) = 0 := by
    rw [hr0.1]; split <;> simp [trans01]
  refine ⟨by simp [block10]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [block10, List.mem_append, List.mem_replicate, List.mem_singleton] at hp
    rcases hp with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) <;> simp
  · simp only [block10, List.append_assoc, firstBit_append]; cases n1 <;> simp [List.replicate_succ, firstBit]
  · simp only [block10, lastBit_append]
    cases hn0 : n0 with
    | zero => simp [lastBit]
    | succ j =>
      have hne : List.replicate (j + 1) (0, 0) ≠ [] := by simp
      simp only [hne, ↓reduceIte]; have h := hr0.2.1; rw [hn0] at h; simpa using h
  · simp only [block10, transCount_append, hr1.2.2.1, hr0.2.2.1]
    have h10 : transCount [(1, 0)] = 0 := rfl
    rw [h10, hlast1, htr1, htr2]
  · simp only [block10, sumIntTrans_append, hr1.2.2.2.1, hr0.2.2.2.1]; rfl
  · simp only [block10, sumFst_append, hr1.2.2.2.2.2.1, hr0.2.2.2.2.2.1, sumFst, Nat.mul_one, Nat.mul_zero]
  · simp only [block10, sumSnd_append, hr1.2.2.2.2.2.2, hr0.2.2.2.2.2.2, sumSnd, Nat.mul_one, Nat.mul_zero]; omega
  · simp only [block10, sumOddMinX_append, hr1.2.2.2.2.1, hr0.2.2.2.2.1, hr0.2.2.1]
    have h10 : transCount [(1, 0)] = 0 := rfl; have h10s : sumOddMinX [(1, 0)] = 0 := rfl
    rw [h10, h10s, hlast1, htr1, htr2]; simp

private theorem buildBlocks_props (c0 c1 : Nat → Nat) (m : Nat) (hm : 1 ≤ m) :
    (buildBlocks c0 c1 m).length = m + sumRange c1 m + sumRange c0 m ∧
    (∀ p ∈ buildBlocks c0 c1 m, p.1 ≤ 1 ∧ p.2 ≤ 1) ∧
    firstBit (buildBlocks c0 c1 m) = 1 ∧
    lastBit (buildBlocks c0 c1 m) = 0 ∧
    transCount (buildBlocks c0 c1 m) = m - 1 ∧
    sumIntTrans (buildBlocks c0 c1 m) = 0 ∧
    sumFst (buildBlocks c0 c1 m) = m + sumRange c1 m ∧
    sumSnd (buildBlocks c0 c1 m) = sumRange c1 m ∧
    sumOddMinX (buildBlocks c0 c1 m) = sumRange (fun L => L * (c1 L + 1 + c0 L)) m := by
  induction m with
  | zero => omega
  | succ k ih =>
    obtain ⟨hblk_len, hblk_bits, hblk_fst, hblk_lst, hblk_tc, hblk_it, hblk_sf, hblk_ss, hblk_so⟩ :=
      block10_props (c1 k) (c0 k)
    cases k with
    | zero =>
      have heq : buildBlocks c0 c1 1 = block10 (c1 0) (c0 0) := by simp [buildBlocks, block10]
      rw [heq]
      refine ⟨?_, hblk_bits, hblk_fst, hblk_lst, hblk_tc, hblk_it, ?_, ?_, ?_⟩
      · simp [sumRange, hblk_len]; omega
      · simp [sumRange, hblk_sf]; omega
      · simp [sumRange, hblk_ss]
      · simp [sumRange, hblk_so]
    | succ j =>
      obtain ⟨ilen, ibits, ifst, ilst, itc, iit, isf, iss, iso⟩ := ih (by omega)
      have heq : buildBlocks c0 c1 (j + 2) = block10 (c1 (j + 1)) (c0 (j + 1)) ++ buildBlocks c0 c1 (j + 1) := by
        simp [buildBlocks, block10, List.append_assoc]
      rw [heq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hblk_len, ilen, sumRange]; omega
      · intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · exact hblk_bits p h1
        · exact ibits p h2
      · rw [firstBit_append]
        have hne : block10 (c1 (j + 1)) (c0 (j + 1)) ≠ [] := fun h => by rw [h] at hblk_len; simp at hblk_len; omega
        simp [hne, hblk_fst]
      · rw [lastBit_append]
        have hne : buildBlocks c0 c1 (j + 1) ≠ [] := fun h => by rw [h] at ilen; simp at ilen; omega
        simp [hne, ilst]
      · rw [transCount_append, hblk_tc, hblk_lst, ifst, itc]
        simp only [trans01, and_self, ↓reduceIte]; omega
      · rw [sumIntTrans_append, hblk_it, iit]
      · rw [sumFst_append, hblk_sf, isf]; simp only [sumRange]; omega
      · rw [sumSnd_append, hblk_ss, iss]; simp only [sumRange]; omega
      · rw [sumOddMinX_append, hblk_so, hblk_len, hblk_lst, ifst, itc, iso]
        simp only [trans01, and_self, ↓reduceIte, sumRange]
        have : 1 + (j + 1 - 1) = j + 1 := by omega
        rw [this, Nat.mul_comm (c1 (j + 1) + 1 + c0 (j + 1)) (j + 1)]; omega

private theorem sumRange_ite_eq (M t v : Nat) (ht : t < M) :
    sumRange (fun i => if i = t then v else 0) M = v := by
  induction M with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases htm : t < m
    · rw [ih htm]; simp [show m ≠ t by omega]
    · have hmt : m = t := by omega
      subst hmt
      rw [sumRange_zero_of_all _ m (fun i hi => by simp [show i ≠ m by omega])]; simp

/-- Realize any total weight `T ≤ n * K` as `Σ_{L ≤ K} L * cnt L` with `Σ_{L ≤ K} cnt L = n`. -/
private theorem exists_level_counts (n K T : Nat) (hT : T ≤ n * K) :
    ∃ cnt : Nat → Nat,
      sumRange cnt (K + 1) = n ∧
      sumRange (fun L => L * cnt L) (K + 1) = T := by
  cases K with
  | zero =>
    have hT0 : T = 0 := by simp at hT; exact hT
    exact ⟨fun _ => n, by simp [sumRange], by simp [sumRange, hT0]⟩
  | succ K' =>
    let q := T / (K' + 1); let rem := T % (K' + 1)
    have hrem_lt : rem < K' + 1 := Nat.mod_lt T (by omega)
    have hdiv : (K' + 1) * q + rem = T := Nat.div_add_mod T (K' + 1)
    have hq_le : q ≤ n := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm]; exact Nat.le_trans (Nat.mul_div_le T (K' + 1)) hT) (by omega)
    let r1 := if rem = 0 then 0 else 1
    have hqr : q + r1 ≤ n := by
      by_cases hr0 : rem = 0
      · simp [r1, hr0, hq_le]
      · simp only [r1, hr0, ↓reduceIte]
        have hq_lt : q < n := Nat.lt_of_not_le fun hge => by
          have h1 := Nat.mul_le_mul_right (K' + 1) hge; rw [Nat.mul_comm q (K' + 1)] at h1; omega
        omega
    let cnt (L : Nat) : Nat :=
      (if L = K' + 1 then q else 0) + (if L = rem then r1 else 0) + (if L = 0 then n - q - r1 else 0)
    refine ⟨cnt, ?_, ?_⟩
    · simp only [cnt]
      rw [sumRange_add, sumRange_add,
          sumRange_ite_eq (K' + 2) (K' + 1) q (by omega),
          sumRange_ite_eq (K' + 2) rem r1 (by omega),
          sumRange_ite_eq (K' + 2) 0 (n - q - r1) (by omega)]
      omega
    · have hmul : sumRange (fun L => L * cnt L) (K' + 2) =
          sumRange (fun L => if L = K' + 1 then (K' + 1) * q else 0) (K' + 2) +
          sumRange (fun L => if L = rem then rem * r1 else 0) (K' + 2) := by
        rw [← sumRange_add]
        refine sumRange_congr fun L _ => ?_
        simp only [cnt, Nat.mul_add]
        by_cases h1 : L = K' + 1
        · subst h1; simp [show K' + 1 ≠ rem by omega]
        · by_cases h2 : L = rem
          · subst h2; by_cases h3 : rem = 0 <;> simp [h1, h3]
          · by_cases h3 : L = 0
            · subst h3; simp [h2]
            · simp [h1, h2, h3]
      rw [hmul, sumRange_ite_eq (K' + 2) (K' + 1) ((K' + 1) * q) (by omega),
          sumRange_ite_eq (K' + 2) rem (rem * r1) (by omega)]
      by_cases hr0 : rem = 0 <;> simp [r1, hr0] <;> omega

/-- Constructive backward direction for `Δ = 0` (`a = b`). -/
private theorem reachable_of_valid_zero (r c b q z11 : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hb : b ≤ r) (hq : q ≤ c) (hdiag : b + q ≤ r + c - 1) (hsum : z11 + q + b ≤ r * c) :
    ∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z11 + q + b ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z11 + q ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z11 + b ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11 := by
  have hr_ne : r ≠ 0 := by omega
  have hrc_sub : r * (c - 1) = r * c - r := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hle_c1 : c - 1 ≤ r * (c - 1) := by simpa [Nat.one_mul] using Nat.mul_le_mul_right (c - 1) hr
  have finish : ∀ ps : List (Nat × Nat), ps.length = r → (∀ p ∈ ps, p.1 ≤ 1 ∧ p.2 ≤ 1) →
      firstBit ps + transCount ps ≤ c → sumIntTrans ps ≤ q →
      q - sumIntTrans ps ≤ c - firstBit ps - transCount ps → sumOddMinX ps ≤ z11 →
      (z11 - sumOddMinX ps) + (q - sumIntTrans ps) ≤ r * (c - firstBit ps - transCount ps) →
      sumFst ps = b → sumSnd ps = b →
      ∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
        countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z11 + q + b ∧
        countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z11 + q ∧
        countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z11 + b ∧
        countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11 := by
    intro ps hlen hbits h1 h2 h3 h4 h5 hsf hss
    rcases exists_young_of_pairs r c q z11 hr ps hlen hbits h1 h2 h3 h4 h5 with ⟨M, hY, h00, h01, h10, h11⟩
    rw [hsf] at h00; rw [hss] at h10; exact ⟨M, hY, h00, h01, h10, h11⟩
  by_cases hconst : b = 0 ∨ b = r
  · let u := if b = 0 then 0 else 1
    have hp := replicate_props (u, u) r rfl
    have hub : r * u = b := by rcases hconst with rfl | rfl <;> simp [u, hr_ne]
    refine finish (List.replicate r (u, u)) (by simp) (fun p h => by rcases List.mem_replicate.mp h with ⟨_, rfl⟩; simp [u]; split <;> omega)
      (by rw [hp.1, hp.2.2.1]; rcases hconst with rfl | rfl <;> simp [u, hr_ne] <;> omega)
      (by rw [hp.2.2.2.1]; omega)
      (by rw [hp.1, hp.2.2.1, hp.2.2.2.1]; rcases hconst with rfl | rfl <;> simp [u, hr_ne] <;> omega)
      (by rw [hp.2.2.2.2.1]; omega)
      (by rw [hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1]; rcases hconst with rfl | rfl <;> simp [u, hr_ne] <;> omega)
      (by rw [hp.2.2.2.2.2.1, hub]) (by rw [hp.2.2.2.2.2.2, hub])
  · have hb0 : b ≠ 0 := fun h => hconst (Or.inl h)
    by_cases hqc : q < c
    · let m := min z11 (r - b)
      let mid := List.replicate b (1, 1) ++ List.replicate (r - b - m) (0, 0)
      let ps := List.replicate m (0, 0) ++ mid
      have hrm := replicate_props (0, 0) m rfl; have hrb := replicate_props (1, 1) b rfl
      have hrt := replicate_props (0, 0) (r - b - m) rfl
      have hmid_tc : transCount mid = 0 := by
        rw [transCount_append, hrb.2.2.1, hrt.2.2.1, hrb.2.1, hrt.1]; simp only [hb0, ↓reduceIte]; split <;> simp [trans01]
      have hmid_so : sumOddMinX mid = 0 := by
        rw [sumOddMinX_append, hrb.2.2.2.2.1, hrt.2.2.2.2.1, hrt.2.2.1, hrb.2.1, hrt.1]; simp only [hb0, ↓reduceIte]; split <;> simp [trans01]
      have hmid_fst : firstBit mid = 1 := by rw [firstBit_append]; simp [show List.replicate b (1, 1) ≠ [] by simp [hb0], hrb.1, hb0]
      have hhead : firstBit ps + transCount ps = 1 := by
        simp only [ps, firstBit_append, transCount_append, hrm.2.2.1, hrm.2.1, hmid_fst, hmid_tc]
        cases m with | zero => simp [trans01] | succ _ => simp [List.replicate_succ, firstBit, trans01]
      have hit : sumIntTrans ps = 0 := by simp only [ps, mid, sumIntTrans_append, hrm.2.2.2.1, hrb.2.2.2.1, hrt.2.2.2.1]
      have hso : sumOddMinX ps = m := by
        simp only [ps, sumOddMinX_append, hrm.2.2.2.2.1, hmid_so, hmid_tc, hrm.2.1, hmid_fst, List.length_replicate]
        cases m with | zero => simp | succ _ => simp [trans01]
      have hhead_sub : c - firstBit ps - transCount ps = c - 1 := by omega
      exact finish ps (by simp [ps, mid]; omega)
        (fun p hp => by simp only [ps, mid, List.mem_append, List.mem_replicate] at hp; rcases hp with ⟨_, rfl⟩ | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp)
        (by omega) (by omega) (by rw [hit, hhead_sub]; omega) (by omega) (by rw [hso, hit, hhead_sub]; omega)
        (by simp only [ps, mid, sumFst_append, hrm.2.2.2.2.2.1, hrb.2.2.2.2.2.1, hrt.2.2.2.2.2.1, Nat.mul_zero, Nat.mul_one]; omega)
        (by simp only [ps, mid, sumSnd_append, hrm.2.2.2.2.2.2, hrb.2.2.2.2.2.2, hrt.2.2.2.2.2.2, Nat.mul_zero, Nat.mul_one]; omega)
    · let m := min z11 (r - b - 1)
      let mid := (0, 1) :: block10 (b - 1) (r - b - 1 - m)
      let ps := List.replicate m (0, 0) ++ mid
      have hrm := replicate_props (0, 0) m rfl
      obtain ⟨ht1_len, ht1_bits, ht1_fst, _, ht1_tc, ht1_it, ht1_sf, ht1_ss, ht1_so⟩ := block10_props (b - 1) (r - b - 1 - m)
      have hmid_fst : firstBit mid = 0 := rfl
      have hmid_tc : transCount mid = 1 := by simp [mid, transCount, ht1_fst, ht1_tc, trans01]
      have hmid_so : sumOddMinX mid = 0 := by simp [mid, sumOddMinX, ht1_fst, ht1_tc, ht1_so, trans01]
      have hhead : firstBit ps + transCount ps = 1 := by
        simp only [ps, firstBit_append, transCount_append, hrm.2.2.1, hrm.2.1, hmid_fst, hmid_tc]
        cases m with | zero => simp [trans01] | succ _ => simp [List.replicate_succ, firstBit, trans01]
      have hit : sumIntTrans ps = 1 := by simp only [ps, mid, sumIntTrans_append, sumIntTrans, hrm.2.2.2.1, ht1_it, trans01]; rfl
      have hso : sumOddMinX ps = m := by
        simp only [ps, sumOddMinX_append, hrm.2.2.2.2.1, hmid_so, hmid_tc, hrm.2.1, hmid_fst, List.length_replicate]
        cases m with | zero => simp | succ _ => simp [trans01]
      have hhead_sub : c - firstBit ps - transCount ps = c - 1 := by omega
      exact finish ps (by simp [ps, mid, ht1_len]; omega)
        (fun p hp => by rcases List.mem_append.mp hp with h1 | h2
                        · rcases List.mem_replicate.mp h1 with ⟨_, rfl⟩; simp
                        · rcases List.mem_cons.mp h2 with rfl | h3; simp; exact ht1_bits p h3)
        (by omega) (by omega) (by rw [hit, hhead_sub]; omega) (by omega) (by rw [hso, hit, hhead_sub]; omega)
        (by simp only [ps, mid, sumFst_append, sumFst, hrm.2.2.2.2.2.1, ht1_sf, Nat.mul_zero]; omega)
        (by simp only [ps, mid, sumSnd_append, sumSnd, hrm.2.2.2.2.2.2, ht1_ss, Nat.mul_zero]; omega)

/-- Constructive backward direction for `z00 + z11 ≥ z01 + z10`. -/
private theorem reachable_of_valid_pos (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (z00 z01 z10 z11 : Nat)
    (hv : IsValidQuadTuple r c z00 z01 z10 z11)
    (hge : z01 + z10 ≤ z00 + z11) :
    ∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z00 ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z01 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z10 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11 := by
  obtain ⟨h11_01, h11_10, h01_00, h10_00, h00_rc, h00_01r, h10_11r, h00_10c, h01_11c, hdiag, hq1, hq2⟩ := hv
  simp only [hge, ↓reduceIte] at hq1 hq2
  let a := z00 - z01
  let b := z10 - z11
  let Δ := a - b
  let q := z01 - z11
  have ha_le : a ≤ r := by omega
  have hb_le : b ≤ a := by omega
  have hΔ_eq : z00 + z11 - (z01 + z10) = Δ := by omega
  rw [hΔ_eq] at hq1 hq2
  have hqΔ : q + Δ ≤ c := by omega
  have haq_diag : a + q ≤ r + c - 1 := by omega
  have htri_lo : Δ * (Δ - 1) / 2 ≤ z11 := by
    have hev := mul_pred_even Δ; omega
  have htri_hi : z11 + q + a + Δ * (Δ - 1) / 2 ≤ r * c := by
    have hev := mul_pred_even Δ; omega
  have hz00_eq : z11 + q + a = z00 := by omega
  have hz01_eq : z11 + q = z01 := by omega
  have hz10_eq : z11 + b = z10 := by omega
  by_cases hΔ : 1 ≤ Δ
  · -- Case Δ ≥ 1: place `Δ` pairs `(1,0)`, `b` pairs `(1,1)`, and `r - a` pairs `(0,0)`
    let tri := Δ * (Δ - 1) / 2
    let maxExtra := (r - a) * Δ + b * (Δ - 1)
    let extra := min (z11 - tri) maxExtra
    let t0 := min extra ((r - a) * Δ)
    let t1 := extra - t0
    have ht0 : t0 ≤ (r - a) * Δ := Nat.min_le_right _ _
    have ht1 : t1 ≤ b * (Δ - 1) := by omega
    obtain ⟨c0, hc0_sum, hc0_wt⟩ := exists_level_counts (r - a) Δ t0 ht0
    obtain ⟨c1, hc1_sum, hc1_wt⟩ := exists_level_counts b (Δ - 1) t1 ht1
    have hΔ1 : Δ - 1 + 1 = Δ := by omega
    rw [hΔ1] at hc1_sum hc1_wt
    let ps := List.replicate (c0 Δ) (0, 0) ++ buildBlocks c0 c1 Δ
    obtain ⟨blen, bbits, bfst, _, btc, bit, bsf, bss, bso⟩ := buildBlocks_props c0 c1 Δ hΔ
    have hr0 := replicate_props (0, 0) (c0 Δ) rfl
    have hps_len : ps.length = r := by
      simp only [ps, List.length_append, List.length_replicate, blen, hc1_sum]
      have : sumRange c0 (Δ + 1) = sumRange c0 Δ + c0 Δ := rfl
      omega
    have hps_bits : ∀ p ∈ ps, p.1 ≤ 1 ∧ p.2 ≤ 1 := by
      intro p hp; rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_replicate.mp h1 with ⟨_, rfl⟩; simp
      · exact bbits p h2
    have hps_head : firstBit ps + transCount ps = Δ := by
      simp only [ps, firstBit_append, transCount_append, hr0.2.2.1, hr0.2.1, bfst, btc]
      cases hc0 : c0 Δ with
      | zero => simp [trans01]; omega
      | succ k => simp [List.replicate_succ, firstBit, trans01]; omega
    have hps_it : sumIntTrans ps = 0 := by
      simp only [ps, sumIntTrans_append, hr0.2.2.2.1, bit]
    have hps_sf : sumFst ps = a := by
      simp only [ps, sumFst_append, hr0.2.2.2.2.2.1, bsf, hc1_sum, Nat.mul_zero]; omega
    have hps_ss : sumSnd ps = b := by
      simp only [ps, sumSnd_append, hr0.2.2.2.2.2.2, bss, hc1_sum, Nat.mul_zero]; omega
    have hps_so : sumOddMinX ps = tri + extra := by
      simp only [ps, sumOddMinX_append, hr0.2.2.2.2.1, List.length_replicate, hr0.2.1, bfst, btc, bso]
      have hterm : c0 Δ * (trans01 (if c0 Δ = 0 then 1 else 0) 1 + (Δ - 1)) = Δ * c0 Δ := by
        cases c0 Δ with
        | zero => simp
        | succ k => simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, trans01, and_self, ↓reduceIte]
                    rw [Nat.mul_comm]; congr 1; omega
      rw [hterm]
      have hsplit : sumRange (fun L => L * (c1 L + 1 + c0 L)) Δ =
          sumRange (fun L => L * c1 L) Δ + sumRange (fun L => L) Δ + sumRange (fun L => L * c0 L) Δ := by
        rw [← sumRange_add, ← sumRange_add]
        exact sumRange_congr fun L _ => by simp [Nat.mul_add]
      have htri_eq : sumRange (fun L => L) Δ = tri := by
        have h1 := sumRange_tri Δ; have h2 := mul_pred_even Δ; omega
      have hc0_wt' : sumRange (fun L => L * c0 L) Δ + Δ * c0 Δ = t0 := by
        simpa [sumRange] using hc0_wt
      rw [hsplit, hc1_wt, htri_eq]; omega
    have hmax_alg : tri + maxExtra + r * (c - Δ) = r * c - a - tri := by
      have htri2 := mul_pred_even Δ
      have hrc : r * (c - Δ) + r * Δ = r * c := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hra : (r - a) * Δ + a * Δ = r * Δ := by rw [← Nat.add_mul, Nat.sub_add_cancel ha_le]
      have hbΔ : b * (Δ - 1) + b = b * Δ := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; have := Nat.le_mul_of_pos_right b hΔ; omega
      have hΔ2 : Δ * Δ = Δ * (Δ - 1) + Δ := by
        have h1 : (Δ - 1) + 1 = Δ := by omega
        calc Δ * Δ = Δ * ((Δ - 1) + 1) := by rw [h1]
          _ = Δ * (Δ - 1) + Δ := by rw [Nat.mul_add, Nat.mul_one]
      have habΔ : a * Δ = b * Δ + Δ * Δ := by
        rw [show a = b + Δ by omega, Nat.add_mul]
      omega
    have hqr : c - Δ ≤ r * (c - Δ) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (c - Δ) hr
    have hhead_sub : c - firstBit ps - transCount ps = c - Δ := by omega
    have hs_hi : (z11 - sumOddMinX ps) + (q - sumIntTrans ps) ≤ r * (c - firstBit ps - transCount ps) := by
      rw [hps_so, hps_it, hhead_sub]; omega
    have hres := exists_young_of_pairs r c q z11 hr ps hps_len hps_bits
      (by rw [hps_head]; omega) (by rw [hps_it]; omega) (by rw [hps_it, hhead_sub]; omega)
      (by rw [hps_so]; omega) hs_hi
    rcases hres with ⟨M, hY, h00, h01, h10, h11⟩
    rw [hps_sf, hz00_eq] at h00; rw [hz01_eq] at h01; rw [hps_ss, hz10_eq] at h10
    exact ⟨M, hY, h00, h01, h10, h11⟩
  · -- Case Δ = 0 (a = b, b + q ≤ r + c - 1, z11 + q + b ≤ r * c)
    obtain ⟨M, hY, h00, h01, h10, h11⟩ :=
      reachable_of_valid_zero r c b q z11 hr hc (by omega) (by omega) (by omega) (by omega)
    exact ⟨M, hY, by omega, by omega, by omega, h11⟩

/-- **Exact Necessary & Sufficient Characterization of `R(2r, 2c)`:**
    For all `r ≥ 1` and `c ≥ 1`, a 4-tuple `(z00, z01, z10, z11)` is the quadrant zero-count
    tuple of some `2r × 2c` binary Young diagram if and only if `IsValidQuadTuple r c z00 z01 z10 z11`. -/
theorem youngQuarterSplit_reachable_iff (r c : Nat) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (z00 z01 z10 z11 : Nat) :
    (∃ M, IsYoungDiagram (2 * r) (2 * c) M ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j)) = z00 ∧
      countZeros2D r c (fun i j => M (2 * i) (2 * j + 1)) = z01 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j)) = z10 ∧
      countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1)) = z11)
    ↔ IsValidQuadTuple r c z00 z01 z10 z11 := by
  constructor
  · rintro ⟨M, hY, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, _, ⟨h01_lo, h01_hi⟩, ⟨h11_lo, h11_hi⟩, ⟨h10_lo, h10_hi⟩, ⟨h11c_lo, h11c_hi⟩, _⟩ :=
      youngQuarterSplit_skew r c M hY
    have hdiag := youngQuarterSplit_diagBound r c hr hc M hY
    have hpc := youngQuarterSplit_parityCorner r c M hY
    have hle := countZeros2D_le r c (fun i j => M (2 * i) (2 * j))
    exact ⟨h11c_lo, h11_lo, h01_lo, h10_lo, hle, h01_hi, h11_hi, h10_hi, h11c_hi, hdiag, hpc⟩
  · intro hv
    by_cases hge : z01 + z10 ≤ z00 + z11
    · exact reachable_of_valid_pos r c hr hc z00 z01 z10 z11 hv hge
    · obtain ⟨h11_01, h11_10, h01_00, h10_00, h00_rc, h00_01r, h10_11r, h00_10c, h01_11c, hdiag, hq1, hq2⟩ := hv
      simp only [show ¬ (z00 + z11 ≥ z01 + z10) by omega, ↓reduceIte] at hq1 hq2
      let z00' := r * c - z11
      let z01' := r * c - z10
      let z10' := r * c - z01
      let z11' := r * c - z00
      have hv' : IsValidQuadTuple r c z00' z01' z10' z11' := by
        refine ⟨by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, ?_⟩
        dsimp only
        have hge' : z00' + z11' ≥ z01' + z10' := by omega
        simp only [hge', ↓reduceIte]
        have hd_eq : z00' + z11' - (z01' + z10') = z01 + z10 - (z00 + z11) := by omega
        rw [hd_eq]
        exact ⟨by simpa [z11'] using hq2, by simpa [z00', show r * c - (r * c - z11) = z11 by omega] using hq1⟩
      obtain ⟨M', hY', h00', h01', h10', h11'⟩ :=
        reachable_of_valid_pos r c hr hc z00' z01' z10' z11' hv' (by omega)
      let M (i j : Nat) : Bool := !(M' (2 * r - 1 - i) (2 * c - 1 - j))
      have hY : IsYoungDiagram (2 * r) (2 * c) M := youngDiagram_dual (2 * r) (2 * c) M' hY'
      have hq : ∀ a b, a < 2 → b < 2 →
          countZeros2D r c (fun i j => M (2 * i + a) (2 * j + b)) +
          countZeros2D r c (fun i j => M' (2 * i + (1 - a)) (2 * j + (1 - b))) = r * c := by
        intro a b ha hb
        have heq : countZeros2D r c (fun i j => M (2 * i + a) (2 * j + b)) =
            countZeros2D r c (fun i j => !(M' (2 * (r - 1 - i) + (1 - a)) (2 * (c - 1 - j) + (1 - b)))) := by
          unfold countZeros2D countZeros1D
          exact sumRange_congr fun i hi => sumRange_congr fun j hj => by
            simp only [M, show 2 * r - 1 - (2 * i + a) = 2 * (r - 1 - i) + (1 - a) by omega,
                show 2 * c - 1 - (2 * j + b) = 2 * (c - 1 - j) + (1 - b) by omega]
        rw [heq]; exact countZeros2D_dual r c (fun i j => M' (2 * i + (1 - a)) (2 * j + (1 - b)))
      have hd00 := hq 0 0 (by omega) (by omega)
      have hd01 := hq 0 1 (by omega) (by omega)
      have hd10 := hq 1 0 (by omega) (by omega)
      have hd11 := hq 1 1 (by omega) (by omega)
      simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at hd00 hd01 hd10 hd11
      exact ⟨M, hY, by omega, by omega, by omega, by omega⟩

/-! ### Part 4: Analytic Infinite Dead-Gate Pruning Theorem for `diagClampNet(d)` -/

/-- A 4-column monotone profile satisfying the 2-core linear corner inequalities
    `z 0 ≤ 2 * z 1 + 1` and `2 * z 2 ≤ R + z 3 + 1`. -/
def IsCornerProfile (d R : Nat) (z : Nat → Nat) : Prop :=
  IsMonotoneProfile 4 d R z ∧ z 0 ≤ 2 * z 1 + 1 ∧ 2 * z 2 ≤ R + z 3 + 1

/-- Pruned finite instantiation of a single 4-column periodic gate `gt`:
    - `{ u := 1, s := 1 }` drops `k = 0` and `k = R - 1`;
    - `{ u := 1, s := 4*δ - 1 }` (`u = 1`, `(u + s) % 4 = 0`) drops `k < δ`;
    - `{ u := 3, s := 4*δ - 1 }` (`u = 3`, `(u + s) % 4 = 2`) drops `R - 2*δ ≤ k < R - δ`;
    - all other gates are left unpruned. -/
def pruneCornerOne (R : Nat) (gt : PGate) : List (Nat × Nat) :=
  let δ := gt.delta 4
  if gt.u = 1 ∧ gt.s = 1 then
    (List.range R).filterMap fun k =>
      if 1 ≤ k ∧ k + 1 < R then some (1 + k * 4, 1 + k * 4 + 1) else none
  else if gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0 then
    (List.range R).filterMap fun k =>
      if δ ≤ k ∧ k + δ < R then some (1 + k * 4, 1 + k * 4 + gt.s) else none
  else if gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2 then
    (List.range R).filterMap fun k =>
      if k + 2 * δ < R then some (3 + k * 4, 3 + k * 4 + gt.s) else none
  else
    instantiateOne 4 R gt

/-- Pruned finite instantiation of a 4-column periodic cleanup template list. -/
def pruneCornerNet (R : Nat) (net : List PGate) : List (Nat × Nat) :=
  net.flatMap (pruneCornerOne R)

/-- Exact count of dead comparators removed by `pruneCornerOne` when `R` is large enough. -/
def cornerDeadOne (gt : PGate) : Nat :=
  if gt.u = 1 ∧ gt.s = 1 then 2
  else if (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) then gt.delta 4
  else 0

/-- Sum of `cornerDeadOne` over a periodic template list. -/
def totalCornerDead : List PGate → Nat
  | [] => 0
  | gt :: rest => cornerDeadOne gt + totalCornerDead rest

/-- Semantic validity of `pruneCornerNet` on every 4-column corner profile of skew `d`. -/
def ValidCornerPeriodic (d : Nat) (net : List PGate) : Prop :=
  ∀ R z, IsCornerProfile d R z →
    IsSortedWithZeros (4 * R) (sumRange z 4) (applyCEs (pruneCornerNet R net) (ProfileInit 4 z))

/-- Pruned finite instantiation of `diagClampNet d f4`: keeps the diagonal clamp `(3, 4d - 3)`
    and middle swap `(1, 1)` intact, and prunes the provably dead corner gates in `f4`. -/
def diagClampNetPruned (d R : Nat) (f4 : List PGate) : List (Nat × Nat) :=
  instantiateOne 4 R { u := 3, s := 4 * d - 3 } ++
  instantiateOne 4 R { u := 1, s := 1 } ++
  pruneCornerNet R f4

/-! #### Private Helpers for Row-Stride Lifting & Wire Untouchedness -/

private theorem applyCE_id {a b : Nat} {v : Nat → Bool} (h : v a = true → v b = true) :
    applyCE a b v = v := by
  funext w; unfold applyCE
  cases ha : v a
  · simp only [Bool.false_and, Bool.false_or]
    by_cases h1 : w = a <;> by_cases h2 : w = b <;> simp_all
  · have hb := h ha
    simp only [hb, Bool.and_true, Bool.true_or]
    by_cases h1 : w = a <;> by_cases h2 : w = b <;> simp_all

private theorem applyCEs_untouched (cs : List (Nat × Nat)) (w : Nat) (v : Nat → Bool)
    (h : ∀ p ∈ cs, p.1 ≠ w ∧ p.2 ≠ w) : applyCEs cs v w = v w := by
  induction cs generalizing v with
  | nil => rfl
  | cons p rest ih =>
    have hp := h p (List.mem_cons_self ..)
    rw [applyCEs, ih (applyCE p.1 p.2 v) (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp [applyCE, hp.1.symm, hp.2.symm]

private theorem pruneCornerOne_bounds (R : Nat) (gt : PGate) (hgt : gt.WellFormed 4) :
    ∀ p ∈ pruneCornerOne R gt, p.1 < p.2 ∧ p.2 < 4 * R := by
  intro p hp
  have h1 := hgt.1; have h2 := hgt.2
  unfold pruneCornerOne at hp; dsimp only at hp
  split at hp
  · rcases List.mem_filterMap.mp hp with ⟨k, _, hsome⟩
    split at hsome
    · injection hsome with h; subst h; omega
    · cases hsome
  · split at hp
    · rcases List.mem_filterMap.mp hp with ⟨k, _, hsome⟩
      split at hsome
      · rename_i hc _; injection hsome with h; subst h
        have hlt := (gate_lt_rows_iff 4 R k (by omega) gt).mpr (by omega)
        omega
      · cases hsome
    · split at hp
      · rcases List.mem_filterMap.mp hp with ⟨k, _, hsome⟩
        split at hsome
        · rename_i hc _ _; injection hsome with h; subst h
          have hlt := (gate_lt_rows_iff 4 R k (by omega) gt).mpr (by omega)
          omega
        · cases hsome
      · rw [instantiateOne_eq_map 4 R (by omega)] at hp
        rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        have hk' := List.mem_range.mp hk
        have hlt := (gate_lt_rows_iff 4 R k (by omega) gt).mpr (by omega)
        omega

private theorem pruneCornerNet_bounds (R : Nat) (net : List PGate) (hwf : ∀ gt ∈ net, gt.WellFormed 4) :
    ∀ p ∈ pruneCornerNet R net, p.1 < p.2 ∧ p.2 < 4 * R := by
  intro p hp
  rcases List.mem_flatMap.mp hp with ⟨gt, hgt, hmem⟩
  exact pruneCornerOne_bounds R gt (hwf gt hgt) p hmem

private theorem pruneCornerNet_append (R : Nat) (a b : List PGate) :
    pruneCornerNet R (a ++ b) = pruneCornerNet R a ++ pruneCornerNet R b := by
  unfold pruneCornerNet; exact List.flatMap_append

private theorem pruneCornerOne_length (R : Nat) (gt : PGate)
    (h11 : gt.u = 1 ∧ gt.s = 1 → 2 ≤ R)
    (hdel : (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) → 2 * gt.delta 4 ≤ R)
    (hdel_le : gt.delta 4 ≤ R) :
    (pruneCornerOne R gt).length + cornerDeadOne gt = (instantiateOne 4 R gt).length := by
  rw [instantiateOne_length 4 R (by omega) gt hdel_le]
  unfold pruneCornerOne cornerDeadOne; dsimp only
  split
  · rename_i h
    have hR := h11 h
    have hd : gt.delta 4 = 0 := by unfold PGate.delta; omega
    have heq := range_filterMap_band R 1 (R - 1) (fun k => 1 ≤ k ∧ k + 1 < R)
      (fun k => (1 + k * 4, 1 + k * 4 + 1)) (by omega) (by omega) (fun k _ => by omega)
    rw [heq, List.length_map, List.length_range, hd]; omega
  · split
    · rename_i h1 h
      have h2 := hdel (Or.inl h)
      have heq := range_filterMap_band R (gt.delta 4) (R - gt.delta 4)
        (fun k => gt.delta 4 ≤ k ∧ k + gt.delta 4 < R)
        (fun k => (1 + k * 4, 1 + k * 4 + gt.s)) (by omega) (by omega) (fun k _ => by omega)
      rw [heq, List.length_map, List.length_range]
      have hor : (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) := Or.inl h
      simp only [hor, ↓reduceIte]; omega
    · split
      · rename_i h1 _ h
        have h2 := hdel (Or.inr h)
        have heq := range_filterMap_band R 0 (R - 2 * gt.delta 4)
          (fun k => k + 2 * gt.delta 4 < R)
          (fun k => (3 + k * 4, 3 + k * 4 + gt.s)) (by omega) (by omega) (fun k _ => by omega)
        rw [heq, List.length_map, List.length_range]
        have hor : (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) := Or.inr h
        simp only [hor, ↓reduceIte]; omega
      · rename_i h1 h2 h3
        have hno : ¬ ((gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2)) := by
          rintro (ha | hb); exact h2 ha; exact h3 hb
        simp only [hno, ↓reduceIte, instantiateOne_length 4 R (by omega) gt hdel_le]; omega

/-! #### Row-Stride Composition for `ValidCornerPeriodic` -/

/-- `pruneCornerOne` commutes with `sliceClass` under `liftRowStrideOne 4 d2` for every gate
    other than `{ u := 1, s := 1 }`. -/
private theorem sliceClass_pruneCornerOne_lift (R d2 t : Nat) (hd2 : 0 < d2) (ht : t < d2)
    (gt : PGate) (hgt : gt.WellFormed 4) (hne11 : ¬ (gt.u = 1 ∧ gt.s = 1)) (v : Nat → Bool) :
    sliceClass 4 d2 t (applyCEs (pruneCornerOne R (liftRowStrideOne 4 d2 gt)) v) =
      applyCEs (pruneCornerOne (classRows R d2 t) gt) (sliceClass 4 d2 t v) := by
  let gt' := liftRowStrideOne 4 d2 gt
  have hadd := liftRowStrideOne_add 4 d2 hd2 gt hgt
  have hdel := liftRowStrideOne_delta 4 d2 (by omega) hd2 gt hgt
  have hrem : (gt'.u + gt'.s) % 4 = (gt.u + gt.s) % 4 := by
    rw [hadd, (div_mod_mul_add (by omega : 0 < 4) (Nat.mod_lt _ (by omega))).2]
  have hu : gt'.u = gt.u := rfl
  have hne11' : ¬ (gt'.u = 1 ∧ gt'.s = 1) := by
    rintro ⟨hu1, hs1⟩
    have : gt.delta 4 = 0 := by
      have h0 : (gt'.u + gt'.s) / 4 = 0 := by rw [hu1, hs1]
      change gt'.delta 4 = 0 at h0; rw [hdel] at h0
      exact (Nat.mul_eq_zero.mp h0).resolve_left (by omega)
    have hr : (gt.u + gt.s) % 4 = 2 := by rw [← hrem, hu1, hs1]
    have := Nat.div_add_mod (gt.u + gt.s) 4
    unfold PGate.delta at ‹gt.delta 4 = 0›
    exact hne11 ⟨hu1, by omega⟩
  have ha_dm : ∀ k, (gt.u + k * 4) / 4 = k ∧ (gt.u + k * 4) % 4 = gt.u := fun k => by
    rw [Nat.add_comm]; exact div_mod_mul_add (by omega) hgt.1
  have hb_dm : ∀ k, (gt.u + k * 4 + gt'.s) / 4 = k + d2 * gt.delta 4 ∧
      (gt.u + k * 4 + gt'.s) % 4 = (gt.u + gt.s) % 4 := fun k => by
    have hmul := Nat.add_mul k (d2 * gt.delta 4) 4
    have hadd' : gt.u + gt'.s = d2 * gt.delta 4 * 4 + (gt.u + gt.s) % 4 := hadd
    rw [show gt.u + k * 4 + gt'.s = (k + d2 * gt.delta 4) * 4 + (gt.u + gt.s) % 4 by omega]
    exact div_mod_mul_add (by omega) (Nat.mod_lt _ (by omega))
  have hproj : ∀ k, (projClass 4 d2 (gt.u + k * 4), projClass 4 d2 (gt.u + k * 4 + gt'.s)) =
      (gt.u + (k / d2) * 4, gt.u + (k / d2) * 4 + gt.s) := fun k => by
    ext
    · unfold projClass; rw [(ha_dm k).1, (ha_dm k).2, Nat.add_comm]
    · unfold projClass; rw [(hb_dm k).1, (hb_dm k).2, Nat.add_comm k _, Nat.mul_add_div hd2, Nat.add_mul]
      have := Nat.div_add_mod (gt.u + gt.s) 4; unfold PGate.delta; rw [Nat.mul_comm ((gt.u + gt.s) / 4) 4]; omega
  -- Generic reduction for a predicate `P' k` on `range R` corresponding to `P q` on `range (classRows R d2 t)`
  have hfilter_gen : ∀ (P' P : Nat → Prop) [DecidablePred P'] [DecidablePred P],
      (∀ k, k % d2 = t → (P' k ↔ P (k / d2))) →
      sliceClass 4 d2 t (applyCEs ((List.range R).filterMap fun k =>
        if P' k then some (gt.u + k * 4, gt.u + k * 4 + gt'.s) else none) v) =
      applyCEs ((List.range (classRows R d2 t)).filterMap fun q =>
        if P q then some (gt.u + q * 4, gt.u + q * 4 + gt.s) else none) (sliceClass 4 d2 t v) := by
    intro P' P _ _ hiff
    have hsame : ∀ p ∈ ((List.range R).filterMap fun k =>
        if P' k then some (gt.u + k * 4, gt.u + k * 4 + gt'.s) else none),
        (p.1 / 4) % d2 = (p.2 / 4) % d2 := by
      intro p hp; rcases List.mem_filterMap.mp hp with ⟨k, _, hsome⟩
      split at hsome
      · injection hsome with h; subst h
        rw [(ha_dm k).1, (hb_dm k).1, Nat.add_comm, Nat.mul_add_mod]
      · cases hsome
    rw [sliceClass_applyCEs 4 d2 t (by omega) hd2 ht _ hsame v]; congr 1
    unfold filterClass
    rw [← range_filterMap_mod R d2 t hd2 ht, List.filterMap_filterMap, List.filterMap_filterMap]
    refine filterMap_congr _ _ _ fun k _ => ?_
    by_cases hkt : k % d2 = t
    · by_cases hp : P' k
      · simp only [hp, hkt, (ha_dm k).1, (hiff k hkt).mp hp, ↓reduceIte, Option.bind_some, hproj k]
      · simp only [hp, hkt, show ¬ P (k / d2) by intro hq; exact hp ((hiff k hkt).mpr hq), ↓reduceIte, Option.bind_none, Option.bind_some]
    · by_cases hp : P' k <;> simp [hp, hkt, (ha_dm k).1]
  have hdel' : gt'.delta 4 = d2 * gt.delta 4 := hdel
  have hcond1 : (gt'.u = 1 ∧ (gt'.u + gt'.s) % 4 = 0) ↔ (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) := by rw [hrem, hu]
  have hcond2 : (gt'.u = 3 ∧ (gt'.u + gt'.s) % 4 = 2) ↔ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) := by rw [hrem, hu]
  have hp_lhs : pruneCornerOne R gt' =
      if gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0 then
        (List.range R).filterMap fun k =>
          if d2 * gt.delta 4 ≤ k ∧ k + d2 * gt.delta 4 < R then some (1 + k * 4, 1 + k * 4 + gt'.s) else none
      else if gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2 then
        (List.range R).filterMap fun k =>
          if k + 2 * (d2 * gt.delta 4) < R then some (3 + k * 4, 3 + k * 4 + gt'.s) else none
      else instantiateOne 4 R gt' := by
    change (if gt'.u = 1 ∧ gt'.s = 1 then _
      else if gt'.u = 1 ∧ (gt'.u + gt'.s) % 4 = 0 then
        (List.range R).filterMap fun k =>
          if gt'.delta 4 ≤ k ∧ k + gt'.delta 4 < R then some (1 + k * 4, 1 + k * 4 + gt'.s) else none
      else if gt'.u = 3 ∧ (gt'.u + gt'.s) % 4 = 2 then
        (List.range R).filterMap fun k =>
          if k + 2 * gt'.delta 4 < R then some (3 + k * 4, 3 + k * 4 + gt'.s) else none
      else instantiateOne 4 R gt') = _
    simp only [hne11', hcond1, hcond2, hdel', ↓reduceIte]
  have hp_rhs : pruneCornerOne (classRows R d2 t) gt =
      if gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0 then
        (List.range (classRows R d2 t)).filterMap fun q =>
          if gt.delta 4 ≤ q ∧ q + gt.delta 4 < classRows R d2 t then some (1 + q * 4, 1 + q * 4 + gt.s) else none
      else if gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2 then
        (List.range (classRows R d2 t)).filterMap fun q =>
          if q + 2 * gt.delta 4 < classRows R d2 t then some (3 + q * 4, 3 + q * 4 + gt.s) else none
      else instantiateOne 4 (classRows R d2 t) gt := by
    change (if gt.u = 1 ∧ gt.s = 1 then _ else _) = _
    simp only [hne11, ↓reduceIte]
  change sliceClass 4 d2 t (applyCEs (pruneCornerOne R gt') v) = _
  rw [hp_lhs, hp_rhs]
  by_cases h1 : gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0
  · simp only [eq_true h1, ↓reduceIte]
    have hfg := hfilter_gen (fun k => d2 * gt.delta 4 ≤ k ∧ k + d2 * gt.delta 4 < R)
      (fun q => gt.delta 4 ≤ q ∧ q + gt.delta 4 < classRows R d2 t) fun k hkt => by
      have hdiv := Nat.div_add_mod k d2; rw [Nat.mul_comm d2 (k / d2), hkt] at hdiv
      have h1_iff : d2 * gt.delta 4 ≤ k ↔ gt.delta 4 ≤ k / d2 := by
        constructor
        · intro hle
          have := Nat.div_le_div_right (c := d2) (show gt.delta 4 * d2 ≤ k by rw [Nat.mul_comm]; exact hle)
          rwa [Nat.mul_div_cancel _ hd2] at this
        · intro hle
          have := Nat.mul_le_mul_right d2 hle
          rw [Nat.mul_comm] at this; omega
      have h2_iff : k + d2 * gt.delta 4 < R ↔ k / d2 + gt.delta 4 < classRows R d2 t := by
        rw [← classRows_iff R d2 t (k / d2 + gt.delta 4) hd2 ht, Nat.add_mul, Nat.mul_comm (gt.delta 4) d2]; omega
      exact and_congr h1_iff h2_iff
    rw [h1.1] at hfg; exact hfg
  · simp only [eq_false h1, ↓reduceIte]
    by_cases h2 : gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2
    · simp only [eq_true h2, ↓reduceIte]
      have hfg := hfilter_gen (fun k => k + 2 * (d2 * gt.delta 4) < R)
        (fun q => q + 2 * gt.delta 4 < classRows R d2 t) fun k hkt => by
        have hdiv := Nat.div_add_mod k d2; rw [Nat.mul_comm d2 (k / d2), hkt] at hdiv
        rw [← classRows_iff R d2 t (k / d2 + 2 * gt.delta 4) hd2 ht, Nat.add_mul]
        have : 2 * gt.delta 4 * d2 = 2 * (d2 * gt.delta 4) := by
          rw [Nat.mul_assoc, Nat.mul_comm (gt.delta 4) d2]
        omega
      rw [h2.1] at hfg; exact hfg
    · simp only [eq_false h2, ↓reduceIte]
      unfold instantiateOne
      have heq_lhs : (List.range R).filterMap (fun k =>
          let a := gt'.u + k * 4; let b := a + gt'.s
          if b < 4 * R then some (a, b) else none) =
        (List.range R).filterMap (fun k =>
          if gt.u + k * 4 + gt'.s < 4 * R then some (gt.u + k * 4, gt.u + k * 4 + gt'.s) else none) := by
        simp only [hu]
      rw [heq_lhs]
      exact hfilter_gen (fun k => gt.u + k * 4 + gt'.s < 4 * R)
        (fun q => gt.u + q * 4 + gt.s < 4 * classRows R d2 t) fun k hkt => by
        have hdiv := Nat.div_add_mod k d2; rw [Nat.mul_comm d2 (k / d2), hkt] at hdiv
        have hlt1 : gt.u + k * 4 + gt'.s < 4 * R ↔ d2 * gt.delta 4 + k < R := by
          have := gate_lt_rows_iff 4 R k (by omega) gt'; rwa [hu, hdel] at this
        have hlt2 : gt.u + (k / d2) * 4 + gt.s < 4 * classRows R d2 t ↔ gt.delta 4 + k / d2 < classRows R d2 t :=
          gate_lt_rows_iff 4 (classRows R d2 t) (k / d2) (by omega) gt
        rw [hlt1, hlt2, ← classRows_iff R d2 t (gt.delta 4 + k / d2) hd2 ht, Nat.add_mul, Nat.mul_comm (gt.delta 4) d2]
        omega

private theorem sliceClass_pruneCornerNet_lift (R d2 t : Nat) (hd2 : 0 < d2) (ht : t < d2)
    (net : List PGate) (hwf : ∀ gt ∈ net, gt.WellFormed 4) (hne11 : ∀ gt ∈ net, ¬ (gt.u = 1 ∧ gt.s = 1))
    (v : Nat → Bool) :
    sliceClass 4 d2 t (applyCEs (pruneCornerNet R (liftRowStride 4 d2 net)) v) =
      applyCEs (pruneCornerNet (classRows R d2 t) net) (sliceClass 4 d2 t v) := by
  induction net generalizing v with
  | nil => rfl
  | cons gt rest ih =>
    have hgt := hwf gt (List.mem_cons_self ..)
    have hgt11 := hne11 gt (List.mem_cons_self ..)
    have hrest_wf := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have hrest_11 := fun x hx => hne11 x (List.mem_cons_of_mem _ hx)
    change sliceClass 4 d2 t (applyCEs (pruneCornerOne R (liftRowStrideOne 4 d2 gt) ++
        pruneCornerNet R (liftRowStride 4 d2 rest)) v) =
      applyCEs (pruneCornerOne (classRows R d2 t) gt ++ pruneCornerNet (classRows R d2 t) rest) (sliceClass 4 d2 t v)
    rw [applyCEs_append, applyCEs_append, ih hrest_wf hrest_11,
        sliceClass_pruneCornerOne_lift R d2 t hd2 ht gt hgt hgt11 v]

/-- **Corner-Invariant Preservation under Residue-Class Slicing:**
    Every residue class `t < d2` of a 2-core corner profile is itself a 2-core corner profile. -/
private theorem isCornerProfile_slice (d1 d2 R t : Nat) (hd2 : 0 < d2) (ht : t < d2)
    (z : Nat → Nat) (hz : IsCornerProfile (d1 * d2) R z) :
    IsCornerProfile d1 (classRows R d2 t) (fun c => classRows (z c) d2 t) := by
  obtain ⟨hmono, htop, hbot⟩ := hz
  refine ⟨⟨fun c1 c2 h12 hc2 => Nat.div_le_div_right (by have := hmono.1 c1 c2 h12 hc2; omega),
           fun _ => Nat.div_le_div_right (by have := hmono.2.1 (by omega); omega),
           fun _ => classRows_le_add hd2 ht (by have := hmono.2.2 (by omega); omega)⟩, ?_, ?_⟩
  · -- Top corner: classRows (z 0) d2 t ≤ 2 * classRows (z 1) d2 t + 1
    have h1 := Nat.div_add_mod (z 1 + d2 - 1 - t) d2
    have hm1 := Nat.mod_lt (z 1 + d2 - 1 - t) hd2
    have h0 := Nat.mul_div_le (z 0 + d2 - 1 - t) d2
    unfold classRows
    have hlt : d2 * ((z 0 + d2 - 1 - t) / d2) < d2 * (2 * ((z 1 + d2 - 1 - t) / d2) + 2) := by
      have : d2 * (2 * ((z 1 + d2 - 1 - t) / d2) + 2) = 2 * (d2 * ((z 1 + d2 - 1 - t) / d2)) + 2 * d2 := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm d2 2, Nat.mul_assoc]
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
  · -- Bottom corner: 2 * classRows (z 2) d2 t ≤ classRows R d2 t + classRows (z 3) d2 t + 1
    have hR := Nat.div_add_mod (R + d2 - 1 - t) d2
    have hmR := Nat.mod_lt (R + d2 - 1 - t) hd2
    have h3 := Nat.div_add_mod (z 3 + d2 - 1 - t) d2
    have hm3 := Nat.mod_lt (z 3 + d2 - 1 - t) hd2
    have h2 := Nat.mul_div_le (z 2 + d2 - 1 - t) d2
    unfold classRows
    have hlt : d2 * (2 * ((z 2 + d2 - 1 - t) / d2)) < d2 * ((R + d2 - 1 - t) / d2 + (z 3 + d2 - 1 - t) / d2 + 2) := by
      have h1 : d2 * (2 * ((z 2 + d2 - 1 - t) / d2)) = 2 * (d2 * ((z 2 + d2 - 1 - t) / d2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm d2 2, Nat.mul_assoc]
      have h2' : d2 * ((R + d2 - 1 - t) / d2 + (z 3 + d2 - 1 - t) / d2 + 2) =
          d2 * ((R + d2 - 1 - t) / d2) + d2 * ((z 3 + d2 - 1 - t) / d2) + 2 * d2 := by
        simp [Nat.mul_add, Nat.mul_comm d2 2]
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)

/-- **Corner-Invariant Preservation under Residue-Class Merging:**
    After sorting each of the `d2` residue classes, the reassembled 4-column profile `z'`
    still satisfies `IsCornerProfile d2 R z'`. -/
private theorem isCornerProfile_merge (d1 d2 R : Nat) (hd2 : 0 < d2)
    (z : Nat → Nat) (hz : IsCornerProfile (d1 * d2) R z) :
    let zt : Nat → Nat → Nat := fun t c => classRows (z c) d2 t
    let Zt : Nat → Nat := fun t => sumRange (zt t) 4
    let z' : Nat → Nat := fun c => sumRange (fun t => classRows (Zt t) 4 c) d2
    IsCornerProfile d2 R z' := by
  intro zt Zt z'
  obtain ⟨hmono, htop, hbot⟩ := hz
  have hzt_mono : ∀ t c1 c2, c1 ≤ c2 → c2 < 4 → zt t c2 ≤ zt t c1 := fun t c1 c2 h12 hc2 =>
    Nat.div_le_div_right (by have := hmono.1 c1 c2 h12 hc2; omega)
  have hzt_leR : ∀ t c, c < 4 → zt t c ≤ classRows R d2 t := fun t c hc =>
    Nat.div_le_div_right (by have := Nat.le_trans (hmono.1 0 c (Nat.zero_le c) hc) (hmono.2.1 (by omega)); omega)
  have hZt_le : ∀ t, Zt t ≤ 4 * classRows R d2 t := fun t => by
    have := hzt_leR t 0 (by omega); have := hzt_leR t 1 (by omega)
    have := hzt_leR t 2 (by omega); have := hzt_leR t 3 (by omega)
    simp only [Zt, sumRange]; omega
  refine ⟨⟨fun c1 c2 _ _ => sumRange_mono _ _ d2 fun _ _ => Nat.div_le_div_right (by omega),
           fun _ => by
             have hle := sumRange_mono (fun t => classRows (Zt t) 4 0) (fun t => classRows R d2 t) d2
               fun t _ => classRows_le_of_mul (by omega) (hZt_le t)
             rwa [sumRange_classRows d2 hd2 R] at hle,
           fun _ => by
             have hle := sumRange_le_add_one (fun t => classRows (Zt t) 4 0) (fun t => classRows (Zt t) 4 3) d2
               fun t _ => classRows_le_add (k := 1) (by omega) (by omega) (by omega)
             exact hle⟩, ?_, ?_⟩
  · -- Top corner: z' 0 ≤ 2 * z' 1 + 1
    by_cases hsmall : z 1 < d2
    · have hz0_le : z' 0 ≤ z 0 := by
        have hle := sumRange_mono (fun t => classRows (Zt t) 4 0) (fun t => zt t 0) d2 fun t _ => by
          have := hzt_mono t 0 1 (by omega) (by omega); have := hzt_mono t 0 2 (by omega) (by omega)
          have := hzt_mono t 0 3 (by omega) (by omega)
          exact classRows_le_of_mul (by omega) (by simp only [Zt, sumRange]; omega)
        rwa [sumRange_classRows d2 hd2 (z 0)] at hle
      have hz1_ge : z 1 ≤ z' 1 := by
        rw [← sumRange_classRows d2 hd2 (z 1)]
        refine sumRange_mono (fun t => zt t 1) (fun t => classRows (Zt t) 4 1) d2 fun t ht => ?_
        have hle1 : zt t 1 ≤ 1 := by
          unfold zt classRows; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
        by_cases h0 : zt t 1 = 0
        · omega
        · have hge1 : 1 ≤ zt t 0 := Nat.le_trans (by omega) (hzt_mono t 0 1 (by omega) (by omega))
          have hZ2 : 2 ≤ Zt t := by simp only [Zt, sumRange]; omega
          have hcr : 1 ≤ classRows (Zt t) 4 1 := by unfold classRows; omega
          omega
      omega
    · have hpt : ∀ t, t < d2 → classRows (Zt t) 4 0 ≤ 2 * classRows (Zt t) 4 1 := by
        intro t ht
        have h1 : 1 ≤ zt t 1 := by
          have := (classRows_iff (z 1) d2 t 0 hd2 ht).mp (by omega); exact this
        have h0 : 1 ≤ zt t 0 := Nat.le_trans h1 (hzt_mono t 0 1 (by omega) (by omega))
        have hZ2 : 2 ≤ Zt t := by simp only [Zt, sumRange]; omega
        unfold classRows; omega
      have hsum := sumRange_mono (fun t => classRows (Zt t) 4 0) (fun t => 2 * classRows (Zt t) 4 1) d2 hpt
      have h2 : sumRange (fun t => 2 * classRows (Zt t) 4 1) d2 = 2 * z' 1 := by
        have hadd := sumRange_add (fun t => classRows (Zt t) 4 1) (fun t => classRows (Zt t) 4 1) d2
        have hcongr : sumRange (fun t => 2 * classRows (Zt t) 4 1) d2 =
            sumRange (fun t => classRows (Zt t) 4 1 + classRows (Zt t) 4 1) d2 :=
          sumRange_congr fun _ _ => by omega
        rw [hcongr, hadd]; dsimp only [z']; omega
      change z' 0 ≤ 2 * z' 1 + 1
      have hsum' : z' 0 ≤ sumRange (fun t => 2 * classRows (Zt t) 4 1) d2 := hsum
      omega
  · -- Bottom corner: 2 * z' 2 ≤ R + z' 3 + 1
    by_cases hsmall : R - z 2 < d2
    · have hz3_ge : z 3 ≤ z' 3 := by
        rw [← sumRange_classRows d2 hd2 (z 3)]
        refine sumRange_mono (fun t => zt t 3) (fun t => classRows (Zt t) 4 3) d2 fun t _ => ?_
        have := hzt_mono t 0 3 (by omega) (by omega); have := hzt_mono t 1 3 (by omega) (by omega)
        have := hzt_mono t 2 3 (by omega) (by omega)
        unfold classRows; simp only [Zt, sumRange]; omega
      have hz2_le : z' 2 ≤ z 2 := by
        rw [← sumRange_classRows d2 hd2 (z 2)]
        refine sumRange_mono (fun t => classRows (Zt t) 4 2) (fun t => zt t 2) d2 fun t ht => ?_
        have hleR := hzt_leR t 2 (by omega)
        have hgap : classRows R d2 t ≤ zt t 2 + 1 :=
          classRows_le_add (k := 1) hd2 ht (x := R) (y := z 2) (t1 := t) (t2 := t) (by omega)
        by_cases heq : zt t 2 = classRows R d2 t
        · have hZ := hZt_le t; rw [← heq] at hZ; unfold classRows; omega
        · have hlt2 : zt t 2 + 1 = classRows R d2 t := by omega
          have hle3 : zt t 3 ≤ zt t 2 := hzt_mono t 2 3 (by omega) (by omega)
          have hle0 := hzt_leR t 0 (by omega); have hle1 := hzt_leR t 1 (by omega)
          have hZhi : Zt t ≤ 4 * zt t 2 + 2 := by simp only [Zt, sumRange]; omega
          unfold classRows; omega
      omega
    · have hpt : ∀ t, t < d2 → 2 * classRows (Zt t) 4 2 ≤ classRows R d2 t + classRows (Zt t) 4 3 := by
        intro t ht
        have h2_lt : zt t 2 < classRows R d2 t := by
          have hlt_sub : zt t 2 * d2 + t < R := by
            have := Nat.mul_div_le (z 2 + d2 - 1 - t) d2
            unfold zt classRows at *
            rw [Nat.mul_comm] at this; omega
          exact (classRows_iff R d2 t (zt t 2) hd2 ht).mp hlt_sub
        have h3_lt : zt t 3 < classRows R d2 t := Nat.lt_of_le_of_lt (hzt_mono t 2 3 (by omega) (by omega)) h2_lt
        have hle0 := hzt_leR t 0 (by omega); have hle1 := hzt_leR t 1 (by omega)
        have hZhi : Zt t + 2 ≤ 4 * classRows R d2 t := by simp only [Zt, sumRange]; omega
        have hdiv : ∀ (S Rt : Nat), S + 2 ≤ 4 * Rt → 2 * ((S + 1) / 4) ≤ Rt + S / 4 := fun _ _ _ => by omega
        exact hdiv (Zt t) (classRows R d2 t) hZhi
      have hsum := sumRange_mono (fun t => 2 * classRows (Zt t) 4 2)
        (fun t => classRows R d2 t + classRows (Zt t) 4 3) d2 hpt
      have h2 : sumRange (fun t => 2 * classRows (Zt t) 4 2) d2 = 2 * z' 2 := by
        have hadd := sumRange_add (fun t => classRows (Zt t) 4 2) (fun t => classRows (Zt t) 4 2) d2
        have hcongr : sumRange (fun t => 2 * classRows (Zt t) 4 2) d2 =
            sumRange (fun t => classRows (Zt t) 4 2 + classRows (Zt t) 4 2) d2 :=
          sumRange_congr fun _ _ => by omega
        rw [hcongr, hadd]; dsimp only [z']; omega
      rw [h2, sumRange_add, sumRange_classRows d2 hd2 R] at hsum
      change 2 * z' 2 ≤ R + z' 3 + 1
      have hsum' : 2 * z' 2 ≤ R + z' 3 := hsum
      omega

/-- **Row-Stride Composition Theorem for Corner-Pruned Periodic Networks:** -/
theorem rowStrideCompose_corner_valid (d1 d2 : Nat) (hd2 : 0 < d2)
    (n1 n2 : List PGate)
    (hwf1 : ∀ gt ∈ n1, gt.WellFormed 4) (hwf2 : ∀ gt ∈ n2, gt.WellFormed 4)
    (hne11 : ∀ gt ∈ n1, ¬ (gt.u = 1 ∧ gt.s = 1))
    (h1 : ValidCornerPeriodic d1 n1) (h2 : ValidCornerPeriodic d2 n2) :
    ValidCornerPeriodic (d1 * d2) (liftRowStride 4 d2 n1 ++ n2) := by
  intro R z hz
  rw [pruneCornerNet_append, applyCEs_append]
  let v1 := applyCEs (pruneCornerNet R (liftRowStride 4 d2 n1)) (ProfileInit 4 z)
  let zt : Nat → Nat → Nat := fun t c => classRows (z c) d2 t
  let Zt : Nat → Nat := fun t => sumRange (zt t) 4
  let z' : Nat → Nat := fun c => sumRange (fun t => classRows (Zt t) 4 c) d2
  have hclass_sorted : ∀ t, t < d2 → IsSortedWithZeros (4 * classRows R d2 t) (Zt t) (sliceClass 4 d2 t v1) := by
    intro t ht; dsimp only [v1]
    rw [sliceClass_pruneCornerNet_lift R d2 t hd2 ht n1 hwf1 hne11]
    have hinit : sliceClass 4 d2 t (ProfileInit 4 z) = ProfileInit 4 (zt t) := by
      funext w; unfold sliceClass ProfileInit
      rw [(embedClass_div_mod 4 d2 t w (by omega)).1, (embedClass_div_mod 4 d2 t w (by omega)).2]
      have := classRows_iff (z (w % 4)) d2 t (w / 4) hd2 ht
      exact decide_eq_decide.mpr (by dsimp only [zt]; omega)
    rw [hinit]
    exact h1 (classRows R d2 t) (zt t) (isCornerProfile_slice d1 d2 R t hd2 ht z hz)
  have hZt_mono : ∀ t1 t2, t1 ≤ t2 → t2 < d2 → Zt t2 ≤ Zt t1 := fun t1 t2 _ _ =>
    sumRange_mono _ _ 4 fun _ _ => Nat.div_le_div_right (by omega)
  have hZt_span : ∀ t1 t2, t1 ≤ t2 → t2 < d2 → Zt t1 ≤ Zt t2 + 4 := fun t1 t2 _ ht2 =>
    sumRange_le_add_one (zt t1) (zt t2) 4 fun _ _ => classRows_le_add (k := 1) hd2 ht2 (by omega)
  have hv1_eq : ∀ w, w < 4 * R → v1 w = ProfileInit 4 z' w := by
    intro w hw; let r := w / 4; let c := w % 4; let q := r / d2; let t := r % d2
    have hc : c < 4 := Nat.mod_lt w (by omega); have ht : t < d2 := Nat.mod_lt r hd2
    have hr_lt : r < R := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4)).mpr (by rw [Nat.mul_comm]; exact hw)
    have hr_eq : r = q * d2 + t := by have := (Nat.div_add_mod r d2).symm; rw [Nat.mul_comm] at this; exact this
    have hidx_lt : q * 4 + c < 4 * classRows R d2 t := by
      have := Nat.mul_le_mul_left 4 ((classRows_iff R d2 t q hd2 ht).mp (by omega))
      rw [Nat.mul_succ, Nat.mul_comm 4 q] at this; omega
    have hv1w : v1 w = decide (Zt t ≤ q * 4 + c) := by
      rw [← embedClass_projClass 4 d2 t w (by omega) rfl]; exact (hclass_sorted t ht).2 _ hidx_lt
    rw [hv1w]; unfold ProfileInit; let f : Nat → Nat := fun s => classRows (Zt s) 4 c
    have hkey := staircase_iff d2 q t f ht
      (fun s1 s2 h12 hs2 => Nat.div_le_div_right (by have := hZt_mono s1 s2 h12 hs2; omega))
      (fun s1 s2 h12 hs2 => classRows_le_add (k := 1) (by omega) hc (by have := hZt_span s1 s2 h12 hs2; omega))
    have hcr : q * 4 + c < Zt t ↔ q < f t := classRows_iff (Zt t) 4 c q (by omega) hc
    change decide (Zt t ≤ q * 4 + c) = decide (sumRange f d2 ≤ r)
    exact decide_eq_decide.mpr (by rw [hr_eq]; omega)
  have hz'_sum : sumRange z' 4 = sumRange z 4 := by
    unfold z'; rw [sumRange_swap, sumRange_congr fun t _ => sumRange_classRows 4 (by omega) (Zt t)]
    dsimp only [Zt, zt]; rw [sumRange_swap, sumRange_congr fun c _ => sumRange_classRows d2 hd2 (z c)]
  have hfinal := h2 R z' (isCornerProfile_merge d1 d2 R hd2 z hz)
  rw [hz'_sum] at hfinal
  refine ⟨hfinal.1, fun w hw => ?_⟩
  rw [applyCEs_congr (4 * R) (pruneCornerNet R n2) v1 (ProfileInit 4 z')
    (fun p hp => by have := pruneCornerNet_bounds R n2 hwf2 p hp; exact ⟨by omega, this.2⟩) hv1_eq w hw]
  exact hfinal.2 w hw

/-! #### Base Cases: `f4_4` and `f4_2` Corner-Pruned Soundness -/

private theorem range_succ_eq_zero_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (1 + ·) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
      _ = (0 :: (List.range k).map (1 + ·)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (1 + ·) ++ [1 + k]) := by simp [Nat.add_comm]
      _ = 0 :: (List.range (k + 1)).map (1 + ·) := by rw [List.range_succ, List.map_append]; rfl

private theorem applyCEs_untouched_inst (R : Nat) (gt : PGate) (w : Nat) (v : Nat → Bool)
    (h : ∀ k, k < R - gt.delta 4 → gt.u + k * 4 ≠ w ∧ gt.u + k * 4 + gt.s ≠ w) :
    applyCEs (instantiateOne 4 R gt) v w = v w :=
  applyCEs_untouched _ w v fun p hp => by
    rw [instantiateOne_eq_map 4 R (by omega)] at hp
    rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
    exact h k (List.mem_range.mp hk)

theorem f4_4_corner_valid : ValidCornerPeriodic 4 f4_4 := by
  intro R z ⟨hmono, htop, hbot⟩
  rw [show applyCEs (pruneCornerNet R f4_4) (ProfileInit 4 z) = applyCEs (instantiate 4 R f4_4) (ProfileInit 4 z) from ?_]
  · exact f4_4_valid R z hmono
  let g0 : PGate := { u := 2, s := 6 }; let g1 : PGate := { u := 3, s := 6 }
  let g2 : PGate := { u := 1, s := 3 }; let g3 : PGate := { u := 3, s := 3 }
  let tail : List PGate := [{ u := 3, s := 5 }, { u := 2, s := 2 }, { u := 3, s := 2 }, { u := 3, s := 1 }]
  have hno : ∀ gt ∈ ([g0, g1] ++ tail), pruneCornerOne R gt = instantiateOne 4 R gt := by
    intro gt hgt; simp only [g0, g1, tail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold pruneCornerOne; simp)
  have htail : pruneCornerNet R tail = instantiate 4 R tail := by
    simp only [pruneCornerNet, instantiate, tail, List.flatMap_cons, List.flatMap_nil]
    rw [hno _ (by simp [tail]), hno _ (by simp [tail]), hno _ (by simp [tail]), hno _ (by simp [tail])]
  have hp_eq : pruneCornerNet R f4_4 =
      instantiateOne 4 R g0 ++ instantiateOne 4 R g1 ++ pruneCornerOne R g2 ++ pruneCornerOne R g3 ++ instantiate 4 R tail := by
    change pruneCornerOne R g0 ++ (pruneCornerOne R g1 ++ (pruneCornerOne R g2 ++ (pruneCornerOne R g3 ++ pruneCornerNet R tail))) = _
    rw [hno g0 (by simp), hno g1 (by simp), htail]; simp [List.append_assoc]
  have hi_eq : instantiate 4 R f4_4 =
      instantiateOne 4 R g0 ++ instantiateOne 4 R g1 ++ instantiateOne 4 R g2 ++ instantiateOne 4 R g3 ++ instantiate 4 R tail := by
    simp only [f4_4, instantiate, List.flatMap_cons, List.append_assoc]; rfl
  rw [hp_eq, hi_eq]; simp only [applyCEs_append]; congr 1
  let v0 := ProfileInit 4 z
  let v1 := applyCEs (instantiateOne 4 R g1) (applyCEs (instantiateOne 4 R g0) v0)
  have hd2 : g2.delta 4 = 1 := by decide
  have hd3 : g3.delta 4 = 1 := by decide
  have hp2_def : pruneCornerOne R g2 =
      (List.range R).filterMap fun k => if 1 ≤ k ∧ k + 1 < R then some (1 + k * 4, 1 + k * 4 + 3) else none := by
    unfold pruneCornerOne; simp [g2, hd2]
  have hp3_def : pruneCornerOne R g3 =
      (List.range R).filterMap fun k => if k + 2 * 1 < R then some (3 + k * 4, 3 + k * 4 + 3) else none := by
    unfold pruneCornerOne; simp [g3, hd3]
  by_cases hR : R < 2
  · have hp2 : pruneCornerOne R g2 = [] := by
      rw [hp2_def, range_filterMap_band R 0 0 _ _ (Nat.le_refl 0) (by omega) (fun _ _ => by omega)]; rfl
    have hp3 : pruneCornerOne R g3 = [] := by
      rw [hp3_def, range_filterMap_band R 0 0 _ _ (Nat.le_refl 0) (by omega) (fun _ _ => by omega)]; rfl
    have hi2 : instantiateOne 4 R g2 = [] := by rw [instantiateOne_eq_map 4 R (by omega), hd2, show R - 1 = 0 by omega]; rfl
    have hi3 : instantiateOne 4 R g3 = [] := by rw [instantiateOne_eq_map 4 R (by omega), hd3, show R - 1 = 0 by omega]; rfl
    rw [hp2, hp3, hi2, hi3]
  · have hi2 : instantiateOne 4 R g2 = (1, 4) :: pruneCornerOne R g2 := by
      rw [instantiateOne_eq_map 4 R (by omega), hd2, hp2_def,
          range_filterMap_band R 1 (R - 1) _ _ (by omega) (by omega) (fun _ _ => by omega),
          show R - 1 = (R - 1 - 1) + 1 by omega, range_succ_eq_zero_cons, List.map_cons, List.map_map]; rfl
    have hstep2 : applyCEs (pruneCornerOne R g2) v1 = applyCEs (instantiateOne 4 R g2) v1 := by
      rw [hi2, applyCEs]
      have hu : ∀ w, (w = 1 ∨ w = 4) → v1 w = v0 w := fun w hw => by
        dsimp only [v1]
        rw [applyCEs_untouched_inst R g1 w _ fun k _ => by dsimp only [g1]; rcases hw with rfl | rfl <;> omega,
            applyCEs_untouched_inst R g0 w _ fun k _ => by dsimp only [g0]; rcases hw with rfl | rfl <;> omega]
      rw [applyCE_id fun h => by
        rw [hu 1 (Or.inl rfl)] at h; rw [hu 4 (Or.inr rfl)]
        simp only [v0, ProfileInit, decide_eq_true_eq] at h ⊢
        rw [show (1 : Nat) % 4 = 1 by decide, show (1 : Nat) / 4 = 0 by decide] at h
        rw [show (4 : Nat) % 4 = 0 by decide, show (4 : Nat) / 4 = 1 by decide]; omega]
    rw [hstep2]
    let v2 := applyCEs (instantiateOne 4 R g2) v1
    let a := 3 + (R - 2) * 4; let b := a + 3
    have hi3 : instantiateOne 4 R g3 = pruneCornerOne R g3 ++ [(a, b)] := by
      rw [instantiateOne_eq_map 4 R (by omega), hd3, hp3_def,
          range_filterMap_band R 0 (R - 2) _ _ (by omega) (by omega) (fun _ _ => by omega),
          show R - 1 = (R - 2) + 1 by omega, List.range_succ, List.map_append]
      simp only [Nat.sub_zero, Nat.zero_add, List.map_cons, List.map_nil, g3, a, b]
    rw [hi3, applyCEs_append, applyCEs, applyCEs]
    let v3 := applyCEs (pruneCornerOne R g3) v2
    have hu3 : ∀ w, (w = a ∨ w = b) → v3 w = v0 w := fun w hw => by
      dsimp only [v3, v2, v1]
      rw [applyCEs_untouched _ w _ (fun p hp => by
            rw [hp3_def] at hp; rcases List.mem_filterMap.mp hp with ⟨k, _, hs⟩
            split at hs
            · injection hs with h; subst h; rcases hw with rfl | rfl <;> omega
            · cases hs),
          applyCEs_untouched_inst R g2 w _ (fun k _ => by dsimp only [g2]; rcases hw with rfl | rfl <;> omega),
          applyCEs_untouched_inst R g1 w _ (fun k hk => by
            have : g1.delta 4 = 2 := by decide
            rw [this] at hk; dsimp only [g1]; rcases hw with rfl | rfl <;> omega),
          applyCEs_untouched_inst R g0 w _ (fun k hk => by
            have : g0.delta 4 = 2 := by decide
            rw [this] at hk; dsimp only [g0]; rcases hw with rfl | rfl <;> omega)]
    change v3 = applyCE a b v3
    exact (applyCE_id fun h => by
      rw [hu3 a (Or.inl rfl)] at h; rw [hu3 b (Or.inr rfl)]
      simp only [v0, ProfileInit, decide_eq_true_eq] at h ⊢
      have := Nat.le_trans (hmono.1 0 2 (by omega) (by omega)) (hmono.2.1 (by omega))
      rw [show a % 4 = 3 by omega, show a / 4 = R - 2 by omega] at h
      rw [show b % 4 = 2 by omega, show b / 4 = R - 1 by omega]; omega).symm

theorem f4_2_corner_valid : ValidCornerPeriodic 2 f4_2 := by
  intro R z ⟨hmono, htop, hbot⟩
  rw [show applyCEs (pruneCornerNet R f4_2) (ProfileInit 4 z) = applyCEs (instantiate 4 R f4_2) (ProfileInit 4 z) from ?_]
  · exact f4_2_valid R z hmono
  let g0 : PGate := { u := 2, s := 2 }; let g1 : PGate := { u := 3, s := 2 }
  let g2 : PGate := { u := 1, s := 1 }; let g3 : PGate := { u := 3, s := 1 }
  have hno : ∀ gt ∈ [g0, g1, g3], pruneCornerOne R gt = instantiateOne 4 R gt := by
    intro gt hgt; simp only [g0, g1, g3, List.mem_cons, List.not_mem_nil, or_false] at hgt
    rcases hgt with rfl | rfl | rfl <;> (unfold pruneCornerOne; simp)
  have hp_eq : pruneCornerNet R f4_2 =
      instantiateOne 4 R g0 ++ instantiateOne 4 R g1 ++ pruneCornerOne R g2 ++ instantiateOne 4 R g3 := by
    change pruneCornerOne R g0 ++ (pruneCornerOne R g1 ++ (pruneCornerOne R g2 ++ (pruneCornerOne R g3 ++ []))) = _
    rw [hno g0 (by simp), hno g1 (by simp), hno g3 (by simp)]; simp [List.append_assoc]
  have hi_eq : instantiate 4 R f4_2 =
      instantiateOne 4 R g0 ++ instantiateOne 4 R g1 ++ instantiateOne 4 R g2 ++ instantiateOne 4 R g3 := by
    change instantiateOne 4 R g0 ++ (instantiateOne 4 R g1 ++ (instantiateOne 4 R g2 ++ (instantiateOne 4 R g3 ++ []))) = _
    simp [List.append_assoc]
  rw [hp_eq, hi_eq]; simp only [applyCEs_append]; congr 1
  let v0 := ProfileInit 4 z
  let v1 := applyCEs (instantiateOne 4 R g1) (applyCEs (instantiateOne 4 R g0) v0)
  by_cases hR0 : R = 0
  · subst hR0; rfl
  · by_cases hR1 : R = 1
    · subst hR1
      change v0 = applyCE 1 2 v0
      exact (applyCE_id fun h => by
        simp only [v0, ProfileInit, decide_eq_true_eq] at h ⊢
        rw [show (1 : Nat) % 4 = 1 by decide, show (1 : Nat) / 4 = 0 by decide] at h
        rw [show (2 : Nat) % 4 = 2 by decide, show (2 : Nat) / 4 = 0 by decide]
        have := hmono.1 1 2 (by omega) (by omega); omega).symm
    · let aL := 1 + (R - 1) * 4; let bL := aL + 1
      have hp2_def : pruneCornerOne R g2 =
          (List.range R).filterMap fun k => if 1 ≤ k ∧ k + 1 < R then some (1 + k * 4, 1 + k * 4 + 1) else none := by
        unfold pruneCornerOne; simp [g2]
      have hi2 : instantiateOne 4 R g2 = (1, 2) :: pruneCornerOne R g2 ++ [(aL, bL)] := by
        rw [instantiateOne_eq_map 4 R (by omega), show g2.delta 4 = 0 by decide, Nat.sub_zero, hp2_def,
            range_filterMap_band R 1 (R - 1) _ _ (by omega) (by omega) (fun _ _ => by omega)]
        rw [show List.range R = 0 :: (List.range (R - 1 - 1)).map (1 + ·) ++ [R - 1] from by
          rw [show R = (R - 1) + 1 by omega, List.range_succ,
              show R - 1 = (R - 1 - 1) + 1 by omega, range_succ_eq_zero_cons]; rfl,
            List.map_append, List.map_cons, List.map_map]; rfl
      rw [hi2, List.cons_append, applyCEs, applyCEs_append, applyCEs, applyCEs]
      have hv1_1 : v1 1 = v0 1 := by
        dsimp only [v1]
        rw [applyCEs_untouched_inst R g1 1 _ fun _ _ => by dsimp only [g1]; omega,
            applyCEs_untouched_inst R g0 1 _ fun _ _ => by dsimp only [g0]; omega]
      have hv1_2 : v1 2 = (v0 2 && v0 4) := by
        dsimp only [v1]
        rw [applyCEs_untouched_inst R g1 2 _ fun _ _ => by dsimp only [g1]; omega,
            show instantiateOne 4 R g0 = (2, 4) :: (List.range (R - 2)).map fun j => (2 + (1 + j) * 4, 2 + (1 + j) * 4 + 2) from by
              rw [instantiateOne_eq_map 4 R (by omega), show g0.delta 4 = 1 by decide,
                  show R - 1 = (R - 2) + 1 by omega, range_succ_eq_zero_cons, List.map_cons, List.map_map]; rfl,
            applyCEs, applyCEs_untouched _ 2 _ fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; omega]
        simp [applyCE]
      have hid1 : applyCE 1 2 v1 = v1 := applyCE_id fun h => by
        rw [hv1_1] at h; rw [hv1_2]
        simp only [v0, ProfileInit, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
        rw [show (1 : Nat) % 4 = 1 by decide, show (1 : Nat) / 4 = 0 by decide] at h
        rw [show (2 : Nat) % 4 = 2 by decide, show (2 : Nat) / 4 = 0 by decide,
            show (4 : Nat) % 4 = 0 by decide, show (4 : Nat) / 4 = 1 by decide]
        have := hmono.1 1 2 (by omega) (by omega); omega
      rw [hid1]
      let v2 := applyCEs (pruneCornerOne R g2) v1
      have hnot_p2 : ∀ w, (w = aL ∨ w = bL) → ∀ p ∈ pruneCornerOne R g2, p.1 ≠ w ∧ p.2 ≠ w := fun w hw p hp => by
        rw [hp2_def] at hp; rcases List.mem_filterMap.mp hp with ⟨k, _, hs⟩
        split at hs
        · injection hs with h; subst h; rcases hw with rfl | rfl <;> omega
        · cases hs
      have hv2_bL : v2 bL = v0 bL := by
        dsimp only [v2, v1]
        rw [applyCEs_untouched _ bL _ (hnot_p2 bL (Or.inr rfl)),
            applyCEs_untouched_inst R g1 bL _ (fun _ _ => by dsimp only [g1]; omega),
            applyCEs_untouched_inst R g0 bL _ (fun k hk => by
              have : g0.delta 4 = 1 := by decide
              rw [this] at hk; dsimp only [g0]; omega)]
      have hv2_aL : v2 aL = (v0 (3 + (R - 2) * 4) || v0 aL) := by
        dsimp only [v2, v1]
        rw [applyCEs_untouched _ aL _ (hnot_p2 aL (Or.inl rfl)),
            show instantiateOne 4 R g1 = ((List.range (R - 2)).map fun k => (3 + k * 4, 3 + k * 4 + 2)) ++ [(3 + (R - 2) * 4, aL)] from by
              rw [instantiateOne_eq_map 4 R (by omega), show g1.delta 4 = 1 by decide,
                  show R - 1 = (R - 2) + 1 by omega, List.range_succ, List.map_append]; simp [g1, aL]; omega,
            applyCEs_append, applyCEs, applyCEs]
        simp only [applyCE, show aL ≠ 3 + (R - 2) * 4 by omega, ↓reduceIte]
        have hu0 : ∀ w, (w = 3 + (R - 2) * 4 ∨ w = aL) →
            applyCEs ((List.range (R - 2)).map fun k => (3 + k * 4, 3 + k * 4 + 2)) (applyCEs (instantiateOne 4 R g0) v0) w = v0 w := fun w hw => by
          rw [applyCEs_untouched _ w _ (fun p hp => by rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩; have := List.mem_range.mp hk; rcases hw with rfl | rfl <;> omega),
              applyCEs_untouched_inst R g0 w _ (fun _ _ => by dsimp only [g0]; rcases hw with rfl | rfl <;> omega)]
        rw [hu0 _ (Or.inl rfl), hu0 _ (Or.inr rfl)]
      change v2 = applyCE aL bL v2
      exact (applyCE_id fun h => by
        rw [hv2_aL] at h; rw [hv2_bL]
        simp only [v0, ProfileInit, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
        rw [show (3 + (R - 2) * 4) % 4 = 3 by omega, show (3 + (R - 2) * 4) / 4 = R - 2 by omega,
            show aL % 4 = 1 by omega, show aL / 4 = R - 1 by omega] at h
        rw [show bL % 4 = 2 by omega, show bL / 4 = R - 1 by omega]
        have := hmono.1 1 2 (by omega) (by omega)
        have := Nat.le_trans (hmono.1 0 1 (by omega) (by omega)) (hmono.2.1 (by omega))
        have := Nat.le_trans (hmono.1 0 2 (by omega) (by omega)) (hmono.2.1 (by omega))
        rcases h with h3' | h1' <;> omega).symm

/-! #### Infinite Families `promotedF4Pow4` & `promotedF4Odd` Corner-Pruned Soundness -/

private theorem f4_4_ne11 : ∀ gt ∈ f4_4, ¬ (gt.u = 1 ∧ gt.s = 1) := by
  intro gt hgt; simp only [f4_4, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem liftRowStride_ne11 (mult : Nat) (hm : 1 ≤ mult) (net : List PGate)
    (hwf : ∀ gt ∈ net, gt.WellFormed 4) (hne : ∀ gt ∈ net, ¬ (gt.u = 1 ∧ gt.s = 1)) :
    ∀ gt ∈ liftRowStride 4 mult net, ¬ (gt.u = 1 ∧ gt.s = 1) := by
  intro gt hgt
  rcases List.mem_map.mp hgt with ⟨x, hx, rfl⟩
  rintro ⟨hu1, hs1⟩
  have hxwf := hwf x hx
  have hadd := liftRowStrideOne_add 4 mult hm x hxwf
  have hdel := liftRowStrideOne_delta 4 mult (by omega) hm x hxwf
  have h0 : (liftRowStrideOne 4 mult x).delta 4 = 0 := by unfold PGate.delta; omega
  rw [hdel] at h0
  have hx0 : x.delta 4 = 0 := (Nat.mul_eq_zero.mp h0).resolve_left (by omega)
  have hr : (x.u + x.s) % 4 = 2 := by
    have := (div_mod_mul_add (q := mult * x.delta 4) (by omega : 0 < 4) (Nat.mod_lt (x.u + x.s) (by omega))).2
    rw [← hadd, hu1, hs1] at this; exact this.symm
  have := Nat.div_add_mod (x.u + x.s) 4; unfold PGate.delta at hx0
  have hxu : x.u = 1 := hu1
  exact hne x hx ⟨hxu, by omega⟩

private theorem promotedF4Pow4_ne11 (m : Nat) : ∀ gt ∈ promotedF4Pow4 m, ¬ (gt.u = 1 ∧ gt.s = 1) := by
  induction m with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro gt hgt; rcases List.mem_append.mp hgt with h1 | h2
    · exact liftRowStride_ne11 4 (by omega) _ (promotedF4Pow4_wf k) ih gt h1
    · exact f4_4_ne11 gt h2

theorem promotedF4Pow4_corner_valid (m : Nat) : ValidCornerPeriodic (4 ^ m) (promotedF4Pow4 m) := by
  induction m with
  | zero =>
    intro R z hz
    exact empty_valid_d1 4 (by omega) R z hz.1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact rowStrideCompose_corner_valid (4 ^ k) 4 (by omega)
      (promotedF4Pow4 k) f4_4 (promotedF4Pow4_wf k) f4_4_wf (promotedF4Pow4_ne11 k) ih f4_4_corner_valid

theorem promotedF4Odd_corner_valid (m : Nat) : ValidCornerPeriodic (4 ^ m * 2) (promotedF4Odd m) :=
  rowStrideCompose_corner_valid (4 ^ m) 2 (by omega)
    (promotedF4Pow4 m) f4_2 (promotedF4Pow4_wf m) f4_2_wf (promotedF4Pow4_ne11 m)
    (promotedF4Pow4_corner_valid m) f4_2_corner_valid

/-! #### Pruned `diagClampNet` Soundness on All 2-Core Profiles & All `2d × 2d` Young Diagrams -/

/-- **Pruned Diagonal-Clamp Soundness on All 2-Core Corner Profiles:**
    For ANY `d ≥ 1`, ANY `R`, ANY corner-valid `f4`, and ANY 4-quarter Young profile `z`
    satisfying the 2-core linear corner inequalities `z 0 ≤ z 1 + z 2 + 1` and
    `z 1 + z 2 ≤ R + z 3 + 1`, `diagClampNetPruned d R f4` sorts all `4 * R` wires. -/
theorem diagClampNetPruned_sorts_corner (d R : Nat) (hd : 0 < d) (f4 : List PGate)
    (hwf : ∀ gt ∈ f4, gt.WellFormed 4) (hf4 : ValidCornerPeriodic d f4)
    (z : Nat → Nat) (hz : IsYoung4Profile d R z)
    (hc1 : z 0 ≤ z 1 + z 2 + 1) (hc2 : z 1 + z 2 ≤ R + z 3 + 1) :
    IsSortedWithZeros (4 * R) (sumRange z 4)
      (applyCEs (diagClampNetPruned d R f4) (ProfileInit 4 z)) := by
  let z' : Nat → Nat := fun c => if c = 0 then min (z 0) (z 3 + d) else if c = 3 then max (z 3) (z 0 - d) else z c
  let z'' : Nat → Nat := fun c => if c = 1 then max (z' 1) (z' 2) else if c = 2 then min (z' 1) (z' 2) else z' c
  have h1 : ∀ w, w < 4 * R →
      applyCEs (instantiateOne 4 R { u := 3, s := 4 * d - 3 }) (ProfileInit 4 z) w = ProfileInit 4 z' w :=
    applyPGate_diagClamp_profile d R hd z hz
  have h2_swap : ∀ w, w < 4 * R →
      applyCEs (instantiateOne 4 R { u := 1, s := 1 }) (ProfileInit 4 z') w = ProfileInit 4 z'' w :=
    applyPGate_swap12_profile R z'
  have h2 : ∀ w, w < 4 * R →
      applyCEs (instantiateOne 4 R { u := 1, s := 1 })
        (applyCEs (instantiateOne 4 R { u := 3, s := 4 * d - 3 }) (ProfileInit 4 z)) w = ProfileInit 4 z'' w := fun w hw =>
    (applyCEs_congr (4 * R) (instantiateOne 4 R { u := 1, s := 1 }) _ _ (fun p hp => by
      rw [instantiateOne_eq_map 4 R (by omega), show ({ u := 1, s := 1 } : PGate).delta 4 = 0 by decide] at hp
      rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩; have := List.mem_range.mp hk; dsimp only; exact ⟨by omega, by omega⟩) h1 w hw).trans (h2_swap w hw)
  have hcorner : IsCornerProfile d R z'' := by
    obtain ⟨hz0R, h10, h01, h20, h02, h31, h13, h32, h23⟩ := hz
    refine ⟨⟨fun c1 c2 hc12 hc2 => ?_, fun _ => by simp [z'', z']; omega, fun _ => by simp [z'', z']; omega⟩,
            by simp [z'', z']; omega, by simp [z'', z']; omega⟩
    have : c1 = 0 ∨ c1 = 1 ∨ c1 = 2 ∨ c1 = 3 := by omega
    have : c2 = 0 ∨ c2 = 1 ∨ c2 = 2 ∨ c2 = 3 := by omega
    rcases ‹c1 = 0 ∨ _› with rfl | rfl | rfl | rfl <;> rcases ‹c2 = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
      simp [z'', z'] <;> omega
  have hsum : sumRange z'' 4 = sumRange z 4 := by
    simp [sumRange, z'', z']; obtain ⟨_, h10, _, _, _, h31, _, _, _⟩ := hz; omega
  have hsort := hf4 R z'' hcorner
  rw [hsum] at hsort
  refine ⟨hsort.1, fun w hw => ?_⟩
  unfold diagClampNetPruned; rw [applyCEs_append, applyCEs_append]
  exact (applyCEs_congr (4 * R) (pruneCornerNet R f4) _ _
    (fun p hp => by have := pruneCornerNet_bounds R f4 hwf p hp; exact ⟨by omega, this.2⟩) h2 w hw).trans (hsort.2 w hw)

/-- **Pruned Diagonal-Clamp Soundness on Every `2d × 2d` Young Diagram:**
    For EVERY `2d × 2d` binary Young diagram `M` (`d ≥ 1`), the pruned network
    `diagClampNetPruned d (d * d) f4` globally sorts the 4 quadrant zero-count profile
    `(z00, z10, z01, z11)` (and works in fact for any `2r × 2c` Young diagram with `r, c ≤ d`
    and `R = r * c`). -/
theorem diagClampNetPruned_sorts_young (r c d : Nat) (hd : 0 < d) (hr : r ≤ d) (hc : c ≤ d)
    (f4 : List PGate) (hwf : ∀ gt ∈ f4, gt.WellFormed 4) (hf4 : ValidCornerPeriodic d f4)
    (M : Nat → Nat → Bool) (hY : IsYoungDiagram (2 * r) (2 * c) M) :
    let z : Nat → Nat := fun q =>
      if q = 0 then countZeros2D r c (fun i j => M (2 * i) (2 * j))
      else if q = 1 then countZeros2D r c (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then countZeros2D r c (fun i j => M (2 * i) (2 * j + 1))
      else countZeros2D r c (fun i j => M (2 * i + 1) (2 * j + 1))
    IsSortedWithZeros (4 * (r * c)) (sumRange z 4)
      (applyCEs (diagClampNetPruned d (r * c) f4) (ProfileInit 4 z)) := by
  intro z
  obtain ⟨_, _, _, _, ⟨h01_lo, h01_hi⟩, ⟨h11_lo, h11_hi⟩, ⟨h10_lo, h10_hi⟩, ⟨h11c_lo, h11c_hi⟩, _⟩ :=
    youngQuarterSplit_skew r c M hY
  have hlc := youngQuarterSplit_linearCorner r c M hY
  have h00_le := countZeros2D_le r c (fun i j => M (2 * i) (2 * j))
  have hz : IsYoung4Profile d (r * c) z := by
    refine ⟨h00_le, h10_lo, ?_, h01_lo, ?_, h11_lo, ?_, h11c_lo, ?_⟩ <;> (simp [z]; omega)
  exact diagClampNetPruned_sorts_corner d (r * c) hd f4 hwf hf4 z hz
    (by simp [z]; dsimp only at hlc; omega) (by simp [z]; dsimp only at hlc; omega)

/-! #### Exact Dead-Gate Counts & Asymptotic `(4/3) * d` Savings over Classical `4*d - 3` -/

private theorem totalCornerDead_append (a b : List PGate) :
    totalCornerDead (a ++ b) = totalCornerDead a + totalCornerDead b := by
  induction a with | nil => simp [totalCornerDead] | cons x xs ih => simp [totalCornerDead, ih, Nat.add_assoc]

private theorem cornerDeadOne_lift (mult : Nat) (hm : 1 ≤ mult) (gt : PGate)
    (hgt : gt.WellFormed 4) (hne11 : ¬ (gt.u = 1 ∧ gt.s = 1)) :
    cornerDeadOne (liftRowStrideOne 4 mult gt) = mult * cornerDeadOne gt := by
  have hne11' := liftRowStride_ne11 mult hm [gt] (fun _ h => by simp at h; subst h; exact hgt)
    (fun _ h => by simp at h; subst h; exact hne11) (liftRowStrideOne 4 mult gt) (by simp [liftRowStride])
  have hadd := liftRowStrideOne_add 4 mult hm gt hgt
  have hdel := liftRowStrideOne_delta 4 mult (by omega) hm gt hgt
  have hrem : ((liftRowStrideOne 4 mult gt).u + (liftRowStrideOne 4 mult gt).s) % 4 = (gt.u + gt.s) % 4 := by
    rw [hadd, (div_mod_mul_add (by omega : 0 < 4) (Nat.mod_lt _ (by omega))).2]
  have hu : (liftRowStrideOne 4 mult gt).u = gt.u := rfl
  have hcond : ((liftRowStrideOne 4 mult gt).u = 1 ∧ ((liftRowStrideOne 4 mult gt).u + (liftRowStrideOne 4 mult gt).s) % 4 = 0) ∨
      ((liftRowStrideOne 4 mult gt).u = 3 ∧ ((liftRowStrideOne 4 mult gt).u + (liftRowStrideOne 4 mult gt).s) % 4 = 2) ↔
      (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) := by rw [hrem, hu]
  unfold cornerDeadOne
  simp only [hne11', hne11, hcond, hdel, ↓reduceIte]
  split <;> simp

private theorem totalCornerDead_lift (mult : Nat) (hm : 1 ≤ mult) (net : List PGate)
    (hwf : ∀ gt ∈ net, gt.WellFormed 4) (hne11 : ∀ gt ∈ net, ¬ (gt.u = 1 ∧ gt.s = 1)) :
    totalCornerDead (liftRowStride 4 mult net) = mult * totalCornerDead net := by
  induction net with
  | nil => simp [liftRowStride, totalCornerDead]
  | cons gt rest ih =>
    have h2 := ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hne11 x (List.mem_cons_of_mem _ hx))
    simp only [liftRowStride, List.map_cons, totalCornerDead, Nat.mul_add] at h2 ⊢
    rw [cornerDeadOne_lift mult hm gt (hwf gt (List.mem_cons_self ..)) (hne11 gt (List.mem_cons_self ..)), h2]

theorem totalCornerDead_f4_4 : totalCornerDead f4_4 = 2 := by decide
theorem totalCornerDead_f4_2 : totalCornerDead f4_2 = 2 := by decide

/-- Exact dead-gate count for `promotedF4Pow4 m` (`d = 4^m`): `3 * dead = 2 * (4^m - 1)`. -/
theorem totalCornerDead_promotedF4Pow4 (m : Nat) :
    3 * totalCornerDead (promotedF4Pow4 m) = 2 * (4 ^ m - 1) := by
  induction m with
  | zero => simp [promotedF4Pow4, iteratedLift, totalCornerDead]
  | succ k ih =>
    change 3 * totalCornerDead (liftRowStride 4 4 (promotedF4Pow4 k) ++ f4_4) = 2 * (4 ^ (k + 1) - 1)
    rw [totalCornerDead_append, totalCornerDead_lift 4 (by omega) _ (promotedF4Pow4_wf k) (promotedF4Pow4_ne11 k),
        totalCornerDead_f4_4, Nat.pow_succ]
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega

/-- Exact dead-gate count for `promotedF4Odd m` (`d = 2 * 4^m`): `3 * dead = 2 * (2 * 4^m) + 2`. -/
theorem totalCornerDead_promotedF4Odd (m : Nat) :
    3 * totalCornerDead (promotedF4Odd m) = 2 * (4 ^ m * 2) + 2 := by
  unfold promotedF4Odd
  rw [totalCornerDead_append, totalCornerDead_lift 2 (by omega) _ (promotedF4Pow4_wf m) (promotedF4Pow4_ne11 m),
      totalCornerDead_f4_2]
  have h1 := totalCornerDead_promotedF4Pow4 m
  have h2 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
  omega

private theorem pruneCornerNet_length (R : Nat) (net : List PGate)
    (h11 : ∀ gt ∈ net, gt.u = 1 ∧ gt.s = 1 → 2 ≤ R)
    (hdel : ∀ gt ∈ net, (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) → 2 * gt.delta 4 ≤ R)
    (hdel_le : ∀ gt ∈ net, gt.delta 4 ≤ R) :
    (pruneCornerNet R net).length + totalCornerDead net = (instantiate 4 R net).length := by
  induction net with
  | nil => simp [pruneCornerNet, totalCornerDead, instantiate]
  | cons gt rest ih =>
    have h1 := pruneCornerOne_length R gt (h11 gt (List.mem_cons_self ..))
      (hdel gt (List.mem_cons_self ..)) (hdel_le gt (List.mem_cons_self ..))
    have h2 := ih (fun x hx => h11 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdel x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdel_le x (List.mem_cons_of_mem _ hx))
    simp only [pruneCornerNet, instantiate, List.flatMap_cons, List.length_append, totalCornerDead] at h2 ⊢
    omega

private theorem f4_4_delta_le : ∀ gt ∈ f4_4, gt.delta 4 ≤ 2 ∧
    (((gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2)) → gt.delta 4 ≤ 1) := by
  intro gt hgt; simp only [f4_4, List.mem_cons, List.not_mem_nil, or_false] at hgt
  rcases hgt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem promotedF4Pow4_delta_le (m : Nat) :
    ∀ gt ∈ promotedF4Pow4 m, 2 * gt.delta 4 ≤ 4 ^ m ∧
      (((gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2)) → 4 * gt.delta 4 ≤ 4 ^ m) := by
  induction m with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro gt hgt
    have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    rcases List.mem_append.mp hgt with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      have hxwf := promotedF4Pow4_wf k x hx
      have hdel := liftRowStrideOne_delta 4 4 (by omega) (by omega) x hxwf
      have hadd := liftRowStrideOne_add 4 4 (by omega) x hxwf
      have hrem : ((liftRowStrideOne 4 4 x).u + (liftRowStrideOne 4 4 x).s) % 4 = (x.u + x.s) % 4 := by
        rw [hadd, (div_mod_mul_add (by omega : 0 < 4) (Nat.mod_lt _ (by omega))).2]
      obtain ⟨ih1, ih2⟩ := ih x hx
      rw [hdel, Nat.pow_succ]
      refine ⟨by omega, fun hc => ?_⟩
      change (x.u = 1 ∧ ((liftRowStrideOne 4 4 x).u + (liftRowStrideOne 4 4 x).s) % 4 = 0) ∨
        (x.u = 3 ∧ ((liftRowStrideOne 4 4 x).u + (liftRowStrideOne 4 4 x).s) % 4 = 2) at hc
      rw [hrem] at hc; have := ih2 hc; omega
    · obtain ⟨hd1, hd2⟩ := f4_4_delta_le gt h2
      rw [Nat.pow_succ]
      exact ⟨by omega, fun hc => by have := hd2 hc; omega⟩

private theorem diagClampNetPruned_length_gen (d R : Nat) (hd : 0 < d) (hdR : d ≤ R) (f4 : List PGate)
    (h11 : ∀ gt ∈ f4, gt.u = 1 ∧ gt.s = 1 → 2 ≤ R)
    (hdel : ∀ gt ∈ f4, (gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2) → 2 * gt.delta 4 ≤ R)
    (hdel_le : ∀ gt ∈ f4, gt.delta 4 ≤ R) :
    (diagClampNetPruned d R f4).length + totalCornerDead f4 = (instantiate 4 R (diagClampNet d f4)).length ∧
    (diagClampNetPruned d R f4).length + (d + sigma 4 f4 + totalCornerDead f4) = (f4.length + 2) * R := by
  have hpn := pruneCornerNet_length R f4 h11 hdel hdel_le
  have heq : (diagClampNetPruned d R f4).length + totalCornerDead f4 = (instantiate 4 R (diagClampNet d f4)).length := by
    unfold diagClampNetPruned diagClampNet
    change ((instantiateOne 4 R { u := 3, s := 4 * d - 3 } ++ instantiateOne 4 R { u := 1, s := 1 }) ++
        pruneCornerNet R f4).length + totalCornerDead f4 =
      (instantiateOne 4 R { u := 3, s := 4 * d - 3 } ++ (instantiateOne 4 R { u := 1, s := 1 } ++ instantiate 4 R f4)).length
    simp only [List.length_append]; omega
  have hinst := instantiate_length 4 R (by omega) (diagClampNet d f4) fun gt hgt => by
    simp only [diagClampNet, List.mem_cons] at hgt
    rcases hgt with rfl | rfl | hmem
    · simp only [PGate.delta]; omega
    · simp only [PGate.delta]; omega
    · exact hdel_le gt hmem
  have hlen : (diagClampNet d f4).length = f4.length + 2 := by simp [diagClampNet]
  rw [hlen, diagClampNet_sigma d hd f4] at hinst
  exact ⟨heq, by omega⟩

/-- **Exact Pruned Comparator Count for Even Powers `d = 4^m` (`m ≥ 1`, `R ≥ 4^m`):**
    `(diagClampNetPruned d R (promotedF4Pow4 m)).length + totalCornerDead (promotedF4Pow4 m)`
    `= (instantiate 4 R (diagClampNet d (promotedF4Pow4 m))).length`,
    with total subtracted boundary+dead term `(16 * d - 13) / 3` from `(8*m + 2) * R`. -/
theorem diagClampNetPruned_length_even (m R : Nat) (hR : 4 ^ m ≤ R) :
    (diagClampNetPruned (4 ^ m) R (promotedF4Pow4 m)).length + totalCornerDead (promotedF4Pow4 m) =
      (instantiate 4 R (diagClampNet (4 ^ m) (promotedF4Pow4 m))).length ∧
    3 * ((diagClampNetPruned (4 ^ m) R (promotedF4Pow4 m)).length) + (16 * 4 ^ m - 13) =
      3 * ((8 * m + 2) * R) := by
  have hd : 0 < 4 ^ m := Nat.one_le_pow m 4 (by omega)
  obtain ⟨heq, hsum⟩ := diagClampNetPruned_length_gen (4 ^ m) R hd hR (promotedF4Pow4 m)
    (fun gt hgt h11 => absurd h11 (promotedF4Pow4_ne11 m gt hgt))
    (fun gt hgt hc => by have := (promotedF4Pow4_delta_le m gt hgt).2 hc; omega)
    (fun gt hgt => by have := (promotedF4Pow4_delta_le m gt hgt).1; omega)
  have hsig4 := promotedF4Pow4_sigma m; have hdead := totalCornerDead_promotedF4Pow4 m
  rw [promotedF4Pow4_length] at hsum
  exact ⟨heq, by omega⟩

/-- **Exact Pruned Comparator Count for Odd Powers `d = 2 * 4^m` (`R ≥ 2 * 4^m`):**
    `(diagClampNetPruned d R (promotedF4Odd m)).length + totalCornerDead (promotedF4Odd m)`
    `= (instantiate 4 R (diagClampNet d (promotedF4Odd m))).length`,
    with total subtracted boundary+dead term `(16 * d - 11) / 3` from `(8*m + 6) * R`. -/
theorem diagClampNetPruned_length_odd (m R : Nat) (hR : 4 ^ m * 2 ≤ R) :
    (diagClampNetPruned (4 ^ m * 2) R (promotedF4Odd m)).length + totalCornerDead (promotedF4Odd m) =
      (instantiate 4 R (diagClampNet (4 ^ m * 2) (promotedF4Odd m))).length ∧
    3 * ((diagClampNetPruned (4 ^ m * 2) R (promotedF4Odd m)).length) + (16 * (4 ^ m * 2) - 11) =
      3 * ((8 * m + 6) * R) := by
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
  have hdel_odd : ∀ gt ∈ promotedF4Odd m, gt.delta 4 ≤ R ∧
      (((gt.u = 1 ∧ (gt.u + gt.s) % 4 = 0) ∨ (gt.u = 3 ∧ (gt.u + gt.s) % 4 = 2)) → 2 * gt.delta 4 ≤ R) := by
    intro gt hgt
    rcases List.mem_append.mp hgt with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      have hxwf := promotedF4Pow4_wf m x hx
      have hdel := liftRowStrideOne_delta 4 2 (by omega) (by omega) x hxwf
      have hrem : ((liftRowStrideOne 4 2 x).u + (liftRowStrideOne 4 2 x).s) % 4 = (x.u + x.s) % 4 := by
        rw [liftRowStrideOne_add 4 2 (by omega) x hxwf, (div_mod_mul_add (by omega : 0 < 4) (Nat.mod_lt _ (by omega))).2]
      obtain ⟨h1', h2'⟩ := promotedF4Pow4_delta_le m x hx
      rw [hdel]; refine ⟨by omega, fun hc => ?_⟩
      change (x.u = 1 ∧ ((liftRowStrideOne 4 2 x).u + (liftRowStrideOne 4 2 x).s) % 4 = 0) ∨
        (x.u = 3 ∧ ((liftRowStrideOne 4 2 x).u + (liftRowStrideOne 4 2 x).s) % 4 = 2) at hc
      rw [hrem] at hc; have := h2' hc; omega
    · simp only [f4_2, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> exact ⟨by simp only [PGate.delta]; omega, fun _ => by simp only [PGate.delta]; omega⟩
  obtain ⟨heq, hsum⟩ := diagClampNetPruned_length_gen (4 ^ m * 2) R (by omega) hR (promotedF4Odd m)
    (fun _ _ _ => by omega) (fun gt hgt hc => (hdel_odd gt hgt).2 hc) (fun gt hgt => (hdel_odd gt hgt).1)
  have hlen : (promotedF4Odd m).length + 2 = 8 * m + 6 := by
    simp [promotedF4Odd, liftRowStride_length, promotedF4Pow4_length, f4_2]
  have hsigO := promotedF4Odd_sigma m; have hdead := totalCornerDead_promotedF4Odd m
  rw [hlen] at hsum
  exact ⟨heq, by omega⟩

/-- **Exact `(4/3) * d` Savings over Classical `2 F(2, d) + F(2, 2d)` (`sigma = 4d - 3`) for Even Powers `d = 4^m`:** -/
theorem diagClampNetPruned_savings_even (m : Nat) :
    3 * (sigma 4 (diagClampNet (4 ^ m) (promotedF4Pow4 m)) + totalCornerDead (promotedF4Pow4 m) - (4 * 4 ^ m - 3)) =
      4 * (4 ^ m - 1) := by
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
  rw [diagClampNet_sigma (4 ^ m) (by omega)]
  have := promotedF4Pow4_sigma m
  have := totalCornerDead_promotedF4Pow4 m
  omega

/-- **Exact `(4/3) * d` Savings over Classical `2 F(2, d) + F(2, 2d)` (`sigma = 4d - 3`) for Odd Powers `d = 2 * 4^m`:** -/
theorem diagClampNetPruned_savings_odd (m : Nat) :
    3 * (sigma 4 (diagClampNet (4 ^ m * 2) (promotedF4Odd m)) + totalCornerDead (promotedF4Odd m) - (4 * (4 ^ m * 2) - 3)) =
      4 * (4 ^ m * 2) - 2 := by
  have h4m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
  rw [diagClampNet_sigma (4 ^ m * 2) (by omega)]
  have := promotedF4Odd_sigma m
  have := totalCornerDead_promotedF4Odd m
  omega

/-- **End-to-End Pruned Sorting for Every `2 * 4^m × 2 * 4^m` Young Diagram:** -/
theorem diagClampNetPruned_sorts_young2d_even (m : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * 4 ^ m) (2 * 4 ^ m) M) :
    let d := 4 ^ m
    let z : Nat → Nat := fun q =>
      if q = 0 then countZeros2D d d (fun i j => M (2 * i) (2 * j))
      else if q = 1 then countZeros2D d d (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then countZeros2D d d (fun i j => M (2 * i) (2 * j + 1))
      else countZeros2D d d (fun i j => M (2 * i + 1) (2 * j + 1))
    IsSortedWithZeros (4 * (d * d)) (sumRange z 4)
      (applyCEs (diagClampNetPruned d (d * d) (promotedF4Pow4 m)) (ProfileInit 4 z)) :=
  diagClampNetPruned_sorts_young (4 ^ m) (4 ^ m) (4 ^ m) (Nat.one_le_pow m 4 (by omega))
    (Nat.le_refl _) (Nat.le_refl _) (promotedF4Pow4 m) (promotedF4Pow4_wf m)
    (promotedF4Pow4_corner_valid m) M hY

/-- **End-to-End Pruned Sorting for Every `2 * (2 * 4^m) × 2 * (2 * 4^m)` Young Diagram:** -/
theorem diagClampNetPruned_sorts_young2d_odd (m : Nat) (M : Nat → Nat → Bool)
    (hY : IsYoungDiagram (2 * (4 ^ m * 2)) (2 * (4 ^ m * 2)) M) :
    let d := 4 ^ m * 2
    let z : Nat → Nat := fun q =>
      if q = 0 then countZeros2D d d (fun i j => M (2 * i) (2 * j))
      else if q = 1 then countZeros2D d d (fun i j => M (2 * i + 1) (2 * j))
      else if q = 2 then countZeros2D d d (fun i j => M (2 * i) (2 * j + 1))
      else countZeros2D d d (fun i j => M (2 * i + 1) (2 * j + 1))
    IsSortedWithZeros (4 * (d * d)) (sumRange z 4)
      (applyCEs (diagClampNetPruned d (d * d) (promotedF4Odd m)) (ProfileInit 4 z)) :=
  diagClampNetPruned_sorts_young (4 ^ m * 2) (4 ^ m * 2) (4 ^ m * 2)
    (by have := Nat.one_le_pow m 4 (by omega); omega)
    (Nat.le_refl _) (Nat.le_refl _) (promotedF4Odd m)
    (fun gt hgt => by
      rcases List.mem_append.mp hgt with h1 | h2
      · exact liftRowStride_wf 4 2 (by omega) _ (promotedF4Pow4_wf m) gt h1
      · exact f4_2_wf gt h2)
    (promotedF4Odd_corner_valid m) M hY

end Young2Core

end

#print axioms Young2Core.youngQuarterSplit_diagBound
#print axioms Young2Core.youngQuarterSplit_linearCorner
#print axioms Young2Core.youngQuarterSplit_reachable_iff
#print axioms Young2Core.rowStrideCompose_corner_valid
#print axioms Young2Core.f4_4_corner_valid
#print axioms Young2Core.f4_2_corner_valid
#print axioms Young2Core.promotedF4Pow4_corner_valid
#print axioms Young2Core.promotedF4Odd_corner_valid
#print axioms Young2Core.diagClampNetPruned_sorts_corner
#print axioms Young2Core.diagClampNetPruned_sorts_young
#print axioms Young2Core.diagClampNetPruned_sorts_young2d_even
#print axioms Young2Core.diagClampNetPruned_sorts_young2d_odd
#print axioms Young2Core.totalCornerDead_f4_4
#print axioms Young2Core.totalCornerDead_f4_2
#print axioms Young2Core.totalCornerDead_promotedF4Pow4
#print axioms Young2Core.totalCornerDead_promotedF4Odd
#print axioms Young2Core.diagClampNetPruned_length_even
#print axioms Young2Core.diagClampNetPruned_length_odd
#print axioms Young2Core.diagClampNetPruned_savings_even
#print axioms Young2Core.diagClampNetPruned_savings_odd
