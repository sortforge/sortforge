module

public import ReserveLiftWindow

/-! # `ReserveLiftPromote`: Promotion Lemmas and Exact Bounded-Error Finishers -/

@[expose] public section

namespace ReserveLiftPromote

open SubtreeBudget SubtreeBudgetNet SubQuadraticSort ReserveSweepBase ReserveSweep
open ReserveLiftCore ReserveLiftWindow

/-! ### Section 1: Monotone Promotion Lemmas -/

private theorem countP_or_le (l : List Nat) (p q : Nat → Bool) :
    l.countP (fun i => p i || q i) ≤ l.countP p + l.countP q := by
  induction l with | nil => exact Nat.le_refl 0 | cons a as ih => simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega

private theorem countP_union_diff (l : List Nat) (B A F : Nat → Bool) :
    l.countP (fun i => B i || (A i && F i)) = l.countP B + l.countP (fun i => A i && !B i && F i) := by
  induction l with | nil => rfl | cons a as ih => simp only [List.countP_cons, ih]; cases B a <;> cases A a <;> cases F a <;> simp <;> omega

theorem lemma_promote {N E t : Nat} (hE : 0 < E)
    (F : (Nat → Bool) → (Nat → Bool))
    (hmono : ∀ u w, (∀ i, i < N → u i = true → w i = true) → ∀ i, i < N → F u i = true → F w i = true)
    (A : Nat → Bool)
    (hbound : ∀ x : Nat → Bool, countOnesRange 0 N x ≤ 2 * E →
      (List.range N).countP (fun i => A i && F x i) ≤ t) :
    ∃ B : Nat → Bool,
      (∀ i, i < N → B i = true → A i = true) ∧
      (List.range N).countP B ≤ t ∧
      ∀ x : Nat → Bool, countOnesRange 0 N x ≤ E →
        E * (List.range N).countP (fun i => A i && !B i && F x i) ≤ t * countOnesRange 0 N x := by
  have _ := hE
  suffices hloop : ∀ fuel (B u : Nat → Bool) (wSum : Nat),
      (∀ i, i < N → B i = true → A i = true) → (∀ i, i < N → B i = true → F u i = true) →
      countOnesRange 0 N u ≤ wSum → wSum ≤ E → t * wSum ≤ E * (List.range N).countP B →
      N < (List.range N).countP B + fuel →
      ∃ B' : Nat → Bool, (∀ i, i < N → B' i = true → A i = true) ∧ (List.range N).countP B' ≤ t ∧
        ∀ x : Nat → Bool, countOnesRange 0 N x ≤ E →
          E * (List.range N).countP (fun i => A i && !B' i && F x i) ≤ t * countOnesRange 0 N x by
    exact hloop (N + 1) (fun _ => false) (fun _ => false) 0 (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (by unfold countOnesRange; simpa [Nat.mul_zero] using sumFin_const N 0) (Nat.zero_le E) (by simp) (by omega)
  intro fuel; induction fuel with
  | zero => intro B _ _ _ _ _ _ _ hfuel; have : (List.range N).countP B ≤ N := (by simpa [List.length_range] using List.countP_le_length (p := B) (l := List.range N)); omega
  | succ fuel ih =>
    intro B u wSum hBA hBFu hu hw hrat hfuel
    by_cases hex : ∃ x : Nat → Bool, countOnesRange 0 N x ≤ E ∧
        t * countOnesRange 0 N x < E * (List.range N).countP (fun i => A i && !B i && F x i)
    · rcases hex with ⟨x, hxE, hxbad⟩
      let B' : Nat → Bool := fun i => B i || (A i && F x i); let u' : Nat → Bool := fun i => u i || x i; let wSum' : Nat := wSum + countOnesRange 0 N x
      have hBA' : ∀ i, i < N → B' i = true → A i = true := fun i hi h => by simp only [B', Bool.or_eq_true, Bool.and_eq_true] at h; exact h.elim (hBA i hi) (·.1)
      have hBFu' : ∀ i, i < N → B' i = true → F u' i = true := fun i hi h => by
        simp only [B', Bool.or_eq_true, Bool.and_eq_true] at h
        exact h.elim (fun hb => hmono u u' (fun j _ hj => by simp [u', hj]) i hi (hBFu i hi hb)) (fun hfx => hmono x u' (fun j _ hj => by simp [u', hj]) i hi hfx.2)
      have hu' : countOnesRange 0 N u' ≤ wSum' := by
        have h1 := countP_or_le (List.range N) u x; rw [← countOnesRange_zero_eq_countP, ← countOnesRange_zero_eq_countP, ← countOnesRange_zero_eq_countP] at h1; dsimp only [u', wSum']; omega
      have hcnt' := countP_union_diff (List.range N) B A (F x)
      have hpos : 0 < (List.range N).countP (fun i => A i && !B i && F x i) := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hxbad; omega
      have hrat' : t * wSum' < E * (List.range N).countP B' := by dsimp only [wSum', B']; rw [Nat.mul_add, hcnt', Nat.mul_add]; omega
      have hBt' : (List.range N).countP B' ≤ t := Nat.le_trans (countP_mono (List.range N) fun i hi hb => by rw [List.mem_range] at hi; simp [hBA' i hi hb, hBFu' i hi hb]) (hbound u' (by dsimp only [wSum'] at hu' ⊢; omega))
      have hw' : wSum' ≤ E := Nat.le_of_not_lt fun hlt => by have h1 := Nat.mul_le_mul_left E hBt'; have h2 := Nat.mul_le_mul_left t (Nat.le_of_lt hlt); rw [Nat.mul_comm E t] at h1; omega
      exact ih B' u' wSum' hBA' hBFu' hu' hw' (Nat.le_of_lt hrat') (by dsimp only [B']; omega)
    · have hBt : (List.range N).countP B ≤ t := Nat.le_trans (countP_mono (List.range N) fun i hi hb => by rw [List.mem_range] at hi; simp [hBA i hi hb, hBFu i hi hb]) (hbound u (by omega))
      exact ⟨B, hBA, hBt, fun x hxE => Nat.le_of_not_lt fun hlt => hex ⟨x, hxE, hlt⟩⟩

theorem lemma_promote_zeros {N E t : Nat} (hE : 0 < E)
    (F : (Nat → Bool) → (Nat → Bool))
    (hmono : ∀ u w, (∀ i, i < N → u i = true → w i = true) → ∀ i, i < N → F u i = true → F w i = true)
    (A : Nat → Bool)
    (hbound : ∀ x : Nat → Bool, countZerosRange 0 N x ≤ 2 * E →
      (List.range N).countP (fun i => A i && !F x i) ≤ t) :
    ∃ B : Nat → Bool,
      (∀ i, i < N → B i = true → A i = true) ∧
      (List.range N).countP B ≤ t ∧
      ∀ x : Nat → Bool, countZerosRange 0 N x ≤ E →
        E * (List.range N).countP (fun i => A i && !B i && !F x i) ≤ t * countZerosRange 0 N x := by
  let F' : (Nat → Bool) → (Nat → Bool) := fun x i => !(F (fun j => !x j) i)
  have hmono' : ∀ u w, (∀ i, i < N → u i = true → w i = true) → ∀ i, i < N → F' u i = true → F' w i = true := by
    intro u w hle i hi hFu
    have hnot : ∀ j, j < N → (!w j) = true → (!u j) = true := fun j hj hw => by
      cases hu : u j
      · rfl
      · simp [hle j hj hu] at hw
    simp only [F', Bool.not_eq_true'] at hFu ⊢
    cases hFw : F (fun j => !w j) i
    · rfl
    · have := hmono (fun j => !w j) (fun j => !u j) hnot i hi hFw; rw [hFu] at this; cases this
  have hcz : ∀ x : Nat → Bool, countZerosRange 0 N (fun j => !x j) = countOnesRange 0 N x := fun x => by rw [countZerosRange_eq_countP, countOnesRange_eq_countP]; exact List.countP_congr fun i _ => by simp
  have hco : ∀ x : Nat → Bool, countOnesRange 0 N (fun j => !x j) = countZerosRange 0 N x := fun x => by rw [countOnesRange_eq_countP, countZerosRange_eq_countP]
  rcases lemma_promote hE F' hmono' A (fun x hx => hbound (fun j => !x j) (by rwa [hcz])) with ⟨B, hBA, hBt, hmain⟩
  refine ⟨B, hBA, hBt, fun x hx => ?_⟩
  have hnn : (fun j => !(!x j)) = x := funext fun j => Bool.not_not (x j)
  simpa only [F', hnn, hco] using hmain (fun j => !x j) (by rwa [hco])

/-! ### Section 2: Bubble-Sort Primitive -/

def bubblePass : Nat → List (Nat × Nat) | 0 => [] | k + 1 => bubblePass k ++ [(k, k + 1)]
def bubbleSort : Nat → List (Nat × Nat) | 0 => [] | k + 1 => bubblePass k ++ bubbleSort k

private theorem bubblePass_valid : ∀ k, ∀ g ∈ bubblePass k, g.1 < g.2 ∧ g.2 < k + 1
  | 0, _, hg => by cases hg
  | j + 1, g, hg => by
    rw [bubblePass, List.mem_append] at hg
    exact hg.elim (fun h1 => by have := bubblePass_valid j g h1; exact ⟨this.1, by omega⟩) (fun h2 => by simp only [List.mem_singleton] at h2; subst h2; exact ⟨by omega, by omega⟩)

private theorem bubblePass_max (k : Nat) (v : Nat → Bool) :
    ∀ i, i ≤ k → v i = true → applyCEs (bubblePass k) v k = true := by
  induction k with
  | zero => intro i hi hv; have hi0 : i = 0 := (by omega); subst i; exact hv
  | succ j ih =>
    intro i hi hv; rw [bubblePass, applyCEs_append, applyCEs, applyCEs]
    have hfr := applyCEs_frame (bubblePass j) v (j + 1) fun g hg => by have := bubblePass_valid j g hg; omega
    unfold applyCE; simp only [show j + 1 ≠ j by omega, ↓reduceIte, hfr, Bool.or_eq_true]
    by_cases hij : i ≤ j
    · exact Or.inl (ih i hij hv)
    · have heq : i = j + 1 := (by omega); subst i; exact Or.inr hv

private theorem bubbleSort_length_le (n : Nat) : (bubbleSort n).length ≤ n * n := by
  have hpl : ∀ k, (bubblePass k).length = k := fun k => by induction k with | zero => rfl | succ j ih => simp [bubblePass, ih]
  induction n with | zero => simp [bubbleSort] | succ k ih => simp only [bubbleSort, List.length_append, hpl]; grind

private theorem bubbleSort_valid : ∀ n, ∀ g ∈ bubbleSort n, g.1 < g.2 ∧ g.2 < n
  | 0, _, hg => by cases hg
  | k + 1, g, hg => by rw [bubbleSort, List.mem_append] at hg; exact hg.elim (bubblePass_valid k g) fun h2 => by have := bubbleSort_valid k g h2; exact ⟨this.1, by omega⟩

private theorem bubbleSort_sorted (n : Nat) (v : Nat → Bool) : IsSorted n (applyCEs (bubbleSort n) v) := by
  induction n generalizing v with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    rw [bubbleSort, applyCEs_append]
    have hwk := applyCEs_frame (bubbleSort k) (applyCEs (bubblePass k) v) k fun g hg => by have := bubbleSort_valid k g hg; omega
    intro i j hij hj hwi
    by_cases hjk : j < k
    · exact ih _ i j hij hjk hwi
    · have hjeq : j = k := (by omega); subst j
      by_cases hik : i = k
      · subst i; exact hwi
      · rw [hwk]
        have hpw : 0 < countOnesRange 0 k (applyCEs (bubbleSort k) (applyCEs (bubblePass k) v)) := by rw [countOnesRange_zero_eq_countP, List.countP_pos_iff]; exact ⟨i, List.mem_range.mpr (by omega), hwi⟩
        have hcu := countOnesRange_applyCEs_conserved (start := 0) (len := k) (fun g hg => by have := bubbleSort_valid k g hg; omega) (applyCEs (bubblePass k) v)
        have hcv := countOnesRange_applyCEs_conserved (start := 0) (len := k + 1) (fun g hg => by have := bubblePass_valid k g hg; omega) v
        have hsp := countOnesRange_split 0 k 1 (applyCEs (bubblePass k) v)
        have hpv : 0 < (List.range (k + 1)).countP v := by rw [← countOnesRange_zero_eq_countP]; omega
        rcases List.countP_pos_iff.mp hpv with ⟨r, hr, hvr⟩; exact bubblePass_max k v r (by rw [List.mem_range] at hr; omega) hvr

/-! ### Section 3: Exact Bounded-Error Finisher (`exists_exact_finish`) -/

def blockSweep (A W : Nat) : Nat → List (Nat × Nat) | 0 => [] | m + 1 => blockSweep A W m ++ shiftNet (m * A) (bubbleSort (W * A))

private theorem blockSweep_length_le (A W m : Nat) : (blockSweep A W m).length ≤ m * (W * A * (W * A)) := by
  induction m with | zero => simp [blockSweep] | succ k ih => simp only [blockSweep, List.length_append, shiftNet_length, Nat.succ_mul]; have := bubbleSort_length_le (W * A); omega

private theorem blockSweep_valid (A W : Nat) (hW : 1 ≤ W) : ∀ m, ∀ g ∈ blockSweep A W m, g.1 < g.2 ∧ g.2 < (m + W - 1) * A
  | 0, _, hg => by cases hg
  | m + 1, g, hg => by
    rw [blockSweep, List.mem_append] at hg; rcases hg with h1 | h2
    · have := blockSweep_valid A W hW m g h1; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.mul_le_mul_right A (by omega))⟩
    · unfold shiftNet at h2; rw [List.mem_map] at h2; rcases h2 with ⟨g', hg', rfl⟩
      have := bubbleSort_valid (W * A) g' hg'; have : (m + 1 + W - 1) * A = m * A + W * A := by rw [← Nat.add_mul]; exact congrArg (· * A) (by omega)
      exact ⟨by omega, by omega⟩

private theorem ones_prefix_mono {a b : Nat} (h : a ≤ b) (v : Nat → Bool) : countOnesRange 0 a v ≤ countOnesRange 0 b v := by
  have hsp := countOnesRange_split 0 a (b - a) v; rw [Nat.zero_add, Nat.add_sub_of_le h] at hsp; omega

private theorem zeros_suffix_mono {a b M : Nat} (h1 : a ≤ b) (h2 : b ≤ M) (v : Nat → Bool) :
    countZerosRange b (M - b) v ≤ countZerosRange a (M - a) v := by
  have hsp := countZerosRange_split a (b - a) (M - b) v; rw [show a + (b - a) = b by omega, show b - a + (M - b) = M - a by omega] at hsp; omega

private theorem fwdSweep_zero_prefix (A : Nat) :
    ∀ s j, j ≤ s → ∀ v : Nat → Bool, countOnesRange 0 ((j + 1) * A) v ≤ A →
      countOnesRange 0 (j * A) (applyCEs (blockSweep A 2 s) v) = 0 := by
  intro s; induction s with
  | zero => intro j hj _ _; have hj0 : j = 0 := (by omega); subst j; simp [countOnesRange, sumFin]
  | succ r ih =>
    intro j hj v hv; by_cases hjr : j ≤ r
    · rw [blockSweep, applyCEs_append]
      have hle := countOnesRange_applyCEs_prefix_le (c := j * A) (net := shiftNet (r * A) (bubbleSort (2 * A)))
        (fun g hg => by unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩; have := bubbleSort_valid (2 * A) g' hg'; omega) (applyCEs (blockSweep A 2 r) v)
      have h0 := ih j hjr v hv; omega
    · have hjeq : j = r + 1 := (by omega); subst j
      have h0 := ih r (Nat.le_refl r) v (Nat.le_trans (ones_prefix_mono (Nat.mul_le_mul_right A (by omega)) v) hv)
      rw [blockSweep, applyCEs_append]
      have hfr : countOnesRange 0 (r * A) (applyCEs (shiftNet (r * A) (bubbleSort (2 * A))) (applyCEs (blockSweep A 2 r) v)) = 0 :=
        (countOnesRange_congr fun i hi => by apply applyCEs_frame; intro g hg; unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; omega).trans h0
      have hcu := countOnesRange_applyCEs_conserved (start := 0) (len := (r + 2) * A) (fun g hg => by
        have h1 := blockSweep_valid A 2 (by omega) r g hg; have h2 : g.2 < (r + 2) * A := Nat.lt_of_lt_of_le h1.2 (Nat.mul_le_mul_right A (by omega)); omega) v
      have hspu := countOnesRange_split 0 (r * A) (2 * A) (applyCEs (blockSweep A 2 r) v)
      rw [Nat.zero_add, show r * A + 2 * A = (r + 2) * A by rw [← Nat.add_mul]] at hspu
      let y := applyCEs (bubbleSort (2 * A)) (fun i => applyCEs (blockSweep A 2 r) v (r * A + i))
      have hy_ones : countOnesRange 0 (2 * A) y ≤ A := by
        have hc := countOnesRange_applyCEs_conserved (start := 0) (len := 2 * A) (fun g hg => by have := bubbleSort_valid (2 * A) g hg; omega) (fun i => applyCEs (blockSweep A 2 r) v (r * A + i))
        have heq : countOnesRange 0 (2 * A) (fun i => applyCEs (blockSweep A 2 r) v (r * A + i)) = countOnesRange (r * A) (2 * A) (applyCEs (blockSweep A 2 r) v) := sumFin_congr fun i _ => by rw [Nat.zero_add]
        dsimp only [y]; rw [hc, heq]; have : r + 1 + 1 = r + 2 := rfl; rw [this] at hv; omega
      have hleft0 : countOnesRange (r * A) A (applyCEs (shiftNet (r * A) (bubbleSort (2 * A))) (applyCEs (blockSweep A 2 r) v)) = 0 := by
        rw [show countOnesRange (r * A) A (applyCEs (shiftNet (r * A) (bubbleSort (2 * A))) (applyCEs (blockSweep A 2 r) v)) = countOnesRange 0 A y from sumFin_congr fun i _ => by rw [Nat.zero_add, applyCEs_shiftNet]]
        by_cases hpos : countOnesRange 0 A y = 0
        · exact hpos
        · have hcp : 0 < (List.range A).countP y := by rw [← countOnesRange_zero_eq_countP]; omega
          rcases List.countP_pos_iff.mp hcp with ⟨i, hi, hui⟩; rw [List.mem_range] at hi; have hys : IsSorted (2 * A) y := bubbleSort_sorted (2 * A) _
          have hR : countOnesRange A A y = A := by unfold countOnesRange; rw [sumFin_congr (g := fun _ => 1) fun k hk => by simp [hys i (A + k) (by omega) (by omega) hui], sumFin_const, Nat.mul_one]
          have hsp2 : countOnesRange 0 (2 * A) y = countOnesRange 0 A y + countOnesRange A A y := by simpa [Nat.two_mul, Nat.zero_add] using countOnesRange_split 0 A A y
          omega
      have hsp3 := countOnesRange_split 0 (r * A) A (applyCEs (shiftNet (r * A) (bubbleSort (2 * A))) (applyCEs (blockSweep A 2 r) v))
      rw [Nat.zero_add, show r * A + A = (r + 1) * A from (Nat.succ_mul r A).symm] at hsp3; omega

private theorem cleanSweep_sorts_window {A M : Nat} :
    ∀ m j, j < m → (m + 2) * A ≤ M → ∀ u : Nat → Bool,
      countOnesRange 0 (j * A) u = 0 → countZerosRange ((j + 3) * A) (M - (j + 3) * A) u = 0 →
      IsSorted M (applyCEs (blockSweep A 3 m) u)
  | 0, _, hj, _, _, _, _ => by omega
  | r + 1, j, hj, hM, u, hpre, hsuf => by
    have hM3 : (r + 3) * A ≤ M := by rwa [show r + 1 + 2 = r + 3 by omega] at hM
    rw [blockSweep, applyCEs_append]
    have hsv : ∀ g ∈ shiftNet (r * A) (bubbleSort (3 * A)), r * A ≤ g.1 ∧ g.1 < g.2 ∧ g.2 < (r + 3) * A := fun g hg => by
      unfold shiftNet at hg; rw [List.mem_map] at hg; rcases hg with ⟨g', hg', rfl⟩
      have := bubbleSort_valid (3 * A) g' hg'; have : r * A + 3 * A = (r + 3) * A := (Nat.add_mul r 3 A).symm; exact ⟨by omega, by omega, by omega⟩
    by_cases hjr : j < r
    · have h0 := (cutError_zero_iff_sorted M _).mpr (cleanSweep_sorts_window r j hjr (Nat.le_trans (Nat.mul_le_mul_right A (by omega)) hM3) u hpre hsuf)
      have hle := cutError_applyCEs_le (N := M) (fun g hg => by have := hsv g hg; omega) (applyCEs (blockSweep A 3 r) u)
      exact (cutError_zero_iff_sorted M _).mp (by omega)
    · have hjeq : j = r := (by omega); subst j
      have hvr : ∀ g ∈ blockSweep A 3 r, g.1 < g.2 ∧ g.2 < M := fun g hg => by
        have := blockSweep_valid A 3 (by omega) r g hg; exact ⟨this.1, Nat.lt_of_lt_of_le this.2 (Nat.le_trans (Nat.mul_le_mul_right A (by omega)) hM3)⟩
      have hu1_0 : countOnesRange 0 (r * A) (applyCEs (blockSweep A 3 r) u) = 0 := by have := countOnesRange_applyCEs_prefix_le (c := r * A) (fun g hg => (hvr g hg).1) u; omega
      have hu1_1 : countZerosRange ((r + 3) * A) (M - (r + 3) * A) (applyCEs (blockSweep A 3 r) u) = 0 := by
        have hle := countZerosRange_applyCEs_suffix_le (N := M) (c := M - (r + 3) * A) (by omega) hvr u; rw [show M - (M - (r + 3) * A) = (r + 3) * A by omega] at hle; omega
      have h0 : countOnesRange 0 (r * A) (applyCEs (shiftNet (r * A) (bubbleSort (3 * A))) (applyCEs (blockSweep A 3 r) u)) = 0 :=
        (countOnesRange_congr fun i hi => by apply applyCEs_frame; intro g hg; have := hsv g hg; omega).trans hu1_0
      have h1 : countZerosRange ((r + 3) * A) (M - (r + 3) * A) (applyCEs (shiftNet (r * A) (bubbleSort (3 * A))) (applyCEs (blockSweep A 3 r) u)) = 0 :=
        (countZerosRange_congr fun i hi => by apply applyCEs_frame; intro g hg; have := hsv g hg; omega).trans hu1_1
      have hmid : IsSorted (3 * A) (fun idx => applyCEs (shiftNet (r * A) (bubbleSort (3 * A))) (applyCEs (blockSweep A 3 r) u) (r * A + idx)) := by
        rw [show (fun idx => applyCEs (shiftNet (r * A) (bubbleSort (3 * A))) (applyCEs (blockSweep A 3 r) u) (r * A + idx)) = applyCEs (bubbleSort (3 * A)) (fun idx => applyCEs (blockSweep A 3 r) u (r * A + idx)) from funext fun idx => applyCEs_shiftNet (r * A) _ _ idx]
        exact bubbleSort_sorted (3 * A) _
      rw [countOnesRange_zero_eq_countP] at h0; rw [countZerosRange_eq_countP] at h1; intro i j' hij hj' hi
      by_cases hiL : i < r * A
      · have := List.countP_eq_zero.mp h0 i (List.mem_range.mpr hiL); simp [hi] at this
      · by_cases hjR : (r + 3) * A ≤ j'
        · have := List.countP_eq_zero.mp h1 (j' - (r + 3) * A) (List.mem_range.mpr (by omega))
          rw [show (r + 3) * A + (j' - (r + 3) * A) = j' by omega] at this
          cases hv : applyCEs (shiftNet (r * A) (bubbleSort (3 * A))) (applyCEs (blockSweep A 3 r) u) j' <;> simp_all
        · have hmul : r * A + 3 * A = (r + 3) * A := (Nat.add_mul r 3 A).symm
          have h2 := hmid (i - r * A) (j' - r * A) (by omega) (by omega) (by dsimp only; rw [show r * A + (i - r * A) = i by omega]; exact hi)
          dsimp only at h2; rwa [show r * A + (j' - r * A) = j' by omega] at h2

private theorem finish3_sorted {A B : Nat} (hA : 1 ≤ A) (hB : 3 ≤ B) {w : Nat → Bool}
    (herr : cutError (B * A) w ≤ A) :
    IsSorted (B * A) (applyCEs (blockSweep A 2 (B - 1) ++ revNet (B * A) (blockSweep A 2 (B - 1)) ++ blockSweep A 3 (B - 2)) w) := by
  have hfv : ∀ g ∈ blockSweep A 2 (B - 1), g.1 < g.2 ∧ g.2 < B * A := fun g hg => by have := blockSweep_valid A 2 (by omega) (B - 1) g hg; rwa [show B - 1 + 2 - 1 = B by omega] at this
  let z := countZerosRange 0 (B * A) w; have hzM : z ≤ B * A := countZerosRange_le 0 (B * A) w
  have hqA : (z / A) * A ≤ z ∧ z < (z / A + 1) * A := by have h1 := Nat.div_add_mod z A; have h2 := Nat.mod_lt z (by omega : 0 < A); rw [Nat.mul_comm] at h1; rw [Nat.succ_mul]; omega
  have hrA : ((B * A - z) / A) * A ≤ B * A - z ∧ B * A - z < ((B * A - z) / A + 1) * A := by have h1 := Nat.div_add_mod (B * A - z) A; have h2 := Nat.mod_lt (B * A - z) (by omega : 0 < A); rw [Nat.mul_comm] at h1; rw [Nat.succ_mul]; omega
  have hqB : z / A ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hzM)
  have hrB : (B * A - z) / A ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)
  have hRM : ((B * A - z) / A - 1) * A ≤ B * A := Nat.mul_le_mul_right A (by omega)
  rw [applyCEs_append, applyCEs_append]; let u0 := applyCEs (blockSweep A 2 (B - 1)) w; let u1 := applyCEs (revNet (B * A) (blockSweep A 2 (B - 1))) u0
  have hu1_pre : countOnesRange 0 ((z / A - 1) * A) u1 = 0 := by
    have hu0 : countOnesRange 0 ((z / A - 1) * A) u0 = 0 := by
      by_cases hq0 : z / A = 0
      · simp [hq0, countOnesRange, sumFin]
      · exact fwdSweep_zero_prefix A (B - 1) (z / A - 1) (by omega) w (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]; exact Nat.le_trans (ones_prefix_mono hqA.1 w) herr)
    have := countOnesRange_applyCEs_prefix_le (c := (z / A - 1) * A) (fun g hg => (revNet_valid hfv g hg).1) u0; dsimp only [u1]; omega
  have hu1_suf : countZerosRange (B * A - ((B * A - z) / A - 1) * A) (((B * A - z) / A - 1) * A) u1 = 0 := by
    by_cases hr0 : (B * A - z) / A = 0
    · simp [hr0, countZerosRange, sumFin]
    · have hu0_ce : countZerosRange z (B * A - z) u0 ≤ A := by
        have h1 := cutError_applyCEs_le hfv w
        have hcz : countZerosRange 0 (B * A) u0 = z := by
          have hc := countOnesRange_applyCEs_conserved (start := 0) (len := B * A) (fun g hg => by have := hfv g hg; omega) w
          have ha1 := countOnesRange_add_zeros 0 (B * A) u0; have ha2 := countOnesRange_add_zeros 0 (B * A) w; dsimp only [u0] at ha1 ⊢; omega
        rw [cutError_eq_suffix_zeros, hcz] at h1; dsimp only [u0]; omega
      have hrin : countOnesRange 0 (((B * A - z) / A - 1 + 1) * A) (revVec (B * A) u0) ≤ A := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), ← countZerosRange_eq_revVec (Nat.mul_le_mul_right A hrB)]
        have h1 := zeros_suffix_mono (M := B * A) (a := z) (b := B * A - ((B * A - z) / A) * A) (by omega) (Nat.sub_le _ _) u0
        rw [show B * A - (B * A - ((B * A - z) / A) * A) = ((B * A - z) / A) * A by have := Nat.mul_le_mul_right A hrB; omega] at h1; omega
      have h0 := fwdSweep_zero_prefix A (B - 1) ((B * A - z) / A - 1) (by omega) (revVec (B * A) u0) hrin
      rw [countZerosRange_eq_revVec hRM]
      exact (countOnesRange_congr fun i hi => by
        rw [Nat.zero_add]; change (!u1 (B * A - 1 - i)) = _; dsimp only [u1]
        rw [applyCEs_revNet hfv u0 (B * A - 1 - i) (by omega), show B * A - 1 - (B * A - 1 - i) = i by omega, Bool.not_not]).trans h0
  have hLR : B ≤ (z / A - 1) + ((B * A - z) / A - 1) + 3 := by
    have hsum : B * A < (z / A + (B * A - z) / A + 2) * A := by have : (z / A + 1) * A + ((B * A - z) / A + 1) * A = (z / A + (B * A - z) / A + 2) * A := (by grind); omega
    have hqr : B < z / A + (B * A - z) / A + 2 := Nat.lt_of_not_ge fun hge => by have := Nat.mul_le_mul_right A hge; omega
    omega
  let j := min (z / A - 1) (B - 3); have hj_lt : j < B - 2 := by have := Nat.min_le_right (z / A - 1) (B - 3); omega
  have hj_pre : countOnesRange 0 (j * A) u1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (ones_prefix_mono (Nat.mul_le_mul_right A (Nat.min_le_left _ _)) u1) (Nat.le_of_eq hu1_pre))
  have hj_suf : countZerosRange ((j + 3) * A) (B * A - (j + 3) * A) u1 = 0 := by
    have hjB : B - ((B * A - z) / A - 1) ≤ j + 3 := by
      by_cases h : z / A - 1 ≤ B - 3
      · rw [show j = z / A - 1 from Nat.min_eq_left h]; omega
      · rw [show j = B - 3 from Nat.min_eq_right (by omega)]; omega
    have hle1 : B * A - ((B * A - z) / A - 1) * A ≤ (j + 3) * A := by have := Nat.mul_le_mul_right A hjB; rwa [Nat.sub_mul] at this
    have h1 := zeros_suffix_mono (M := B * A) hle1 (Nat.mul_le_mul_right A (by omega)) u1
    rw [show B * A - (B * A - ((B * A - z) / A - 1) * A) = ((B * A - z) / A - 1) * A by omega, hu1_suf] at h1; omega
  exact cleanSweep_sorts_window (B - 2) j hj_lt (Nat.mul_le_mul_right A (by omega)) u1 hj_pre hj_suf

theorem exists_exact_finish (A : Nat) (hA : 1 ≤ A) :
    ∃ C_A : Nat, ∀ N : Nat, 1 ≤ N →
      ∃ net : List (Nat × Nat),
        (∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) ∧
        net.length ≤ C_A * N ∧
        ∀ v : Nat → Bool, cutError N v ≤ A → IsSorted N (applyCEs net v) := by
  refine ⟨17 * A * A, fun N hN => ?_⟩
  let B := (N + A - 1) / A
  have hBN : B ≤ N := Nat.div_le_of_le_mul (by have h1 := Nat.mul_le_mul_left (N - 1) hA; have h2 : (N - 1 + 1) * A = (N - 1) * A + A := Nat.succ_mul (N - 1) A; rw [show N - 1 + 1 = N by omega, Nat.mul_comm N A] at h2; omega)
  have hNM : N ≤ B * A := by have hmod := Nat.mod_lt (N + A - 1) (by omega : 0 < A); have hdiv := Nat.div_add_mod (N + A - 1) A; rw [Nat.mul_comm] at hdiv; dsimp only [B]; omega
  let netM : List (Nat × Nat) := if B ≤ 2 then bubbleSort (B * A) else blockSweep A 2 (B - 1) ++ revNet (B * A) (blockSweep A 2 (B - 1)) ++ blockSweep A 3 (B - 2)
  have hstdM : ∀ g ∈ netM, g.1 < g.2 ∧ g.2 < B * A := by
    dsimp only [netM]; split
    · exact bubbleSort_valid (B * A)
    · intro g hg; rw [List.mem_append, List.mem_append] at hg
      have hf : ∀ g' ∈ blockSweep A 2 (B - 1), g'.1 < g'.2 ∧ g'.2 < B * A := fun g' hg' => by have := blockSweep_valid A 2 (by omega) (B - 1) g' hg'; rwa [show B - 1 + 2 - 1 = B by omega] at this
      exact hg.elim (fun h12 => h12.elim (hf g) (revNet_valid hf g)) fun h3 => by have := blockSweep_valid A 3 (by omega) (B - 2) g h3; rwa [show B - 2 + 3 - 1 = B by omega] at this
  have hlenM : netM.length ≤ 17 * A * A * N := by
    have hmul : 17 * A * A * B ≤ 17 * A * A * N := Nat.mul_le_mul_left (17 * A * A) hBN
    dsimp only [netM]; split
    · rename_i hle; have h1 := bubbleSort_length_le (B * A); have h2 := Nat.mul_le_mul_right A hle; have h3 := Nat.mul_le_mul h2 h2; have hN1 := Nat.mul_le_mul_left (17 * A * A) hN; grind
    · simp only [List.length_append, revNet_length]
      have h1 := blockSweep_length_le A 2 (B - 1); have h2 := blockSweep_length_le A 3 (B - 2)
      have h4 : (B - 1) * (2 * A * (2 * A)) ≤ B * (2 * A * (2 * A)) := Nat.mul_le_mul_right _ (by omega); have h5 : (B - 2) * (3 * A * (3 * A)) ≤ B * (3 * A * (3 * A)) := Nat.mul_le_mul_right _ (by omega)
      have h6 : 2 * (B * (2 * A * (2 * A))) + B * (3 * A * (3 * A)) = 17 * A * A * B := (by grind); omega
  refine ⟨pruneNet N netM, pruneNet_valid (fun g hg => (hstdM g hg).1), Nat.le_trans (pruneNet_length_le N netM) hlenM, fun v hv => ?_⟩
  let vPad : Nat → Bool := fun w => if w < N then v w else true
  have hsortM : IsSorted (B * A) (applyCEs netM vPad) := by
    dsimp only [netM]; split
    · exact bubbleSort_sorted (B * A) vPad
    · exact finish3_sorted hA (by omega) (by rw [cutError_pad_high hNM]; exact hv)
  have hceM : cutError (B * A) (applyCEs netM vPad) = 0 := (cutError_zero_iff_sorted _ _).mpr hsortM
  exact (cutError_zero_iff_sorted N _).mp (by rw [cutError_pruneNet_eq hNM hstdM v, hceM])

end ReserveLiftPromote

end
