module

/-
  LeafYoungBits.lean — Bit-vector and monotone-profile helpers for `Y8` and `Y128`
  kernel certificates (`countZeroBits64`, `interleaveBits64`, `evalNet64`, `col0Diagram`, `col7Diagram`).
-/

public import PeriodicMerge
public import TerminalCapsLeavesCert
public import YoungCornerSort

@[expose] public section

namespace LeafYoungBits

open PeriodicMerge TerminalCapsLeavesCert YoungCornerSort

theorem countZeroBits64_eq (x : Nat) :
    countZeroBits64 x = countZeros 64 (fun i => Nat.testBit x i) := by
  have hrec : ∀ n acc, (List.range n).foldl (fun a i => if Nat.testBit x i then a else a + 1) acc =
      acc + countZeros n (fun i => Nat.testBit x i) := by
    intro n; induction n with
    | zero => intro acc; simp [countZeros, countZeros1D, sumRange]
    | succ m ih =>
      intro acc; rw [List.range_succ, List.foldl_append, ih]; simp only [List.foldl_cons, List.foldl_nil]
      unfold countZeros countZeros1D; simp only [sumRange]
      by_cases h : Nat.testBit x m = true <;> simp [h] <;> omega
  simpa [countZeroBits64] using hrec 64 0

private theorem testBit_or_bit (x idx k : Nat) (b : Bool) :
    Nat.testBit (if b then x ||| (1 <<< idx) else x) k =
      if k = idx then (Nat.testBit x k || b) else Nat.testBit x k := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft,
      show Nat.testBit 1 (k - idx) = decide (0 = k - idx) from @Nat.testBit_two_pow 0 (k - idx)]
    by_cases hk : k = idx
    · subst hk; simp
    · simp [hk, show ¬ (idx ≤ k ∧ 0 = k - idx) by omega]

theorem testBit_interleaveBits64 (u v w : Nat) (hw : w < 128) :
    Nat.testBit (interleaveBits64 u v) w = if w % 2 = 0 then Nat.testBit u (w / 2) else Nat.testBit v (w / 2) := by
  let step := fun a i =>
    let a1 := if Nat.testBit u i then a ||| (1 <<< (2 * i)) else a
    if Nat.testBit v i then a1 ||| (1 <<< (2 * i + 1)) else a1
  have hstep : ∀ a i, step a i =
      if Nat.testBit v i then (if Nat.testBit u i then a ||| (1 <<< (2 * i)) else a) ||| (1 <<< (2 * i + 1))
      else (if Nat.testBit u i then a ||| (1 <<< (2 * i)) else a) := fun _ _ => rfl
  have hrec : ∀ m,
      (∀ k, 2 * m ≤ k → Nat.testBit ((List.range m).foldl step 0) k = false) ∧
      (∀ k, k < 2 * m → Nat.testBit ((List.range m).foldl step 0) k =
        if k % 2 = 0 then Nat.testBit u (k / 2) else Nat.testBit v (k / 2)) := by
    intro m; induction m with
    | zero => exact ⟨fun k _ => Nat.zero_testBit k, fun _ hk => by omega⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [hstep, testBit_or_bit, testBit_or_bit]
        simp [show k ≠ 2 * r + 1 by omega, show k ≠ 2 * r by omega, ih.1 k (by omega)]
      · rw [hstep, testBit_or_bit, testBit_or_bit]
        by_cases hk1 : k = 2 * r + 1
        · subst hk1; simp [show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega, ih.1 (2 * r + 1) (by omega)]
        · by_cases hk0 : k = 2 * r
          · subst hk0; simp [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, ih.1 (2 * r) (by omega)]
          · simp [hk1, hk0, ih.2 k (by omega)]
  exact (hrec 64).2 w hw

theorem testBit_evalNet64 (net : List (Nat × Nat)) (x : Nat) (w : Nat) :
    Nat.testBit (evalNet64 net x) w = YoungCornerSort.applyCEs net (fun i => Nat.testBit x i) w := by
  induction net generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalNet64, List.foldl_cons, YoungCornerSort.applyCEs] at ih ⊢
    rw [ih]; congr 1; funext k; unfold YoungCornerSort.applyCE
    by_cases hswap : Nat.testBit x g.1 = true ∧ Nat.testBit x g.2 = false
    · have hc : (Nat.testBit x g.1 && !Nat.testBit x g.2) = true := by simp [hswap.1, hswap.2]
      simp only [hc, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft,
        show Nat.testBit 1 (k - g.1) = decide (0 = k - g.1) from @Nat.testBit_two_pow 0 (k - g.1),
        show Nat.testBit 1 (k - g.2) = decide (0 = k - g.2) from @Nat.testBit_two_pow 0 (k - g.2)]
      have hsh : ∀ p q, (decide (p ≤ q) && decide (0 = q - p)) = decide (q = p) := fun p q => by
        by_cases h : q = p
        · subst h; simp
        · by_cases hle : p ≤ q <;> simp [h, hle] <;> omega
      simp only [hsh]
      have hne : g.1 ≠ g.2 := fun heq => by rw [heq] at hswap; simp [hswap.2] at hswap
      by_cases h1 : k = g.1
      · subst h1; simp [hne, hswap.1, hswap.2]
      · by_cases h2 : k = g.2
        · subst h2; simp [h1, hswap.1, hswap.2]
        · simp [h1, h2]
    · have hc : (Nat.testBit x g.1 && !Nat.testBit x g.2) = false := by
        cases h1 : Nat.testBit x g.1 <;> cases h2 : Nat.testBit x g.2 <;> simp_all
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : k = g.1
      · rw [h1]; simp only [↓reduceIte]; cases h1' : Nat.testBit x g.1 <;> cases h2' : Nat.testBit x g.2 <;> simp_all
      · by_cases h2 : k = g.2
        · rw [h2]; simp only [show g.2 ≠ g.1 by omega, ↓reduceIte]; cases h1' : Nat.testBit x g.1 <;> cases h2' : Nat.testBit x g.2 <;> simp_all
        · simp [h1, h2]

theorem testBit_col0Diagram (k w : Nat) (hw : w < 64) :
    Nat.testBit (col0Diagram k) w = decide (¬ (w / 8 < k ∧ w % 8 = 0)) := by
  have hrec : ∀ n,
      (∀ j, n ≤ j → Nat.testBit ((List.range n).foldl (fun a i => if i / 8 < k && i % 8 == 0 then a else a ||| (1 <<< i)) 0) j = false) ∧
      (∀ m, m < n → Nat.testBit ((List.range n).foldl (fun a i => if i / 8 < k && i % 8 == 0 then a else a ||| (1 <<< i)) 0) m =
        decide (¬ (m / 8 < k ∧ m % 8 = 0))) := by
    intro n; induction n with
    | zero => exact ⟨fun _ _ => Nat.zero_testBit _, fun _ h => by omega⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨fun j hj => ?_, fun m hm => ?_⟩
      · split
        · exact ih.1 j (by omega)
        · rw [Nat.testBit_or, ih.1 j (by omega), Nat.testBit_shiftLeft,
              show Nat.testBit 1 (j - r) = decide (0 = j - r) from @Nat.testBit_two_pow 0 (j - r)]
          simp [show 0 ≠ j - r by omega]
      · by_cases hmr : m < r
        · split
          · exact ih.2 m hmr
          · rw [Nat.testBit_or, ih.2 m hmr, Nat.testBit_shiftLeft]; simp [show ¬ (r ≤ m) by omega]
        · have hmeq : m = r := by omega
          subst hmeq; split
          · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; rw [ih.1 m (Nat.le_refl m)]; simp [hc]
          · next hc =>
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
            have : Nat.testBit 1 0 = true := rfl
            rw [this, Bool.or_true]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; simp [hc]
  exact (hrec 64).2 w hw

theorem testBit_col7Diagram (k w : Nat) (hw : w < 64) :
    Nat.testBit (col7Diagram k) w = decide (k ≤ w / 8 ∧ w % 8 = 7) := by
  have hrec : ∀ n,
      (∀ j, n ≤ j → Nat.testBit ((List.range n).foldl (fun a i => if k ≤ i / 8 && i % 8 == 7 then a ||| (1 <<< i) else a) 0) j = false) ∧
      (∀ m, m < n → Nat.testBit ((List.range n).foldl (fun a i => if k ≤ i / 8 && i % 8 == 7 then a ||| (1 <<< i) else a) 0) m =
        decide (k ≤ m / 8 ∧ m % 8 = 7)) := by
    intro n; induction n with
    | zero => exact ⟨fun _ _ => Nat.zero_testBit _, fun _ h => by omega⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨fun j hj => ?_, fun m hm => ?_⟩
      · split
        · rw [Nat.testBit_or, ih.1 j (by omega), Nat.testBit_shiftLeft,
              show Nat.testBit 1 (j - r) = decide (0 = j - r) from @Nat.testBit_two_pow 0 (j - r)]
          simp [show 0 ≠ j - r by omega]
        · exact ih.1 j (by omega)
      · by_cases hmr : m < r
        · split
          · rw [Nat.testBit_or, ih.2 m hmr, Nat.testBit_shiftLeft]; simp [show ¬ (r ≤ m) by omega]
          · exact ih.2 m hmr
        · have hmeq : m = r := by omega
          subst hmeq; split
          · next hc =>
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp only [Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and]
            have : Nat.testBit 1 0 = true := rfl
            rw [this, Bool.or_true]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; simp [hc]
          · next hc => rw [ih.1 m (Nat.le_refl m)]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc; simp [hc]
  exact (hrec 64).2 w hw

theorem countZeros_young8 (f : Nat → Nat) (hb : ∀ r, r < 8 → f r ≤ 8) :
    countZeros 64 (fun x => decide (f (x / 8) ≤ x % 8)) = sumRange f 8 := by
  have h3 : ∀ r, r ≤ 8 → countZeros (8 * r) (fun x => decide (f (x / 8) ≤ x % 8)) = sumRange f r := by
    intro r; induction r with
    | zero => intro _; simp [countZeros, countZeros1D, sumRange]
    | succ m ihm =>
      intro hm
      have hs : ∀ c, c ≤ 8 → countZeros (8 * m + c) (fun x => decide (f (x / 8) ≤ x % 8)) =
          countZeros (8 * m) (fun x => decide (f (x / 8) ≤ x % 8)) + min (f m) c := by
        intro c; induction c with
        | zero => intro _; simp [countZeros, countZeros1D]
        | succ k ihk =>
          intro hk; rw [← Nat.add_assoc]; unfold countZeros countZeros1D; simp only [sumRange]
          have h' := ihk (by omega); unfold countZeros countZeros1D at h'; rw [h']
          simp only [show (8 * m + k) / 8 = m by omega, show (8 * m + k) % 8 = k by omega]
          by_cases hzm : f m ≤ k <;> simp [hzm] <;> omega
      rw [Nat.mul_succ, hs 8 (Nat.le_refl 8), ihm (by omega), Nat.min_eq_left (hb m (by omega))]; rfl
  exact h3 8 (Nat.le_refl 8)

theorem mono01_eq_lt_sumRange (f : Nat → Nat) (n : Nat)
    (hmono : ∀ i j, i ≤ j → j < n → f j ≤ f i) (hb : ∀ i, i < n → f i ≤ 1) :
    ∀ r, r < n → f r = if r < sumRange f n then 1 else 0 := by
  induction n with
  | zero => intro _ hr; omega
  | succ m ihm =>
    intro r hr; simp only [sumRange]
    by_cases hrm : r < m
    · have h1 := ihm (fun i j h12 h2 => hmono i j h12 (by omega)) (fun i hi => hb i (by omega)) r hrm
      by_cases hzm : f m = 0
      · simp only [hzm, Nat.add_zero]; exact h1
      · have hzm1 : f m = 1 := by have := hb m (by omega); omega
        have hall1 : ∀ i, i < m → f i = 1 := fun i hi => by have := hmono i m (by omega) (by omega); have := hb i (by omega); omega
        have hsm : sumRange f m = m := by rw [sumRange_congr hall1, sumRange_const, Nat.mul_one]
        simp only [hall1 r hrm, hsm, hzm1, show r < m + 1 by omega, ↓reduceIte]
    · have hreq : r = m := by omega
      subst hreq
      by_cases hzm : f r = 0
      · have hsm : sumRange f r ≤ r := by have := sumRange_mono f (fun _ => 1) r fun i hi => hb i (by omega); rwa [sumRange_const, Nat.mul_one] at this
        simp [hzm, show ¬ (r < sumRange f r) by omega]
      · have hzm1 : f r = 1 := by have := hb r (by omega); omega
        have hall1 : ∀ i, i < r → f i = 1 := fun i hi => by have := hmono i r (by omega) (by omega); have := hb i (by omega); omega
        have hsm : sumRange f r = r := by rw [sumRange_congr hall1, sumRange_const, Nat.mul_one]
        simp [hzm1, hsm]

theorem applyCEs_const (net : List (Nat × Nat)) (b : Bool) (w : Nat) :
    YoungCornerSort.applyCEs net (fun _ => b) w = b := by
  induction net with
  | nil => rfl
  | cons g rest ih =>
    simp only [YoungCornerSort.applyCEs]
    have : YoungCornerSort.applyCE g.1 g.2 (fun _ => b) = fun _ => b := by
      funext u; unfold YoungCornerSort.applyCE; cases b <;> split <;> (try split) <;> rfl
    rw [this]; exact ih

end LeafYoungBits
