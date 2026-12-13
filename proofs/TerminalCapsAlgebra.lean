module

/-
  TerminalCapsAlgebra.lean — Core pure-core network theorems for `TerminalCaps`:
  * `applyCEs_dropHigh`: drop gates with `g.2 ≥ hi` when all wires `≥ hi` are `true`
  * Lemma 1 (`cutNet_sound`, `terminal_cap_replace`): terminal restriction across merges
  * Lemma 2 (`lemma2_second_row_min`): wire-1 cap replacement reduces to single-row diagrams
-/

public import GridSort
public import NetAlgebra
public import PeriodicMerge
public import YoungCornerSort

@[expose] public section

namespace TerminalCapsAlgebra

open GridSort NetAlgebra YoungCornerSort

/-! ### 1. Dropping Inactive High Gates (`applyCEs_dropHigh`) -/

theorem applyCEs_dropHigh (hi : Nat) :
    ∀ net : List (Nat × Nat), (∀ g ∈ net, g.1 < g.2) →
      ∀ v : Nat → Bool, (∀ w, hi ≤ w → v w = true) →
        (∀ w, hi ≤ w → applyCEs net v w = true) ∧
        applyCEs net v = applyCEs (net.filter fun g => decide (g.2 < hi)) v := by
  intro net; induction net with
  | nil => intro _ v hv; exact ⟨hv, rfl⟩
  | cons g rest ih =>
    intro hlt v hv
    have hg := hlt g (List.mem_cons.mpr (Or.inl rfl))
    have hr := fun e he => hlt e (List.mem_cons.mpr (Or.inr he))
    simp only [applyCEs, List.filter_cons]
    by_cases h2 : g.2 < hi
    · simp only [h2, decide_true, ↓reduceIte, applyCEs]
      have hv' : ∀ w, hi ≤ w → applyCE g.1 g.2 v w = true := fun w hw => by
        unfold applyCE; simp [show w ≠ g.1 by omega, show w ≠ g.2 by omega, hv w hw]
      exact ih hr (applyCE g.1 g.2 v) hv'
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnoop : applyCE g.1 g.2 v = v := by
        funext w; unfold applyCE; split
        · next h => subst h; rw [hv g.2 (by omega), Bool.and_true]
        · split
          · next h => subst h; rw [hv g.2 (by omega), Bool.or_true]
          · rfl
      rw [hnoop]; exact ih hr v hv

/-! ### 2. Lemma 1: `cutNet` & Terminal Cap Replacement -/

private theorem applyCE_comm_disjoint (a b c d : Nat) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d)
    (v : Nat → Bool) :
    applyCE c d (applyCE a b v) = applyCE a b (applyCE c d v) := by
  funext w; unfold applyCE
  by_cases hw1 : w = a
  · subst hw1; simp [h1, h2, h3, h4]
  · by_cases hw2 : w = b
    · subst hw2; simp [hw1, h1, h2, h3, h4]
    · by_cases hw3 : w = c
      · subst hw3; simp [hw1, hw2, Ne.symm h2, Ne.symm h4]
      · by_cases hw4 : w = d
        · subst hw4; simp [hw1, hw2, hw3, Ne.symm h1, Ne.symm h3]
        · simp [hw1, hw2, hw3, hw4]

private theorem applyCEs_comm_disjoint (g : Nat × Nat) :
    ∀ body : List (Nat × Nat), (∀ b ∈ body, g.1 ≠ b.1 ∧ g.1 ≠ b.2 ∧ g.2 ≠ b.1 ∧ g.2 ≠ b.2) →
      ∀ v : Nat → Bool, applyCEs (g :: body) v = applyCEs (body ++ [g]) v := by
  intro body; induction body with
  | nil => intro _ _; rfl
  | cons b rest ih =>
    intro hdisj v
    have hb := hdisj b (List.mem_cons.mpr (Or.inl rfl))
    have hr := fun e he => hdisj e (List.mem_cons.mpr (Or.inr he))
    simp only [List.cons_append, applyCEs]
    rw [applyCE_comm_disjoint g.1 g.2 b.1 b.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 v]
    exact ih hr (applyCE b.1 b.2 v)

def clearBit (m x : Nat) : Nat :=
  if Nat.testBit m x then m ^^^ (1 <<< x) else m

private theorem testBit_clearBit (m x w : Nat) :
    Nat.testBit (clearBit m x) w = if w = x then false else Nat.testBit m w := by
  unfold clearBit
  by_cases hx : Nat.testBit m x
  · simp only [hx, ↓reduceIte, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hwx : w = x
    · subst hwx; simp [hx]
    · have h0 : (decide (x ≤ w) && Nat.testBit 1 (w - x)) = false := by
        by_cases hle : x ≤ w
        · simp [hle, @Nat.testBit_two_pow 0 (w - x), show 0 ≠ w - x by omega]
        · simp [hle]
      simp [hwx, h0]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]
    by_cases hwx : w = x
    · subst hwx; simp [hx]
    · simp [hwx]

def cutStep (live : Nat) (body tail : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | [] => (body, tail)
  | g :: rest =>
    if Nat.testBit live g.1 && Nat.testBit live g.2 then cutStep live body (g :: tail) rest
    else cutStep (clearBit (clearBit live g.1) g.2) (g :: body) tail rest

def cutNet (width : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) × List (Nat × Nat) :=
  cutStep ((1 <<< width) - 1) [] [] net.reverse

private theorem cutStep_spec (width : Nat) :
    ∀ rev live body tail,
      (∀ w, Nat.testBit live w = true → w < width) →
      (∀ b ∈ body, Nat.testBit live b.1 = false ∧ Nat.testBit live b.2 = false) →
      (∀ t ∈ tail, t.1 < width ∧ t.2 < width) →
      let res := cutStep live body tail rev
      (∀ v, applyCEs (res.1 ++ res.2) v = applyCEs (rev.reverse ++ body ++ tail) v) ∧
      (res.1.length + res.2.length = rev.length + body.length + tail.length) ∧
      (∀ t ∈ res.2, t.1 < width ∧ t.2 < width) ∧
      (∀ g ∈ res.1 ++ res.2, g ∈ rev ∨ g ∈ body ∨ g ∈ tail) := by
  intro rev; induction rev with
  | nil =>
    intro live body tail _ _ ht
    exact ⟨fun _ => rfl, by simp [cutStep], ht, fun g hg => by
      rcases List.mem_append.mp hg with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2)⟩
  | cons g rest ih =>
    intro live body tail hlw hb ht
    simp only [cutStep]
    by_cases hlive : Nat.testBit live g.1 && Nat.testBit live g.2
    · simp only [hlive, ↓reduceIte]
      have h1 : Nat.testBit live g.1 = true := (Bool.and_eq_true _ _).mp hlive |>.1
      have h2 : Nat.testBit live g.2 = true := (Bool.and_eq_true _ _).mp hlive |>.2
      have hgt : ∀ t ∈ g :: tail, t.1 < width ∧ t.2 < width := fun t ht' => by
        rcases List.mem_cons.mp ht' with rfl | hr; exact ⟨hlw _ h1, hlw _ h2⟩; exact ht t hr
      have hih := ih live body (g :: tail) hlw hb hgt
      have hdisj : ∀ b ∈ body, g.1 ≠ b.1 ∧ g.1 ≠ b.2 ∧ g.2 ≠ b.1 ∧ g.2 ≠ b.2 := fun b hbm => by
        have hbf := hb b hbm
        exact ⟨fun h => (by rw [h, hbf.1] at h1; cases h1),
               fun h => (by rw [h, hbf.2] at h1; cases h1),
               fun h => (by rw [h, hbf.1] at h2; cases h2),
               fun h => (by rw [h, hbf.2] at h2; cases h2)⟩
      refine ⟨fun v => ?_, by simp only [List.length_cons] at hih ⊢; omega, hih.2.2.1, fun e he => ?_⟩
      · rw [hih.1 v, List.reverse_cons]
        simp only [List.append_assoc, applyCEs_append]
        have hc := applyCEs_comm_disjoint g body hdisj (applyCEs rest.reverse v)
        simp only [applyCEs_append, applyCEs] at hc ⊢; rw [← hc]
      · rcases hih.2.2.2 e he with h | h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · rcases List.mem_cons.mp h with rfl | hr
          · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
          · exact Or.inr (Or.inr hr)
    · simp only [hlive, Bool.false_eq_true, ↓reduceIte]
      let live' := clearBit (clearBit live g.1) g.2
      have hlw' : ∀ w, Nat.testBit live' w = true → w < width := fun w hw => by
        dsimp only [live'] at hw; rw [testBit_clearBit, testBit_clearBit] at hw
        split at hw; cases hw; split at hw; cases hw; exact hlw w hw
      have hb' : ∀ b ∈ g :: body, Nat.testBit live' b.1 = false ∧ Nat.testBit live' b.2 = false := fun b hbm => by
        dsimp only [live']; simp only [testBit_clearBit]
        rcases List.mem_cons.mp hbm with rfl | hr
        · exact ⟨by split <;> simp, by simp⟩
        · have := hb b hr; exact ⟨(by split; rfl; split; rfl; exact this.1), (by split; rfl; split; rfl; exact this.2)⟩
      have hih := ih live' (g :: body) tail hlw' hb' ht
      refine ⟨fun v => ?_, by dsimp only [live'] at hih; simp only [List.length_cons] at hih ⊢; omega, hih.2.2.1, fun e he => ?_⟩
      · rw [hih.1 v, List.reverse_cons]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      · rcases hih.2.2.2 e he with h | h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inr h))
        · rcases List.mem_cons.mp h with rfl | hr
          · exact Or.inl (List.mem_cons.mpr (Or.inl rfl))
          · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr h)

theorem cutNet_sound (width : Nat) (net : List (Nat × Nat)) :
    let res := cutNet width net
    (∀ v, applyCEs (res.1 ++ res.2) v = applyCEs net v) ∧
    (res.1.length + res.2.length = net.length) ∧
    (∀ t ∈ res.2, t.1 < width ∧ t.2 < width) ∧
    (∀ g ∈ res.1 ++ res.2, g ∈ net) := by
  have hmask : ∀ w, Nat.testBit ((1 <<< width) - 1) w = true → w < width := fun w hw => by
    rw [show (1 <<< width) - 1 = 2 ^ width - 1 by rw [Nat.shiftLeft_eq, Nat.one_mul]] at hw
    rw [Nat.testBit_two_pow_sub_one] at hw; exact of_decide_eq_true hw
  have h := cutStep_spec width net.reverse ((1 <<< width) - 1) [] []
    hmask (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨fun v => by simpa [cutNet] using h.1 v, by simpa [cutNet] using h.2.1, h.2.2.1, fun g hg => ?_⟩
  rcases h.2.2.2 g hg with h1 | h2 | h3
  · exact List.mem_reverse.mp h1
  · cases h2
  · cases h3

private theorem applyCEs_all_false_below (w : Nat) :
    ∀ net : List (Nat × Nat), (∀ g ∈ net, g.1 < w ∧ g.2 < w) →
      ∀ u : Nat → Bool, (∀ i, i < w → u i = false) → applyCEs net u = u := by
  intro net; induction net with
  | nil => intro _ _ _; rfl
  | cons g rest ih =>
    intro hlt u hu
    have hg := hlt g (List.mem_cons.mpr (Or.inl rfl))
    have hnoop : applyCE g.1 g.2 u = u := by
      funext x; unfold applyCE; split
      · next h => subst h; rw [hu g.1 hg.1, Bool.false_and]
      · split
        · next h => subst h; rw [hu g.1 hg.1, hu g.2 hg.2, Bool.false_or]
        · rfl
    simp only [applyCEs, hnoop]; exact ih (fun e he => hlt e (List.mem_cons.mpr (Or.inr he))) u hu

/-- **Lemma 1 (`terminal_cap_replace`):** Replacing a terminal list `tail` on wires `[0, w)`
    with `cap` on `[0, w)` preserves exact output on every input sorted by `body ++ tail`
    as soon as `cap` matches `tail` on inputs with `< w` zeros. -/
theorem terminal_cap_replace (N w : Nat) (hwN : w ≤ N) (body tail cap : List (Nat × Nat))
    (hbody : ∀ g ∈ body, g.1 < N ∧ g.2 < N)
    (htail : ∀ g ∈ tail, g.1 < w ∧ g.2 < w)
    (hcap : ∀ g ∈ cap, g.1 < w ∧ g.2 < w)
    (v : Nat → Bool) (hsort : IsSorted N (applyCEs (body ++ tail) v))
    (hsmall : countZeros N v < w → applyCEs cap (applyCEs body v) = applyCEs tail (applyCEs body v)) :
    applyCEs (body ++ cap) v = applyCEs (body ++ tail) v := by
  simp only [applyCEs_append]
  by_cases hlt : countZeros N v < w
  · exact hsmall hlt
  · let u := applyCEs body v
    have hcz_v : countZeros N (applyCEs (body ++ tail) v) = countZeros N v :=
      countZeros_applyCEs N (body ++ tail) (fun g hg => by
        rcases List.mem_append.mp hg with h1 | h2
        · exact hbody g h1
        · have := htail g h2; exact ⟨by omega, by omega⟩) v
    have hzero_out : ∀ i, i < w → applyCEs tail u i = false := fun i hi => by
      have h1 := isSorted_iff_decide_countZeros N _ hsort i (by omega)
      rw [hcz_v, applyCEs_append] at h1
      change applyCEs tail u i = decide (countZeros N v ≤ i) at h1
      rw [h1]; exact decide_eq_false (by omega)
    have hcz_w : countZeros w u = w := by
      have h1 := countZeros_applyCEs w tail htail u
      rw [← h1]; unfold countZeros PeriodicMerge.countZeros1D
      have hsum : PeriodicMerge.sumRange (fun i => if applyCEs tail u i = false then 1 else 0) w =
          PeriodicMerge.sumRange (fun _ => 1) w :=
        PeriodicMerge.sumRange_congr fun i hi => by rw [hzero_out i hi]; rfl
      rw [hsum, PeriodicMerge.sumRange_const, Nat.mul_one]
    have hu_false : ∀ i, i < w → u i = false := by
      intro i hi; by_cases hti : u i = true
      · have hle : countZeros w u < w := by
          unfold countZeros PeriodicMerge.countZeros1D
          have h1 : PeriodicMerge.sumRange (fun j => if u j = false then 1 else 0) w + 1 ≤
              PeriodicMerge.sumRange (fun _ => 1) w := by
            have hstep : ∀ k, i < k → PeriodicMerge.sumRange (fun j => if u j = false then 1 else 0) k + 1 ≤
                PeriodicMerge.sumRange (fun _ => 1) k := by
              intro k; induction k with
              | zero => intro h; omega
              | succ m ihm =>
                intro him; simp only [PeriodicMerge.sumRange]
                by_cases hmeq : i = m
                · subst hmeq; rw [hti]; simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
                  have := PeriodicMerge.sumRange_mono (fun j => if u j = false then 1 else 0) (fun _ => 1) i
                    (fun j _ => by split <;> omega)
                  omega
                · have := ihm (by omega); split <;> omega
            exact hstep w hi
          rw [PeriodicMerge.sumRange_const, Nat.mul_one] at h1; omega
        omega
      · cases hu : u i; rfl; exact False.elim (hti hu)
    rw [applyCEs_all_false_below w cap hcap u hu_false, applyCEs_all_false_below w tail htail u hu_false]

/-! ### 3. Lemma 2: Second-Row Minimum (Outer Wire-1 Cap Replacement) -/

private theorem applyCEs_drop_wire1_false :
    ∀ net : List (Nat × Nat), (∀ g ∈ net, g.2 ≠ 1) →
      ∀ v : Nat → Bool, v 1 = false →
        applyCEs net v 1 = false ∧
        applyCEs net v = applyCEs (net.filter fun g => decide (g.1 ≠ 1)) v := by
  intro net; induction net with
  | nil => intro _ v hv; exact ⟨hv, rfl⟩
  | cons g rest ih =>
    intro hne v hv
    have hg := hne g (List.mem_cons.mpr (Or.inl rfl))
    have hr := fun e he => hne e (List.mem_cons.mpr (Or.inr he))
    simp only [applyCEs, List.filter_cons]
    by_cases h1 : g.1 = 1
    · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnoop : applyCE 1 g.2 v = v := by
        funext w; unfold applyCE; split
        · next h => subst h; rw [hv, Bool.false_and]
        · split
          · next h => subst h; rw [hv, Bool.false_or]
          · rfl
      rw [hnoop]; exact ih hr v hv
    · simp only [h1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, applyCEs]
      have hv' : applyCE g.1 g.2 v 1 = false := by
        unfold applyCE; simp [Ne.symm h1, Ne.symm hg, hv]
      exact ih hr (applyCE g.1 g.2 v) hv'

/-- **Lemma 2 (`lemma2_second_row_min`):** If wire `1` holds cell `(1, 0)` and is never a
    larger endpoint in `net1` or `net2`, and all non-wire-1 gates match in order, then
    equality on single-row diagrams implies equality on EVERY Young diagram! -/
theorem lemma2_second_row_min (H W N : Nat) (φ : Nat → Nat → Nat) (h10 : φ 1 0 = 1) (_hH : 2 ≤ H) (hW : 1 ≤ W)
    (net1 net2 : List (Nat × Nat))
    (h1 : ∀ g ∈ net1, g.2 ≠ 1) (h2 : ∀ g ∈ net2, g.2 ≠ 1)
    (hfilt : net1.filter (fun g => decide (g.1 ≠ 1)) = net2.filter (fun g => decide (g.1 ≠ 1)))
    (hrow0 : ∀ v : Nat → Bool, IsYoung H W φ v →
      (∀ i j, 1 ≤ i → i < H → j < W → v (φ i j) = true) →
      ∀ w, w < N → applyCEs net2 v w = applyCEs net1 v w) :
    ∀ v : Nat → Bool, IsYoung H W φ v → ∀ w, w < N → applyCEs net2 v w = applyCEs net1 v w := by
  intro v hv w hw
  cases hv1 : v 1
  · have ha := (applyCEs_drop_wire1_false net1 h1 v hv1).2
    have hb := (applyCEs_drop_wire1_false net2 h2 v hv1).2
    rw [ha, hb, hfilt]
  · refine hrow0 v hv (fun i j hi1 hi hj => ?_) w hw
    have hcol := hv.2 1 i 0 hi1 hi (by omega) (by rw [h10]; exact hv1)
    exact hv.1 i 0 j hi (Nat.zero_le j) hj hcol

end TerminalCapsAlgebra
