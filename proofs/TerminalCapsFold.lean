module

/-
  TerminalCapsFold.lean — Theorem 5 (single-pair `fold1_sorts_pair` and iterated
  shortened binary fold chain `foldChain_sorts` / `foldChain_length`).
-/

public import B2Pair
public import CornerLiftJoin
public import GridSort
public import PeriodicMerge
public import TerminalCapsFoldCore

@[expose] public section

namespace TerminalCapsFold

open B2Pair CornerLift GridSort PeriodicMerge PGateDisjoint YoungCornerSort

/-! ### 1. Single-Pair Short Fold Theorem (`fold1_sorts_pair`) -/

private theorem nearSorted_ends (L k : Nat) (hL : 4 ≤ L) (hk : 4 ≤ k ∧ k + 4 ≤ 4 * L)
    (u : Nat → Bool) (hu : IsNearSorted (4 * L) k u) :
    u 0 = decide (k ≤ 0) ∧ u 1 = decide (k ≤ 1) ∧ u 2 = decide (k ≤ 2) ∧
    u (4 * L - 3) = decide (k ≤ 4 * L - 3) ∧ u (4 * L - 2) = decide (k ≤ 4 * L - 2) ∧ u (4 * L - 1) = decide (k ≤ 4 * L - 1) := by
  rcases hu with hs | ⟨_, _, h2⟩
  · exact ⟨hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs _ (by omega), hs _ (by omega), hs _ (by omega)⟩
  · exact ⟨by rw [h2 0 (by omega)]; simp [show 0 ≠ k - 1 by omega, show 0 ≠ k by omega],
           by rw [h2 1 (by omega)]; simp [show 1 ≠ k - 1 by omega, show 1 ≠ k by omega],
           by rw [h2 2 (by omega)]; simp [show 2 ≠ k - 1 by omega, show 2 ≠ k by omega],
           by rw [h2 (4 * L - 3) (by omega)]; simp [show 4 * L - 3 ≠ k - 1 by omega, show 4 * L - 3 ≠ k by omega],
           by rw [h2 (4 * L - 2) (by omega)]; simp [show 4 * L - 2 ≠ k - 1 by omega, show 4 * L - 2 ≠ k by omega],
           by rw [h2 (4 * L - 1) (by omega)]; simp [show 4 * L - 1 ≠ k - 1 by omega, show 4 * L - 1 ≠ k by omega]⟩

theorem interleave2_eq_profileInit4 (L a b : Nat) (hba : b ≤ a) (hab : a ≤ b + 4) :
    ∀ w, w < 8 * L →
      interleave2 (fun j => decide (a ≤ j)) (fun j => decide (b ≤ j)) w =
        ProfileInit 4 (fun c => (a + 3 - c) / 4 + (b + 3 - c) / 4) w := by
  intro w _; unfold interleave2 ProfileInit
  have hc : w % 4 < 4 := Nat.mod_lt w (by omega)
  have hba4 : (b + 3 - w % 4) / 4 ≤ (a + 3 - w % 4) / 4 ∧ (a + 3 - w % 4) / 4 ≤ (b + 3 - w % 4) / 4 + 1 := by omega
  split
  · next he =>
    have hq : w / 4 = 2 * (w / 8) := by omega
    rw [hq]; dsimp only; exact decide_eq_decide.mpr (by omega)
  · next ho =>
    have hq : w / 4 = 2 * (w / 8) + 1 := by omega
    rw [hq]; dsimp only; exact decide_eq_decide.mpr (by omega)

private theorem applyPNet_f4_2_congr (L : Nat) (u v : Nat → Bool) (h : ∀ w, w < 8 * L → u w = v w) :
    ∀ w, w < 8 * L → applyPNet 4 (2 * L) f4_2 u w = applyPNet 4 (2 * L) f4_2 v w :=
  fun w hw => applyPNet_congr 4 (2 * L) f4_2 f4_2_wf u v (fun x hx => h x (by omega)) w (by omega)

/-- **Theorem 5 (Single-Pair Short Fold):** `fold1 (2 * L)` sorts any pair of sorted words
    (with `b ≤ a ≤ b + 4`, `(a, b) ∉ {(1, 1), (4*L-1, 4*L-1)}`) AND repairs both first-fold
    near-sorted exceptions (`(6, 4)`, `(8, 6)` and high duals). -/
theorem fold1_sorts_pair (L a b : Nat) (hL : 4 ≤ L) (ha : a ≤ 4 * L) (hba : b ≤ a) (hab : a ≤ b + 4)
    (hlo : ¬ (a = 1 ∧ b = 1)) (hhi : ¬ (a = 4 * L - 1 ∧ b = 4 * L - 1))
    (v0 v1 : Nat → Bool)
    (hv : (∀ w, w < 4 * L → v0 w = decide (a ≤ w)) ∧ (∀ w, w < 4 * L → v1 w = decide (b ≤ w)) ∨
          ((a = 6 ∧ b = 4 ∨ a = 4 * L - 6 ∧ b = 4 * L - 8) ∧ IsNearSorted (4 * L) a v0 ∧ ∀ w, w < 4 * L → v1 w = decide (b ≤ w)) ∨
          ((a = 8 ∧ b = 6 ∨ a = 4 * L - 4 ∧ b = 4 * L - 6) ∧ (∀ w, w < 4 * L → v0 w = decide (a ≤ w)) ∧ IsNearSorted (4 * L) b v1)) :
    ∀ w, w < 8 * L → YoungCornerSort.applyCEs (fold1 (2 * L)) (interleave2 v0 v1) w = decide (a + b ≤ w) := by
  have hv0 : v0 1 = decide (a ≤ 1) ∧ v0 2 = decide (a ≤ 2) ∧ v0 (4 * L - 1) = decide (a ≤ 4 * L - 1) := by
    rcases hv with ⟨h0, _⟩ | ⟨hc, h0, _⟩ | ⟨_, h0, _⟩
    · exact ⟨h0 1 (by omega), h0 2 (by omega), h0 _ (by omega)⟩
    · have := nearSorted_ends L a hL (by omega) v0 h0; exact ⟨this.2.1, this.2.2.1, this.2.2.2.2.2⟩
    · exact ⟨h0 1 (by omega), h0 2 (by omega), h0 _ (by omega)⟩
  have hv1 : v1 0 = decide (b ≤ 0) ∧ v1 (4 * L - 3) = decide (b ≤ 4 * L - 3) ∧ v1 (4 * L - 2) = decide (b ≤ 4 * L - 2) := by
    rcases hv with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨hc, _, h1⟩
    · exact ⟨h1 0 (by omega), h1 _ (by omega), h1 _ (by omega)⟩
    · exact ⟨h1 0 (by omega), h1 _ (by omega), h1 _ (by omega)⟩
    · have := nearSorted_ends L b hL (by omega) v1 h1; exact ⟨this.1, this.2.2.2.1, this.2.2.2.2.1⟩
  have hends : (interleave2 v0 v1 1 = false ∨ (interleave2 v0 v1 2 && interleave2 v0 v1 4) = true) ∧
      ((interleave2 v0 v1 (4 * (2 * L) - 5) || interleave2 v0 v1 (4 * (2 * L) - 3)) = false ∨
        interleave2 v0 v1 (4 * (2 * L) - 2) = true) := by
    have hi1 : interleave2 v0 v1 1 = v0 1 := by unfold interleave2; simp
    have hi2 : interleave2 v0 v1 2 = v0 2 := by unfold interleave2; simp
    have hi4 : interleave2 v0 v1 4 = v1 0 := by unfold interleave2; simp
    have him5 : interleave2 v0 v1 (4 * (2 * L) - 5) = v0 (4 * L - 1) := by
      unfold interleave2; simp [show (4 * (2 * L) - 5) / 4 % 2 = 0 by omega, show 4 * ((4 * (2 * L) - 5) / 8) + (4 * (2 * L) - 5) % 4 = 4 * L - 1 by omega]
    have him3 : interleave2 v0 v1 (4 * (2 * L) - 3) = v1 (4 * L - 3) := by
      unfold interleave2; simp [show (4 * (2 * L) - 3) / 4 % 2 = 1 by omega, show 4 * ((4 * (2 * L) - 3) / 8) + (4 * (2 * L) - 3) % 4 = 4 * L - 3 by omega]
    have him2 : interleave2 v0 v1 (4 * (2 * L) - 2) = v1 (4 * L - 2) := by
      unfold interleave2; simp [show (4 * (2 * L) - 2) / 4 % 2 = 1 by omega, show 4 * ((4 * (2 * L) - 2) / 8) + (4 * (2 * L) - 2) % 4 = 4 * L - 2 by omega]
    rw [hi1, hi2, hi4, him5, him3, him2, hv0.1, hv0.2.1, hv0.2.2, hv1.1, hv1.2.1, hv1.2.2]
    refine ⟨?_, ?_⟩
    · by_cases ha1 : a ≤ 1
      · right; simp [show a ≤ 2 by omega, show b ≤ 0 by omega]
      · left; exact decide_eq_false ha1
    · by_cases hb2 : b ≤ 4 * L - 2
      · right; exact decide_eq_true hb2
      · left; simp [show ¬ (a ≤ 4 * L - 1) by omega, show ¬ (b ≤ 4 * L - 3) by omega]
  rw [fold1_eq_f4_2_of_ends (2 * L) (by omega) _ hends.1 hends.2]
  rcases hv with ⟨h0, h1⟩ | ⟨hc, h0, h1⟩ | ⟨hc, h0, h1⟩
  · let z : Nat → Nat := fun c => (a + 3 - c) / 4 + (b + 3 - c) / 4
    have hcongr : ∀ w, w < 8 * L → interleave2 v0 v1 w = ProfileInit 4 z w := fun w hw => by
      have hi : interleave2 v0 v1 w = interleave2 (fun j => decide (a ≤ j)) (fun j => decide (b ≤ j)) w := by
        unfold interleave2; split; exact h0 _ (by omega); exact h1 _ (by omega)
      rw [hi]; exact interleave2_eq_profileInit4 L a b hba hab w hw
    have hmp : IsMonotoneProfile 4 2 (2 * L) z :=
      ⟨fun i j h12 h2 => by dsimp [z]; omega, fun _ => by dsimp [z]; omega, fun _ => by dsimp [z]; omega⟩
    have hv4 := (f4_2_valid (2 * L) z hmp).2
    have hdiv4 : ∀ x : Nat, (x + 3) / 4 + (x + 2) / 4 + (x + 1) / 4 + x / 4 = x := fun x => by omega
    have hsum : sumRange z 4 = a + b := by
      have ha4 := hdiv4 a; have hb4 := hdiv4 b
      change (((0 + ((a + 3) / 4 + (b + 3) / 4)) + ((a + 2) / 4 + (b + 2) / 4)) +
        ((a + 1) / 4 + (b + 1) / 4)) + (a / 4 + b / 4) = a + b
      generalize (a + 3) / 4 = a3 at ha4 ⊢; generalize (a + 2) / 4 = a2 at ha4 ⊢
      generalize (a + 1) / 4 = a1 at ha4 ⊢; generalize a / 4 = a0 at ha4 ⊢
      generalize (b + 3) / 4 = b3 at hb4 ⊢; generalize (b + 2) / 4 = b2 at hb4 ⊢
      generalize (b + 1) / 4 = b1 at hb4 ⊢; generalize b / 4 = b0 at hb4 ⊢
      omega
    intro w hw; rw [applyPNet_f4_2_congr L _ _ hcongr w hw]; have hvw := hv4 w (by omega); rwa [hsum] at hvw
  · have hcongr : ∀ w, w < 8 * L → interleave2 v0 v1 w = interleave2 v0 (fun x => decide (a - 2 ≤ x)) w := fun w _ => by
      unfold interleave2; split; rfl; rw [h1 _ (by omega)]; exact decide_eq_decide.mpr (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    have hb2 := (b2_pair_iff L a (by omega) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) false v0).mpr h0
    simp only [Bool.false_eq_true, ↓reduceIte] at hb2
    intro w hw; rw [applyPNet_f4_2_congr L _ _ hcongr w hw, hb2 w hw]; exact decide_eq_decide.mpr (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
  · have hcongr : ∀ w, w < 8 * L → interleave2 v0 v1 w = interleave2 (fun x => decide (b + 2 ≤ x)) v1 w := fun w _ => by
      unfold interleave2; split; rw [h0 _ (by omega)]; exact decide_eq_decide.mpr (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega); rfl
    have hb2 := (b2_pair_iff L b (by omega) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega) true v1).mpr h1
    simp only [↓reduceIte] at hb2
    intro w hw; rw [applyPNet_f4_2_congr L _ _ hcongr w hw, hb2 w hw]; exact decide_eq_decide.mpr (by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)

/-! ### 2. Iterated Shortened Fold Chain `foldChain` -/

def foldChain : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | j + 1, L => sliceNet (2 ^ j) (fold1 (2 * L)) ++ foldChain j (2 * L)

theorem sliceMap_inj_pow2 (m N : Nat) :
    ∀ q1 a1 q2 a2, q1 < 2 ^ m → a1 < N → q2 < 2 ^ m → a2 < N →
      sliceMap (2 ^ m) q1 a1 = sliceMap (2 ^ m) q2 a2 → q1 = q2 ∧ a1 = a2 := fun q1 a1 q2 a2 h1 _ h2 _ heq => by
  unfold sliceMap at heq; have hd : q1 + a1 / 4 * 2 ^ m = q2 + a2 / 4 * 2 ^ m := by omega
  have hq : q1 = q2 := by
    have := congrArg (· % 2 ^ m) hd; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this; exact this
  subst hq; have ha4 : a1 / 4 = a2 / 4 := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (by omega : a1 / 4 * 2 ^ m = a2 / 4 * 2 ^ m)
  exact ⟨rfl, by omega⟩

theorem sliceMap_interleave (m i x : Nat) :
    sliceMap (2 ^ m) i x =
      if (x / 4) % 2 = 0 then sliceMap (2 ^ (m + 1)) i (4 * (x / 8) + x % 4)
      else sliceMap (2 ^ (m + 1)) (i + 2 ^ m) (4 * (x / 8) + x % 4) := by
  have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  unfold sliceMap; rw [h2p]; split
  · next he =>
    rw [show (4 * (x / 8) + x % 4) / 4 = x / 8 by omega, show (4 * (x / 8) + x % 4) % 4 = x % 4 by omega,
        show x / 4 = 2 * (x / 8) by omega, show 2 * (x / 8) * 2 ^ m = x / 8 * (2 * 2 ^ m) by rw [Nat.mul_comm 2 (x / 8), Nat.mul_assoc]]
  · next ho =>
    rw [show (4 * (x / 8) + x % 4) / 4 = x / 8 by omega, show (4 * (x / 8) + x % 4) % 4 = x % 4 by omega,
        show x / 4 = 2 * (x / 8) + 1 by omega,
        show (2 * (x / 8) + 1) * 2 ^ m = x / 8 * (2 * 2 ^ m) + 2 ^ m by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 (x / 8), Nat.mul_assoc]]; omega

theorem foldChain_valid : ∀ j L, 2 ≤ L → ∀ g ∈ foldChain j L, g.1 < g.2 ∧ g.2 < 4 * (2 ^ j * L) := by
  intro j; induction j with
  | zero => intro _ _ _ h; cases h
  | succ m ih =>
    intro L hL g hg
    have hpow : 2 ^ (m + 1) * L = 2 ^ m * (2 * L) := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hpow]; unfold foldChain at hg; rcases List.mem_append.mp hg with h1 | h2
    · unfold sliceNet at h1; rcases List.mem_flatMap.mp h1 with ⟨i, hi, hm⟩
      rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
      have hi' := List.mem_range.mp hi; have he' := fold1_valid (2 * L) (by omega) e he
      unfold sliceMap; dsimp only
      have hdiv : e.1 / 4 < e.2 / 4 ∨ (e.1 / 4 = e.2 / 4 ∧ e.1 % 4 < e.2 % 4) := by omega
      have hlt2 : i + e.2 / 4 * 2 ^ m < 2 ^ m * (2 * L) := by
        have := Nat.mul_le_mul_left (2 ^ m) (show e.2 / 4 + 1 ≤ 2 * L by omega)
        rw [Nat.mul_succ, Nat.mul_comm (2 ^ m) (e.2 / 4)] at this; omega
      refine ⟨?_, ?_⟩
      · rcases hdiv with hd | ⟨hd, hmod⟩
        · have := Nat.mul_le_mul_left (2 ^ m) hd
          rw [Nat.mul_succ, Nat.mul_comm (2 ^ m) (e.1 / 4), Nat.mul_comm (2 ^ m) (e.2 / 4)] at this; omega
        · rw [hd]; omega
      · have := Nat.mul_le_mul_left 4 hlt2; rw [Nat.mul_succ] at this; omega
    · exact ih (2 * L) (by omega) g h2

theorem foldChain_length : ∀ j L, 2 ≤ L →
    (foldChain j L).length + 5 * (2 ^ j - 1) = 4 * j * (2 ^ j * L) := by
  intro j; induction j with
  | zero => intro L _; simp [foldChain]
  | succ m ih =>
    intro L hL; unfold foldChain; rw [List.length_append]
    have hsl : (sliceNet (2 ^ m) (fold1 (2 * L))).length = 2 ^ m * (4 * (2 * L) - 5) := by
      unfold sliceNet; rw [GridSort.mapCopies_length, fold1_length (2 * L) (by omega)]
    have hih := ih (2 * L) (by omega)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    have hmul : 2 ^ m * (4 * (2 * L) - 5) + 5 * 2 ^ m = 4 * (2 ^ m * (2 * L)) := by
      rw [Nat.mul_sub_left_distrib, show 2 ^ m * (4 * (2 * L)) = 4 * (2 ^ m * (2 * L)) by rw [Nat.mul_left_comm]]
      have h5 : 5 * 2 ^ m ≤ 4 * (2 ^ m * (2 * L)) := by
        have := Nat.mul_le_mul_left (2 ^ m) (show 5 ≤ 4 * (2 * L) by omega)
        rw [Nat.mul_comm (2 ^ m) 5, Nat.mul_left_comm] at this; exact this
      rw [Nat.mul_comm (2 ^ m) 5]; omega
    rw [hsl, hpow, show 2 * 2 ^ m * L = 2 ^ m * (2 * L) by rw [Nat.mul_assoc, Nat.mul_left_comm],
        show 4 * (m + 1) * (2 ^ m * (2 * L)) = 4 * (2 ^ m * (2 * L)) + 4 * m * (2 ^ m * (2 * L)) by
          rw [Nat.mul_succ, Nat.add_mul, Nat.add_comm]]; omega

theorem projSum_le_4L (M i L d A B C D : Nat) (hM : 0 < M) (_hi : i < M) (hQ : InQ d (M * L) A B C D) :
    projSum M i A B C D ≤ 4 * L := by
  have h1 : ∀ x, x ≤ M * L → proj M i x ≤ L := fun x hx => by
    unfold proj
    have h2 := Nat.div_le_div_right (c := M) (show x + M - 1 - i ≤ (M - 1) + M * L by omega)
    rwa [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (show M - 1 < M by omega), Nat.zero_add] at h2
  have hDB := hQ.1; have hBA := hQ.2.1; have hDC := hQ.2.2.1; have hCA := hQ.2.2.2.1; have hA := hQ.2.2.2.2.1
  have := h1 A hA; have := h1 B (by omega); have := h1 C (by omega); have := h1 D (by omega)
  unfold projSum; omega

theorem foldChain_sorts : ∀ j L d A B C D, 4 ≤ L → InQ d (2 ^ j * L) A B C D →
    ∀ v : Nat → Bool,
      (∀ i w, i < 2 ^ j → w < 4 * L → v (sliceMap (2 ^ j) i w) = decide (projSum (2 ^ j) i A B C D ≤ w)) →
      ∀ w, w < 4 * (2 ^ j * L) → YoungCornerSort.applyCEs (foldChain j L) v w = decide (A + B + C + D ≤ w) := by
  intro j; induction j with
  | zero =>
    intro L d A B C D _ _ v hv w hw
    simp only [foldChain, YoungCornerSort.applyCEs]
    have h := hv 0 w (by omega) (by simpa using hw)
    have hsm : sliceMap 1 0 w = w := by unfold sliceMap; omega
    have hps : projSum 1 0 A B C D = A + B + C + D := by unfold projSum proj; simp
    rwa [hsm, hps] at h
  | succ m ih =>
    intro L d A B C D hL hQ v hv w hw
    have hpow : 2 ^ (m + 1) * L = 2 ^ m * (2 * L) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have h2p : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hQ hw; unfold foldChain; rw [YoungCornerSort.applyCEs_append]
    let v' := YoungCornerSort.applyCEs (sliceNet (2 ^ m) (fold1 (2 * L))) v
    refine ih (2 * L) d A B C D (by omega) hQ v' (fun i u hi hu => ?_) w hw
    have hwf : ∀ g ∈ fold1 (2 * L), g.1 < 8 * L ∧ g.2 < 8 * L := fun g hg => by
      have := fold1_valid (2 * L) (by omega) g hg; exact ⟨by omega, by omega⟩
    have hmc := (applyCEs_mapCopies (2 ^ m) (8 * L) (sliceMap (2 ^ m)) (sliceMap_inj_pow2 m (8 * L)) (fold1 (2 * L)) hwf v).1 i u hi (by omega)
    dsimp only [v']; unfold sliceNet; rw [hmc]
    have hsm : ∀ x, x < 8 * L → v (sliceMap (2 ^ m) i x) =
        interleave2 (fun a => v (sliceMap (2 ^ (m + 1)) i a)) (fun a => v (sliceMap (2 ^ (m + 1)) (i + 2 ^ m) a)) x := fun x _ => by
      rw [sliceMap_interleave m i x]; unfold interleave2; split <;> rfl
    rw [YoungCornerSort.applyCEs_congr (8 * L) (fold1 (2 * L)) _ _ hwf hsm u (by omega)]
    have hQ2 : InQ d (2 * 2 ^ m * L) A B C D := by rw [← h2p, hpow]; exact hQ
    have hst := projSum_step_bounds (2 ^ m) i A B C D hi
    have hlo := lemma4_excluded_low (2 ^ m) i d (2 * 2 ^ m * L) A B C D hi hQ2
    have hhi := lemma4_excluded_high (2 ^ m) i d L A B C D hi (by omega) hQ2
    have ha_le := projSum_le_4L (2 * 2 ^ m) i L d A B C D (by have := Nat.pow_pos (a := 2) (n := m) (by omega); omega) (by omega) hQ2
    have hf := fold1_sorts_pair L (projSum (2 * 2 ^ m) i A B C D) (projSum (2 * 2 ^ m) (i + 2 ^ m) A B C D)
      hL ha_le hst.1 hst.2 hlo hhi (fun a => v (sliceMap (2 ^ (m + 1)) i a)) (fun a => v (sliceMap (2 ^ (m + 1)) (i + 2 ^ m) a))
      (Or.inl ⟨fun a ha => by rw [← h2p]; exact hv i a (by rw [h2p]; omega) ha,
               fun a ha => by rw [← h2p]; exact hv (i + 2 ^ m) a (by rw [h2p]; omega) ha⟩) u (by omega)
    rwa [projSum_fold_add (2 ^ m) i A B C D hi] at hf

end TerminalCapsFold
