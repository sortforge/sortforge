module

/-
  TerminalCapsFoldCore.lean — Lemma 4 (excluded pair `(1, 1)` and `(4L-1, 4L-1)`)
  and `fold1` (shortened binary fold omitting end `(1, 2)` gates).
-/

public import B2Pair
public import CornerLiftCore
public import PeriodicMerge

@[expose] public section

namespace TerminalCapsFold

open B2Pair CornerLift PeriodicMerge PGateDisjoint YoungCornerSort

private theorem applyCEs_pm_eq' : ∀ net v w,
    YoungCornerSort.applyCEs net v w = PeriodicMerge.applyCEs net v w := by
  intro net; induction net with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro v w; simp only [YoungCornerSort.applyCEs, PeriodicMerge.applyCEs]
    have hce : YoungCornerSort.applyCE g.1 g.2 v = PeriodicMerge.applyCE g.1 g.2 v := rfl
    rw [hce]; exact ih _ w

/-! ### 1. Projection Fold Additivity & Lemma 4 (Excluded Pair) -/

theorem proj_fold_add (M i x : Nat) (hi : i < M) :
    proj (2 * M) i x + proj (2 * M) (i + M) x = proj M i x := by
  unfold proj
  have h1 : x + 2 * M - 1 - i = (x + M - 1 - i) + M := by omega
  have h2 : x + 2 * M - 1 - (i + M) = x + M - 1 - i := by omega
  rw [h1, h2]
  have hM : 0 < M := by omega
  generalize x + M - 1 - i = n
  have hdiv : n = 2 * M * (n / (2 * M)) + n % (2 * M) := (Nat.div_add_mod n (2 * M)).symm
  have hmod : n % (2 * M) < 2 * M := Nat.mod_lt n (by omega)
  have hmul2 : 2 * M * (n / (2 * M)) = M * (2 * (n / (2 * M))) := by
    rw [Nat.mul_comm 2 M, Nat.mul_assoc]
  by_cases hlt : n % (2 * M) < M
  · have ha : (n + M) / (2 * M) = n / (2 * M) := by
      have heq : n + M = (n % (2 * M) + M) + (2 * M) * (n / (2 * M)) := by omega
      have h3 := Nat.add_mul_div_left (n % (2 * M) + M) (n / (2 * M)) (by omega : 0 < 2 * M)
      rw [← heq, Nat.div_eq_of_lt (show n % (2 * M) + M < 2 * M by omega), Nat.zero_add] at h3; exact h3
    have hb : n / M = 2 * (n / (2 * M)) := by
      have heq : n = n % (2 * M) + M * (2 * (n / (2 * M))) := by omega
      have h3 := Nat.add_mul_div_left (n % (2 * M)) (2 * (n / (2 * M))) hM
      rw [← heq, Nat.div_eq_of_lt hlt, Nat.zero_add] at h3; exact h3
    omega
  · have ha : (n + M) / (2 * M) = n / (2 * M) + 1 := by
      have heq : n + M = (n % (2 * M) - M) + (2 * M) * (n / (2 * M) + 1) := by
        rw [Nat.mul_succ]; omega
      have h3 := Nat.add_mul_div_left (n % (2 * M) - M) (n / (2 * M) + 1) (by omega : 0 < 2 * M)
      rw [← heq, Nat.div_eq_of_lt (show n % (2 * M) - M < 2 * M by omega), Nat.zero_add] at h3; exact h3
    have hb : n / M = 2 * (n / (2 * M)) + 1 := by
      have heq : n = (n % (2 * M) - M) + M * (2 * (n / (2 * M)) + 1) := by
        rw [Nat.mul_succ]; omega
      have h3 := Nat.add_mul_div_left (n % (2 * M) - M) (2 * (n / (2 * M)) + 1) hM
      rw [← heq, Nat.div_eq_of_lt (show n % (2 * M) - M < M by omega), Nat.zero_add] at h3; exact h3
    omega

def projSum (M i A B C D : Nat) : Nat :=
  proj M i A + proj M i B + proj M i C + proj M i D

theorem projSum_fold_add (M i A B C D : Nat) (hi : i < M) :
    projSum (2 * M) i A B C D + projSum (2 * M) (i + M) A B C D = projSum M i A B C D := by
  unfold projSum
  have hA := proj_fold_add M i A hi; have hB := proj_fold_add M i B hi
  have hC := proj_fold_add M i C hi; have hD := proj_fold_add M i D hi
  omega

theorem projSum_step_bounds (t i A B C D : Nat) (hi : i < t) :
    projSum (2 * t) (i + t) A B C D ≤ projSum (2 * t) i A B C D ∧
    projSum (2 * t) i A B C D ≤ projSum (2 * t) (i + t) A B C D + 4 := by
  have h1 : ∀ x, proj (2 * t) (i + t) x ≤ proj (2 * t) i x ∧ proj (2 * t) i x ≤ proj (2 * t) (i + t) x + 1 := fun x => by
    unfold proj
    have hlt : x + 2 * t - 1 - (i + t) ≤ x + 2 * t - 1 - i := by omega
    have hle : x + 2 * t - 1 - i ≤ (x + 2 * t - 1 - (i + t)) + 2 * t := by omega
    refine ⟨Nat.div_le_div_right hlt, ?_⟩
    have := Nat.div_le_div_right (c := 2 * t) hle
    rwa [Nat.add_div_right _ (by omega : 0 < 2 * t)] at this
  have hA := h1 A; have hB := h1 B; have hC := h1 C; have hD := h1 D
  unfold projSum; omega

private theorem tri_succ_succ_gt (D : Nat) : D < tri (D + 2) := by
  unfold tri
  have hsub : D + 2 - 1 = D + 1 := by omega
  rw [hsub]
  have h : 2 * D + 2 ≤ (D + 2) * (D + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- **Lemma 4 (Low End):** At every fold level `2 * t`, partnered totals cannot both be `1`. -/
theorem lemma4_excluded_low (t i d R A B C D : Nat) (hi : i < t) (hQ : InQ d R A B C D) :
    ¬ (projSum (2 * t) i A B C D = 1 ∧ projSum (2 * t) (i + t) A B C D = 1) := by
  rintro ⟨ha, hb⟩
  have hDB := hQ.1; have hBA := hQ.2.1; have hDC := hQ.2.2.1; have hCA := hQ.2.2.2.1
  have htriD := hQ.2.2.2.2.2.2.2.2.2.1
  have hA1 : 1 ≤ proj (2 * t) (i + t) A := by
    by_cases h0 : proj (2 * t) (i + t) A = 0
    · have hpm : ∀ x y, x ≤ y → proj (2 * t) (i + t) x ≤ proj (2 * t) (i + t) y := fun x y hxy =>
        Nat.div_le_div_right (by omega)
      have hB0 : proj (2 * t) (i + t) B = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hpm B A hBA)
      have hC0 : proj (2 * t) (i + t) C = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hpm C A hCA)
      have hD0 : proj (2 * t) (i + t) D = 0 := Nat.eq_zero_of_le_zero (hB0 ▸ hpm D B hDB)
      unfold projSum at hb; omega
    · omega
  have hAge : i + t + 1 ≤ A := by
    unfold proj at hA1
    have h1 := Nat.mul_le_mul_left (2 * t) hA1
    have h2 := Nat.div_mul_le_self (A + 2 * t - 1 - (i + t)) (2 * t)
    rw [Nat.mul_comm] at h2; omega
  have hA0ge : 1 ≤ proj (2 * t) i A := Nat.le_trans hA1 (Nat.div_le_div_right (by omega))
  have hB0 : proj (2 * t) i B = 0 := by unfold projSum at ha; omega
  have hC0 : proj (2 * t) i C = 0 := by unfold projSum at ha; omega
  have hle_of_proj0 : ∀ x, proj (2 * t) i x = 0 → x ≤ i := fun x hx => by
    unfold proj at hx
    by_cases hge : 2 * t ≤ x + 2 * t - 1 - i
    · have := Nat.div_le_div_right (c := 2 * t) hge; rw [Nat.div_self (by omega)] at this; omega
    · omega
  have hBle := hle_of_proj0 B hB0
  have hCle := hle_of_proj0 C hC0
  have hqa : D + 2 ≤ quadAbs A B C D := by unfold quadAbs; split <;> omega
  have htri_le : tri (D + 2) ≤ tri (quadAbs A B C D) := tri_mono hqa
  have hgt := tri_succ_succ_gt D
  omega

/-- **Lemma 4 (High End):** By exact reflection duality, partnered totals cannot both be `4 * L - 1`. -/
theorem lemma4_excluded_high (t i d L A B C D : Nat) (hi : i < t) (hL : 1 ≤ L)
    (hQ : InQ d (2 * t * L) A B C D) :
    ¬ (projSum (2 * t) i A B C D = 4 * L - 1 ∧ projSum (2 * t) (i + t) A B C D = 4 * L - 1) := by
  rintro ⟨ha, hb⟩
  have hQd := inQ_dual hQ
  have hDB := hQ.1; have hBA := hQ.2.1; have hDC := hQ.2.2.1; have hCA := hQ.2.2.2.1; have hA := hQ.2.2.2.2.1
  have hdu : ∀ j x, j < 2 * t → x ≤ 2 * t * L → proj (2 * t) j (2 * t * L - x) + proj (2 * t) (2 * t - 1 - j) x = L := fun j x hj hx => by
    have h := proj_dual (2 * t) (2 * t - 1 - j) L x (by omega) (by omega) hx
    have hle : proj (2 * t) (2 * t - 1 - j) x ≤ L := by
      unfold proj
      have h1 : x + 2 * t - 1 - (2 * t - 1 - j) ≤ (2 * t - 1) + 2 * t * L := by omega
      have h2 := Nat.div_le_div_right (c := 2 * t) h1
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * t),
          Nat.div_eq_of_lt (show 2 * t - 1 < 2 * t by omega), Nat.zero_add] at h2; exact h2
    have hswap : 2 * t - 1 - (2 * t - 1 - j) = j := by omega
    rw [hswap] at h; omega
  have h0 := hdu (t - 1 - i) A (by omega) hA; have h1 := hdu (t - 1 - i) B (by omega) (by omega)
  have h2 := hdu (t - 1 - i) C (by omega) (by omega); have h3 := hdu (t - 1 - i) D (by omega) (by omega)
  have h4 := hdu (t - 1 - i + t) A (by omega) hA; have h5 := hdu (t - 1 - i + t) B (by omega) (by omega)
  have h6 := hdu (t - 1 - i + t) C (by omega) (by omega); have h7 := hdu (t - 1 - i + t) D (by omega) (by omega)
  have hr1 : 2 * t - 1 - (t - 1 - i) = i + t := by omega
  have hr2 : 2 * t - 1 - (t - 1 - i + t) = i := by omega
  rw [hr1] at h0 h1 h2 h3; rw [hr2] at h4 h5 h6 h7
  exact lemma4_excluded_low t (t - 1 - i) d (2 * t * L) _ _ _ _ (by omega) hQd
    ⟨by unfold projSum at hb ⊢; omega, by unfold projSum at ha ⊢; omega⟩

/-! ### 2. Shortened Binary Fold `fold1` -/

def fold1 (M : Nat) : List (Nat × Nat) :=
  instantiateOne 4 M { u := 2, s := 2 } ++
  instantiateOne 4 M { u := 3, s := 2 } ++
  ((List.range (M - 2)).map fun i => (4 * (i + 1) + 1, 4 * (i + 1) + 2)) ++
  instantiateOne 4 M { u := 3, s := 1 }

theorem fold1_length (M : Nat) (hM : 2 ≤ M) : (fold1 M).length = 4 * M - 5 := by
  unfold fold1; simp only [List.length_append, List.length_map, List.length_range]
  have h1 := instantiateOne_length 4 M (by omega) { u := 2, s := 2 } (by dsimp [PGate.delta]; omega)
  have h2 := instantiateOne_length 4 M (by omega) { u := 3, s := 2 } (by dsimp [PGate.delta]; omega)
  have h3 := instantiateOne_length 4 M (by omega) { u := 3, s := 1 } (by dsimp [PGate.delta]; omega)
  dsimp only [PGate.delta] at h1 h2 h3; omega

theorem fold1_valid (M : Nat) (hM : 2 ≤ M) : ∀ g ∈ fold1 M, g.1 < g.2 ∧ g.2 < 4 * M := by
  unfold fold1; intro g hg
  have hinst : ∀ gt : PGate, gt.WellFormed 4 → ∀ e ∈ instantiateOne 4 M gt, e.1 < e.2 ∧ e.2 < 4 * M := fun gt hwf e he => by
    rw [instantiateOne_eq_map 4 M (by omega) gt] at he
    rcases List.mem_map.mp he with ⟨k, hk, rfl⟩
    have hlt := (gate_lt_rows_iff 4 M k (by omega) gt).mpr (by have := List.mem_range.mp hk; omega)
    unfold PGate.WellFormed at hwf; exact ⟨by omega, hlt⟩
  rcases List.mem_append.mp hg with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hinst { u := 2, s := 2 } ⟨by decide, by decide⟩ g h1
      · exact hinst { u := 3, s := 2 } ⟨by decide, by decide⟩ g h2
    · rcases List.mem_map.mp h3 with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; omega
  · exact hinst { u := 3, s := 1 } ⟨by decide, by decide⟩ g h4

private theorem applyCEs_mid1 (M : Nat) (_hM : 2 ≤ M) (v : Nat → Bool) :
    ∀ k, k ≤ M - 2 → ∀ w,
      YoungCornerSort.applyCEs ((List.range k).map fun i => (4 * (i + 1) + 1, 4 * (i + 1) + 2)) v w =
        if w % 4 = 1 ∧ 1 ≤ w / 4 ∧ w / 4 < k + 1 then v w && v (w + 1)
        else if w % 4 = 2 ∧ 1 ≤ w / 4 ∧ w / 4 < k + 1 then v (w - 1) || v w else v w := by
  intro k; induction k with
  | zero => intro _ w; simp [YoungCornerSort.applyCEs, show ¬ (1 ≤ w / 4 ∧ w < 4) by omega]
  | succ m ih =>
    intro hm w
    rw [List.range_succ, List.map_append, YoungCornerSort.applyCEs_append]
    simp only [List.map_cons, List.map_nil, YoungCornerSort.applyCEs, YoungCornerSort.applyCE]
    have hm' := ih (by omega)
    by_cases h1 : w = 4 * (m + 1) + 1
    · subst h1; simp only [↓reduceIte, hm']
      have hc1 : (4 * (m + 1) + 1) % 4 = 1 := by omega
      have hc2 : (4 * (m + 1) + 1) / 4 = m + 1 := by omega
      have hc3 : (4 * (m + 1) + 2) % 4 = 2 := by omega
      have hc4 : (4 * (m + 1) + 2) / 4 = m + 1 := by omega
      simp [hc1, hc2, hc3, hc4]
    · by_cases h2 : w = 4 * (m + 1) + 2
      · subst h2; simp only [h1, ↓reduceIte, hm']
        have hc1 : (4 * (m + 1) + 1) % 4 = 1 := by omega
        have hc2 : (4 * (m + 1) + 1) / 4 = m + 1 := by omega
        have hc3 : (4 * (m + 1) + 2) % 4 = 2 := by omega
        have hc4 : (4 * (m + 1) + 2) / 4 = m + 1 := by omega
        simp [hc1, hc2, hc3, hc4]
      · simp only [h1, h2, ↓reduceIte, hm']
        by_cases ha : w % 4 = 1 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 1
        · have : w % 4 = 1 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 2 := ⟨ha.1, ha.2.1, by omega⟩
          simp [ha, this]
        · by_cases hb : w % 4 = 2 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 1
          · have : w % 4 = 2 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 2 := ⟨hb.1, hb.2.1, by omega⟩
            simp [hb, this]
          · have ha' : ¬ (w % 4 = 1 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 2) := by omega
            have hb' : ¬ (w % 4 = 2 ∧ 1 ≤ w / 4 ∧ w / 4 < m + 2) := by omega
            simp [ha, hb, ha', hb']

theorem fold1_eq_f4_2_of_ends (M : Nat) (hM : 2 ≤ M) (v : Nat → Bool)
    (hlo : v 1 = false ∨ (v 2 && v 4) = true)
    (hhi : (v (4 * M - 5) || v (4 * M - 3)) = false ∨ v (4 * M - 2) = true) :
    YoungCornerSort.applyCEs (fold1 M) v = applyPNet 4 M f4_2 v := by
  let v1 := applyPGate 4 M { u := 2, s := 2 } v
  let v2 := applyPGate 4 M { u := 3, s := 2 } v1
  have hv1_1 : v1 1 = v 1 := by change applyPGate 4 M { u := 2, s := 2 } v 1 = _; rw [applyPGate_2_2]; simp
  have hv1_2 : v1 2 = (v 2 && v 4) := by
    change applyPGate 4 M { u := 2, s := 2 } v 2 = _; rw [applyPGate_2_2]; simp [show 4 < 4 * M by omega]
  have hv2_1 : v2 1 = v 1 := by change applyPGate 4 M { u := 3, s := 2 } v1 1 = _; rw [applyPGate_3_2]; simp [hv1_1]
  have hv2_2 : v2 2 = (v 2 && v 4) := by change applyPGate 4 M { u := 3, s := 2 } v1 2 = _; rw [applyPGate_3_2]; simp [hv1_2]
  have hv1_m5 : v1 (4 * M - 5) = v (4 * M - 5) := by
    change applyPGate 4 M { u := 2, s := 2 } v (4 * M - 5) = _; rw [applyPGate_2_2]; simp [show (4 * M - 5) % 4 = 3 by omega]
  have hv1_m3 : v1 (4 * M - 3) = v (4 * M - 3) := by
    change applyPGate 4 M { u := 2, s := 2 } v (4 * M - 3) = _; rw [applyPGate_2_2]; simp [show (4 * M - 3) % 4 = 1 by omega]
  have hv1_m2 : v1 (4 * M - 2) = v (4 * M - 2) := by
    change applyPGate 4 M { u := 2, s := 2 } v (4 * M - 2) = _; rw [applyPGate_2_2]
    simp [show ¬ (4 * M - 2 + 2 < 4 * M) by omega, show (4 * M - 2) % 4 = 2 by omega]
  have hv2_m3 : v2 (4 * M - 3) = (v (4 * M - 5) || v (4 * M - 3)) := by
    change applyPGate 4 M { u := 3, s := 2 } v1 (4 * M - 3) = _; rw [applyPGate_3_2]
    simp [show (4 * M - 3) % 4 = 1 by omega, show 2 ≤ 4 * M - 3 by omega, show 4 * M - 3 < 4 * M by omega,
          show 4 * M - 3 - 2 = 4 * M - 5 by omega, hv1_m5, hv1_m3]
  have hv2_m2 : v2 (4 * M - 2) = v (4 * M - 2) := by
    change applyPGate 4 M { u := 3, s := 2 } v1 (4 * M - 2) = _; rw [applyPGate_3_2]
    simp [show (4 * M - 2) % 4 = 2 by omega, hv1_m2]
  have hmid : YoungCornerSort.applyCEs ((List.range (M - 2)).map fun i => (4 * (i + 1) + 1, 4 * (i + 1) + 2)) v2 =
      applyPGate 4 M { u := 1, s := 1 } v2 := by
    funext w; rw [applyCEs_mid1 M hM v2 (M - 2) (Nat.le_refl _), applyPGate_1_1]
    by_cases hw1 : w = 1
    · subst hw1; simp only [show 1 % 4 = 1 by decide, show 1 / 4 = 0 by decide, show 1 + 1 < 4 * M by omega,
        show ¬ (1 ≤ 0) by decide, false_and, and_false, true_and, ↓reduceIte, hv2_1, hv2_2]
      rcases hlo with h | h <;> simp [h]
    · by_cases hw2 : w = 2
      · subst hw2; simp only [show 2 % 4 = 2 by decide, show 2 / 4 = 0 by decide, show 2 < 4 * M by omega,
          show ¬ (2 % 4 = 1) by decide, show ¬ (1 ≤ 0) by decide, false_and, and_false, true_and, ↓reduceIte,
          show 2 - 1 = 1 by decide, hv2_1, hv2_2]
        rcases hlo with h | h <;> simp [h]
      · by_cases hwm3 : w = 4 * M - 3
        · subst hwm3
          simp only [show (4 * M - 3) % 4 = 1 by omega, show (4 * M - 3) / 4 = M - 1 by omega,
            show 4 * M - 3 + 1 = 4 * M - 2 by omega, show ¬ (M - 1 < M - 2 + 1) by omega, and_false,
            show 4 * M - 2 < 4 * M by omega, true_and, ↓reduceIte, hv2_m3, hv2_m2]
          rcases hhi with h | h <;> simp [h]
        · by_cases hwm2 : w = 4 * M - 2
          · subst hwm2
            simp only [show (4 * M - 2) % 4 = 2 by omega, show (4 * M - 2) / 4 = M - 1 by omega,
              show 4 * M - 2 - 1 = 4 * M - 3 by omega, show ¬ (2 = 1) by decide, show ¬ (M - 1 < M - 2 + 1) by omega,
              false_and, and_false, show 1 ≤ 4 * M - 2 by omega, show 4 * M - 2 < 4 * M by omega,
              true_and, ↓reduceIte, hv2_m3, hv2_m2]
            rcases hhi with h | h <;> simp [h]
          · by_cases ha : w % 4 = 1 ∧ 1 ≤ w / 4 ∧ w / 4 < M - 2 + 1
            · simp [ha, show w % 4 = 1 ∧ w + 1 < 4 * M by omega]
            · by_cases hb : w % 4 = 2 ∧ 1 ≤ w / 4 ∧ w / 4 < M - 2 + 1
              · simp [hb, show w % 4 = 2 ∧ 1 ≤ w ∧ w < 4 * M by omega]
              · simp [ha, hb, show ¬ (w % 4 = 1 ∧ w + 1 < 4 * M) by omega, show ¬ (w % 4 = 2 ∧ 1 ≤ w ∧ w < 4 * M) by omega]
  unfold fold1; rw [applyPNet_f4_2]; simp only [YoungCornerSort.applyCEs_append]
  have hp : ∀ net u, YoungCornerSort.applyCEs net u = PeriodicMerge.applyCEs net u := fun net u => funext (applyCEs_pm_eq' net u)
  rw [hp (instantiateOne 4 M { u := 2, s := 2 }), hp (instantiateOne 4 M { u := 3, s := 2 }),
      show PeriodicMerge.applyCEs (instantiateOne 4 M { u := 2, s := 2 }) v = v1 from rfl,
      show PeriodicMerge.applyCEs (instantiateOne 4 M { u := 3, s := 2 }) v1 = v2 from rfl,
      hmid, hp]; rfl

end TerminalCapsFold
