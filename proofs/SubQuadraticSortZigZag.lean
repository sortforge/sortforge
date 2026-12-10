module

public import WindowFinisher
public import SubQuadraticSortWrap
public import SubQuadraticSortZigZag1

/-!
# SubQuadraticSortZigZag: Zoom Sweep Soundness & Period-`R` Multi-Zoom Recursion

Continuation of `SubQuadraticSortZigZag1` (pure core Lean 4.35.0, zero Mathlib, zero external
dependencies, zero `sorry`, zero `native_decide`, standard axioms only):
1. Disjoint-pair (`oeOddBlocks`, `oeEvenBlocks`) and sequential (`zigBlocks`, `zagBlocks`)
   sweep soundness for `zoomOeOdd`, `zoomOeEven`, `zoomZigAux`, `zoomZagAux`, and `verifyZoomRow`.
2. General Period-`R` multi-zoom recursion (`exists_periodR_sort`) with leaf handoff to
   `WindowFinisher.final_zigzag_finisher_sorts` + `bitonicSort`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SubQuadraticSortZigZag

open HalverCore AlgebraicHalvers SubQuadraticSortCert SubQuadraticSortBase SubQuadraticSortWrap

/-! ### Disjoint-Pair & Sequential Sweep Soundness for `zoomOeOdd`, `zoomOeEven`, `zoomZigAux`, `zoomZagAux` -/

/-- Disjoint even-start pairs (`oeOddBlocks M m H`) preserve all even boundaries `2*r` and update
    each odd boundary `2*r + 1` identically to applying `H` on `(2*r, 2*r + 1)` alone! -/
theorem oeOddBlocks_boundary_eq (M m : Nat) (H : List (Nat × Nat))
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m) (v : Nat → Bool) :
    (∀ k : Int, k % 2 = 0 →
      prefOnes M m (applyCEs (oeOddBlocks M m H) v) k = prefOnes M m v k ∧
      sufZeros M m (applyCEs (oeOddBlocks M m H) v) k = sufZeros M m v k) ∧
    (∀ k : Int, k % 2 = 1 →
      let vSingle := if 1 ≤ k ∧ k < M then applyCEs (shiftNet ((k - 1).toNat * m) H) v else v
      prefOnes M m (applyCEs (oeOddBlocks M m H) v) k = prefOnes M m vSingle k ∧
      sufZeros M m (applyCEs (oeOddBlocks M m H) v) k = sufZeros M m vSingle k) := by
  -- Prove locality on each disjoint block pair `[2*r*m, (2*r + 2)*m)` by induction on `n ≤ M / 2`!
  have haux : ∀ n, n ≤ M / 2 →
      (∀ w, 2 * n * m ≤ w → applyCEs (oeOddBlocksAux m H n) v w = v w) ∧
      (∀ r, r < n → ∀ i, i < 2 * m →
        applyCEs (oeOddBlocksAux m H n) v (2 * r * m + i) = applyCEs (shiftNet (2 * r * m) H) v (2 * r * m + i)) ∧
      (∀ r, r ≤ n → countOnesRange 0 (2 * r * m) (applyCEs (oeOddBlocksAux m H n) v) = countOnesRange 0 (2 * r * m) v) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ _ => rfl, fun _ h => by omega, fun r hr => by
                have hr0 : r = 0 := by omega
                subst hr0; rfl⟩
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      let v1 := applyCEs (oeOddBlocksAux m H s) v
      have hsh_b : ∀ g ∈ shiftNet (2 * s * m) H,
          2 * s * m ≤ g.1 ∧ g.1 < 2 * (s + 1) * m ∧ 2 * s * m ≤ g.2 ∧ g.2 < 2 * (s + 1) * m := by
        intro g hg; simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'; rw [Nat.mul_add, Nat.add_mul]; omega
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        simp only [oeOddBlocksAux, applyCEs_append]
        rw [applyCEs_outside (fun g hg => ⟨by have := hsh_b g hg; omega, by have := hsh_b g hg; omega⟩) v1]
        exact hih.1 w (by have : 2 * s * m ≤ 2 * (s + 1) * m := Nat.mul_le_mul_right m (by omega); omega)
      · intro r hr i hi
        simp only [oeOddBlocksAux, applyCEs_append]
        by_cases hrs : r = s
        · subst hrs
          exact applyCEs_congr_on (lo := 2 * r * m) (len := 2 * m)
            (fun g hg => ⟨(hsh_b g hg).1, by have := (hsh_b g hg).2.1; rw [Nat.mul_add, Nat.add_mul] at this; omega,
                          (hsh_b g hg).2.2.1, by have := (hsh_b g hg).2.2.2; rw [Nat.mul_add, Nat.add_mul] at this; omega⟩)
            (fun w hw1 _ => hih.1 w hw1) (2 * r * m + i) (by omega) (by omega)
        · rw [applyCEs_outside (fun g hg => by
            have := hsh_b g hg; have hle : (2 * r + 2) * m ≤ 2 * s * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩) v1]
          exact hih.2.1 r (by omega) i hi
      · intro r hr
        simp only [oeOddBlocksAux, applyCEs_append]
        by_cases hrs : r = s + 1
        · subst hrs
          have hsp1 := countOnesRange_add 0 (2 * s * m) (2 * m) (applyCEs (shiftNet (2 * s * m) H) v1)
          have hsp2 := countOnesRange_add 0 (2 * s * m) (2 * m) v
          have hlen : 2 * s * m + 2 * m = 2 * (s + 1) * m := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          rw [Nat.zero_add, hlen] at hsp1 hsp2
          rw [hsp1, hsp2,
              countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hsh_b g hg; omega), Or.inr (by have := hsh_b g hg; omega)⟩) v1,
              hih.2.2 s (Nat.le_refl _),
              countOnesRange_applyCEs_inside (lo := 2 * s * m) (len := 2 * m)
                (fun g hg => ⟨(hsh_b g hg).1, by have := (hsh_b g hg).2.1; omega, (hsh_b g hg).2.2.1, by have := (hsh_b g hg).2.2.2; omega⟩) v1]
          congr 1; exact countOnesRange_congr fun i _ => hih.1 (2 * s * m + i) (by omega)
        · rw [countOnesRange_applyCEs_outside (fun g hg => by
            have := hsh_b g hg; have hle : 2 * r * m ≤ 2 * s * m := Nat.mul_le_mul_right m (by omega)
            exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v1]
          exact hih.2.2 r (by omega)
  have hmain := haux (M / 2) (Nat.le_refl _)
  have hoe_std := oeOddBlocks_valid M m hstd
  have hoe_rng : InRange (M * m) (oeOddBlocks M m H) :=
    fun g hg => ⟨Nat.lt_trans (hoe_std g hg).1 (hoe_std g hg).2, (hoe_std g hg).2⟩
  have hpref_to_suf : ∀ (u w : Nat → Bool) (k : Int),
      countZerosRange 0 (M * m) u = countZerosRange 0 (M * m) w →
      prefOnes M m u k = prefOnes M m w k → sufZeros M m u k = sufZeros M m w k := by
    intro u w k hz hp
    have e1 := prefOnes_sufZeros_eq M m u k
    have e2 := prefOnes_sufZeros_eq M m w k
    omega
  constructor
  · intro k hk
    have hp : prefOnes M m (applyCEs (oeOddBlocks M m H) v) k = prefOnes M m v k := by
      unfold prefOnes
      split <;> try split
      · rfl
      · rw [countOnesRange_applyCEs hoe_rng v]
      · have hkr : k.toNat = 2 * (k.toNat / 2) := by omega
        have hr_le : k.toNat / 2 ≤ M / 2 := by omega
        rw [hkr]; exact hmain.2.2 (k.toNat / 2) hr_le
    exact ⟨hp, hpref_to_suf _ _ k (countZerosRange_applyCEs hoe_rng v) hp⟩
  · intro k hk
    dsimp only
    by_cases hkr : 1 ≤ k ∧ k < M
    · simp only [hkr, and_self, ↓reduceIte]
      have hsh_std : ∀ g ∈ shiftNet ((k - 1).toNat * m) H, g.1 < g.2 ∧ g.2 < M * m := by
        intro g hg; simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'
        have hle : ((k - 1).toNat + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩
      have hsh_rng : InRange (M * m) (shiftNet ((k - 1).toNat * m) H) :=
        fun g hg => ⟨Nat.lt_trans (hsh_std g hg).1 (hsh_std g hg).2, (hsh_std g hg).2⟩
      let r := (k - 1).toNat / 2
      have h2r : 2 * r = (k - 1).toNat := by omega
      have hr_lt : r < M / 2 := by omega
      have hp : prefOnes M m (applyCEs (oeOddBlocks M m H) v) k =
          prefOnes M m (applyCEs (shiftNet ((k - 1).toNat * m) H) v) k := by
        unfold prefOnes
        simp only [show ¬ (k ≤ 0) by omega, show ¬ ((M : Int) ≤ k) by omega, ↓reduceIte]
        have hk_eq : k.toNat = 2 * r + 1 := by omega
        rw [hk_eq, Nat.add_mul, Nat.one_mul, countOnesRange_add, countOnesRange_add, Nat.zero_add]
        have hleft1 : countOnesRange 0 (2 * r * m) (applyCEs (oeOddBlocks M m H) v) = countOnesRange 0 (2 * r * m) v :=
          hmain.2.2 r (by omega)
        have hleft2 : countOnesRange 0 (2 * r * m) (applyCEs (shiftNet ((k - 1).toNat * m) H) v) = countOnesRange 0 (2 * r * m) v :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; rw [← h2r]; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v
        have hmid : countOnesRange (2 * r * m) m (applyCEs (oeOddBlocks M m H) v) =
            countOnesRange (2 * r * m) m (applyCEs (shiftNet ((k - 1).toNat * m) H) v) := by
          apply countOnesRange_congr; intro i hi
          rw [← h2r]; exact hmain.2.1 r hr_lt i (by omega)
        rw [hleft1, hleft2, hmid]
      exact ⟨hp, hpref_to_suf _ _ k (by rw [countZerosRange_applyCEs hoe_rng v, countZerosRange_applyCEs hsh_rng v]) hp⟩
    · simp only [hkr, ↓reduceIte]
      have hp : prefOnes M m (applyCEs (oeOddBlocks M m H) v) k = prefOnes M m v k := by
        unfold prefOnes; split <;> try split
        · rfl
        · rw [countOnesRange_applyCEs hoe_rng v]
        · omega
      exact ⟨hp, hpref_to_suf _ _ k (countZerosRange_applyCEs hoe_rng v) hp⟩

theorem oeEvenBlocks_boundary_eq (M m : Nat) (H : List (Nat × Nat))
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m) (v : Nat → Bool) :
    (∀ k : Int, k % 2 = 1 →
      prefOnes M m (applyCEs (oeEvenBlocks M m H) v) k = prefOnes M m v k ∧
      sufZeros M m (applyCEs (oeEvenBlocks M m H) v) k = sufZeros M m v k) ∧
    (∀ k : Int, k % 2 = 0 →
      let vSingle := if 1 ≤ k ∧ k < M then applyCEs (shiftNet ((k - 1).toNat * m) H) v else v
      prefOnes M m (applyCEs (oeEvenBlocks M m H) v) k = prefOnes M m vSingle k ∧
      sufZeros M m (applyCEs (oeEvenBlocks M m H) v) k = sufZeros M m vSingle k) := by
  -- Identical locality proof on shifted disjoint pairs `[(2*r + 1)*m, (2*r + 3)*m)`!
  have haux : ∀ n, n ≤ (M - 1) / 2 →
      (∀ w, w < m ∨ (2 * n + 1) * m ≤ w → applyCEs (oeEvenBlocksAux m H n) v w = v w) ∧
      (∀ r, r < n → ∀ i, i < 2 * m →
        applyCEs (oeEvenBlocksAux m H n) v ((2 * r + 1) * m + i) = applyCEs (shiftNet ((2 * r + 1) * m) H) v ((2 * r + 1) * m + i)) ∧
      (∀ r, r ≤ n → countOnesRange 0 ((2 * r + 1) * m) (applyCEs (oeEvenBlocksAux m H n) v) = countOnesRange 0 ((2 * r + 1) * m) v) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ _ => rfl, fun _ h => by omega, fun r hr => by
                have hr0 : r = 0 := by omega
                subst hr0; rfl⟩
    | succ s ih =>
      intro hs
      have hih := ih (by omega)
      let v1 := applyCEs (oeEvenBlocksAux m H s) v
      have hsh_b : ∀ g ∈ shiftNet ((2 * s + 1) * m) H,
          (2 * s + 1) * m ≤ g.1 ∧ g.1 < (2 * (s + 1) + 1) * m ∧
          (2 * s + 1) * m ≤ g.2 ∧ g.2 < (2 * (s + 1) + 1) * m := by
        intro g hg; simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'
        have e : (2 * s + 1) * m + 2 * m = (2 * (s + 1) + 1) * m := by rw [← Nat.add_mul]; congr 1
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        simp only [oeEvenBlocksAux, applyCEs_append]
        rw [applyCEs_outside (fun g hg => by
          have := hsh_b g hg
          have hm1 : m ≤ (2 * s + 1) * m := Nat.le_mul_of_pos_left m (by omega)
          rcases hw with hlt | hge <;> exact ⟨by omega, by omega⟩) v1]
        exact hih.1 w (by
          rcases hw with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr (by have : (2 * s + 1) * m ≤ (2 * (s + 1) + 1) * m := Nat.mul_le_mul_right m (by omega); omega))
      · intro r hr i hi
        simp only [oeEvenBlocksAux, applyCEs_append]
        by_cases hrs : r = s
        · subst hrs
          exact applyCEs_congr_on (lo := (2 * r + 1) * m) (len := 2 * m)
            (fun g hg => by
              have := hsh_b g hg
              have e : (2 * r + 1) * m + 2 * m = (2 * (r + 1) + 1) * m := by rw [← Nat.add_mul]; congr 1
              omega)
            (fun w hw1 _ => hih.1 w (Or.inr hw1)) ((2 * r + 1) * m + i) (by omega) (by omega)
        · rw [applyCEs_outside (fun g hg => by
            have := hsh_b g hg; have hle : (2 * r + 1 + 2) * m ≤ (2 * s + 1) * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩) v1]
          exact hih.2.1 r (by omega) i hi
      · intro r hr
        simp only [oeEvenBlocksAux, applyCEs_append]
        by_cases hrs : r = s + 1
        · subst hrs
          have hlen : (2 * s + 1) * m + 2 * m = (2 * (s + 1) + 1) * m := by rw [← Nat.add_mul]; congr 1
          have hsp1 := countOnesRange_add 0 ((2 * s + 1) * m) (2 * m) (applyCEs (shiftNet ((2 * s + 1) * m) H) v1)
          have hsp2 := countOnesRange_add 0 ((2 * s + 1) * m) (2 * m) v
          rw [Nat.zero_add, hlen] at hsp1 hsp2
          rw [hsp1, hsp2,
              countOnesRange_applyCEs_outside (fun g hg => ⟨Or.inr (by have := hsh_b g hg; omega), Or.inr (by have := hsh_b g hg; omega)⟩) v1,
              hih.2.2 s (Nat.le_refl _),
              countOnesRange_applyCEs_inside (lo := (2 * s + 1) * m) (len := 2 * m)
                (fun g hg => by have := hsh_b g hg; omega) v1]
          congr 1; exact countOnesRange_congr fun i _ => hih.1 ((2 * s + 1) * m + i) (Or.inr (by omega))
        · rw [countOnesRange_applyCEs_outside (fun g hg => by
            have := hsh_b g hg; have hle : (2 * r + 1) * m ≤ (2 * s + 1) * m := Nat.mul_le_mul_right m (by omega)
            exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v1]
          exact hih.2.2 r (by omega)
  have hmain := haux ((M - 1) / 2) (Nat.le_refl _)
  have hoe_std := oeEvenBlocks_valid M m hstd
  have hoe_rng : InRange (M * m) (oeEvenBlocks M m H) :=
    fun g hg => ⟨Nat.lt_trans (hoe_std g hg).1 (hoe_std g hg).2, (hoe_std g hg).2⟩
  have hpref_to_suf : ∀ (u w : Nat → Bool) (k : Int),
      countZerosRange 0 (M * m) u = countZerosRange 0 (M * m) w →
      prefOnes M m u k = prefOnes M m w k → sufZeros M m u k = sufZeros M m w k := by
    intro u w k hz hp
    have e1 := prefOnes_sufZeros_eq M m u k
    have e2 := prefOnes_sufZeros_eq M m w k
    omega
  constructor
  · intro k hk
    have hp : prefOnes M m (applyCEs (oeEvenBlocks M m H) v) k = prefOnes M m v k := by
      unfold prefOnes; split <;> try split
      · rfl
      · rw [countOnesRange_applyCEs hoe_rng v]
      · have hkr : k.toNat = 2 * ((k.toNat - 1) / 2) + 1 := by omega
        have hr_le : (k.toNat - 1) / 2 ≤ (M - 1) / 2 := by omega
        rw [hkr]; exact hmain.2.2 ((k.toNat - 1) / 2) hr_le
    exact ⟨hp, hpref_to_suf _ _ k (countZerosRange_applyCEs hoe_rng v) hp⟩
  · intro k hk
    dsimp only
    by_cases hkr : 1 ≤ k ∧ k < M
    · simp only [hkr, and_self, ↓reduceIte]
      have hsh_std : ∀ g ∈ shiftNet ((k - 1).toNat * m) H, g.1 < g.2 ∧ g.2 < M * m := by
        intro g hg; simp only [shiftNet, List.mem_map] at hg
        rcases hg with ⟨g', hg', rfl⟩; have := hstd g' hg'
        have hle : ((k - 1).toNat + 2) * m ≤ M * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_mul] at hle; exact ⟨by omega, by omega⟩
      have hsh_rng : InRange (M * m) (shiftNet ((k - 1).toNat * m) H) :=
        fun g hg => ⟨Nat.lt_trans (hsh_std g hg).1 (hsh_std g hg).2, (hsh_std g hg).2⟩
      let r := ((k - 1).toNat - 1) / 2
      have h2r : 2 * r + 1 = (k - 1).toNat := by omega
      have hr_lt : r < (M - 1) / 2 := by omega
      have hp : prefOnes M m (applyCEs (oeEvenBlocks M m H) v) k =
          prefOnes M m (applyCEs (shiftNet ((k - 1).toNat * m) H) v) k := by
        unfold prefOnes
        simp only [show ¬ (k ≤ 0) by omega, show ¬ ((M : Int) ≤ k) by omega, ↓reduceIte]
        have hk_eq : k.toNat = (2 * r + 1) + 1 := by omega
        rw [hk_eq, Nat.add_mul, Nat.one_mul, countOnesRange_add, countOnesRange_add, Nat.zero_add]
        have hleft1 : countOnesRange 0 ((2 * r + 1) * m) (applyCEs (oeEvenBlocks M m H) v) = countOnesRange 0 ((2 * r + 1) * m) v :=
          hmain.2.2 r (by omega)
        have hleft2 : countOnesRange 0 ((2 * r + 1) * m) (applyCEs (shiftNet ((k - 1).toNat * m) H) v) = countOnesRange 0 ((2 * r + 1) * m) v :=
          countOnesRange_applyCEs_outside (fun g hg => by
            simp only [shiftNet, List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; rw [← h2r]; exact ⟨Or.inr (by omega), Or.inr (by omega)⟩) v
        have hmid : countOnesRange ((2 * r + 1) * m) m (applyCEs (oeEvenBlocks M m H) v) =
            countOnesRange ((2 * r + 1) * m) m (applyCEs (shiftNet ((k - 1).toNat * m) H) v) := by
          apply countOnesRange_congr; intro i hi
          rw [← h2r]; exact hmain.2.1 r hr_lt i (by omega)
        rw [hleft1, hleft2, hmid]
      exact ⟨hp, hpref_to_suf _ _ k (by rw [countZerosRange_applyCEs hoe_rng v, countZerosRange_applyCEs hsh_rng v]) hp⟩
    · simp only [hkr, ↓reduceIte]
      have hp : prefOnes M m (applyCEs (oeEvenBlocks M m H) v) k = prefOnes M m v k := by
        unfold prefOnes; split <;> try split
        · rfl
        · rw [countOnesRange_applyCEs hoe_rng v]
        · omega
      exact ⟨hp, hpref_to_suf _ _ k (countZerosRange_applyCEs hoe_rng v) hp⟩

theorem zoomOeOdd_sound {M m : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (base : Int) (hbase : base % 2 = 0) (ps : List (Nat × Nat))
    (h : HoldsPS M m v base ps) :
    (zoomOeOdd t11d ps).length = ps.length ∧
    HoldsPS M m (applyCEs (oeOddBlocks M m H) v) base (zoomOeOdd t11d ps) := by
  have hbe := oeOddBlocks_boundary_eq M m H hstd v
  have hoe_std := oeOddBlocks_valid M m hstd
  have haux : ∀ n, ∀ (b : Int) (xs : List (Nat × Nat)), xs.length = n → b % 2 = 0 → HoldsPS M m v b xs →
      (zoomOeOdd t11d xs).length = xs.length ∧
      HoldsPS M m (applyCEs (oeOddBlocks M m H) v) b (zoomOeOdd t11d xs) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b xs hlen hb hxs
      match xs with
      | [] => exact ⟨rfl, fun _ hi => by cases hi⟩
      | [a] =>
        refine ⟨rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simpa [zoomOeOdd] using hi
        subst hi0
        have he := hbe.1 b hb
        simpa [zoomOeOdd, he.1, he.2] using hxs 0 (by simp)
      | [a, b0] =>
        refine ⟨rfl, fun i hi => ?_⟩
        have hi_lt : i < 2 := by simpa [zoomOeOdd] using hi
        cases i with
        | zero => have he := hbe.1 b hb; simpa [zoomOeOdd, he.1, he.2] using hxs 0 (by simp)
        | succ i' =>
          have hi'0 : i' = 0 := by omega
          subst hi'0
          have h1 := hxs 1 (by simp)
          exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hoe_std v _)) h1.1,
                 Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hoe_std v _)) h1.2⟩
      | a :: b0 :: c :: more =>
        have hrec := ih (c :: more).length (by simp only [List.length_cons] at hlen ⊢; omega) (b + 2) (c :: more) rfl (by omega) (fun k hk => by
          have := hxs (k + 2) (by simpa using hk)
          have _heq : b + ((k + 2 : Nat) : Int) = (b + 2) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        refine ⟨by simp [zoomOeOdd, hrec.1], ?_⟩
        intro i hi
        rw [zoomOeOdd] at hi ⊢
        simp only [eagerReduce_eq, nat_add_eq, nat_sub_eq, natMin_eq_min] at hi ⊢
        cases i with
        | zero =>
          have he := hbe.1 b hb
          simpa [he.1, he.2] using hxs 0 (by simp)
        | succ i1 =>
          cases i1 with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_cons_zero]
            have ha := hxs 0 (by simp)
            have hb0 := hxs 1 (by simp)
            have hc := hxs 2 (by simp)
            simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero, List.getD_cons_succ] at ha hb0 hc
            have hodd : (b + 1) % 2 = 1 := by omega
            have hstep := hbe.2 (b + 1) hodd
            rw [show b + ((1 : Nat) : Int) = b + 1 by omega, hstep.1, hstep.2]
            exact single_pair_halver_update hSCm hstd ht11 v (b + 1)
              (by have _heq : b + 1 - 1 = b := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.1) | (rw [← _heq]; exact ha.1))
              (by have _heq : b + ((1 : Nat) : Int) = b + 1 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb0.1) | (rw [← _heq]; exact hb0.1))
              (by have _heq : b + 1 + 1 = b + ((2 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc.1) | (rw [← _heq]; exact hc.1))
              (by have _heq : b + 1 - 1 = b := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.2) | (rw [← _heq]; exact ha.2))
              (by have _heq : b + ((1 : Nat) : Int) = b + 1 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb0.2) | (rw [← _heq]; exact hb0.2))
              (by have _heq : b + 1 + 1 = b + ((2 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc.2) | (rw [← _heq]; exact hc.2))
              _ ⟨fun h => by simp [h], fun h => by simp [show ¬ (1 ≤ b + 1 ∧ b + 1 < M) by omega]⟩
          | succ i2 =>
            have hi2 : i2 < (zoomOeOdd t11d (c :: more)).length := by simpa using hi
            have h2 := hrec.2 i2 hi2
            have _heq : b + ((i2 + 2 : Nat) : Int) = (b + 2) + (i2 : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact h2) | (rw [← _heq]; exact h2)
  exact haux ps.length base ps rfl hbase h

theorem zoomOeEven_sound {M m : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (base : Int) (hbase : base % 2 = 0) (ps : List (Nat × Nat))
    (h : HoldsPS M m v base ps) :
    (zoomOeEven t11d ps).length = ps.length ∧
    HoldsPS M m (applyCEs (oeEvenBlocks M m H) v) base (zoomOeEven t11d ps) := by
  have hbe := oeEvenBlocks_boundary_eq M m H hstd v
  have hoe_std := oeEvenBlocks_valid M m hstd
  have haux : ∀ n, ∀ (b : Int) (xs : List (Nat × Nat)), xs.length = n → b % 2 = 1 → HoldsPS M m v b xs →
      (zoomOeOdd t11d xs).length = xs.length ∧
      HoldsPS M m (applyCEs (oeEvenBlocks M m H) v) b (zoomOeOdd t11d xs) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b xs hlen hb hxs
      match xs with
      | [] => exact ⟨rfl, fun _ hi => by cases hi⟩
      | [a] =>
        refine ⟨rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simpa [zoomOeOdd] using hi
        subst hi0
        have he := hbe.1 b hb
        simpa [zoomOeOdd, he.1, he.2] using hxs 0 (by simp)
      | [a, b0] =>
        refine ⟨rfl, fun i hi => ?_⟩
        have hi_lt : i < 2 := by simpa [zoomOeOdd] using hi
        cases i with
        | zero => have he := hbe.1 b hb; simpa [zoomOeOdd, he.1, he.2] using hxs 0 (by simp)
        | succ i' =>
          have hi'0 : i' = 0 := by omega
          subst hi'0
          have h1 := hxs 1 (by simp)
          exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hoe_std v _)) h1.1,
                 Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hoe_std v _)) h1.2⟩
      | a :: b0 :: c :: more =>
        have hrec := ih (c :: more).length (by simp only [List.length_cons] at hlen ⊢; omega) (b + 2) (c :: more) rfl (by omega) (fun k hk => by
          have := hxs (k + 2) (by simpa using hk)
          have _heq : b + ((k + 2 : Nat) : Int) = (b + 2) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        refine ⟨by simp [zoomOeOdd, hrec.1], ?_⟩
        intro i hi
        rw [zoomOeOdd] at hi ⊢
        simp only [eagerReduce_eq, nat_add_eq, nat_sub_eq, natMin_eq_min] at hi ⊢
        cases i with
        | zero =>
          have he := hbe.1 b hb
          simpa [he.1, he.2] using hxs 0 (by simp)
        | succ i1 =>
          cases i1 with
          | zero =>
            simp only [List.getD_cons_succ, List.getD_cons_zero]
            have ha := hxs 0 (by simp)
            have hb0 := hxs 1 (by simp)
            have hc := hxs 2 (by simp)
            simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero, List.getD_cons_succ] at ha hb0 hc
            have heven : (b + 1) % 2 = 0 := by omega
            have hstep := hbe.2 (b + 1) heven
            rw [show b + ((1 : Nat) : Int) = b + 1 by omega, hstep.1, hstep.2]
            exact single_pair_halver_update hSCm hstd ht11 v (b + 1)
              (by have _heq : b + 1 - 1 = b := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.1) | (rw [← _heq]; exact ha.1))
              (by have _heq : b + ((1 : Nat) : Int) = b + 1 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb0.1) | (rw [← _heq]; exact hb0.1))
              (by have _heq : b + 1 + 1 = b + ((2 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc.1) | (rw [← _heq]; exact hc.1))
              (by have _heq : b + 1 - 1 = b := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.2) | (rw [← _heq]; exact ha.2))
              (by have _heq : b + ((1 : Nat) : Int) = b + 1 := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb0.2) | (rw [← _heq]; exact hb0.2))
              (by have _heq : b + 1 + 1 = b + ((2 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc.2) | (rw [← _heq]; exact hc.2))
              _ ⟨fun h => by simp [h], fun h => by simp [show ¬ (1 ≤ b + 1 ∧ b + 1 < M) by omega]⟩
          | succ i2 =>
            have hi2 : i2 < (zoomOeOdd t11d (c :: more)).length := by simpa using hi
            have h2 := hrec.2 i2 hi2
            have _heq : b + ((i2 + 2 : Nat) : Int) = (b + 2) + (i2 : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact h2) | (rw [← _heq]; exact h2)
  cases ps with
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons a rest =>
    have hrec := haux rest.length (base + 1) rest rfl (by omega) (fun k hk => by
      have := h (k + 1) (by simpa using hk)
      have _heq : base + ((k + 1 : Nat) : Int) = (base + 1) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
    refine ⟨by simp [zoomOeEven, hrec.1], ?_⟩
    intro i hi
    cases i with
    | zero =>
      have h0 := h 0 (by simp)
      simp only [Int.ofNat_zero, Int.add_zero, zoomOeEven, List.getD_cons_zero] at h0 ⊢
      exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hoe_std v _)) h0.1,
             Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hoe_std v _)) h0.2⟩
    | succ i' =>
      have hi' : i' < (zoomOeOdd t11d rest).length := by simpa [zoomOeEven] using hi
      have h2 := hrec.2 i' hi'
      have _heq : base + ((i' + 1 : Nat) : Int) = (base + 1) + (i' : Int) := by omega
      simp only [zoomOeEven, List.getD_cons_succ]
      rw [_heq]; exact h2

/-- Single-cell dual clamp soundness (used inside both `zoomZigGo` and `zoomZagAux`). -/
theorem zoomClampDual_cell {M m shLo shHi : Nat} {v : Nat → Bool} {base : Int} (j : Nat) {p s : Nat}
    (hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int))
    (hshHi : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int))
    (hp : prefOnes M m v (base + (j : Int)) * SC ≤ p * m)
    (hs : sufZeros M m v (base + (j : Int)) * SC ≤ s * m) :
    let pv2 := min p ((s + j * SC) - shLo)
    let sv2 := min s ((pv2 + shHi) - j * SC)
    prefOnes M m v (base + (j : Int)) * SC ≤ pv2 * m ∧
    sufZeros M m v (base + (j : Int)) * SC ≤ sv2 * m := by
  have hgs := prefOnes_sufZeros_eq M m v (base + (j : Int))
  have hgsSC : (prefOnes M m v (base + (j : Int)) * SC : Int) +
      ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) =
      (sufZeros M m v (base + (j : Int)) * SC : Int) + (j * SC * m : Int) := by
    have h1 := congrArg (· * (SC : Int)) hgs
    have e1 : (base + (j : Int)) * (m : Int) = base * (m : Int) + (j : Int) * (m : Int) := Int.add_mul ..
    rw [e1] at h1
    have e2 : (base * (m : Int) + (j : Int) * (m : Int)) * (SC : Int) =
        base * (m : Int) * (SC : Int) + (j : Int) * (SC : Int) * (m : Int) := by
      rw [Int.add_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have e3 : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) =
        (countZerosRange 0 (M * m) v : Int) * (SC : Int) - base * (m : Int) * (SC : Int) := Int.sub_mul ..
    rw [e3]; rw [Int.add_mul, Int.add_mul, e2] at h1; omega
  have hp_dual : prefOnes M m v (base + (j : Int)) * SC ≤ ((s + j * SC) - shLo) * m := by
    have h1 : ((prefOnes M m v (base + (j : Int)) * SC : Nat) : Int) ≤ (((s + j * SC) * m : Nat) : Int) - ((shLo * m : Nat) : Int) := by
      have hsI : (sufZeros M m v (base + (j : Int)) * SC : Int) ≤ (s * m : Int) := by
        have := Int.ofNat_le.mpr hs; simpa only [Int.natCast_mul] using this
      simp only [Int.natCast_add, Int.natCast_mul] at hgsSC ⊢; rw [Int.add_mul]; omega
    rw [Nat.sub_mul]; omega
  let pv2 := min p ((s + j * SC) - shLo)
  have hpv2 : prefOnes M m v (base + (j : Int)) * SC ≤ pv2 * m := by
    dsimp only [pv2]
    by_cases h' : p ≤ (s + j * SC) - shLo
    · rw [Nat.min_eq_left h']; exact hp
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h')]; exact hp_dual
  have hs_dual : sufZeros M m v (base + (j : Int)) * SC ≤ ((pv2 + shHi) - j * SC) * m := by
    have h1 : ((sufZeros M m v (base + (j : Int)) * SC : Nat) : Int) ≤ (((pv2 + shHi) * m : Nat) : Int) - ((j * SC * m : Nat) : Int) := by
      have hpI : (prefOnes M m v (base + (j : Int)) * SC : Int) ≤ (pv2 * m : Int) := by
        have := Int.ofNat_le.mpr hpv2; simpa only [Int.natCast_mul] using this
      simp only [Int.natCast_add, Int.natCast_mul] at hgsSC ⊢; rw [Int.add_mul]; omega
    rw [Nat.sub_mul]; omega
  refine ⟨hpv2, ?_⟩
  by_cases h' : s ≤ (pv2 + shHi) - j * SC
  · rw [Nat.min_eq_left h']; exact hs
  · rw [Nat.min_eq_right (Nat.le_of_not_ge h')]; exact hs_dual

/-- Single-step locality of `zigBlocks M m H` at boundary `k : Int`:
    given `a` holding for `vAfter` at `k - 1` and `b, c` holding for `v` at `k, k + 1`,
    we get both `pv` and `sv` for `vAfter` at `k`! -/
theorem zigBlocks_single_step_ps {M m : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (k : Int) {a b c : Nat × Nat}
    (ha1 : prefOnes M m (applyCEs (zigBlocks M m H) v) (k - 1) * SC ≤ a.1 * m)
    (ha2 : sufZeros M m (applyCEs (zigBlocks M m H) v) (k - 1) * SC ≤ a.2 * m)
    (hb1 : prefOnes M m v k * SC ≤ b.1 * m)
    (hb2 : sufZeros M m v k * SC ≤ b.2 * m)
    (hc1 : prefOnes M m v (k + 1) * SC ≤ c.1 * m)
    (hc2 : sufZeros M m v (k + 1) * SC ≤ c.2 * m) :
    prefOnes M m (applyCEs (zigBlocks M m H) v) k * SC ≤ min b.1 (a.1 + t11d (c.1 - a.1)) * m ∧
    sufZeros M m (applyCEs (zigBlocks M m H) v) k * SC ≤ min b.2 (c.2 + t11d (a.2 - c.2)) * m := by
  let vAfter := applyCEs (zigBlocks M m H) v
  have hzig_std := zigBlocks_valid M m hstd
  have hzig_rng : InRange (M * m) (zigBlocks M m H) :=
    fun g hg => ⟨Nat.lt_trans (hzig_std g hg).1 (hzig_std g hg).2, (hzig_std g hg).2⟩
  have hz_after : countZerosRange 0 (M * m) vAfter = countZerosRange 0 (M * m) v :=
    countZerosRange_applyCEs hzig_rng v
  have ho_after : countOnesRange 0 (M * m) vAfter = countOnesRange 0 (M * m) v :=
    countOnesRange_applyCEs hzig_rng v
  have hp_to_s : ∀ (u w : Nat → Bool) (j : Int),
      countZerosRange 0 (M * m) u = countZerosRange 0 (M * m) w →
      prefOnes M m u j = prefOnes M m w j → sufZeros M m u j = sufZeros M m w j := by
    intro u w j hz hp
    have e1 := prefOnes_sufZeros_eq M m u j
    have e2 := prefOnes_sufZeros_eq M m w j
    omega
  by_cases hk_in : 1 ≤ k ∧ k < M
  · let r := (k - 1).toNat
    have hr_le : r + 1 ≤ M - 1 := by omega
    let v1 := applyCEs (zigBlocksAux m H r) v
    let v2 := applyCEs (shiftNet (r * m) H) v1
    have hv2_eq : applyCEs (zigBlocksAux m H (r + 1)) v = v2 := by
      simp [zigBlocksAux, applyCEs_append, v2, v1]
    have hloc := zigBlocksAux_locality M m H hstd r (by omega) v
    have hv1_std := zigBlocksAux_valid M m r (by omega) hstd
    have hv1_rng : InRange (M * m) (zigBlocksAux m H r) :=
      fun g hg => ⟨Nat.lt_trans (hv1_std g hg).1 (hv1_std g hg).2, (hv1_std g hg).2⟩
    have hv2_std := zigBlocksAux_valid M m (r + 1) hr_le hstd
    have hv2_rng : InRange (M * m) (zigBlocksAux m H (r + 1)) :=
      fun g hg => ⟨Nat.lt_trans (hv2_std g hg).1 (hv2_std g hg).2, (hv2_std g hg).2⟩
    have hz_v1 : countZerosRange 0 (M * m) v1 = countZerosRange 0 (M * m) v :=
      countZerosRange_applyCEs hv1_rng v
    have hz_v2 : countZerosRange 0 (M * m) v2 = countZerosRange 0 (M * m) v := by
      rw [← hv2_eq]; exact countZerosRange_applyCEs hv2_rng v
    -- `v1` matches `vAfter` at `k - 1`, and matches `v` at `k` and `k + 1`!
    have hp_km1 : prefOnes M m v1 (k - 1) = prefOnes M m vAfter (k - 1) := by
      unfold prefOnes; split <;> try split
      · rfl
      · omega
      · have hre : (k - 1).toNat = r := rfl
        rw [hre]; symm
        exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact zigBlocks_prefix_eq_aux M m H hstd r (by omega) v i hi
    have hs_km1 : sufZeros M m v1 (k - 1) = sufZeros M m vAfter (k - 1) :=
      hp_to_s v1 vAfter (k - 1) (by omega) hp_km1
    have hp_k : prefOnes M m v1 k = prefOnes M m v k := by
      unfold prefOnes; simp only [show ¬ (k ≤ 0) by omega, show ¬ ((M : Int) ≤ k) by omega, ↓reduceIte]
      rw [show k.toNat = r + 1 by omega]; exact hloc.2
    have hs_k : sufZeros M m v1 k = sufZeros M m v k := hp_to_s v1 v k hz_v1 hp_k
    have hp_kp1 : prefOnes M m v1 (k + 1) = prefOnes M m v (k + 1) := by
      unfold prefOnes; split <;> try split
      · rfl
      · congr 1; exact countOnesRange_applyCEs hv1_rng v
      · have hk1 : (k + 1).toNat = (r + 1) + 1 := by omega
        rw [hk1, Nat.add_mul, Nat.one_mul, countOnesRange_add, countOnesRange_add, Nat.zero_add, hloc.2]
        congr 1; exact countOnesRange_congr fun i _ => hloc.1 ((r + 1) * m + i) (by omega)
    have hs_kp1 : sufZeros M m v1 (k + 1) = sufZeros M m v (k + 1) := hp_to_s v1 v (k + 1) hz_v1 hp_kp1
    -- `vAfter` matches `v2` at `k`!
    have hp_out : prefOnes M m vAfter k = prefOnes M m v2 k := by
      unfold prefOnes; simp only [show ¬ (k ≤ 0) by omega, show ¬ ((M : Int) ≤ k) by omega, ↓reduceIte]
      rw [show k.toNat = r + 1 by omega, ← hv2_eq]
      exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact zigBlocks_prefix_eq_aux M m H hstd (r + 1) hr_le v i hi
    have hs_out : sufZeros M m vAfter k = sufZeros M m v2 k := hp_to_s vAfter v2 k (by omega) hp_out
    rw [hp_out, hs_out]
    exact single_pair_halver_update hSCm hstd ht11 v1 k
      (by rw [hp_km1]; exact ha1) (by rw [hp_k]; exact hb1) (by rw [hp_kp1]; exact hc1)
      (by rw [hs_km1]; exact ha2) (by rw [hs_k]; exact hb2) (by rw [hs_kp1]; exact hc2)
      v2 ⟨fun _ => rfl, fun h => by omega⟩
  · by_cases hk0 : k ≤ 0
    · have hp_km1 : prefOnes M m v (k - 1) = prefOnes M m vAfter (k - 1) := by simp [prefOnes, show k - 1 ≤ 0 by omega]
      have hs_km1 : sufZeros M m v (k - 1) = sufZeros M m vAfter (k - 1) := hp_to_s v vAfter (k - 1) hz_after.symm hp_km1
      have hp_k : prefOnes M m vAfter k = prefOnes M m v k := by simp [prefOnes, hk0]
      have hs_k : sufZeros M m vAfter k = sufZeros M m v k := hp_to_s vAfter v k hz_after hp_k
      rw [hp_k, hs_k]
      exact single_pair_halver_update hSCm hstd ht11 v k
        (by rw [hp_km1]; exact ha1) hb1 hc1 (by rw [hs_km1]; exact ha2) hb2 hc2
        v ⟨fun h => by omega, fun _ => rfl⟩
    · have hkM : (M : Int) ≤ k := by omega
      have hp_k : prefOnes M m vAfter k = prefOnes M m v k := by
        unfold prefOnes; simp only [hk0, hkM, ↓reduceIte, ho_after]
      have hs_k : sufZeros M m vAfter k = sufZeros M m v k := hp_to_s vAfter v k hz_after hp_k
      have hp_kp1 : prefOnes M m vAfter (k + 1) = prefOnes M m v (k + 1) := by
        unfold prefOnes; simp only [show ¬ (k + 1 ≤ 0) by omega, show (M : Int) ≤ k + 1 by omega, ↓reduceIte, ho_after]
      have hs_kp1 : sufZeros M m vAfter (k + 1) = sufZeros M m v (k + 1) := hp_to_s vAfter v (k + 1) hz_after hp_kp1
      exact single_pair_halver_update hSCm hstd ht11 vAfter k
        ha1 (by rw [hp_k]; exact hb1) (by rw [hp_kp1]; exact hc1)
        ha2 (by rw [hs_k]; exact hb2) (by rw [hs_kp1]; exact hc2)
        vAfter ⟨fun h => by omega, fun _ => rfl⟩

theorem zoomZigAux_sound {M m shLo shHi : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (base : Int)
    (hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int))
    (hshHi : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int))
    (ps : List (Nat × Nat)) (h : HoldsPS M m v base ps) :
    (zoomZigAux t11d shLo shHi ps).length = ps.length ∧
    HoldsPS M m (applyCEs (zigBlocks M m H) v) base (zoomZigAux t11d shLo shHi ps) := by
  let vAfter := applyCEs (zigBlocks M m H) v
  have hzig_std := zigBlocks_valid M m hstd
  have hzig_rng : InRange (M * m) (zigBlocks M m H) :=
    fun g hg => ⟨Nat.lt_trans (hzig_std g hg).1 (hzig_std g hg).2, (hzig_std g hg).2⟩
  have hz_eq : countZerosRange 0 (M * m) vAfter = countZerosRange 0 (M * m) v :=
    countZerosRange_applyCEs hzig_rng v
  have hshLo' : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) vAfter : Int) - base * (m : Int)) * (SC : Int) := by
    rwa [hz_eq]
  have hshHi' : ((countZerosRange 0 (M * m) vAfter : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int) := by
    rwa [hz_eq]
  have hgo : ∀ (xs : List (Nat × Nat)) (a : Nat × Nat) (j : Nat),
      1 ≤ j →
      prefOnes M m vAfter (base + ((j - 1 : Nat) : Int)) * SC ≤ a.1 * m →
      sufZeros M m vAfter (base + ((j - 1 : Nat) : Int)) * SC ≤ a.2 * m →
      HoldsPS M m v (base + (j : Int)) xs →
      (zoomZigGo t11d shLo shHi a j xs).length = xs.length + 1 ∧
      HoldsPS M m vAfter (base + ((j - 1 : Nat) : Int)) (zoomZigGo t11d shLo shHi a j xs) := by
    intro xs
    induction xs with
    | nil =>
      intro a j hj ha1 ha2 _
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by simpa [zoomZigGo] using hi
      subst hi0; simpa using ⟨ha1, ha2⟩
    | cons b rest ih =>
      cases rest with
      | nil =>
        intro a j hj ha1 ha2 hxs
        refine ⟨rfl, fun i hi => ?_⟩
        have hilt : i < 2 := by simpa [zoomZigGo] using hi
        cases i with
        | zero => simpa using ⟨ha1, ha2⟩
        | succ i' =>
          have hi0 : i' = 0 := by omega
          subst hi0
          have hb := hxs 0 (by simp)
          simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero] at hb
          simp only [zoomZigGo, List.getD_cons_succ, List.getD_cons_zero,
            show base + ((j - 1 : Nat) : Int) + ((1 : Nat) : Int) = base + (j : Int) by omega]
          exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v _)) hb.1,
                 Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzig_std v _)) hb.2⟩
      | cons c more =>
        intro a j hj ha1 ha2 hxs
        have hb := hxs 0 (by simp)
        have hc := hxs 1 (by simp)
        simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero, List.getD_cons_succ] at hb hc
        have hstep := zigBlocks_single_step_ps hSCm hstd ht11 v (base + (j : Int))
          (by rw [show base + (j : Int) - 1 = base + ((j - 1 : Nat) : Int) by omega]; exact ha1)
          (by rw [show base + (j : Int) - 1 = base + ((j - 1 : Nat) : Int) by omega]; exact ha2)
          hb.1 hb.2
          (by rw [show base + (j : Int) + 1 = base + (j : Int) + ((1 : Nat) : Int) by omega]; exact hc.1)
          (by rw [show base + (j : Int) + 1 = base + (j : Int) + ((1 : Nat) : Int) by omega]; exact hc.2)
        have hcl := zoomClampDual_cell j hshLo' hshHi' hstep.1 hstep.2
        let pv := min b.1 (a.1 + t11d (c.1 - a.1))
        let sv := min b.2 (c.2 + t11d (a.2 - c.2))
        let pv2 := min pv ((sv + j * SC) - shLo)
        let sv2 := min sv ((pv2 + shHi) - j * SC)
        have hrec := ih (pv2, sv2) (j + 1) (by omega)
          hcl.1 hcl.2 (fun k hk => by
            have := hxs (k + 1) (by simpa using hk)
            have _heq : base + (j : Int) + ((k + 1 : Nat) : Int) = base + ((j + 1 : Nat) : Int) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
        have hgo_eq : zoomZigGo t11d shLo shHi a j (b :: c :: more) =
            a :: zoomZigGo t11d shLo shHi (pv2, sv2) (j + 1) (c :: more) := by
          conv => lhs; rw [zoomZigGo]
          dsimp only [eagerReduce, pv2, sv2, pv, sv]
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, natMin_eq_min]
        rw [hgo_eq]
        refine ⟨by simp [hrec.1], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using ⟨ha1, ha2⟩
        | succ i' =>
          have hi' : i' < (zoomZigGo t11d shLo shHi (pv2, sv2) (j + 1) (c :: more)).length := by simpa using hi
          have h2 := hrec.2 i' hi'
          have _heq : base + ((j - 1 : Nat) : Int) + ((i' + 1 : Nat) : Int) = base + (j : Int) + (i' : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact h2) | (rw [← _heq]; exact h2)
  cases ps with
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons a rest =>
    have h0 := h 0 (by simp)
    simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero] at h0
    have h1 := hgo rest a 1 (Nat.le_refl 1)
      (by simpa using Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzig_std v _)) h0.1)
      (by simpa using Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzig_std v _)) h0.2)
      (fun k hk => by
        have := h (k + 1) (by simpa using hk)
        have _heq : base + ((k + 1 : Nat) : Int) = base + ((1 : Nat) : Int) + (k : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact this) | (rw [← _heq]; exact this))
    simpa [zoomZigAux] using h1

/-- Single-step locality of `zagBlocks M m H` at boundary `k : Int` (via `revNet` duality to `zigBlocks_single_step_ps`!). -/
theorem zagBlocks_single_step_ps {M m : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (k : Int) {a b c : Nat × Nat}
    (ha1 : prefOnes M m v (k - 1) * SC ≤ a.1 * m)
    (ha2 : sufZeros M m v (k - 1) * SC ≤ a.2 * m)
    (hb1 : prefOnes M m v k * SC ≤ b.1 * m)
    (hb2 : sufZeros M m v k * SC ≤ b.2 * m)
    (hc1 : prefOnes M m (applyCEs (zagBlocks M m H) v) (k + 1) * SC ≤ c.1 * m)
    (hc2 : sufZeros M m (applyCEs (zagBlocks M m H) v) (k + 1) * SC ≤ c.2 * m) :
    prefOnes M m (applyCEs (zagBlocks M m H) v) k * SC ≤ min b.1 (a.1 + t11d (c.1 - a.1)) * m ∧
    sufZeros M m (applyCEs (zagBlocks M m H) v) k * SC ≤ min b.2 (c.2 + t11d (a.2 - c.2)) * m := by
  let vR := revVec (M * m) v
  have hzig_std := zigBlocks_valid M m hstd
  have hzag_std := zagBlocks_valid M m hstd
  have hinv : ∀ i, i < M * m → revVec (M * m) (revVec (M * m) v) i = v i := by
    intro i hi; simp [revVec, show M * m - 1 - (M * m - 1 - i) = i by omega]
  have hdu : ∀ i, i < M * m →
      applyCEs (zagBlocks M m H) v i = revVec (M * m) (applyCEs (zigBlocks M m H) vR) i := by
    intro i hi
    exact applyCEs_revNet hzig_std v i hi
  have hp_du : ∀ j : Int, prefOnes M m (applyCEs (zagBlocks M m H) v) j =
      sufZeros M m (applyCEs (zigBlocks M m H) vR) ((M : Int) - j) := by
    intro j
    rw [← prefOnes_revVec M m (applyCEs (zigBlocks M m H) vR) j]
    unfold prefOnes; split <;> try split
    · rfl
    · congr 1; exact countOnesRange_congr fun i hi => by rw [Nat.zero_add]; exact hdu i hi
    · exact countOnesRange_congr fun i hi => by
        rw [Nat.zero_add]
        exact hdu i (by have : j.toNat * m ≤ M * m := Nat.mul_le_mul_right m (by omega); omega)
  have hs_du : ∀ j : Int, sufZeros M m (applyCEs (zagBlocks M m H) v) j =
      prefOnes M m (applyCEs (zigBlocks M m H) vR) ((M : Int) - j) := by
    intro j
    rw [← sufZeros_revVec M m (applyCEs (zigBlocks M m H) vR) j]
    unfold sufZeros; split <;> try split
    · congr 1; exact countZerosRange_congr fun i hi => by rw [Nat.zero_add]; exact hdu i hi
    · rfl
    · exact countZerosRange_congr fun i hi => hdu (j.toNat * m + i) (by
        have hsum : j.toNat * m + (M - j.toNat) * m = M * m := by rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
        omega)
  have hstep := zigBlocks_single_step_ps hSCm hstd ht11 vR ((M : Int) - k)
    (a := (c.2, c.1)) (b := (b.2, b.1)) (c := (a.2, a.1))
    (by rw [show (M : Int) - k - 1 = (M : Int) - (k + 1) by omega, ← hs_du (k + 1)]; exact hc2)
    (by rw [show (M : Int) - k - 1 = (M : Int) - (k + 1) by omega, ← hp_du (k + 1)]; exact hc1)
    (by rw [prefOnes_revVec, show (M : Int) - ((M : Int) - k) = k by omega]; exact hb2)
    (by rw [sufZeros_revVec, show (M : Int) - ((M : Int) - k) = k by omega]; exact hb1)
    (by rw [show (M : Int) - k + 1 = (M : Int) - (k - 1) by omega, prefOnes_revVec, show (M : Int) - ((M : Int) - (k - 1)) = k - 1 by omega]; exact ha2)
    (by rw [show (M : Int) - k + 1 = (M : Int) - (k - 1) by omega, sufZeros_revVec, show (M : Int) - ((M : Int) - (k - 1)) = k - 1 by omega]; exact ha1)
  rw [hp_du k, hs_du k]
  exact ⟨hstep.2, hstep.1⟩

theorem zoomZagAux_sound {M m shLo shHi : Nat} {H : List (Nat × Nat)} {t11d : Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs H u) * SC ≤ t11d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs H u) * SC ≤ t11d X * m))
    (v : Nat → Bool) (base : Int)
    (hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int))
    (hshHi : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int))
    (ps : List (Nat × Nat)) (h : HoldsPS M m v base ps) :
    (zoomZagAux t11d shLo shHi 1 ps).length = ps.length ∧
    HoldsPS M m (applyCEs (zagBlocks M m H) v) base (zoomZagAux t11d shLo shHi 1 ps) := by
  let vAfter := applyCEs (zagBlocks M m H) v
  have hzag_std := zagBlocks_valid M m hstd
  have hzag_rng : InRange (M * m) (zagBlocks M m H) :=
    fun g hg => ⟨Nat.lt_trans (hzag_std g hg).1 (hzag_std g hg).2, (hzag_std g hg).2⟩
  have hz_eq : countZerosRange 0 (M * m) vAfter = countZerosRange 0 (M * m) v :=
    countZerosRange_applyCEs hzag_rng v
  have hshLo' : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) vAfter : Int) - base * (m : Int)) * (SC : Int) := by
    rwa [hz_eq]
  have hshHi' : ((countZerosRange 0 (M * m) vAfter : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int) := by
    rwa [hz_eq]
  have hgo : ∀ (xs : List (Nat × Nat)) (j : Nat), 1 ≤ j →
      HoldsPS M m v (base + ((j - 1 : Nat) : Int)) xs →
      (zoomZagAux t11d shLo shHi j xs).length = xs.length ∧
      (∀ x xs', xs = x :: xs' → ∃ ys', zoomZagAux t11d shLo shHi j xs = x :: ys') ∧
      HoldsPS M m vAfter (base + ((j - 1 : Nat) : Int)) (zoomZagAux t11d shLo shHi j xs) := by
    intro xs
    induction xs with
    | nil => intro j _ _; exact ⟨rfl, (fun _ _ h => by cases h), (fun _ hi => by cases hi)⟩
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro j _ hxs
        refine ⟨rfl, fun x xs' heq => by cases heq; exact ⟨[], rfl⟩, fun i hi => ?_⟩
        have hi0 : i = 0 := by simpa [zoomZagAux] using hi
        subst hi0
        have h0 := hxs 0 (by simp)
        exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzag_std v _)) h0.1,
               Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzag_std v _)) h0.2⟩
      | cons b more =>
        cases more with
        | nil =>
          intro j _ hxs
          refine ⟨rfl, fun x xs' heq => by cases heq; exact ⟨[b], rfl⟩, fun i hi => ?_⟩
          have hilt : i < 2 := by simpa [zoomZagAux] using hi
          have h0 := hxs i (by simpa [zoomZagAux] using hi)
          exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzag_std v _)) h0.1,
                 Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzag_std v _)) h0.2⟩
        | cons c tail0 =>
          intro j hj hxs
          have hrec := ih (j + 1) (by omega) (fun k hk => by
            have := hxs (k + 1) (by simpa using hk)
            simp only [List.getD_cons_succ] at this
            rw [show base + ((j + 1 - 1 : Nat) : Int) + (k : Int) = base + ((j - 1 : Nat) : Int) + ((k + 1 : Nat) : Int) by omega]
            exact this)
          rcases hrec.2.1 b (c :: tail0) rfl with ⟨ys', hys'⟩
          have hys_len : ys'.length = (c :: tail0).length := by
            have := hrec.1; rw [hys'] at this; simpa using this
          cases ys' with
          | nil => simp at hys_len
          | cons c' tail =>
            have hzag_eq : zoomZagAux t11d shLo shHi j (a :: b :: c :: tail0) =
                let sv := min b.2 (c'.2 + t11d (a.2 - c'.2))
                let pv := min b.1 (a.1 + t11d (c'.1 - a.1))
                let pv2 := min pv ((sv + j * SC) - shLo)
                let sv2 := min sv ((pv2 + shHi) - j * SC)
                a :: (pv2, sv2) :: c' :: tail := by
              conv => lhs; dsimp only [zoomZagAux]
              simp only [nat_add_eq, hys']
              dsimp only [eagerReduce]
              simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, natMin_eq_min]
            rw [hzag_eq]
            dsimp only
            refine ⟨by simpa using hys_len, fun x xs' heq => by cases heq; exact ⟨_, rfl⟩, ?_⟩
            intro i hi
            cases i with
            | zero =>
              have h0 := hxs 0 (by simp)
              simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero] at h0 ⊢
              exact ⟨Nat.le_trans (Nat.mul_le_mul_right SC (prefOnes_applyCEs_le hzag_std v _)) h0.1,
                     Nat.le_trans (Nat.mul_le_mul_right SC (sufZeros_applyCEs_le hzag_std v _)) h0.2⟩
            | succ i1 =>
              cases i1 with
              | zero =>
                have ha := hxs 0 (by simp)
                have hb := hxs 1 (by simp)
                have hc' := hrec.2.2 1 (by rw [hys']; simp)
                rw [hys'] at hc'
                simp only [Int.ofNat_zero, Int.add_zero, List.getD_cons_zero, List.getD_cons_succ] at ha hb hc' ⊢
                have hstep := zagBlocks_single_step_ps hSCm hstd ht11 v (base + (j : Int))
                  (by have _heq : base + (j : Int) - 1 = base + ((j - 1 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.1) | (rw [← _heq]; exact ha.1))
                  (by have _heq : base + (j : Int) - 1 = base + ((j - 1 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact ha.2) | (rw [← _heq]; exact ha.2))
                  (by have _heq : base + ((j - 1 : Nat) : Int) + ((1 : Nat) : Int) = base + (j : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb.1) | (rw [← _heq]; exact hb.1))
                  (by have _heq : base + ((j - 1 : Nat) : Int) + ((1 : Nat) : Int) = base + (j : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hb.2) | (rw [← _heq]; exact hb.2))
                  (by have _heq : base + (j : Int) + 1 = base + (j : Int) + ((1 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc'.1) | (rw [← _heq]; exact hc'.1))
                  (by have _heq : base + (j : Int) + 1 = base + (j : Int) + ((1 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hc'.2) | (rw [← _heq]; exact hc'.2))
                have hcl := zoomClampDual_cell j hshLo' hshHi' hstep.1 hstep.2
                have _heq : base + ((j - 1 : Nat) : Int) + ((1 : Nat) : Int) = base + (j : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact hcl) | (rw [← _heq]; exact hcl)
              | succ i2 =>
                have hi2 : i2 + 1 < (b :: c' :: tail).length := by simpa using hi
                have h2 := hrec.2.2 (i2 + 1) (by rw [hys']; exact hi2)
                rw [hys'] at h2
                have _heq : base + ((j - 1 : Nat) : Int) + ((i2 + 2 : Nat) : Int) = base + (j : Int) + ((i2 + 1 : Nat) : Int) := (by omega); try simp only [List.getD_cons_succ, List.getD_cons_zero] at *; first | (rw [_heq]; exact h2) | (rw [← _heq]; exact h2)
  have h1 := hgo ps 1 (Nat.le_refl 1) (by simpa using h)
  exact ⟨h1.1, by simpa using h1.2.2⟩

/-! ### Section 4: `buildZoomPS`, `applyZoomOps`, and `verifyZoomRow` Soundness -/

theorem buildZoomPS_sound {M m H cflo cfhi plRow srRow : Nat} {v : Nat → Bool} {q : Int} {rem : Nat}
    (hz : countZerosRange 0 (M * (2 * m)) v = q * (2 * m : Int) + (rem : Int))
    (hlo : cflo * (2 * m) ≤ rem * SC) (hhi : rem * SC ≤ cfhi * (2 * m))
    (hpl : ∀ d, d ≤ H → prefOnes M (2 * m) v (q - (d : Int)) * SC ≤ getCol BITS_V MASK_V plRow d * (2 * m))
    (hsr : ∀ d, d ≤ H → sufZeros M (2 * m) v (q + 1 + (d : Int)) * SC ≤ getCol BITS_V MASK_V srRow d * (2 * m)) :
    (buildZoomPS H cflo cfhi plRow srRow).length = 4 * H + 3 ∧
    HoldsPS (2 * M) m v (2 * q - 2 * (H : Int)) (buildZoomPS H cflo cfhi plRow srRow) := by
  have hmkL_len : ∀ (d : Nat) (xs : List Nat), (buildZoomPS.mkLeft cfhi d xs).length = xs.length := by
    intro d xs; induction xs generalizing d with
    | nil => rfl
    | cons _ _ ih => simp [buildZoomPS.mkLeft, ih]
  have hmkR_len : ∀ (d : Nat) (xs : List Nat), (buildZoomPS.mkRight cflo d xs).length = xs.length := by
    intro d xs; induction xs generalizing d with
    | nil => rfl
    | cons _ _ ih => simp [buildZoomPS.mkRight, ih]
  have hmkL_get : ∀ (d : Nat) (xs : List Nat) (k : Nat), k < xs.length →
      (buildZoomPS.mkLeft cfhi d xs).getD k (0, 0) =
        (2 * xs.getD k 0, 2 * (xs.getD k 0 + (d + k) * SC + cfhi)) := by
    intro d xs; induction xs generalizing d with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro k hk
      cases k with
      | zero => simp [buildZoomPS.mkLeft, eagerReduce_eq, nat_mul_eq, nat_add_eq]
      | succ k' =>
        have := ih (d + 1) k' (by simpa using hk)
        simpa [buildZoomPS.mkLeft, nat_add_eq, show d + 1 + k' = d + (k' + 1) by omega] using this
  have hmkR_get : ∀ (d : Nat) (xs : List Nat) (k : Nat), k < xs.length →
      (buildZoomPS.mkRight cflo d xs).getD k (0, 0) =
        (2 * ((xs.getD k 0 + (d + k) * SC) - cflo), 2 * xs.getD k 0) := by
    intro d xs; induction xs generalizing d with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro k hk
      cases k with
      | zero => simp [buildZoomPS.mkRight, eagerReduce_eq, nat_mul_eq, nat_add_eq, nat_sub_eq]
      | succ k' =>
        have := ih (d + 1) k' (by simpa using hk)
        simpa [buildZoomPS.mkRight, nat_add_eq, show d + 1 + k' = d + (k' + 1) by omega] using this
  let leftL := (buildZoomPS.mkLeft cfhi 0 (unpackRowList H plRow)).reverse
  let rightL := buildZoomPS.mkRight cflo 1 (unpackRowList H srRow)
  have hLlen : leftL.length = H + 1 := by simp [leftL, hmkL_len, unpackRowList_len]
  have hRlen : rightL.length = H + 1 := by simp [rightL, hmkR_len, unpackRowList_len]
  let evenPS := leftL ++ rightL
  have heven_len : evenPS.length = 2 * H + 2 := by simp [evenPS, hLlen, hRlen]; omega
  have heven_holds : ∀ k, k < evenPS.length →
      let (p, s) := evenPS.getD k (0, 0)
      prefOnes (2 * M) m v (2 * q - 2 * (H : Int) + 2 * (k : Int)) * SC ≤ p * m ∧
      sufZeros (2 * M) m v (2 * q - 2 * (H : Int) + 2 * (k : Int)) * SC ≤ s * m := by
    intro k hk
    by_cases hkL : k < H + 1
    · have hget : evenPS.getD k (0, 0) = leftL.getD k (0, 0) := by
        simp [evenPS, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < leftL.length)]
      have hrev : leftL.getD k (0, 0) = (buildZoomPS.mkLeft cfhi 0 (unpackRowList H plRow)).getD (H - k) (0, 0) := by
        simp only [leftL, List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by rw [hmkL_len, unpackRowList_len]; omega)]
        congr 2; rw [hmkL_len, unpackRowList_len]; omega
      rw [hget, hrev, hmkL_get 0 _ (H - k) (by rw [unpackRowList_len]; omega),
          unpackRowList_getD H plRow (H - k) (by omega), Nat.zero_add]
      dsimp only
      let d := H - k
      have hidx : 2 * q - 2 * (H : Int) + 2 * (k : Int) = 2 * (q - (d : Int)) := by omega
      rw [hidx, prefOnes_zoom, sufZeros_zoom]
      have hp := hpl d (by omega)
      have hp' : prefOnes M (2 * m) v (q - (d : Int)) * SC ≤ (2 * getCol BITS_V MASK_V plRow d) * m := by
        calc prefOnes M (2 * m) v (q - (d : Int)) * SC ≤ getCol BITS_V MASK_V plRow d * (2 * m) := hp
          _ = (2 * getCol BITS_V MASK_V plRow d) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hgs := prefOnes_sufZeros_eq M (2 * m) v (q - (d : Int))
      have hs' : sufZeros M (2 * m) v (q - (d : Int)) * SC ≤
          (2 * (getCol BITS_V MASK_V plRow d + d * SC + cfhi)) * m := by
        have hgs_eq : (sufZeros M (2 * m) v (q - (d : Int)) : Int) =
            (prefOnes M (2 * m) v (q - (d : Int)) : Int) + (d : Int) * (2 * m : Int) + (rem : Int) := by
          rw [hz, show ((2 * m : Nat) : Int) = 2 * (m : Int) by rw [Int.natCast_mul]; rfl] at hgs
          have e : (q - (d : Int)) * (2 * (m : Int)) = q * (2 * (m : Int)) - (d : Int) * (2 * (m : Int)) := Int.sub_mul ..
          rw [e] at hgs; omega
        have hSC_eq : sufZeros M (2 * m) v (q - (d : Int)) * SC =
            prefOnes M (2 * m) v (q - (d : Int)) * SC + d * SC * (2 * m) + rem * SC := by
          have h1 : (sufZeros M (2 * m) v (q - (d : Int)) : Int) * (SC : Int) =
              ((prefOnes M (2 * m) v (q - (d : Int)) : Int) + (d : Int) * (2 * m : Int) + (rem : Int)) * (SC : Int) :=
            congrArg (· * (SC : Int)) hgs_eq
          rw [Int.add_mul, Int.add_mul] at h1
          have e2 : (d : Int) * (2 * (m : Int)) * (SC : Int) = ((d * SC * (2 * m) : Nat) : Int) := by
            simp only [Int.natCast_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          rw [e2] at h1
          have h2 : ((sufZeros M (2 * m) v (q - (d : Int)) * SC : Nat) : Int) =
              ((prefOnes M (2 * m) v (q - (d : Int)) * SC + d * SC * (2 * m) + rem * SC : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul]; exact h1
          exact Int.ofNat.inj h2
        calc sufZeros M (2 * m) v (q - (d : Int)) * SC
            = prefOnes M (2 * m) v (q - (d : Int)) * SC + d * SC * (2 * m) + rem * SC := hSC_eq
          _ ≤ getCol BITS_V MASK_V plRow d * (2 * m) + d * SC * (2 * m) + cfhi * (2 * m) := by omega
          _ = (2 * (getCol BITS_V MASK_V plRow d + d * SC + cfhi)) * m := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact ⟨hp', hs'⟩
    · let r := k - (H + 1)
      have hr : r ≤ H := by omega
      have hget : evenPS.getD k (0, 0) = rightL.getD r (0, 0) := by
        simp only [evenPS, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hLlen]; omega), hLlen]
      rw [hget, hmkR_get 1 _ r (by rw [unpackRowList_len]; omega),
          unpackRowList_getD H srRow r hr]
      dsimp only
      have hidx : 2 * q - 2 * (H : Int) + 2 * (k : Int) = 2 * (q + 1 + (r : Int)) := by omega
      rw [hidx, prefOnes_zoom, sufZeros_zoom]
      have hs := hsr r hr
      have hs' : sufZeros M (2 * m) v (q + 1 + (r : Int)) * SC ≤ (2 * getCol BITS_V MASK_V srRow r) * m := by
        calc sufZeros M (2 * m) v (q + 1 + (r : Int)) * SC ≤ getCol BITS_V MASK_V srRow r * (2 * m) := hs
          _ = (2 * getCol BITS_V MASK_V srRow r) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hgs := prefOnes_sufZeros_eq M (2 * m) v (q + 1 + (r : Int))
      have hp' : prefOnes M (2 * m) v (q + 1 + (r : Int)) * SC ≤
          (2 * (getCol BITS_V MASK_V srRow r + (1 + r) * SC - cflo)) * m := by
        have hgs_eq : (prefOnes M (2 * m) v (q + 1 + (r : Int)) : Int) + (rem : Int) =
            (sufZeros M (2 * m) v (q + 1 + (r : Int)) : Int) + ((1 + r : Nat) : Int) * (2 * m : Int) := by
          rw [hz, show ((2 * m : Nat) : Int) = 2 * (m : Int) by rw [Int.natCast_mul]; rfl] at hgs
          have e : (q + 1 + (r : Int)) * (2 * (m : Int)) = q * (2 * (m : Int)) + ((1 + r : Nat) : Int) * (2 * (m : Int)) := by
            rw [show q + 1 + (r : Int) = q + ((1 + r : Nat) : Int) by omega, Int.add_mul]
          rw [e] at hgs; omega
        have hSC_eq : prefOnes M (2 * m) v (q + 1 + (r : Int)) * SC + rem * SC =
            sufZeros M (2 * m) v (q + 1 + (r : Int)) * SC + (1 + r) * SC * (2 * m) := by
          have h1 : ((prefOnes M (2 * m) v (q + 1 + (r : Int)) : Int) + (rem : Int)) * (SC : Int) =
              ((sufZeros M (2 * m) v (q + 1 + (r : Int)) : Int) + ((1 + r : Nat) : Int) * (2 * m : Int)) * (SC : Int) :=
            congrArg (· * (SC : Int)) hgs_eq
          rw [Int.add_mul, Int.add_mul] at h1
          have e2 : ((1 + r : Nat) : Int) * (2 * (m : Int)) * (SC : Int) = (((1 + r) * SC * (2 * m) : Nat) : Int) := by
            simp only [Int.natCast_mul]; simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          rw [e2] at h1
          have h2 : ((prefOnes M (2 * m) v (q + 1 + (r : Int)) * SC + rem * SC : Nat) : Int) =
              ((sufZeros M (2 * m) v (q + 1 + (r : Int)) * SC + (1 + r) * SC * (2 * m) : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul]; exact h1
          exact Int.ofNat.inj h2
        have hsub : prefOnes M (2 * m) v (q + 1 + (r : Int)) * SC + cflo * (2 * m) ≤
            (getCol BITS_V MASK_V srRow r + (1 + r) * SC) * (2 * m) := by
          rw [Nat.add_mul]; omega
        have heq_rhs : (2 * (getCol BITS_V MASK_V srRow r + (1 + r) * SC - cflo)) * m =
            (getCol BITS_V MASK_V srRow r + (1 + r) * SC) * (2 * m) - cflo * (2 * m) := by
          rw [show (2 * (getCol BITS_V MASK_V srRow r + (1 + r) * SC - cflo)) * m =
              (getCol BITS_V MASK_V srRow r + (1 + r) * SC - cflo) * (2 * m) by
                simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm], Nat.sub_mul]
        rw [heq_rhs]; omega
      exact ⟨hp', hs'⟩
  have hinterp := interpOddPS_sound (M := 2 * M) (m := m) (v := v) (2 * q - 2 * (H : Int)) evenPS heven_holds
  refine ⟨by
    change (interpOddPS evenPS).length = 4 * H + 3
    rw [interpOddPS_len]; omega, ?_⟩
  simpa [buildZoomPS, evenPS, leftL, rightL] using hinterp

/-- Execute a `List ZoomOp` schedule on `M` blocks of size `m` using a halver family `halverOf d`. -/
def zoomOpsNet (M m : Nat) (halverOf : Nat → List (Nat × Nat)) : List ZoomOp → List (Nat × Nat)
  | [] => []
  | op :: ops =>
    let cur := match op with
      | .nop => []
      | .oeOdd d => oeOddBlocks M m (halverOf d)
      | .oeEven d => oeEvenBlocks M m (halverOf d)
      | .zig d => zigBlocks M m (halverOf d)
      | .zag d => zagBlocks M m (halverOf d)
    cur ++ zoomOpsNet M m halverOf ops

/-- Predicate checking that every non-`nop` halver degree used by a `ZoomOp` satisfies `P`. -/
def zoomOpDegOK (P : Nat → Prop) : ZoomOp → Prop
  | .nop => True
  | .oeOdd d => P d
  | .oeEven d => P d
  | .zig d => P d
  | .zag d => P d

theorem zoomOpsNet_valid {P : Nat → Prop} (M m : Nat) (halverOf : Nat → List (Nat × Nat)) (ops : List ZoomOp)
    (hops : ∀ op ∈ ops, zoomOpDegOK P op)
    (hstd : ∀ d, P d → ∀ g ∈ halverOf d, g.1 < g.2 ∧ g.2 < 2 * m) :
    ∀ g ∈ zoomOpsNet M m halverOf ops, g.1 < g.2 ∧ g.2 < M * m := by
  induction ops with
  | nil => intro g hg; cases hg
  | cons op rest ih =>
    intro g hg
    have hop : zoomOpDegOK P op := hops op (List.mem_cons_self ..)
    have hrest : ∀ o ∈ rest, zoomOpDegOK P o := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    simp only [zoomOpsNet, List.mem_append] at hg
    rcases hg with h1 | h2
    · cases op with
      | nop => cases h1
      | oeOdd d => exact oeOddBlocks_valid M m (hstd d hop) g h1
      | oeEven d => exact oeEvenBlocks_valid M m (hstd d hop) g h1
      | zig d => exact zigBlocks_valid M m (hstd d hop) g h1
      | zag d => exact zagBlocks_valid M m (hstd d hop) g h1
    · exact ih hrest g h2

/-- Cost in half-gates per wire (`2 * CEs / (M * m)`):
    `.oeOdd d` and `.oeEven d` cost `≤ d/2` per wire (`d * (M/2) * m`), while `.zig d` and `.zag d` cost `≤ d` per wire (`d * (M - 1) * m`)! -/
def zoomOpCost2 : ZoomOp → Nat
  | .nop => 0
  | .oeOdd d => d
  | .oeEven d => d
  | .zig d => 2 * d
  | .zag d => 2 * d

def zoomOpsCost2 : List ZoomOp → Nat
  | [] => 0
  | op :: rest => zoomOpCost2 op + zoomOpsCost2 rest

theorem zoomOpsNet_length_le {P : Nat → Prop} (M m : Nat) (halverOf : Nat → List (Nat × Nat)) (ops : List ZoomOp)
    (hops : ∀ op ∈ ops, zoomOpDegOK P op)
    (hlen : ∀ d, P d → (halverOf d).length ≤ d * m) :
    2 * (zoomOpsNet M m halverOf ops).length ≤ zoomOpsCost2 ops * (M * m) := by
  induction ops with
  | nil => simp [zoomOpsNet, zoomOpsCost2]
  | cons op rest ih =>
    have hop : zoomOpDegOK P op := hops op (List.mem_cons_self ..)
    have hrest : ∀ o ∈ rest, zoomOpDegOK P o := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    have ih' := ih hrest
    simp only [zoomOpsNet, zoomOpsCost2, List.length_append, Nat.mul_add, Nat.add_mul]
    have hcur : 2 * (match op with
        | .nop => ([] : List (Nat × Nat))
        | .oeOdd d => oeOddBlocks M m (halverOf d)
        | .oeEven d => oeEvenBlocks M m (halverOf d)
        | .zig d => zigBlocks M m (halverOf d)
        | .zag d => zagBlocks M m (halverOf d)).length ≤ zoomOpCost2 op * (M * m) := by
      cases op with
      | nop => simp [zoomOpCost2]
      | oeOdd d =>
        simp only [oeOddBlocks_length, zoomOpCost2]
        calc 2 * (M / 2 * (halverOf d).length) ≤ 2 * (M / 2 * (d * m)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hlen d hop))
          _ = d * ((2 * (M / 2)) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ d * (M * m) := Nat.mul_le_mul_left d (Nat.mul_le_mul_right m (by omega))
      | oeEven d =>
        simp only [oeEvenBlocks_length, zoomOpCost2]
        calc 2 * ((M - 1) / 2 * (halverOf d).length) ≤ 2 * ((M - 1) / 2 * (d * m)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hlen d hop))
          _ = d * ((2 * ((M - 1) / 2)) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ d * (M * m) := Nat.mul_le_mul_left d (Nat.mul_le_mul_right m (by omega))
      | zig d =>
        simp only [zigBlocks_length, zoomOpCost2]
        calc 2 * ((M - 1) * (halverOf d).length) ≤ 2 * ((M - 1) * (d * m)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hlen d hop))
          _ = 2 * d * ((M - 1) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 2 * d * (M * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m (by omega))
      | zag d =>
        simp only [zagBlocks_length, zoomOpCost2]
        calc 2 * ((M - 1) * (halverOf d).length) ≤ 2 * ((M - 1) * (d * m)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hlen d hop))
          _ = 2 * d * ((M - 1) * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 2 * d * (M * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m (by omega))
    omega

theorem applyZoomOps_sound {P : Nat → Prop} {M m shLo shHi : Nat} {halverOf : Nat → List (Nat × Nat)} {t11Fn : Nat → Nat → Nat}
    (hSCm : SC ∣ m)
    (hstd : ∀ d, P d → ∀ g ∈ halverOf d, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ d, P d → ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs (halverOf d) u) * SC ≤ t11Fn d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs (halverOf d) u) * SC ≤ t11Fn d X * m))
    (ops : List ZoomOp) (hops : ∀ op ∈ ops, zoomOpDegOK P op)
    (v : Nat → Bool) (base : Int) (hbase : base % 2 = 0)
    (hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int))
    (hshHi : ((countZerosRange 0 (M * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int))
    (ps : List (Nat × Nat)) (h : HoldsPS M m v base ps) :
    (applyZoomOps t11Fn shLo shHi ops ps).length = ps.length ∧
    HoldsPS M m (applyCEs (zoomOpsNet M m halverOf ops) v) base (applyZoomOps t11Fn shLo shHi ops ps) := by
  induction ops generalizing v ps with
  | nil => exact ⟨rfl, h⟩
  | cons op rest ih =>
    have hop : zoomOpDegOK P op := hops op (List.mem_cons_self ..)
    have hrest : ∀ o ∈ rest, zoomOpDegOK P o := fun o ho => hops o (List.mem_cons_of_mem _ ho)
    simp only [zoomOpsNet, applyCEs_append, applyZoomOps]
    let curNet := match op with
      | .nop => []
      | .oeOdd d => oeOddBlocks M m (halverOf d)
      | .oeEven d => oeEvenBlocks M m (halverOf d)
      | .zig d => zigBlocks M m (halverOf d)
      | .zag d => zagBlocks M m (halverOf d)
    let ps1 := match op with
      | .nop => ps
      | .oeOdd d => zoomOeOdd (t11Fn d) ps
      | .oeEven d => zoomOeEven (t11Fn d) ps
      | .zig d => zoomZigAux (t11Fn d) shLo shHi ps
      | .zag d => zoomZagAux (t11Fn d) shLo shHi 1 ps
    have hstep : ps1.length = ps.length ∧ HoldsPS M m (applyCEs curNet v) base ps1 ∧
        countZerosRange 0 (M * m) (applyCEs curNet v) = countZerosRange 0 (M * m) v := by
      cases op with
      | nop => exact ⟨rfl, h, rfl⟩
      | oeOdd d =>
        have hr := zoomOeOdd_sound hSCm (hstd d hop) (ht11 d hop) v base hbase ps h
        have hv := oeOddBlocks_valid M m (hstd d hop)
        exact ⟨hr.1, hr.2, countZerosRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hv g hg).1 (hv g hg).2, (hv g hg).2⟩) v⟩
      | oeEven d =>
        have hr := zoomOeEven_sound hSCm (hstd d hop) (ht11 d hop) v base hbase ps h
        have hv := oeEvenBlocks_valid M m (hstd d hop)
        exact ⟨hr.1, hr.2, countZerosRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hv g hg).1 (hv g hg).2, (hv g hg).2⟩) v⟩
      | zig d =>
        have hr := zoomZigAux_sound hSCm (hstd d hop) (ht11 d hop) v base hshLo hshHi ps h
        have hv := zigBlocks_valid M m (hstd d hop)
        exact ⟨hr.1, hr.2, countZerosRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hv g hg).1 (hv g hg).2, (hv g hg).2⟩) v⟩
      | zag d =>
        have hr := zoomZagAux_sound hSCm (hstd d hop) (ht11 d hop) v base hshLo hshHi ps h
        have hv := zagBlocks_valid M m (hstd d hop)
        exact ⟨hr.1, hr.2, countZerosRange_applyCEs (fun g hg => ⟨Nat.lt_trans (hv g hg).1 (hv g hg).2, (hv g hg).2⟩) v⟩
    have hcl := zoomClampDual_sound (by rw [hstep.2.2]; exact hshLo) (by rw [hstep.2.2]; exact hshHi) ps1 hstep.2.1
    have hrec := ih hrest (applyCEs curNet v) (by rw [hstep.2.2]; exact hshLo) (by rw [hstep.2.2]; exact hshHi)
      (zoomClampDual shLo shHi 0 ps1) hcl
    refine ⟨?_, hrec.2⟩
    exact hrec.1.trans ((zoomClampDual_len shLo shHi 0 ps1).trans hstep.1)

/-- Fast, context-free extraction lemma for `verifyZoomRow = true` (zero `SC` unfolding!). -/
private theorem verifyZoomRow_elim {F H fdepth : Nat} {t11Fn : Nat → Nat → Nat} {ops : List ZoomOp}
    {inPL inSR outPL outSR : QTree} {fb : Nat}
    (h : verifyZoomRow F H fdepth t11Fn ops inPL inSR outPL outSR fb = true) :
    let cflo := (fb * SC) / F
    let cfhi := ceilDiv ((fb + 1) * SC) F
    let shLo := 2 * (H * SC + cflo)
    let shHi := 2 * (H * SC + cfhi)
    let psF := applyZoomOps t11Fn shLo shHi ops
      (buildZoomPS H cflo cfhi (QTree.get fdepth inPL fb) (QTree.get fdepth inSR fb))
    let nb0 := if fb < F / 2 then 2 * fb else 2 * (fb - F / 2)
    let baseIdx := if fb < F / 2 then 2 * H else 2 * H + 1
    let pOut := ((psF.take (baseIdx + 1)).reverse.take (H + 1)).map Prod.fst
    let sOut := ((psF.drop (baseIdx + 1)).take (H + 1)).map Prod.snd
    checkListLeRow (QTree.get fdepth outPL nb0) pOut = true ∧
    checkListLeRow (QTree.get fdepth outSR nb0) sOut = true ∧
    checkListLeRow (QTree.get fdepth outPL (nb0 + 1)) pOut = true ∧
    checkListLeRow (QTree.get fdepth outSR (nb0 + 1)) sOut = true := by
  unfold verifyZoomRow at h
  dsimp only at h
  generalize hcflo : eagerReduce (Nat.div (Nat.mul fb SC) F) = cflo at h
  generalize hcfhi : eagerReduce (ceilDiv (Nat.mul (Nat.add fb (nat_lit 1)) SC) F) = cfhi at h
  generalize hshLo : eagerReduce (Nat.mul (nat_lit 2) (Nat.add (Nat.mul H SC) cflo)) = shLo at h
  generalize hshHi : eagerReduce (Nat.mul (nat_lit 2) (Nat.add (Nat.mul H SC) cfhi)) = shHi at h
  have hcflo' : cflo = (fb * SC) / F := by rw [← hcflo, eagerReduce_eq]; rfl
  have hcfhi' : cfhi = ceilDiv ((fb + 1) * SC) F := by rw [← hcfhi, eagerReduce_eq]; rfl
  have hshLo' : shLo = 2 * (H * SC + cflo) := by rw [← hshLo, eagerReduce_eq]; rfl
  have hshHi' : shHi = 2 * (H * SC + cfhi) := by rw [← hshHi, eagerReduce_eq]; rfl
  subst hcflo'; subst hcfhi'; subst hshLo'; subst hshHi'
  dsimp only
  generalize applyZoomOps t11Fn (2 * (H * SC + fb * SC / F)) (2 * (H * SC + ceilDiv ((fb + 1) * SC) F)) ops
      (buildZoomPS H (fb * SC / F) (ceilDiv ((fb + 1) * SC) F) (QTree.get fdepth inPL fb) (QTree.get fdepth inSR fb)) = psF at h ⊢
  by_cases hlt : fb < F / 2
  · have hblt : Nat.blt fb (Nat.div F (nat_lit 2)) = true := Nat.blt_eq.mpr hlt
    rw [hblt] at h
    dsimp only at h
    have hsp := splitListAt_spec (2 * H + 1) psF
    rcases hsp_eq : splitListAt (Nat.add (Nat.mul (nat_lit 2) H) (nat_lit 1)) psF with ⟨lP, rP⟩
    rw [hsp_eq] at h
    change let (l, r) := splitListAt (Nat.add (Nat.mul (nat_lit 2) H) (nat_lit 1)) psF; l = psF.take (2 * H + 1) ∧ r = psF.drop (2 * H + 1) at hsp
    rw [hsp_eq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    simp only [hlt, ↓reduceIte, Bool.and_eq_true, eagerReduce_eq, nat_add_eq, nat_mul_eq] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · have hblt : Nat.blt fb (Nat.div F (nat_lit 2)) = false := blt_eq_false.mpr (Nat.not_lt.mp hlt)
    rw [hblt] at h
    dsimp only at h
    have hsp := splitListAt_spec (2 * H + 1 + 1) psF
    rcases hsp_eq : splitListAt (Nat.add (Nat.add (Nat.mul (nat_lit 2) H) (nat_lit 1)) (nat_lit 1)) psF with ⟨lP, rP⟩
    rw [hsp_eq] at h
    change let (l, r) := splitListAt (Nat.add (Nat.add (Nat.mul (nat_lit 2) H) (nat_lit 1)) (nat_lit 1)) psF; l = psF.take (2 * H + 1 + 1) ∧ r = psF.drop (2 * H + 1 + 1) at hsp
    rw [hsp_eq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    simp only [hlt, ↓reduceIte, Bool.and_eq_true, eagerReduce_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- **Full Operational Soundness of `verifyZoomRow`:**
    Given `HoldsTreePLSR F H fdepth M (2 * m) inPL inSR v`, applying `zoomOpsNet (2 * M) m halverOf ops`
    produces `HoldsTreePLSR F H fdepth (2 * M) m outPL outSR v'`! -/
theorem verifyZoomRow_sound {P : Nat → Prop} {F H fdepth M m : Nat}
    {halverOf : Nat → List (Nat × Nat)} {t11Fn : Nat → Nat → Nat} {ops : List ZoomOp}
    {inPL inSR outPL outSR : QTree}
    (hF_pos : 0 < F) (hF_even : 2 * (F / 2) = F) (hm_pos : 0 < m) (hSCm : SC ∣ m)
    (hops : ∀ op ∈ ops, zoomOpDegOK P op)
    (hstd : ∀ d, P d → ∀ g ∈ halverOf d, g.1 < g.2 ∧ g.2 < 2 * m)
    (ht11 : ∀ d, P d → ∀ u : Nat → Bool, ∀ X,
      (countOnesRange 0 (2 * m) u * SC ≤ X * m → countOnesRange 0 m (applyCEs (halverOf d) u) * SC ≤ t11Fn d X * m) ∧
      (countZerosRange 0 (2 * m) u * SC ≤ X * m → countZerosRange m m (applyCEs (halverOf d) u) * SC ≤ t11Fn d X * m))
    (hver : ∀ fb, fb < F → verifyZoomRow F H fdepth t11Fn ops inPL inSR outPL outSR fb = true)
    (v : Nat → Bool)
    (hin : HoldsTreePLSR F H fdepth M (2 * m) inPL inSR v) :
    HoldsTreePLSR F H fdepth (2 * M) m outPL outSR (applyCEs (zoomOpsNet (2 * M) m halverOf ops) v) := by
  have h2m_pos : 0 < 2 * m := by omega
  have hnet_std := zoomOpsNet_valid (2 * M) m halverOf ops hops hstd
  have hnet_rng : InRange ((2 * M) * m) (zoomOpsNet (2 * M) m halverOf ops) :=
    fun g hg => ⟨Nat.lt_trans (hnet_std g hg).1 (hnet_std g hg).2, (hnet_std g hg).2⟩
  let v' := applyCEs (zoomOpsNet (2 * M) m halverOf ops) v
  have hlen_eq : M * (2 * m) = (2 * M) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hz_eq : countZerosRange 0 ((2 * M) * m) v' = countZerosRange 0 (M * (2 * m)) v := by
    rw [hlen_eq]; exact countZerosRange_applyCEs hnet_rng v
  intro z' hz' hz_pos hz_lt
  let z := countZerosRange 0 (M * (2 * m)) v
  have hz_eq' : z' = z := by rw [hz', hz_eq]
  have hz_pos0 : 0 < z := by omega
  have hz_lt0 : z < M * (2 * m) := by omega
  have hin0 := hin z rfl hz_pos0 hz_lt0
  let q := z / (2 * m)
  let rem := z % (2 * m)
  have hrem_lt : rem < 2 * m := Nat.mod_lt z h2m_pos
  have hz_decomp : z = q * (2 * m) + rem := by
    have := Nat.div_add_mod z (2 * m); rw [Nat.mul_comm] at this; exact this.symm
  let fb := (rem * F) / (2 * m)
  have hfb_lt : fb < F := by
    dsimp only [fb]; rw [Nat.div_lt_iff_lt_mul h2m_pos, Nat.mul_comm F (2 * m)]
    exact Nat.mul_lt_mul_of_pos_right hrem_lt hF_pos
  let cflo := (fb * SC) / F
  let cfhi := ceilDiv ((fb + 1) * SC) F
  have hcflo : cflo * (2 * m) ≤ rem * SC := by
    apply Nat.le_of_mul_le_mul_right _ hF_pos
    have h1 := Nat.div_mul_le_self (fb * SC) F
    have h2 := Nat.div_mul_le_self (rem * F) (2 * m)
    calc cflo * (2 * m) * F = ((fb * SC) / F * F) * (2 * m) := by simp [cflo, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (fb * SC) * (2 * m) := Nat.mul_le_mul_right _ h1
      _ = (fb * (2 * m)) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (rem * F) * SC := Nat.mul_le_mul_right SC h2
      _ = rem * SC * F := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hcfhi : rem * SC ≤ cfhi * (2 * m) := by
    apply Nat.le_of_mul_le_mul_right _ hF_pos
    have h1 := ceilDiv_spec (a := (fb + 1) * SC) (b := F) hF_pos
    have hdm := Nat.div_add_mod (rem * F) (2 * m)
    have hmd := Nat.mod_lt (rem * F) h2m_pos
    have h2 : rem * F ≤ (fb + 1) * (2 * m) := by
      have : (fb + 1) * (2 * m) = 2 * m * fb + 2 * m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      dsimp only [fb] at this ⊢; omega
    calc rem * SC * F = (rem * F) * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ ((fb + 1) * (2 * m)) * SC := Nat.mul_le_mul_right SC h2
      _ = ((fb + 1) * SC) * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ (F * cfhi) * (2 * m) := Nat.mul_le_mul_right _ h1
      _ = cfhi * (2 * m) * F := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  let base : Int := 2 * (q : Int) - 2 * (H : Int)
  let shLo := 2 * (H * SC + cflo)
  let shHi := 2 * (H * SC + cfhi)
  have hshLo : (shLo : Int) * (m : Int) ≤ ((countZerosRange 0 ((2 * M) * m) v : Int) - base * (m : Int)) * (SC : Int) := by
    have hzI : (countZerosRange 0 ((2 * M) * m) v : Int) - base * (m : Int) = ((2 * H * m + rem : Nat) : Int) := by
      rw [← hlen_eq]; change (z : Int) - base * (m : Int) = _
      have h2I : ((2 : Nat) : Int) = 2 := rfl
      rw [hz_decomp]; dsimp only [base]; simp only [Int.natCast_add, Int.natCast_mul, h2I]; rw [Int.sub_mul]
      have : (2 : Int) * (q : Int) * (m : Int) = (q : Int) * (2 * (m : Int)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    rw [hzI]
    have hle : shLo * m ≤ (2 * H * m + rem) * SC := by
      dsimp only [shLo]; rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have : 2 * (H * SC) * m = 2 * H * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have : 2 * cflo * m = cflo * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have := Int.ofNat_le.mpr hle; simpa only [Int.natCast_mul] using this
  have hshHi : ((countZerosRange 0 ((2 * M) * m) v : Int) - base * (m : Int)) * (SC : Int) ≤ (shHi : Int) * (m : Int) := by
    have hzI : (countZerosRange 0 ((2 * M) * m) v : Int) - base * (m : Int) = ((2 * H * m + rem : Nat) : Int) := by
      rw [← hlen_eq]; change (z : Int) - base * (m : Int) = _
      have h2I : ((2 : Nat) : Int) = 2 := rfl
      rw [hz_decomp]; dsimp only [base]; simp only [Int.natCast_add, Int.natCast_mul, h2I]; rw [Int.sub_mul]
      have : (2 : Int) * (q : Int) * (m : Int) = (q : Int) * (2 * (m : Int)) := by simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    rw [hzI]
    have hle : (2 * H * m + rem) * SC ≤ shHi * m := by
      dsimp only [shHi]; rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      have : 2 * (H * SC) * m = 2 * H * m * SC := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have : 2 * cfhi * m = cfhi * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    have := Int.ofNat_le.mpr hle; simpa only [Int.natCast_mul] using this
  have hps0 := buildZoomPS_sound (M := M) (m := m) (H := H) (cflo := cflo) (cfhi := cfhi)
    (plRow := QTree.get fdepth inPL fb) (srRow := QTree.get fdepth inSR fb) (v := v) (q := (q : Int)) (rem := rem)
    (by
      have h1 := congrArg (fun n : Nat => (n : Int)) hz_decomp
      have h2I : ((2 : Nat) : Int) = 2 := rfl
      change (z : Int) = (q : Int) * (2 * (m : Int)) + (rem : Int)
      simpa only [Int.natCast_add, Int.natCast_mul, h2I] using h1) hcflo hcfhi
    (fun d hd => by
      have h := hin0.1 d (by rw [unpackRowList_len]; omega)
      rw [unpackRowList_getD H _ d hd] at h; exact h)
    (fun d hd => by
      have h := hin0.2 d (by rw [unpackRowList_len]; omega)
      rw [unpackRowList_getD H _ d hd] at h; exact h)
  have hpsF := applyZoomOps_sound hSCm hstd ht11 ops hops v base (by dsimp only [base]; omega) hshLo hshHi _ hps0.2
  have hlenF : (applyZoomOps t11Fn shLo shHi ops (buildZoomPS H cflo cfhi (QTree.get fdepth inPL fb) (QTree.get fdepth inSR fb))).length = 4 * H + 3 := by
    rw [hpsF.1, hps0.1]
  -- Extract `verifyZoomRow` checks for `fb` via fast context-free `verifyZoomRow_elim`!
  have hvrow := verifyZoomRow_elim (hver fb hfb_lt)
  dsimp only at hvrow
  let psF := applyZoomOps t11Fn shLo shHi ops (buildZoomPS H cflo cfhi (QTree.get fdepth inPL fb) (QTree.get fdepth inSR fb))
  change psF.length = 4 * H + 3 at hlenF
  -- Determine fine cut `(q', rem', fb')`!
  let q' := z / m
  let rem' := z % m
  let fb' := (rem' * F) / m
  -- Helper extracting `PL / SR` bounds from `checkListLeRow`!
  have hextract : ∀ (baseIdx nb : Nat),
      baseIdx ≤ 2 * H + 1 →
      H ≤ baseIdx →
      (q' : Int) = base + (baseIdx : Int) →
      checkListLeRow (QTree.get fdepth outPL nb) (((psF.take (baseIdx + 1)).reverse.take (H + 1)).map Prod.fst) = true →
      checkListLeRow (QTree.get fdepth outSR nb) (((psF.drop (baseIdx + 1)).take (H + 1)).map Prod.snd) = true →
      HoldsListPLSR (2 * M) m v' (q' : Int) (unpackRowList H (QTree.get fdepth outPL nb)) (unpackRowList H (QTree.get fdepth outSR nb)) := by
    intro baseIdx nb hbi_hi hbi_lo hq'_eq hpl_chk hsr_chk
    have hLlen' : (psF.take (baseIdx + 1)).length = baseIdx + 1 := by
      rw [List.length_take]; omega
    have hRlen' : (psF.drop (baseIdx + 1)).length = 4 * H + 3 - (baseIdx + 1) := by
      rw [List.length_drop, hlenF]
    constructor
    · intro d hd
      rw [unpackRowList_len] at hd
      rw [unpackRowList_getD H _ d (by omega)]
      have hlen_p : (((psF.take (baseIdx + 1)).reverse.take (H + 1)).map Prod.fst).length = H + 1 := by
        rw [List.length_map, List.length_take, List.length_reverse, hLlen']; omega
      have hle := checkListLeRow_go_sound _ _ hpl_chk d (by omega)
      have hget_p : (((psF.take (baseIdx + 1)).reverse.take (H + 1)).map Prod.fst).getD d 0 =
          (psF.getD (baseIdx - d) (0, 0)).1 := by
        have hd_lt : d < (psF.take (baseIdx + 1)).length := by rw [hLlen']; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_take_of_lt (by omega : d < H + 1),
          List.getElem?_reverse hd_lt, hLlen',
          List.getElem?_take_of_lt (by omega : baseIdx + 1 - 1 - d < baseIdx + 1)]
        have hidx_eq : baseIdx + 1 - 1 - d = baseIdx - d := by omega
        rw [hidx_eq]
        cases hps : psF[baseIdx - d]? with
        | none => have := List.getElem?_eq_none_iff.mp hps; omega
        | some pr => rfl
      rw [hget_p] at hle
      have hbd := hpsF.2 (baseIdx - d) (by rw [hpsF.1, hps0.1]; omega)
      have hq_d : (q' : Int) - (d : Int) = base + ((baseIdx - d : Nat) : Int) := by omega
      rw [hq_d]
      exact Nat.le_trans hbd.1 (Nat.mul_le_mul_right m hle)
    · intro d hd
      rw [unpackRowList_len] at hd
      rw [unpackRowList_getD H _ d (by omega)]
      have hlen_s : (((psF.drop (baseIdx + 1)).take (H + 1)).map Prod.snd).length = H + 1 := by
        rw [List.length_map, List.length_take, hRlen']; omega
      have hle := checkListLeRow_go_sound _ _ hsr_chk d (by omega)
      have hget_s : (((psF.drop (baseIdx + 1)).take (H + 1)).map Prod.snd).getD d 0 =
          (psF.getD (baseIdx + 1 + d) (0, 0)).2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_take_of_lt (by omega : d < H + 1), List.getElem?_drop]
        cases hps : psF[baseIdx + 1 + d]? with
        | none => have := List.getElem?_eq_none_iff.mp hps; omega
        | some pr => rfl
      rw [hget_s] at hle
      have hbd := hpsF.2 (baseIdx + 1 + d) (by rw [hpsF.1, hps0.1]; omega)
      have hq_d : (q' : Int) + 1 + (d : Int) = base + ((baseIdx + 1 + d : Nat) : Int) := by omega
      rw [hq_d]
      exact Nat.le_trans hbd.2 (Nat.mul_le_mul_right m hle)
  dsimp only
  rw [hz_eq']
  change HoldsListPLSR (2 * M) m v' (q' : Int) (unpackRowList H (QTree.get fdepth outPL fb')) (unpackRowList H (QTree.get fdepth outSR fb'))
  -- Split on `fb < F / 2` (`isLeft`)!
  by_cases hisL : fb < F / 2
  · simp only [hisL, ↓reduceIte] at hvrow
    have hrem_lt_m : rem < m := by
      have hdm := Nat.div_add_mod (rem * F) (2 * m)
      have hmd := Nat.mod_lt (rem * F) h2m_pos
      have h1 : rem * F < (fb + 1) * (2 * m) := by
        have : (fb + 1) * (2 * m) = 2 * m * fb + 2 * m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        dsimp only [fb] at this ⊢; omega
      have h2 : (fb + 1) * (2 * m) ≤ F * m := by
        have : fb + 1 ≤ F / 2 := by omega
        calc (fb + 1) * (2 * m) ≤ (F / 2) * (2 * m) := Nat.mul_le_mul_right _ this
          _ = (2 * (F / 2)) * m := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = F * m := by rw [hF_even]
      have h3 : rem * F < m * F := by rw [Nat.mul_comm m F]; omega
      exact Nat.lt_of_mul_lt_mul_right h3
    have hq'_val : q' = 2 * q := by
      dsimp only [q']; rw [hz_decomp, show q * (2 * m) = (2 * q) * m by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hrem_lt_m, Nat.zero_add]
    have hrem'_val : rem' = rem := by
      dsimp only [rem']; rw [hz_decomp, show q * (2 * m) = (2 * q) * m by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt_m]
    have hfb'_cases : fb' = 2 * fb ∨ fb' = 2 * fb + 1 := by
      dsimp only [fb']; rw [hrem'_val]
      have hdm := Nat.div_add_mod (rem * F) (2 * m)
      have hmd := Nat.mod_lt (rem * F) h2m_pos
      have hlo' : (2 * fb) * m ≤ rem * F := by
        have : (2 * fb) * m = 2 * m * fb := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        dsimp only [fb] at this ⊢; omega
      have hhi' : rem * F < (2 * fb + 2) * m := by
        have : (2 * fb + 2) * m = 2 * m * fb + 2 * m := by rw [Nat.add_mul]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        dsimp only [fb] at this ⊢; omega
      have h1 : 2 * fb ≤ (rem * F) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo'
      have h2 : (rem * F) / m < 2 * fb + 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr hhi'
      omega
    have hq'_base : (q' : Int) = base + ((2 * H : Nat) : Int) := by dsimp only [base]; omega
    rcases hfb'_cases with hfb0 | hfb1
    · rw [hfb0]; exact hextract (2 * H) (2 * fb) (by omega) (by omega) hq'_base hvrow.1 hvrow.2.1
    · rw [hfb1]; exact hextract (2 * H) (2 * fb + 1) (by omega) (by omega) hq'_base hvrow.2.2.1 hvrow.2.2.2
  · simp only [hisL, ↓reduceIte] at hvrow
    have hm_le_rem : m ≤ rem := by
      have h1 : F * m ≤ fb * (2 * m) := by
        calc F * m = (2 * (F / 2)) * m := by rw [hF_even]
          _ = (F / 2) * (2 * m) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ fb * (2 * m) := Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.div_mul_le_self (rem * F) (2 * m)
      have h3 : m * F ≤ rem * F := by rw [Nat.mul_comm m F]; exact Nat.le_trans h1 h2
      exact Nat.le_of_mul_le_mul_right h3 hF_pos
    have hq'_val : q' = 2 * q + 1 := by
      dsimp only [q']
      have hsp : z = (rem - m) + (2 * q + 1) * m := by
        rw [hz_decomp, Nat.add_mul, Nat.one_mul, show (2 * q) * m = q * (2 * m) by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
        omega
      rw [hsp, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt (by omega : rem - m < m), Nat.zero_add]
    have hrem'_val : rem' = rem - m := by
      dsimp only [rem']
      have hsp : z = (rem - m) + (2 * q + 1) * m := by
        rw [hz_decomp, Nat.add_mul, Nat.one_mul, show (2 * q) * m = q * (2 * m) by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
        omega
      rw [hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : rem - m < m)]
    have hfb'_cases : fb' = 2 * (fb - F / 2) ∨ fb' = 2 * (fb - F / 2) + 1 := by
      dsimp only [fb']; rw [hrem'_val, Nat.sub_mul]
      have hdm := Nat.div_add_mod (rem * F) (2 * m)
      have hmd := Nat.mod_lt (rem * F) h2m_pos
      have hlo' : (2 * (fb - F / 2)) * m ≤ rem * F - m * F := by
        have e1 : (2 * (fb - F / 2)) * m + m * F = 2 * m * fb := by
          have : m * F = 2 * m * (F / 2) := by
            calc m * F = m * (2 * (F / 2)) := by rw [hF_even]
              _ = 2 * m * (F / 2) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [this, show (2 * (fb - F / 2)) * m = 2 * m * (fb - F / 2) by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm],
              ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have : m * F ≤ rem * F := Nat.mul_le_mul_right F hm_le_rem
        dsimp only [fb] at e1 ⊢; omega
      have hhi' : rem * F - m * F < (2 * (fb - F / 2) + 2) * m := by
        have e1 : (2 * (fb - F / 2) + 2) * m + m * F = 2 * m * fb + 2 * m := by
          have : m * F = 2 * m * (F / 2) := by
            calc m * F = m * (2 * (F / 2)) := by rw [hF_even]
              _ = 2 * m * (F / 2) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [Nat.add_mul, this, show (2 * (fb - F / 2)) * m = 2 * m * (fb - F / 2) by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]]
          have : 2 * m * (fb - F / 2) + 2 * m * (F / 2) = 2 * m * fb := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have : m * F ≤ rem * F := Nat.mul_le_mul_right F hm_le_rem
        dsimp only [fb] at e1 ⊢; omega
      have h1 : 2 * (fb - F / 2) ≤ (rem * F - m * F) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hlo'
      have h2 : (rem * F - m * F) / m < 2 * (fb - F / 2) + 2 := (Nat.div_lt_iff_lt_mul hm_pos).mpr hhi'
      omega
    have hq'_base : (q' : Int) = base + ((2 * H + 1 : Nat) : Int) := by dsimp only [base]; omega
    rcases hfb'_cases with hfb0 | hfb1
    · rw [hfb0]; exact hextract (2 * H + 1) (2 * (fb - F / 2)) (by omega) (by omega) hq'_base hvrow.1 hvrow.2.1
    · rw [hfb1]; exact hextract (2 * H + 1) (2 * (fb - F / 2) + 1) (by omega) (by omega) hq'_base hvrow.2.2.1 hvrow.2.2.2

/-! ### Section 5: Bridge to `WindowFinisher.final_zigzag_finisher_sorts` & Period-`R` Sorting Theorem -/

theorem youngApplyCE_eq (a b : Nat) (v : Nat → Bool) :
    YoungCornerSort.applyCE a b v = HalverCore.applyCE a b v := by
  funext w; unfold YoungCornerSort.applyCE HalverCore.applyCE; rfl

theorem youngApplyCEs_eq (net : List (Nat × Nat)) (v : Nat → Bool) :
    YoungCornerSort.applyCEs net v = HalverCore.applyCEs net v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih => simp only [YoungCornerSort.applyCEs, HalverCore.applyCEs, youngApplyCE_eq, ih]

theorem windowCountOnes_eq (start len : Nat) (v : Nat → Bool) :
    WindowFinisher.countOnesRange start len v = HalverCore.countOnesRange start len v := by
  unfold WindowFinisher.countOnesRange HalverCore.countOnesRange
  induction len with
  | zero => rfl
  | succ k ih => simp [PeriodicMerge.sumRange, HalverCore.sumFin, ih]

theorem windowCountZeros_eq (start len : Nat) (v : Nat → Bool) :
    WindowFinisher.countZerosRange start len v = HalverCore.countZerosRange start len v := by
  unfold WindowFinisher.countZerosRange HalverCore.countZerosRange
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [PeriodicMerge.sumRange, HalverCore.sumFin, ih]
    congr 1
    cases v (start + k) <;> rfl

theorem youngIsSorted_iff (N : Nat) (v : Nat → Bool) :
    YoungCornerSort.IsSorted N v ↔ HalverCore.IsSorted N v := Iff.rfl

theorem youngIsSortingNet_iff (N : Nat) (net : List (Nat × Nat)) :
    YoungCornerSort.IsSortingNet N net ↔ HalverCore.IsSortingNet N net := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun v => by
      have hv := (youngIsSorted_iff N _).mp (h2 v)
      rwa [youngApplyCEs_eq] at hv⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun v => by
      have hv := (youngIsSorted_iff N _).mpr (h2 v)
      rwa [← youngApplyCEs_eq] at hv⟩

/-- Bundled Period-`R` outer Zig-Zag + `R`-level Zoom certificate specification. -/
structure PeriodRSpec where
  F : Nat
  H : Nat
  fdepth : Nat
  R : Nat
  rtDn : Nat
  dx : Nat
  PL0 : QTree
  SR0 : QTree
  PL1 : QTree
  SR1 : QTree
  zoomStages : List (List ZoomOp × QTree × QTree) -- length `R`: stage `k` transitions `(curPL, curSR) -> (nextPL, nextSR)`
  evalFn : Nat → Nat → Nat
  t11Fn : Nat → Nat → Nat
  hF_pos : 0 < F
  hF_even : 2 * (F / 2) = F
  hR_pos : 0 < R
  hstages_len : zoomStages.length = R
  hlast_eq : ∀ last, zoomStages.getLast? = some last → last.2.1 = PL0 ∧ last.2.2 = SR0
  hRzig : ∀ fb, fb < F → verifyRzigRzagRow F H fdepth rtDn dx evalFn PL0 SR0 PL1 SR1 fb = true
  hZoom : ∀ k, (hk : k < zoomStages.length) →
    let inPL := match k with | 0 => PL1 | k' + 1 => (zoomStages.getD k' ([], PL0, SR0)).2.1
    let inSR := match k with | 0 => SR1 | k' + 1 => (zoomStages.getD k' ([], PL0, SR0)).2.2
    let st := zoomStages[k]
    ∀ fb, fb < F → verifyZoomRow F H fdepth t11Fn st.1 inPL inSR st.2.1 st.2.2 fb = true

/-- Total `2 * CEs / N` across all `R` zoom schedules of a `PeriodRSpec`. -/
def periodRZoomCost2 (stages : List (List ZoomOp × QTree × QTree)) : Nat :=
  stages.foldr (fun st acc => zoomOpsCost2 st.1 + acc) 0

private def stageInPL (S : PeriodRSpec) : Nat → QTree
  | 0 => S.PL1
  | k' + 1 => (S.zoomStages.getD k' ([], S.PL0, S.SR0)).2.1

private def stageInSR (S : PeriodRSpec) : Nat → QTree
  | 0 => S.SR1
  | k' + 1 => (S.zoomStages.getD k' ([], S.PL0, S.SR0)).2.2

private theorem hZoom_stage (S : PeriodRSpec) (k : Nat) (hk : k < S.zoomStages.length) :
    ∀ fb, fb < S.F → verifyZoomRow S.F S.H S.fdepth S.t11Fn S.zoomStages[k].1
      (stageInPL S k) (stageInSR S k) S.zoomStages[k].2.1 S.zoomStages[k].2.2 fb = true := by
  cases k with
  | zero => exact S.hZoom 0 hk
  | succ j => exact S.hZoom (j + 1) hk

/-- **One full Period-`R` macro-round** taking `HoldsTreePLSR M (2^e) PL0 SR0` (with `e ≥ eMin + R`, `20 ≤ eMin`)
    to `HoldsTreePLSR (M * 2^R) (2^(e - R)) PL0 SR0`! -/
theorem periodR_round_exists (S : PeriodRSpec) (eMin : Nat) (heMin : 20 ≤ eMin)
    (Pdeg : Nat → Prop) (hPdeg : ∀ st ∈ S.zoomStages, ∀ op ∈ st.1, zoomOpDegOK Pdeg op)
    (ec2CostBound : Nat → Nat)
    (ec2At : ∀ e, eMin ≤ e → ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      net.length ≤ ec2CostBound e ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ S.rtDn * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ S.dx * countOnesRange (2 ^ e) (2 ^ e) v) ∧
      (∀ v : Nat → Bool, ∀ a t,
        countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ S.evalFn a t * 2 ^ e))
    (halverAt : ∀ e, eMin ≤ e → ∀ d : Nat, Pdeg d → ∃ H : List (Nat × Nat),
      (∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      H.length ≤ d * 2 ^ e ∧
      (∀ u : Nat → Bool, ∀ X,
        (countOnesRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countOnesRange 0 (2 ^ e) (applyCEs H u) * SC ≤ S.t11Fn d X * 2 ^ e) ∧
        (countZerosRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countZerosRange (2 ^ e) (2 ^ e) (applyCEs H u) * SC ≤ S.t11Fn d X * 2 ^ e)))
    (M e : Nat) (he : eMin + S.R ≤ e) :
    ∃ roundNet : List (Nat × Nat),
      (∀ g ∈ roundNet, g.1 < g.2 ∧ g.2 < M * 2 ^ e) ∧
      2 * roundNet.length ≤
        4 * (M - 1) * ec2CostBound e + periodRZoomCost2 S.zoomStages * (M * 2 ^ e) ∧
      (∀ v : Nat → Bool,
        HoldsTreePLSR S.F S.H S.fdepth M (2 ^ e) S.PL0 S.SR0 v →
        HoldsTreePLSR S.F S.H S.fdepth (M * 2 ^ S.R) (2 ^ (e - S.R)) S.PL0 S.SR0 (applyCEs roundNet v)) := by
  have he_ge : eMin ≤ e := by omega
  have hSC_e : SC ∣ 2 ^ e := by
    have : SC = 2 ^ 20 := by decide
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  rcases ec2At e he_ge with ⟨ec2, hec2_std, hec2_len, hec2_tele, hec2_eval⟩
  let rzigNet := zigBlocks M (2 ^ e) ec2 ++ zagBlocks M (2 ^ e) ec2
  have hrzig_std : ∀ g ∈ rzigNet, g.1 < g.2 ∧ g.2 < M * 2 ^ e := by
    intro g hg; simp only [rzigNet, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact zigBlocks_valid M (2 ^ e) hec2_std g h1
    · exact zagBlocks_valid M (2 ^ e) hec2_std g h2
  have hrzig_len : rzigNet.length ≤ 2 * (M - 1) * ec2CostBound e := by
    simp only [rzigNet, List.length_append, zigBlocks_length, zagBlocks_length]
    have h1 : (M - 1) * ec2.length ≤ (M - 1) * ec2CostBound e := Nat.mul_le_mul_left _ hec2_len
    rw [Nat.mul_assoc]; omega
  -- Chain the `R` zoom stages (`k = 0 .. R - 1`) by induction on prefix `k ≤ R`!
  have hchain : ∀ k, k ≤ S.R →
      ∃ zNet : List (Nat × Nat),
        (∀ g ∈ zNet, g.1 < g.2 ∧ g.2 < (M * 2 ^ k) * 2 ^ (e - k)) ∧
        2 * zNet.length ≤
          periodRZoomCost2 (S.zoomStages.take k) * (M * 2 ^ e) ∧
        (∀ v : Nat → Bool,
          HoldsTreePLSR S.F S.H S.fdepth M (2 ^ e) S.PL1 S.SR1 v →
          HoldsTreePLSR S.F S.H S.fdepth (M * 2 ^ k) (2 ^ (e - k)) (stageInPL S k) (stageInSR S k) (applyCEs zNet v)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], (fun _ h => by cases h), by simp [periodRZoomCost2], fun v hv => by simpa [applyCEs, stageInPL, stageInSR] using hv⟩
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨zPrev, hzPrev_std, hzPrev_len, hzPrev_holds⟩
      have hk'_lt : k' < S.zoomStages.length := by rw [S.hstages_len]; omega
      let st := S.zoomStages[k']
      let eNext := e - (k' + 1)
      have heNext_ge : eMin ≤ eNext := by omega
      have hpow_step : 2 ^ (e - k') = 2 * 2 ^ eNext := by
        dsimp only [eNext]; rw [show e - k' = (e - (k' + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hM_step : M * 2 ^ (k' + 1) = 2 * (M * 2 ^ k') := by
        rw [Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hN_eq : (M * 2 ^ (k' + 1)) * 2 ^ eNext = M * 2 ^ e := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show k' + 1 + eNext = e by omega]
      have hSC_next : SC ∣ 2 ^ eNext := by
        have : SC = 2 ^ 20 := by decide
        rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
      have hst_ops : ∀ op ∈ st.1, zoomOpDegOK Pdeg op :=
        hPdeg st (List.getElem_mem hk'_lt)
      haveI := Classical.propDecidable
      let halverOf : Nat → List (Nat × Nat) := fun d =>
        if hd : Pdeg d then Classical.choose (halverAt eNext heNext_ge d hd) else []
      have hhalverSpec : ∀ d, Pdeg d → (∀ g ∈ halverOf d, g.1 < g.2 ∧ g.2 < 2 * 2 ^ eNext) ∧
          (halverOf d).length ≤ d * 2 ^ eNext ∧
          (∀ u : Nat → Bool, ∀ X,
            (countOnesRange 0 (2 * 2 ^ eNext) u * SC ≤ X * 2 ^ eNext → countOnesRange 0 (2 ^ eNext) (applyCEs (halverOf d) u) * SC ≤ S.t11Fn d X * 2 ^ eNext) ∧
            (countZerosRange 0 (2 * 2 ^ eNext) u * SC ≤ X * 2 ^ eNext → countZerosRange (2 ^ eNext) (2 ^ eNext) (applyCEs (halverOf d) u) * SC ≤ S.t11Fn d X * 2 ^ eNext)) :=
        fun d hd => by
          have hspec := Classical.choose_spec (halverAt eNext heNext_ge d hd)
          simpa [halverOf, hd] using hspec
      let stepNet := zoomOpsNet (2 * (M * 2 ^ k')) (2 ^ eNext) halverOf st.1
      have hstep_std : ∀ g ∈ stepNet, g.1 < g.2 ∧ g.2 < (M * 2 ^ (k' + 1)) * 2 ^ eNext := by
        intro g hg; rw [hM_step]
        exact zoomOpsNet_valid _ _ _ _ hst_ops (fun d hd => (hhalverSpec d hd).1) g hg
      have hprev_std' : ∀ g ∈ zPrev, g.1 < g.2 ∧ g.2 < (M * 2 ^ (k' + 1)) * 2 ^ eNext := by
        intro g hg
        have h := hzPrev_std g hg
        have hN2 : (M * 2 ^ k') * 2 ^ (e - k') = (M * 2 ^ (k' + 1)) * 2 ^ eNext := by
          rw [hpow_step, hM_step]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rwa [hN2] at h
      have htake_eq : S.zoomStages.take (k' + 1) = S.zoomStages.take k' ++ [st] :=
        List.take_succ_eq_append_getElem hk'_lt
      have hcost_add : periodRZoomCost2 (S.zoomStages.take (k' + 1)) =
          periodRZoomCost2 (S.zoomStages.take k') + zoomOpsCost2 st.1 := by
        rw [htake_eq]
        have hfold : ∀ (l1 l2 : List (List ZoomOp × QTree × QTree)),
            periodRZoomCost2 (l1 ++ l2) = periodRZoomCost2 l1 + periodRZoomCost2 l2 := by
          intro l1 l2; induction l1 with
          | nil => simp [periodRZoomCost2]
          | cons hd tl ih1 =>
            simp only [periodRZoomCost2, List.cons_append, List.foldr_cons] at ih1 ⊢
            rw [ih1, Nat.add_assoc]
        rw [hfold]; simp [periodRZoomCost2]
      refine ⟨zPrev ++ stepNet, ?_, ?_, ?_⟩
      · intro g hg; simp only [List.mem_append] at hg
        rcases hg with h1 | h2; exact hprev_std' g h1; exact hstep_std g h2
      · rw [List.length_append, Nat.mul_add, hcost_add, Nat.add_mul]
        have hN2 : 2 * (M * 2 ^ k') * 2 ^ eNext = M * 2 ^ e := by rw [← hM_step, hN_eq]
        have hstep_len : 2 * stepNet.length ≤ zoomOpsCost2 st.1 * (M * 2 ^ e) := by
          have h := zoomOpsNet_length_le (2 * (M * 2 ^ k')) (2 ^ eNext) halverOf st.1
            hst_ops (fun d hd => (hhalverSpec d hd).2.1)
          rwa [hN2] at h
        exact Nat.add_le_add hzPrev_len hstep_len
      · intro v hv
        rw [applyCEs_append]
        have hprev := hzPrev_holds v hv
        rw [hpow_step] at hprev
        have hzoom := verifyZoomRow_sound S.hF_pos S.hF_even (Nat.two_pow_pos eNext) hSC_next
          hst_ops
          (fun d hd => (hhalverSpec d hd).1)
          (fun d hd => (hhalverSpec d hd).2.2)
          (hZoom_stage S k' hk'_lt) (applyCEs zPrev v) hprev
        have hgetD_eq : S.zoomStages.getD k' ([], S.PL0, S.SR0) = st := by
          simp [List.getD_eq_getElem?_getD, hk'_lt, st]
        dsimp only [stageInPL, stageInSR]; rw [hgetD_eq, hM_step]; exact hzoom
  rcases hchain S.R (Nat.le_refl S.R) with ⟨zNet, hzNet_std, hzNet_len, hzNet_holds⟩
  have hN_fin : (M * 2 ^ S.R) * 2 ^ (e - S.R) = M * 2 ^ e := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have htake_all : S.zoomStages.take S.R = S.zoomStages := by
    rw [← S.hstages_len]; exact List.take_length
  rw [htake_all] at hzNet_len
  -- Identify `(stageInPL S S.R, stageInSR S S.R)` with `(S.PL0, S.SR0)` via `S.hlast_eq`!
  have hlast_pair : stageInPL S S.R = S.PL0 ∧ stageInSR S S.R = S.SR0 := by
    cases hR : S.R with
    | zero => have := S.hR_pos; omega
    | succ r =>
      have hlen_r : S.zoomStages.length = r + 1 := by rw [S.hstages_len, hR]
      have hgl : S.zoomStages.getLast? = some (S.zoomStages.getD r ([], S.PL0, S.SR0)) := by
        rw [List.getLast?_eq_getElem?, hlen_r]
        simp only [Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
        have hlt : r < S.zoomStages.length := by omega
        simp [hlt]
      exact S.hlast_eq _ hgl
  refine ⟨rzigNet ++ zNet, ?_, ?_, ?_⟩
  · intro g hg; simp only [List.mem_append] at hg
    rcases hg with h1 | h2; exact hrzig_std g h1; rw [← hN_fin]; exact hzNet_std g h2
  · rw [List.length_append, Nat.mul_add]
    have hrz2 : 2 * rzigNet.length ≤ 4 * (M - 1) * ec2CostBound e := by
      calc 2 * rzigNet.length ≤ 2 * (2 * (M - 1) * ec2CostBound e) := Nat.mul_le_mul_left 2 hrzig_len
        _ = 4 * (M - 1) * ec2CostBound e := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.add_le_add hrz2 hzNet_len
  · intro v hv
    rw [applyCEs_append]
    have h1 := verifyRzigRzag_sound S.hF_pos (Nat.two_pow_pos e) hSC_e hec2_std hec2_tele hec2_eval S.hRzig v hv
    have h2 := hzNet_holds (applyCEs rzigNet v) h1
    rw [hlast_pair.1, hlast_pair.2] at h2
    exact h2

/-- **General Period-`R` All-`2^e` Sorting Network Theorem:**
    Starting from `M = 1, m = 2^e` (where `HoldsTreePLSR` holds trivially with 0 gates!),
    runs `q = (e - eMin) / R` Period-`R` rounds down to leaf block size `B0 = 2^{eLeaf}` (`eMin ≤ eLeaf < eMin + R`),
    then finishes with `WindowFinisher.finalZigZagFinisher` + `bitonicSort 0 (eLeaf + 1)`!
    For small `e < eMin + R`, returns `bitonicSort 0 e` directly. -/
theorem exists_periodR_sort (S : PeriodRSpec) (eMin : Nat) (heMin : 20 ≤ eMin)
    (Pdeg : Nat → Prop) (hPdeg : ∀ st ∈ S.zoomStages, ∀ op ∈ st.1, zoomOpDegOK Pdeg op)
    (ec2CostBound : Nat → Nat)
    (ec2At : ∀ e, eMin ≤ e → ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      net.length ≤ ec2CostBound e ∧
      (∀ v : Nat → Bool,
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ S.rtDn * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ S.dx * countOnesRange (2 ^ e) (2 ^ e) v) ∧
      (∀ v : Nat → Bool, ∀ a t,
        countOnesRange 0 (2 ^ e) v * SC ≤ a * 2 ^ e →
        countOnesRange 0 (2 * 2 ^ e) v * SC ≤ t * 2 ^ e →
        countOnesRange 0 (2 ^ e) (applyCEs net v) * SC ≤ S.evalFn a t * 2 ^ e))
    (halverAt : ∀ e, eMin ≤ e → ∀ d : Nat, Pdeg d → ∃ H : List (Nat × Nat),
      (∀ g ∈ H, g.1 < g.2 ∧ g.2 < 2 * 2 ^ e) ∧
      H.length ≤ d * 2 ^ e ∧
      (∀ u : Nat → Bool, ∀ X,
        (countOnesRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countOnesRange 0 (2 ^ e) (applyCEs H u) * SC ≤ S.t11Fn d X * 2 ^ e) ∧
        (countZerosRange 0 (2 * 2 ^ e) u * SC ≤ X * 2 ^ e → countZerosRange (2 ^ e) (2 ^ e) (applyCEs H u) * SC ≤ S.t11Fn d X * 2 ^ e)))
    (e : Nat) :
    ∃ net : List (Nat × Nat),
      IsSortingNet (2 ^ e) net ∧
      (e < eMin + S.R → net.length = (bitonicSort 0 e).length) ∧
      (eMin + S.R ≤ e →
        let nRounds := (e - eMin) / S.R
        let eLeaf := e - nRounds * S.R
        2 * net.length ≤
          sumFin nRounds (fun r => 4 * (2 ^ (r * S.R) - 1) * ec2CostBound (e - r * S.R)) +
          nRounds * periodRZoomCost2 S.zoomStages * 2 ^ e +
          4 * (2 ^ (nRounds * S.R) - 1) * (bitonicSort 0 (eLeaf + 1)).length) := by
  by_cases hsmall : e < eMin + S.R
  · refine ⟨bitonicSort 0 e, bitonicSort_isSortingNet e, fun _ => rfl, fun h => by omega⟩
  · have hge : eMin + S.R ≤ e := by omega
    let nRounds := (e - eMin) / S.R
    let eLeaf := e - nRounds * S.R
    have hnR_pos : 1 ≤ nRounds := by
      dsimp only [nRounds]; exact (Nat.le_div_iff_mul_le S.hR_pos).mpr (by omega)
    have hmul_le : nRounds * S.R ≤ e - eMin := Nat.div_mul_le_self (e - eMin) S.R
    have heLeaf_ge : eMin ≤ eLeaf := by omega
    -- Initial `M = 1, m = 2^e`: `HoldsTreePLSR` holds vacuously (`q = 0 => prefOnes (-d) = 0, sufZeros (1 + d) = 0`)!
    have hinit : ∀ v : Nat → Bool, HoldsTreePLSR S.F S.H S.fdepth 1 (2 ^ e) S.PL0 S.SR0 v := by
      intro v z _ _ hzl
      have hq0 : z / 2 ^ e = 0 := Nat.div_eq_of_lt (by simpa using hzl)
      dsimp only; rw [hq0]
      constructor <;> intro d _
      · simp [prefOnes, show ((0 : Nat) : Int) - (d : Int) ≤ 0 by omega]
      · simp [sufZeros, show ¬ ((1 : Int) + (d : Int) ≤ 0) by omega,
          show (1 : Int) ≤ 1 + (d : Int) by omega]
    -- Induction over `t ≤ nRounds` macro-rounds!
    have hloop : ∀ t, t ≤ nRounds →
        ∃ net : List (Nat × Nat),
          (∀ g ∈ net, g.1 < g.2 ∧ g.2 < 2 ^ e) ∧
          2 * net.length ≤
            sumFin t (fun r => 4 * (2 ^ (r * S.R) - 1) * ec2CostBound (e - r * S.R)) +
            t * periodRZoomCost2 S.zoomStages * 2 ^ e ∧
          (∀ v : Nat → Bool,
            HoldsTreePLSR S.F S.H S.fdepth (2 ^ (t * S.R)) (2 ^ (e - t * S.R)) S.PL0 S.SR0 (applyCEs net v)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨[], (fun _ h => by cases h), by simp [sumFin], fun v => by simpa [applyCEs] using hinit v⟩
      | succ t' ih =>
        intro ht
        rcases ih (by omega) with ⟨prevNet, hprev_std, hprev_len, hprev_holds⟩
        have ht1_le : t' * S.R + S.R ≤ e - eMin := by
          have h1 : (t' + 1) * S.R ≤ nRounds * S.R := Nat.mul_le_mul_right S.R ht
          rw [Nat.add_mul, Nat.one_mul] at h1
          exact Nat.le_trans h1 hmul_le
        have he_step : eMin + S.R ≤ e - t' * S.R := by
          have h1 : t' * S.R + S.R + eMin ≤ e := by
            have := Nat.add_le_add_right ht1_le eMin
            rwa [Nat.sub_add_cancel (by omega : eMin ≤ e)] at this
          have h2 : eMin + S.R + t' * S.R ≤ e := by
            calc eMin + S.R + t' * S.R = t' * S.R + S.R + eMin := by
                  rw [Nat.add_comm (eMin + S.R), Nat.add_assoc, Nat.add_comm eMin S.R, ← Nat.add_assoc]
              _ ≤ e := h1
          exact Nat.le_sub_of_add_le h2
        rcases periodR_round_exists S eMin heMin Pdeg hPdeg ec2CostBound ec2At halverAt
            (2 ^ (t' * S.R)) (e - t' * S.R) he_step with ⟨rNet, hr_std, hr_len, hr_holds⟩
        have hN_eq : 2 ^ (t' * S.R) * 2 ^ (e - t' * S.R) = 2 ^ e := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hM_next : 2 ^ (t' * S.R) * 2 ^ S.R = 2 ^ ((t' + 1) * S.R) := by
          rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul]
        have he_next : e - t' * S.R - S.R = e - (t' + 1) * S.R := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        refine ⟨prevNet ++ rNet, ?_, ?_, ?_⟩
        · intro g hg; simp only [List.mem_append] at hg
          rcases hg with h1 | h2
          · exact hprev_std g h1
          · rw [hN_eq] at hr_std; exact hr_std g h2
        · rw [List.length_append, Nat.mul_add, sumFin]
          rw [hN_eq] at hr_len
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          omega
        · intro v
          rw [applyCEs_append]
          have h := hr_holds (applyCEs prevNet v) (hprev_holds v)
          rwa [hM_next, he_next] at h
    rcases hloop nRounds (Nat.le_refl nRounds) with ⟨bodyNet, hbody_std, hbody_len, hbody_holds⟩
    -- Leaf finisher: `WindowFinisher.finalZigZagFinisher K B0 (bitonicSort 0 (eLeaf + 1))`!
    let K := 2 ^ (nRounds * S.R)
    let B0 := 2 ^ eLeaf
    have hK_ge2 : 2 ≤ K := by
      have : 1 ≤ nRounds * S.R := Nat.mul_pos (by omega) S.hR_pos
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (nRounds * S.R) := Nat.pow_le_pow_right (by omega) this
    have hB0_pos : 0 < B0 := Nat.two_pow_pos eLeaf
    have hKB_eq : K * B0 = 2 ^ e := by
      dsimp only [K, B0, eLeaf]; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    let sort2B := bitonicSort 0 (eLeaf + 1)
    have h2B_eq : 2 ^ (eLeaf + 1) = 2 * B0 := by dsimp only [B0]; rw [Nat.pow_succ, Nat.mul_comm]
    have hsort2B : YoungCornerSort.IsSortingNet (2 * B0) sort2B :=
      (youngIsSortingNet_iff _ _).mpr (by rw [← h2B_eq]; exact bitonicSort_isSortingNet (eLeaf + 1))
    let finNet := WindowFinisher.finalZigZagFinisher K B0 sort2B
    have hfin_std : ∀ g ∈ finNet, g.1 < g.2 ∧ g.2 < 2 ^ e := by
      rw [← hKB_eq]; exact WindowFinisher.finalZigZagFinisher_valid K B0 sort2B hsort2B.1
    have hfin_len : finNet.length = 2 * (K - 1) * sort2B.length :=
      WindowFinisher.finalZigZagFinisher_length K B0 sort2B
    -- Extract `PL0[fb, 0] ≤ SC` and `SR0[fb, 0] ≤ SC` from `S.hRzig`!
    have hPLSR0_le_SC : ∀ fb, fb < S.F →
        getCol BITS_V MASK_V (QTree.get S.fdepth S.PL0 fb) 0 ≤ SC ∧
        getCol BITS_V MASK_V (QTree.get S.fdepth S.SR0 fb) 0 ≤ SC := fun fb hfb => by
      have ⟨_, _, h1, h2, _⟩ := verifyRzigRzagRow_elim (S.hRzig fb hfb)
      exact ⟨h1, h2⟩
    refine ⟨bodyNet ++ finNet, ⟨?_, ?_⟩, fun h => by omega, fun _ => ?_⟩
    · intro g hg; simp only [List.mem_append] at hg
      rcases hg with h1 | h2; exact hbody_std g h1; exact hfin_std g h2
    · intro v
      rw [applyCEs_append]
      let u := applyCEs bodyNet v
      have hSC_pos : 0 < SC := by decide
      by_cases hz0 : countZerosRange 0 (K * B0) u = 0
      · -- All-`true` vector on `[0, 2^e)` is already sorted, preserved by `finNet`!
        have hu_sorted : YoungCornerSort.IsSorted (K * B0) u := by
          intro i j hij hj hi
          have hall := (WindowFinisher.countZerosRange_eq_zero_iff 0 (K * B0) u).mp (by rwa [windowCountZeros_eq])
          simpa using hall j hj
        rw [← hKB_eq, ← youngIsSorted_iff, ← youngApplyCEs_eq]
        exact WindowFinisher.applyCEs_preserves_isSorted (K * B0) finNet (by rwa [hKB_eq]) u hu_sorted
      · by_cases hzN : countZerosRange 0 (K * B0) u = K * B0
        · -- All-`false` vector on `[0, 2^e)` is already sorted!
          have ho0 : countOnesRange 0 (K * B0) u = 0 := by
            have := countOnes_add_countZeros 0 (K * B0) u; omega
          have hu_sorted : YoungCornerSort.IsSorted (K * B0) u := by
            intro i j hij hj hi
            have hall := (WindowFinisher.countOnesRange_eq_zero_iff 0 (K * B0) u).mp (by rwa [windowCountOnes_eq])
            have hfalse := hall i (by omega); simp at hfalse; rw [hfalse] at hi; cases hi
          rw [← hKB_eq, ← youngIsSorted_iff, ← youngApplyCEs_eq]
          exact WindowFinisher.applyCEs_preserves_isSorted (K * B0) finNet (by rwa [hKB_eq]) u hu_sorted
        · -- Non-trivial `0 < z < K * B0`: apply `WindowFinisher.final_zigzag_finisher_sorts`!
          have hz_le := countZerosRange_le 0 (K * B0) u
          let z := countZerosRange 0 (K * B0) u
          have hz_pos : 0 < z := Nat.pos_of_ne_zero hz0
          have hz_lt : z < K * B0 := Nat.lt_of_le_of_ne hz_le hzN
          have hu_tree := hbody_holds v z rfl hz_pos hz_lt
          let q := z / B0
          let rem := z % B0
          let fb := (rem * S.F) / B0
          have hq_lt : q < K := (Nat.div_lt_iff_lt_mul hB0_pos).mpr hz_lt
          have hfb_lt : fb < S.F := by
            dsimp only [fb]; rw [Nat.div_lt_iff_lt_mul hB0_pos, Nat.mul_comm S.F B0]
            exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt z hB0_pos) S.hF_pos
          have hsc0 := hPLSR0_le_SC fb hfb_lt
          have hL_0 := hu_tree.1 0 (by rw [unpackRowList_len]; omega)
          rw [unpackRowList_getD S.H _ 0 (Nat.zero_le _)] at hL_0
          have hR_0 := hu_tree.2 0 (by rw [unpackRowList_len]; omega)
          rw [unpackRowList_getD S.H _ 0 (Nat.zero_le _)] at hR_0
          have hL_0' : prefOnes K B0 u (q : Int) * SC ≤ getCol BITS_V MASK_V (QTree.get S.fdepth S.PL0 fb) 0 * B0 := by
            simpa only [Int.ofNat_zero, Int.sub_zero] using hL_0
          have hR_0' : sufZeros K B0 u ((q : Int) + 1) * SC ≤ getCol BITS_V MASK_V (QTree.get S.fdepth S.SR0 fb) 0 * B0 := by
            simpa only [Int.ofNat_zero, Int.add_zero] using hR_0
          have hL_SC : prefOnes K B0 u (q : Int) * SC ≤ SC * B0 :=
            Nat.le_trans hL_0' (Nat.mul_le_mul_right B0 hsc0.1)
          have hR_SC : sufZeros K B0 u ((q : Int) + 1) * SC ≤ SC * B0 :=
            Nat.le_trans hR_0' (Nat.mul_le_mul_right B0 hsc0.2)
          have hL_le : countOnesRange 0 (q * B0) u ≤ B0 := by
            have hp_eq : prefOnes K B0 u (q : Int) = countOnesRange 0 (q * B0) u := by
              unfold prefOnes
              by_cases hq0 : (q : Int) ≤ 0
              · simp only [hq0, ↓reduceIte]
                have hq_eq0 : q = 0 := by
                  have hle : q ≤ 0 := Int.ofNat_le.mp hq0
                  exact Nat.eq_zero_of_le_zero hle
                rw [hq_eq0, Nat.zero_mul]; simp [countOnesRange, sumFin]
              · have hqK : ¬ ((K : Int) ≤ (q : Int)) := fun h => Nat.not_le_of_gt hq_lt (Int.ofNat_le.mp h)
                simp only [hq0, hqK, ↓reduceIte]; rfl
            rw [hp_eq, Nat.mul_comm SC B0] at hL_SC
            exact Nat.le_of_mul_le_mul_right hL_SC hSC_pos
          have hR_le : countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) u ≤ B0 := by
            have hs_eq : sufZeros K B0 u ((q : Int) + 1) = countZerosRange ((q + 1) * B0) ((K - (q + 1)) * B0) u := by
              unfold sufZeros
              have hq1_pos : ¬ ((q : Int) + 1 ≤ 0) :=
                Int.not_le.mpr (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg q) Int.one_pos)
              simp only [hq1_pos, ↓reduceIte]
              by_cases hK1 : (K : Int) ≤ (q : Int) + 1
              · simp only [hK1, ↓reduceIte]
                have hK_le : K ≤ q + 1 := Int.ofNat_le.mp (by rw [← Int.natCast_succ] at hK1; exact hK1)
                have hsub0 : K - (q + 1) = 0 := Nat.sub_eq_zero_of_le hK_le
                rw [hsub0, Nat.zero_mul]; simp [countZerosRange, sumFin]
              · simp only [hK1, ↓reduceIte]
                have hq1 : ((q : Int) + 1).toNat = q + 1 := by rw [← Int.natCast_succ]; rfl
                rw [hq1]
            rw [hs_eq, Nat.mul_comm SC B0] at hR_SC
            exact Nat.le_of_mul_le_mul_right hR_SC hSC_pos
          rw [← hKB_eq, ← youngIsSorted_iff, ← youngApplyCEs_eq]
          exact WindowFinisher.final_zigzag_finisher_sorts K B0 hK_ge2 hB0_pos sort2B hsort2B u q hq_lt
            (by rw [windowCountOnes_eq]; exact hL_le)
            (by rw [windowCountZeros_eq]; exact hR_le)
    · rw [List.length_append, Nat.mul_add, hfin_len]
      have hfin2 : 2 * (2 * (K - 1) * sort2B.length) = 4 * (K - 1) * sort2B.length := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hfin2]
      exact Nat.add_le_add_right hbody_len _

end SubQuadraticSortZigZag
