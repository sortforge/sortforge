module

public import ReserveSweepProb

/-!
# `ReserveSweepStages`: Opening, Peel, and Right-Drain Stages for Lemma 5

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Proves the three random bipartite stages of `paper/exch_sort.tex` Lemma 5:
1. `exists_opening` (`d = 36`, `[0, M)` → `[M, 2M)`): `≤ M/5` total ⇒ `≤ M/40` left survivors.
2. `exists_peel` (`d = 32`, `[0, 3Q)` → `[3Q, 4Q)`): `≤ Q/10` total ⇒ `≤ x/17` left survivors.
3. `exists_right_drain` (`d = 24`, `[4Q, 5Q)` → `[5Q, 8Q)`): `≤ 4Q/5` total ⇒ `≤ Q/10` left survivors.
-/

@[expose] public section

namespace ReserveSweepStages

open DarbouxLog SubtreeBudgetComb SubtreeBudgetWords SubtreeBudgetNet SubQuadraticSort
open ReserveSweepBase ReserveSweepProb

private theorem rat_pow_mul_exp (x : Rat) (a b : Nat) : (x ^ a) ^ b = x ^ (a * b) := by
  induction b with | zero => simp [Rat.pow_zero] | succ k ih => rw [Rat.pow_succ, ih, ← rat_pow_add, Nat.mul_succ]

private theorem rat_pow_le_pow_of_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right ih hx) (Rat.mul_le_mul_of_nonneg_left hxy (rat_pow_nonneg (by grind) k))

private theorem rat_pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : Nat} (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rw [show b = a + (b - a) by omega, rat_pow_add]
  have hle : x ^ (b - a) ≤ 1 := by have := rat_pow_le_pow_of_le hx0 hx1 (b - a); rwa [rat_one_pow] at this
  have := Rat.mul_le_mul_of_nonneg_left hle (rat_pow_nonneg hx0 a); grind

private theorem rat_lt_one_of_pow_lt_one {x : Rat} {k : Nat} (h : x ^ k < 1) : x < 1 := by
  by_cases hx : x < 1
  · exact hx
  · exfalso
    have hge : ∀ m : Nat, 1 ≤ x ^ m := fun m => by
      induction m with
      | zero => rw [Rat.pow_zero]; exact Rat.le_refl
      | succ t iht => rw [Rat.pow_succ]; have := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ x) (by grind : 0 ≤ x ^ t); grind
    have := hge k; grind

private theorem rat_pow_lt_one_of_lt {x : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1) {m : Nat} (hm : 1 ≤ m) : x ^ m < 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [Rat.pow_succ, Rat.pow_zero] using hx1
    | succ k' =>
      rw [Rat.pow_succ]; have h1 := ih (by omega)
      have := rat_mul_le_mul_of_nonneg_right (by grind : x ^ (k' + 1) ≤ 1) hx0; grind

private theorem rat_div_pow_eq (a b : Nat) (hb : 0 < b) (k : Nat) :
    ((a : Rat) / (b : Rat)) ^ k = ((a ^ k : Nat) : Rat) / ((b ^ k : Nat) : Rat) := by
  have hbp : (0 : Rat) < ((b ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos hb)
  have h1 : ((a : Rat) / (b : Rat)) ^ k * ((b ^ k : Nat) : Rat) = ((a ^ k : Nat) : Rat) := by
    rw [Rat.natCast_pow, ← rat_pow_mul, rat_div_mul_cancel (by have := rat_natCast_pos hb; grind), Rat.natCast_pow]
  have h2 := congrArg (fun x => x / ((b ^ k : Nat) : Rat)) h1
  rwa [rat_mul_div_cancel (by grind)] at h2

private theorem rat_lt_of_mul_lt_pos {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  have hdiff := rat_mul_pos (by grind : 0 < b * c - a * c) (rat_inv_pos hc)
  have hfac : (b * c - a * c) * c⁻¹ = b - a := by
    rw [show b * c - a * c = (b - a) * c by grind, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
  rw [hfac] at hdiff; grind

private theorem exists_single_pair_bipartite {offL nL nR d s t : Nat} (hnR : 0 < nR)
    (hs : s ≤ nL) (ht : t ≤ nR)
    (hbound : (choose nL s : Rat) * (choose nR t : Rat) * ((t : Rat) / (nR : Rat)) ^ (d * s) < 1) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, offL ≤ g.1 ∧ g.1 < offL + nL ∧ offL + nL ≤ g.2 ∧ g.2 < offL + nL + nR) ∧
      net.length = d * nL ∧
      ∀ v : Nat → Bool, countOnesRange offL (nL + nR) v ≤ t →
        countOnesRange offL nL (applyCEs net v) < s := by
  have hb : sumListRat (fun p =>
      (choose nL p.1 : Rat) * (choose nR p.2 : Rat) * ((p.2 : Rat) / (nR : Rat)) ^ (d * p.1)) [(s, t)] < 1 := by
    simpa [sumListRat, Rat.add_zero] using hbound
  obtain ⟨nbr, hnbr⟩ := exists_bipartite_expander hnR [(s, t)]
    (fun p hp => by cases hp with | head => exact ⟨hs, ht⟩ | tail _ h => cases h) hb
  refine ⟨bipartiteNet offL (offL + nL) nbr, fun g hg => ?_, bipartiteNet_length _ _ nbr, fun v hv => ?_⟩
  · have := bipartiteNet_valid offL (offL + nL) nbr g hg; omega
  · by_cases hok : countOnesRange offL nL (applyCEs (bipartiteNet offL (offL + nL) nbr) v) < s
    · exact hok
    · exfalso
      let v' := applyCEs (bipartiteNet offL (offL + nL) nbr) v
      have hcons : countOnesRange offL (nL + nR) v' = countOnesRange offL (nL + nR) v :=
        countOnesRange_applyCEs_conserved (fun g hg => by have := bipartiteNet_valid offL (offL + nL) nbr g hg; omega) v
      have hsplit := countOnesRange_split offL nL nR v'
      let fL : Fin nL → Bool := fun i => v' (offL + i.val)
      let fR : Fin nR → Bool := fun j => v' (offL + nL + j.val)
      have hwL : weight fL = countOnesRange offL nL v' := (countOnesRange_eq_weight offL nL v').symm
      have hwR : weight fR = countOnesRange (offL + nL) nR v' := (countOnesRange_eq_weight (offL + nL) nR v').symm
      have hnot : ¬(countOnesRange offL nL v' < s) := hok
      obtain ⟨A, hAw, hAsub⟩ := exists_subset_of_weight (s := s) fL (by omega)
      obtain ⟨B, hBw, hBsup⟩ := exists_superset_of_weight (t := t) fR (by omega) ht
      refine hnbr (s, t) (List.Mem.head _) A B hAw hBw fun i hAi r => hBsup (nbr i r) ?_
      have hmem : (offL + i.val, offL + nL + (nbr i r).val) ∈ bipartiteNet offL (offL + nL) nbr := by
        unfold bipartiteNet; rw [List.mem_flatMap]
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩
      exact bipartite_survivors_hit (mid := offL + nL)
        (fun g hg => by have := bipartiteNet_valid offL (offL + nL) nbr g hg; omega) v hmem (hAsub i hAi)

/-! ### Stage 1: Opening (`d = 36`, `[0, M)` → `[M, 2M)`) -/

theorem exists_opening {M : Nat} (hM : 4 ≤ M) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < M ∧ M ≤ g.2 ∧ g.2 < 2 * M) ∧
      net.length = 36 * M ∧
      ∀ v : Nat → Bool, 5 * countOnesRange 0 (2 * M) v ≤ M →
        40 * countOnesRange 0 M (applyCEs net v) ≤ M := by
  let s := M / 40 + 1; let t := M / 5
  have hbound : (choose M s : Rat) * (choose M t : Rat) * ((t : Rat) / (M : Rat)) ^ (36 * s) < 1 := by
    have hc1 : (choose M s : Rat) ≤ (2 : Rat) ^ M := by
      have := Rat.natCast_le_natCast.mpr (choose_le_two_pow M s); rwa [Rat.natCast_pow] at this
    have hc2 : (choose M t : Rat) ≤ (2 : Rat) ^ M := by
      have := Rat.natCast_le_natCast.mpr (choose_le_two_pow M t); rwa [Rat.natCast_pow] at this
    have htm : (t : Rat) / (M : Rat) ≤ ((1 : Nat) : Rat) / ((5 : Nat) : Rat) := by
      rw [rat_div_le_iff (rat_natCast_pos (by omega))]
      have h5t : ((5 : Nat) : Rat) * (t : Rat) ≤ (M : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 5 * t ≤ M by omega); rwa [Rat.natCast_mul] at this
      grind
    have hpow := rat_pow_le_pow_of_le (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos (by omega))) htm (36 * s)
    have h24 : (2 : Rat) ^ M * (2 : Rat) ^ M = (4 : Rat) ^ M := by rw [← rat_pow_mul, show (2 : Rat) * 2 = 4 by grind]
    have h12 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hc1 (rat_natCast_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hc2 (rat_pow_nonneg (by grind) M))
    rw [h24] at h12
    have hterm_le := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h12
      (rat_pow_nonneg (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos (by omega))) _))
      (Rat.mul_le_mul_of_nonneg_left hpow (rat_pow_nonneg (by grind) M))
    have h1 := Rat.mul_le_mul_of_nonneg_left (rat_pow_antitone (x := ((1 : Nat) : Rat) / ((5 : Nat) : Rat)) (by grind) (by grind) (show 9 * M ≤ 36 * s * 10 by omega)) (rat_pow_nonneg (by grind : (0 : Rat) ≤ 4) (M * 10))
    have hlt : (4 : Rat) ^ M * (((1 : Nat) : Rat) / ((5 : Nat) : Rat)) ^ (36 * s) < 1 := by
      apply rat_lt_one_of_pow_lt_one (k := 10)
      rw [rat_pow_mul, rat_pow_mul_exp, rat_pow_mul_exp]
      have hbase : (4 : Rat) ^ 10 * (((1 : Nat) : Rat) / ((5 : Nat) : Rat)) ^ 9 < 1 := by
        rw [rat_div_pow_eq 1 5 (by decide) 9]
        apply rat_lt_of_mul_lt_pos (rat_natCast_pos (by decide : 0 < 5 ^ 9))
        rw [Rat.mul_assoc, rat_div_mul_cancel (by have := rat_natCast_pos (by decide : 0 < 5 ^ 9); grind), Rat.one_mul,
            show (1 ^ 9 : Nat) = 1 by decide, show (4 : Rat) ^ 10 = ((4 ^ 10 : Nat) : Rat) by rw [Rat.natCast_pow]; rfl]
        have : ((4 ^ 10 : Nat) : Rat) < ((5 ^ 9 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (by decide)
        grind
      have hstep : (4 : Rat) ^ (M * 10) * (((1 : Nat) : Rat) / ((5 : Nat) : Rat)) ^ (9 * M) < 1 := by
        rw [show M * 10 = 10 * M by omega, ← rat_pow_mul_exp, ← rat_pow_mul_exp, ← rat_pow_mul]
        exact rat_pow_lt_one_of_lt (rat_mul_nonneg (rat_pow_nonneg (by grind) _) (rat_pow_nonneg (by grind) _)) hbase (by omega)
      grind
    grind
  obtain ⟨net, hv, hlen, hok⟩ := exists_single_pair_bipartite (offL := 0) (nL := M) (nR := M) (d := 36)
    (s := s) (t := t) (by omega) (by omega) (by omega) hbound
  refine ⟨net, fun g hg => by have := hv g hg; omega, hlen, fun v h5 => ?_⟩
  have := hok v (by rw [show M + M = 2 * M by omega]; omega); omega

/-! ### Stage 2: Peel (`d = 32`, `[0, 3Q)` → `[3Q, 4Q)`) -/

private theorem peel_single_term_lt {Q j k : Nat} (hQ : 1 ≤ Q) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hk16 : k ≤ 16 * j) (hjk : 10 * (j + k) ≤ Q) :
    (choose (3 * Q) j : Rat) * (choose Q k : Rat) * ((k : Rat) / (Q : Rat)) ^ (32 * j) < (1 / 4 : Rat) ^ j := by
  have h85 : 85 * k ≤ 8 * Q := by omega
  have hQpos : 0 < Q := by omega
  have hnum : 4 ^ j * choose (3 * Q) j * choose Q k * k ^ (32 * j) < Q ^ (32 * j) := by
    have hconst : 4 * 16 * 9 * 3 ^ 16 * 8 ^ 15 < 85 ^ 15 := by decide
    have hc1 := choose_mul_pow_le (3 * Q) j
    have hc2 := choose_mul_pow_le Q k
    have hkj : k ^ j ≤ 16 ^ j * j ^ j := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hk16 j
    have hk3Q : k ^ (16 * j - k) ≤ (3 * Q) ^ (16 * j - k) := Nat.pow_le_pow_left (by omega) _
    have h85p : (85 ^ 15) ^ j * k ^ (15 * j) ≤ (8 ^ 15) ^ j * Q ^ (15 * j) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h85 (15 * j)
    have hstrict : (4 * 16 * 9 * 3 ^ 16 * 8 ^ 15) ^ j < (85 ^ 15) ^ j := Nat.pow_lt_pow_left hconst (by omega)
    have hk_split : k ^ (32 * j) = k ^ (16 * j - k) * k ^ k * k ^ j * k ^ (15 * j) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h3Q_comb : (3 * Q) ^ k * (3 * Q) ^ (16 * j - k) = (3 ^ 16) ^ j * Q ^ (16 * j) := by
      rw [← Nat.pow_add, show k + (16 * j - k) = 16 * j by omega, Nat.mul_pow, Nat.pow_mul]
    have h9Q : (3 * (3 * Q)) ^ j = 9 ^ j * Q ^ j := by rw [← Nat.mul_assoc, Nat.mul_pow]
    have hQ32 : Q ^ j * Q ^ (16 * j) * Q ^ (15 * j) = Q ^ (32 * j) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hbig : (4 ^ j * 16 ^ j * 9 ^ j * (3 ^ 16) ^ j) * ((8 ^ 15) ^ j * Q ^ (15 * j))
        = (4 * 16 * 9 * 3 ^ 16 * 8 ^ 15) ^ j * Q ^ (15 * j) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
    have h1 : (4 ^ j * choose (3 * Q) j * choose Q k * k ^ (32 * j)) * ((85 ^ 15) ^ j * (16 ^ j * j ^ j) * k ^ k)
        < Q ^ (32 * j) * ((85 ^ 15) ^ j * (16 ^ j * j ^ j) * k ^ k) := by
      calc (4 ^ j * choose (3 * Q) j * choose Q k * k ^ (32 * j)) * ((85 ^ 15) ^ j * (16 ^ j * j ^ j) * k ^ k)
          = 4 ^ j * 16 ^ j * (choose (3 * Q) j * j ^ j) * (choose Q k * k ^ k) * k ^ (32 * j) * (85 ^ 15) ^ j := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 4 ^ j * 16 ^ j * (3 * (3 * Q)) ^ j * (3 * Q) ^ k * k ^ (32 * j) * (85 ^ 15) ^ j := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hc2
        _ = 4 ^ j * 16 ^ j * (9 ^ j * Q ^ j) * ((3 * Q) ^ k * k ^ (16 * j - k)) * ((85 ^ 15) ^ j * k ^ (15 * j)) * (k ^ j * k ^ k) := by
            rw [h9Q, hk_split]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ 4 ^ j * 16 ^ j * (9 ^ j * Q ^ j) * ((3 * Q) ^ k * (3 * Q) ^ (16 * j - k)) * ((8 ^ 15) ^ j * Q ^ (15 * j)) * ((16 ^ j * j ^ j) * k ^ k) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk3Q)) h85p) (Nat.mul_le_mul_right _ hkj)
        _ = (4 * 16 * 9 * 3 ^ 16 * 8 ^ 15) ^ j * (Q ^ (32 * j) * (16 ^ j * j ^ j) * k ^ k) := by
            rw [h3Q_comb]
            calc 4 ^ j * 16 ^ j * (9 ^ j * Q ^ j) * ((3 ^ 16) ^ j * Q ^ (16 * j)) * ((8 ^ 15) ^ j * Q ^ (15 * j)) * (16 ^ j * j ^ j * k ^ k)
                = ((4 ^ j * 16 ^ j * 9 ^ j * (3 ^ 16) ^ j) * ((8 ^ 15) ^ j * Q ^ (15 * j))) * (Q ^ j * Q ^ (16 * j)) * (16 ^ j * j ^ j * k ^ k) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = ((4 * 16 * 9 * 3 ^ 16 * 8 ^ 15) ^ j * Q ^ (15 * j)) * (Q ^ j * Q ^ (16 * j)) * (16 ^ j * j ^ j * k ^ k) := by rw [hbig]
              _ = (4 * 16 * 9 * 3 ^ 16 * 8 ^ 15) ^ j * ((Q ^ j * Q ^ (16 * j) * Q ^ (15 * j)) * (16 ^ j * j ^ j) * k ^ k) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              _ = _ := by rw [hQ32]
        _ < (85 ^ 15) ^ j * (Q ^ (32 * j) * (16 ^ j * j ^ j) * k ^ k) :=
            Nat.mul_lt_mul_of_pos_right hstrict (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hQpos) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega)))) (Nat.pow_pos (by omega)))
        _ = Q ^ (32 * j) * ((85 ^ 15) ^ j * (16 ^ j * j ^ j) * k ^ k) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hpos := rat_mul_pos (rat_pow_pos (by grind : (0 : Rat) < ((4 : Nat) : Rat)) j) (rat_pow_pos (rat_natCast_pos hQpos) (32 * j))
  apply rat_lt_of_mul_lt_pos hpos
  have hrat : ((4 : Nat) : Rat) ^ j * (choose (3 * Q) j : Rat) * (choose Q k : Rat) * (k : Rat) ^ (32 * j) < (Q : Rat) ^ (32 * j) := by
    have := Rat.natCast_lt_natCast.mpr hnum; simpa only [Rat.natCast_mul, Rat.natCast_pow] using this
  have hdiv : ((k : Rat) / (Q : Rat)) ^ (32 * j) * (Q : Rat) ^ (32 * j) = (k : Rat) ^ (32 * j) := by
    rw [← rat_pow_mul, rat_div_mul_cancel (by have := rat_natCast_pos hQpos; grind)]
  have h14 : (1 / 4 : Rat) ^ j * ((4 : Nat) : Rat) ^ j = 1 := by
    rw [← rat_pow_mul, show (1 / 4 : Rat) * ((4 : Nat) : Rat) = 1 by grind, rat_one_pow]
  have hl : ((choose (3 * Q) j : Rat) * (choose Q k : Rat) * ((k : Rat) / (Q : Rat)) ^ (32 * j)) *
      (((4 : Nat) : Rat) ^ j * (Q : Rat) ^ (32 * j)) =
      ((4 : Nat) : Rat) ^ j * (choose (3 * Q) j : Rat) * (choose Q k : Rat) * (k : Rat) ^ (32 * j) := by rw [← hdiv]; grind
  have hr : (1 / 4 : Rat) ^ j * (((4 : Nat) : Rat) ^ j * (Q : Rat) ^ (32 * j)) = (Q : Rat) ^ (32 * j) := by
    rw [← Rat.mul_assoc, h14, Rat.one_mul]
  rw [hl, hr]; exact hrat

private theorem sum_quarter_pow_lt_one (n : Nat) :
    sumListRat (fun j0 => (1 / 4 : Rat) ^ (j0 + 1)) (List.range n) < 1 := by
  have h : sumListRat (fun j0 => (1 / 4 : Rat) ^ (j0 + 1)) (List.range n) = (1 - (1 / 4 : Rat) ^ n) / 3 := by
    induction n with
    | zero => simp only [List.range_zero, sumListRat, Rat.pow_zero]; grind
    | succ k ih => rw [List.range_succ, sumListRat_append, sumListRat, sumListRat, ih, Rat.pow_succ]; grind
  rw [h]; have := rat_pow_nonneg (by grind : (0 : Rat) ≤ 1 / 4) n; grind

theorem exists_peel {Q : Nat} (hQ : 1 ≤ Q) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, g.1 < 3 * Q ∧ 3 * Q ≤ g.2 ∧ g.2 < 4 * Q) ∧
      net.length = 96 * Q ∧
      ∀ v : Nat → Bool, 10 * countOnesRange 0 (4 * Q) v ≤ Q →
        17 * countOnesRange 0 (3 * Q) (applyCEs net v) ≤ countOnesRange 0 (4 * Q) v := by
  let cap := Q / 10
  let mkPair : Nat → Nat × Nat := fun j0 => (j0 + 1, min (16 * (j0 + 1)) (cap - (j0 + 1)))
  let bad := ((List.range cap).map mkPair).filter (fun p => decide (0 < p.2))
  have hbad : ∀ p ∈ bad, p.1 ≤ 3 * Q ∧ p.2 ≤ Q := by
    intro p hp; rw [List.mem_filter] at hp
    rcases List.mem_map.mp hp.1 with ⟨j0, hj0, rfl⟩; rw [List.mem_range] at hj0; dsimp [mkPair]; omega
  have hbound : sumListRat (fun p =>
      (choose (3 * Q) p.1 : Rat) * (choose Q p.2 : Rat) * ((p.2 : Rat) / (Q : Rat)) ^ (32 * p.1)) bad < 1 := by
    dsimp only [bad]; rw [sumListRat_filter_ind, sumListRat_map]
    have hle := sumListRat_mono (l := List.range cap)
      (f := fun j0 => if decide (0 < (mkPair j0).2) then
        (choose (3 * Q) (mkPair j0).1 : Rat) * (choose Q (mkPair j0).2 : Rat) *
          (((mkPair j0).2 : Rat) / (Q : Rat)) ^ (32 * (mkPair j0).1) else 0)
      (g := fun j0 => (1 / 4 : Rat) ^ (j0 + 1)) fun j0 hj0 => by
        rw [List.mem_range] at hj0
        by_cases hk : 0 < (mkPair j0).2
        · simp only [hk, decide_true, ↓reduceIte]
          have hlt := peel_single_term_lt hQ (j := j0 + 1) (k := (mkPair j0).2)
            (by omega) hk (by dsimp [mkPair]; omega) (by dsimp [mkPair, cap]; omega)
          grind
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact rat_pow_nonneg (by grind) _
    have hlt1 := sum_quarter_pow_lt_one cap; grind
  obtain ⟨nbr, hnbr⟩ := exists_bipartite_expander (nL := 3 * Q) (nR := Q) (d := 32) (by omega) bad hbad hbound
  refine ⟨bipartiteNet 0 (3 * Q) nbr, fun g hg => ?_, by rw [bipartiteNet_length]; omega, fun v hv => ?_⟩
  · have := bipartiteNet_valid 0 (3 * Q) nbr g hg; omega
  · by_cases hok : 17 * countOnesRange 0 (3 * Q) (applyCEs (bipartiteNet 0 (3 * Q) nbr) v) ≤ countOnesRange 0 (4 * Q) v
    · exact hok
    · exfalso
      let v' := applyCEs (bipartiteNet 0 (3 * Q) nbr) v
      have hcons : countOnesRange 0 (4 * Q) v' = countOnesRange 0 (4 * Q) v :=
        countOnesRange_applyCEs_conserved (fun g hg => by have := bipartiteNet_valid 0 (3 * Q) nbr g hg; omega) v
      have hsplit : countOnesRange 0 (4 * Q) v' = countOnesRange 0 (3 * Q) v' + countOnesRange (3 * Q) Q v' := by
        simpa [show 3 * Q + Q = 4 * Q by omega] using countOnesRange_split 0 (3 * Q) Q v'
      let j := countOnesRange 0 (3 * Q) v'
      have hnot : ¬(17 * j ≤ countOnesRange 0 (4 * Q) v) := hok
      let fL : Fin (3 * Q) → Bool := fun i => v' (0 + i.val)
      let fR : Fin Q → Bool := fun i => v' (3 * Q + i.val)
      have hwL : weight fL = j := (countOnesRange_eq_weight 0 (3 * Q) v').symm
      have hwR : weight fR = countOnesRange (3 * Q) Q v' := (countOnesRange_eq_weight (3 * Q) Q v').symm
      have hr_hit : ∀ i : Fin (3 * Q), fL i = true → ∀ r : Fin 32, fR (nbr i r) = true := fun i hi r => by
        have hmem : (0 + i.val, 3 * Q + (nbr i r).val) ∈ bipartiteNet 0 (3 * Q) nbr := by
          unfold bipartiteNet; rw [List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩
        exact bipartite_survivors_hit (mid := 3 * Q) (fun g hg => by have := bipartiteNet_valid 0 (3 * Q) nbr g hg; omega) v hmem hi
      have hr_pos : 1 ≤ weight fR := by
        have hex : ∃ i : Fin (3 * Q), fL i = true := by
          by_cases ha : (List.finRange (3 * Q)).any fL = true
          · rcases List.any_eq_true.mp ha with ⟨i, _, hi⟩; exact ⟨i, hi⟩
          · have h0 : weight fL = 0 := by
              unfold weight; rw [List.countP_eq_zero]; intro i hi hfi
              exact ha (List.any_eq_true.mpr ⟨i, hi, hfi⟩)
            omega
        rcases hex with ⟨i, hi⟩
        exact List.countP_pos_iff.mpr ⟨nbr i ⟨0, by decide⟩, List.mem_finRange _, hr_hit i hi ⟨0, by decide⟩⟩
      let k := min (16 * j) (cap - j)
      have hk_ge : weight fR ≤ k := by dsimp [k, cap]; omega
      have hk_pos : 0 < k := by omega
      have hmem_bad : (j, k) ∈ bad := by
        dsimp only [bad]; rw [List.mem_filter, List.mem_map]
        refine ⟨⟨j - 1, List.mem_range.mpr (by dsimp [cap]; omega), ?_⟩, decide_eq_true hk_pos⟩
        dsimp only [mkPair, k]; congr 1 <;> omega
      obtain ⟨B, hBw, hBsup⟩ := exists_superset_of_weight (t := k) fR hk_ge (by dsimp [k, cap]; omega)
      exact hnbr (j, k) hmem_bad fL B hwL hBw fun i hi r => hBsup (nbr i r) (hr_hit i hi r)

/-! ### Stage 3: Right-Drain (`d = 24`, `[4Q, 5Q)` → `[5Q, 8Q)`) -/

theorem exists_right_drain {Q : Nat} (hQ : 1 ≤ Q) :
    ∃ net : List (Nat × Nat),
      (∀ g ∈ net, 4 * Q ≤ g.1 ∧ g.1 < 5 * Q ∧ 5 * Q ≤ g.2 ∧ g.2 < 8 * Q) ∧
      net.length = 24 * Q ∧
      ∀ v : Nat → Bool, 5 * countOnesRange (4 * Q) (4 * Q) v ≤ 4 * Q →
        10 * countOnesRange (4 * Q) Q (applyCEs net v) ≤ Q := by
  let s := Q / 10 + 1; let t := 4 * Q / 5
  have hbound : (choose Q s : Rat) * (choose (3 * Q) t : Rat) * ((t : Rat) / ((3 * Q : Nat) : Rat)) ^ (24 * s) < 1 := by
    have hc1 : (choose Q s : Rat) ≤ (2 : Rat) ^ Q := by
      have := Rat.natCast_le_natCast.mpr (choose_le_two_pow Q s); rwa [Rat.natCast_pow] at this
    have hc2 : (choose (3 * Q) t : Rat) ≤ (2 : Rat) ^ (3 * Q) := by
      have := Rat.natCast_le_natCast.mpr (choose_le_two_pow (3 * Q) t); rwa [Rat.natCast_pow] at this
    have htq : (t : Rat) / ((3 * Q : Nat) : Rat) ≤ ((4 : Nat) : Rat) / ((15 : Nat) : Rat) := by
      rw [rat_div_le_iff (rat_natCast_pos (by omega))]
      have h5t : ((5 : Nat) : Rat) * (t : Rat) ≤ ((4 : Nat) : Rat) * (Q : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 5 * t ≤ 4 * Q by omega); rwa [Rat.natCast_mul, Rat.natCast_mul] at this
      rw [Rat.natCast_mul]; grind
    have hpow := rat_pow_le_pow_of_le (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos (by omega))) htq (24 * s)
    have h24 : (2 : Rat) ^ Q * (2 : Rat) ^ (3 * Q) = (2 : Rat) ^ (4 * Q) := by rw [← rat_pow_add]; congr 1; omega
    have h12 := Rat.le_trans (rat_mul_le_mul_of_nonneg_right hc1 (rat_natCast_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hc2 (rat_pow_nonneg (by grind) _))
    rw [h24] at h12
    have hterm_le := Rat.le_trans (rat_mul_le_mul_of_nonneg_right h12
      (rat_pow_nonneg (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos (by omega))) _))
      (Rat.mul_le_mul_of_nonneg_left hpow (rat_pow_nonneg (by grind) _))
    have hlt : (2 : Rat) ^ (4 * Q) * (((4 : Nat) : Rat) / ((15 : Nat) : Rat)) ^ (24 * s) < 1 := by
      apply rat_lt_one_of_pow_lt_one (k := 5)
      rw [rat_pow_mul, rat_pow_mul_exp, rat_pow_mul_exp]
      have h12 := rat_pow_antitone (x := ((4 : Nat) : Rat) / ((15 : Nat) : Rat)) (by grind) (by grind) (show 12 * Q ≤ 24 * s * 5 by omega)
      have hbase : (2 : Rat) ^ 20 * (((4 : Nat) : Rat) / ((15 : Nat) : Rat)) ^ 12 < 1 := by
        rw [rat_div_pow_eq 4 15 (by decide) 12]
        apply rat_lt_of_mul_lt_pos (rat_natCast_pos (by decide : 0 < 15 ^ 12))
        rw [Rat.mul_assoc, rat_div_mul_cancel (by have := rat_natCast_pos (by decide : 0 < 15 ^ 12); grind), Rat.one_mul,
            show (2 : Rat) ^ 20 = ((2 ^ 20 : Nat) : Rat) by rw [Rat.natCast_pow]; rfl, ← Rat.natCast_mul]
        exact Rat.natCast_lt_natCast.mpr (by decide)
      have hstep : (2 : Rat) ^ (4 * Q * 5) * (((4 : Nat) : Rat) / ((15 : Nat) : Rat)) ^ (12 * Q) < 1 := by
        rw [show 4 * Q * 5 = 20 * Q by omega, ← rat_pow_mul_exp, ← rat_pow_mul_exp, ← rat_pow_mul]
        exact rat_pow_lt_one_of_lt (rat_mul_nonneg (rat_pow_nonneg (by grind) _) (rat_pow_nonneg (by grind) _)) hbase hQ
      have := Rat.mul_le_mul_of_nonneg_left h12 (rat_pow_nonneg (by grind : (0 : Rat) ≤ 2) (4 * Q * 5)); grind
    grind
  obtain ⟨net, hv, hlen, hok⟩ := exists_single_pair_bipartite (offL := 4 * Q) (nL := Q) (nR := 3 * Q) (d := 24)
    (s := s) (t := t) (by omega) (by omega) (by omega) hbound
  refine ⟨net, fun g hg => by have := hv g hg; omega, hlen, fun v h5 => ?_⟩
  have := hok v (by rw [show Q + 3 * Q = 4 * Q by omega]; omega); omega

end ReserveSweepStages

end
