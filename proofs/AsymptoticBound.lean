module

/-
  AsymptoticBound.lean — Unconditional all-power-of-two sorting-network upper bound
  from any `2^r × 2^r` Young-merger family `Y r` (`r ≥ 3`).
  Proves:
  1. `rectSplit_step`: for `3 ≤ p ≤ q`, `S(2^(p+q))` satisfies `v(p+q) ≤ v(p) + v(q) + a_p`.
  2. `asymptotic_sort_pow2`: from `v(64) + a_64 ≤ -64 * num / den`, for EVERY `m ≥ 1`,
     there exists an explicit sorting network on `2^m` wires with
     `4 * den * net.length + 4 * num * m * 2^m ≤ den * m^2 * 2^m + 260 * den * 2^m`.
-/

public import BinaryMerge
public import GridSort
public import LeafSorters
public import LeafSort64
public import LeafYoung
public import YoungCornerSort

@[expose] public section

namespace AsymptoticBound

open BinaryMerge GridSort LeafSorters LeafSort64 LeafYoung NetAlgebra PeriodicMerge TerminalCapsLeavesCert YoungCornerSort

/-- From sorters on `2^p` and `2^q` wires (`3 ≤ p ≤ q`) and a `2^p × 2^p` Young merger `Yp`,
    build a sorter on `2^(p+q)` wires using `rectYoungMerger` + `cleanupNet (q - p) (4^p) p`. -/
theorem rectSplit_step (p q : Nat) (hp : 3 ≤ p) (hpq : p ≤ q)
    (netP netQ Yp : List (Nat × Nat))
    (hP : IsSortingNet (2 ^ p) netP) (hQ : IsSortingNet (2 ^ q) netQ)
    (hYp : IsYoungMerger (2 ^ p) (2 ^ p) (cell p) Yp) :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ (p + q)) net ∧
      2 * net.length ≤ 2 * (2 ^ p * netQ.length + 2 ^ q * netP.length + 2 ^ (q - p) * Yp.length) +
        (q - p) * p * 2 ^ (p + q) := by
  let k := 2 ^ (q - p)
  have hk_pos : 0 < k := Nat.pow_pos (by omega)
  have hkd : k * 2 ^ p = 2 ^ q := by dsimp [k]; rw [← Nat.pow_add, show q - p + p = q by omega]
  have hsq : 2 ^ p * 2 ^ p = 4 ^ p := by rw [← Nat.mul_pow]
  have hclean_sorts : ∀ z, IsMonotoneProfile k (2 ^ p) (2 ^ p * 2 ^ p) z →
      IsSorted (k * (2 ^ p * 2 ^ p)) (YoungCornerSort.applyCEs (cleanupNet (q - p) (2 ^ p * 2 ^ p) p) (ProfileInit k z)) := by
    intro z hz i j hij hj hi
    dsimp only [k] at hj
    rw [cleanupNet_sorts (q - p) (2 ^ p * 2 ^ p) p z hz i (by omega)] at hi
    rw [cleanupNet_sorts (q - p) (2 ^ p * 2 ^ p) p z hz j hj]
    simp only [decide_eq_true_eq] at hi ⊢; omega
  have hrect := rectYoungMerger_sorts k (2 ^ p) hk_pos (cell p) (cell_gridBijection p hp)
    Yp (cleanupNet (q - p) (2 ^ p * 2 ^ p) p) hYp (cleanupNet_valid (q - p) (2 ^ p * 2 ^ p) p) hclean_sorts
  have hbij := rectWire_gridBijection k (2 ^ p) hk_pos (cell p) (cell_gridBijection p hp)
  have hgrid := gridSort_sorts (k * 2 ^ p) (2 ^ p) (rectWire k (cell p)) hbij netQ netP _
    (by rw [hkd]; exact hQ) hP hrect
  have htot_w : k * 2 ^ p * 2 ^ p = 2 ^ (p + q) := by rw [hkd, ← Nat.pow_add, Nat.add_comm]
  refine ⟨_, by rw [← htot_w]; exact hgrid.1, ?_⟩
  rw [hgrid.2, hkd, List.length_append, GridSort.mapCopies_length]
  have hcl_len := cleanupNet_length (q - p) (2 ^ p * 2 ^ p) p (by
    have h1 : 1 ≤ 2 ^ p := Nat.pow_pos (by omega)
    exact Nat.le_mul_of_pos_right (2 ^ p) h1)
  have h2cl : 2 * (cleanupNet (q - p) (2 ^ p * 2 ^ p) p).length ≤ (q - p) * p * 2 ^ (p + q) := by
    cases hqp : q - p with
    | zero => simp [cleanupNet]
    | succ a =>
      rw [hqp, show a + 1 - 1 = a by omega] at hcl_len
      have h1 : (cleanupNet (a + 1) (2 ^ p * 2 ^ p) p).length ≤ (a + 1) * p * (2 ^ p * 2 ^ p) * 2 ^ a := by omega
      have h2 : 2 * ((a + 1) * p * (2 ^ p * 2 ^ p) * 2 ^ a) = (a + 1) * p * 2 ^ (p + q) := by
        have hpow : 2 * (2 ^ p * 2 ^ p * 2 ^ a) = 2 ^ (p + q) := by
          rw [Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_assoc ((a + 1) * p) (2 ^ p * 2 ^ p), Nat.mul_left_comm 2 ((a + 1) * p), hpow]
      omega
  dsimp only [k]; omega

/-- Exact square doubling step `p = q`: `S(2^(2r)) = 2 * 2^r * S(2^r) + |Y r|`. -/
theorem squareSplit_step (r : Nat) (hr : 3 ≤ r) (netR Yr : List (Nat × Nat))
    (hR : IsSortingNet (2 ^ r) netR) (hYr : IsYoungMerger (2 ^ r) (2 ^ r) (cell r) Yr) :
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ (2 * r)) net ∧
      net.length = 2 * 2 ^ r * netR.length + Yr.length := by
  have hg := gridSort_sorts (2 ^ r) (2 ^ r) (cell r) (cell_gridBijection r hr) netR netR Yr hR hR hYr
  have h2r : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← Nat.pow_add, Nat.two_mul]
  refine ⟨_, by rw [← h2r]; exact hg.1, ?_⟩
  rw [hg.2, Nat.mul_assoc]; omega

/-- Base leaves `1 ≤ m ≤ 8` satisfy `4 * net.length ≤ (m^2 + 4) * 2^m`. -/
private theorem exists_leaf_le8 : ∀ m, 1 ≤ m → m ≤ 8 →
    ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧ 4 * net.length ≤ (m * m + 4) * 2 ^ m := by
  intro m hm1 hm8
  have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨smallSort 2, smallSort_2_sorts.1, by rw [smallSort_2_sorts.2]; decide⟩
  · exact ⟨smallSort 4, smallSort_4_sorts.1, by rw [smallSort_4_sorts.2]; decide⟩
  · exact ⟨s8Gates, s8_sorts.1, by rw [s8_sorts.2]; decide⟩
  · rcases exists_sort16_60 with ⟨n, hn, hl⟩; exact ⟨n, hn, by rw [hl]; decide⟩
  · exact ⟨s32Net, s32_sorts.1, by rw [s32_sorts.2]; decide⟩
  · rcases exists_sort64_521 with ⟨n, hn, hl⟩; exact ⟨n, hn, by rw [hl]; decide⟩
  · rcases exists_sort128_1409 with ⟨n, hn, hl⟩; exact ⟨n, hn, by rw [hl]; decide⟩
  · rcases exists_sort256_3639 with ⟨n, hn, hl⟩; exact ⟨n, hn, by rw [hl]; decide⟩

/-- Main unconditional all-power-of-two asymptotic theorem for any `2^r × 2^r` Young-merger family `Y`. -/
theorem asymptotic_sort_pow2 (Y : Nat → List (Nat × Nat))
    (hY_sorts : ∀ r, 3 ≤ r → IsYoungMerger (2 ^ r) (2 ^ r) (cell r) (Y r))
    (hY_a_le : ∀ r, 3 ≤ r → 2 * (Y r).length + 2 * 4 ^ r ≤ r * r * 4 ^ r)
    (num den : Nat) (_hden : 0 < den) (hnd : 2 * num ≤ den)
    (h64 : den * (8 * 3639 * 4 ^ 60 + 4 * (Y 8).length * 4 ^ 56 + 2 * (Y 16).length * 4 ^ 48 +
                  (Y 32).length * 4 ^ 32 + (Y 64).length) + 64 * num * 4 ^ 64 ≤ 3072 * den * 4 ^ 64) :
    ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * den * net.length + 4 * num * m * 2 ^ m ≤ den * m * m * 2 ^ m + 260 * den * 2 ^ m := by
  -- Step 1: Build exact sorters at m = 8, 16, 32, 64 and show `v(64) + a_64 ≤ -64 * num / den`
  have hex64 : ∃ net64 : List (Nat × Nat), IsSortingNet (2 ^ 64) net64 ∧
      den * (net64.length * 2 ^ 64 + (Y 64).length) + 64 * num * 4 ^ 64 ≤ 3072 * den * 4 ^ 64 := by
    rcases exists_sort256_3639 with ⟨n8, hn8, hl8⟩
    rcases squareSplit_step 8 (by omega) n8 (Y 8) hn8 (hY_sorts 8 (by omega)) with ⟨n16, hn16, hl16⟩
    rcases squareSplit_step 16 (by omega) n16 (Y 16) hn16 (hY_sorts 16 (by omega)) with ⟨n32, hn32, hl32⟩
    rcases squareSplit_step 32 (by omega) n32 (Y 32) hn32 (hY_sorts 32 (by omega)) with ⟨n64, hn64, hl64⟩
    refine ⟨n64, hn64, ?_⟩
    have hpow_eq : n64.length * 2 ^ 64 =
        8 * 3639 * 4 ^ 60 + 4 * (Y 8).length * 4 ^ 56 + 2 * (Y 16).length * 4 ^ 48 + (Y 32).length * 4 ^ 32 := by
      rw [hl64, hl32, hl16, hl8]
      have h1 : 2 * 2 ^ 32 * (2 * 2 ^ 16 * (2 * 2 ^ 8 * 3639)) * 2 ^ 64 = 8 * 3639 * 4 ^ 60 := by
        have hp : 2 ^ 32 * 2 ^ 16 * 2 ^ 8 * 2 ^ 64 = 4 ^ 60 := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
        calc 2 * 2 ^ 32 * (2 * 2 ^ 16 * (2 * 2 ^ 8 * 3639)) * 2 ^ 64
            = 8 * 3639 * (2 ^ 32 * 2 ^ 16 * 2 ^ 8 * 2 ^ 64) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 8 * 3639 * 4 ^ 60 := by rw [hp]
      have h2 : 2 * 2 ^ 32 * (2 * 2 ^ 16 * (Y 8).length) * 2 ^ 64 = 4 * (Y 8).length * 4 ^ 56 := by
        have hp : 2 ^ 32 * 2 ^ 16 * 2 ^ 64 = 4 ^ 56 := by
          rw [← Nat.pow_add, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
        calc 2 * 2 ^ 32 * (2 * 2 ^ 16 * (Y 8).length) * 2 ^ 64
            = 4 * (Y 8).length * (2 ^ 32 * 2 ^ 16 * 2 ^ 64) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]; omega
          _ = 4 * (Y 8).length * 4 ^ 56 := by rw [hp]
      have h3 : 2 * 2 ^ 32 * (Y 16).length * 2 ^ 64 = 2 * (Y 16).length * 4 ^ 48 := by
        have hp : 2 ^ 32 * 2 ^ 64 = 4 ^ 48 := by
          rw [← Nat.pow_add, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
        calc 2 * 2 ^ 32 * (Y 16).length * 2 ^ 64
            = 2 * (Y 16).length * (2 ^ 32 * 2 ^ 64) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 2 * (Y 16).length * 4 ^ 48 := by rw [hp]
      have h4 : (Y 32).length * 2 ^ 64 = (Y 32).length * 4 ^ 32 := by
        rw [show 2 ^ 64 = 4 ^ 32 by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]]
      simp only [Nat.add_mul, Nat.mul_add]
      rw [h1, h2, h3, h4]
    rw [hpow_eq]; exact h64
  -- Step 2: For every m ≥ 1, `v(m) ≤ 1` (i.e. `4 * net.length ≤ (m^2 + 4) * 2^m`) by strong induction
  have hle1 : ∀ m, 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧ 4 * net.length ≤ (m * m + 4) * 2 ^ m := by
    intro m
    refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧ 4 * net.length ≤ (m * m + 4) * 2 ^ m) m (fun m ih hm1 => ?_)
    by_cases hm8 : m ≤ 8
    · exact exists_leaf_le8 m hm1 hm8
    · let p := m / 2; let q := m - p
      have hp3 : 3 ≤ p := by omega
      have hpq : p ≤ q := by omega
      rcases ih p (by omega) (by omega) with ⟨nP, hP, hlP⟩
      rcases ih q (by omega) (by omega) with ⟨nQ, hQ, hlQ⟩
      rcases rectSplit_step p q hp3 hpq nP nQ (Y p) hP hQ (hY_sorts p hp3) with ⟨net, hnet, hlen⟩
      refine ⟨net, by rw [show p + q = m by omega] at hnet; exact hnet, ?_⟩
      rw [show p + q = m by omega] at hlen
      have hYle := hY_a_le p hp3
      have hpow_pq : 2 ^ p * 2 ^ q = 2 ^ m := by rw [← Nat.pow_add, show p + q = m by omega]
      have hpow_qp : 2 ^ (q - p) * 4 ^ p = 2 ^ m := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      have h1 : 4 * (2 ^ p * nQ.length) ≤ (q * q + 4) * 2 ^ m := by
        have := Nat.mul_le_mul_right (2 ^ p) hlQ
        rw [Nat.mul_assoc (q * q + 4), Nat.mul_comm (2 ^ q) (2 ^ p), hpow_pq, Nat.mul_assoc 4, Nat.mul_comm nQ.length] at this
        exact this
      have h2 : 4 * (2 ^ q * nP.length) ≤ (p * p + 4) * 2 ^ m := by
        have := Nat.mul_le_mul_right (2 ^ q) hlP
        rw [Nat.mul_assoc (p * p + 4), hpow_pq, Nat.mul_assoc 4, Nat.mul_comm nP.length] at this
        exact this
      have h3 : 4 * (2 ^ (q - p) * (Y p).length) + 4 * 2 ^ m ≤ 2 * p * p * 2 ^ m := by
        have hmul := Nat.mul_le_mul_left (2 * 2 ^ (q - p)) hYle
        rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc,
            show 2 * 2 ^ (q - p) * 2 = 4 * 2 ^ (q - p) by omega,
            Nat.mul_assoc 4 (2 ^ (q - p)) (4 ^ p), hpow_qp] at hmul
        have hr : 2 * 2 ^ (q - p) * (p * p * 4 ^ p) = 2 * p * p * 2 ^ m := by
          rw [← hpow_qp]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hl : 4 * 2 ^ (q - p) * (Y p).length = 4 * (2 ^ (q - p) * (Y p).length) := Nat.mul_assoc _ _ _
        omega
      have hsq_id : (q * q + 4) * 2 ^ m + (p * p + 4) * 2 ^ m + 2 * p * p * 2 ^ m + 2 * ((q - p) * p * 2 ^ m) =
          (m * m + 4) * 2 ^ m + 4 * 2 ^ m := by
        have : q * q + 4 + (p * p + 4) + 2 * p * p + 2 * ((q - p) * p) = (p + q) * (p + q) + 4 + 4 := by
          have h1' : (p + q) * (p + q) = p * p + 2 * (q * p) + q * q := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm p q]; omega
          have h2' : (q - p) * p + p * p = q * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hpq]
          rw [h1', Nat.mul_assoc 2 p p]; omega
        rw [show p + q = m by omega] at this
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.mul_assoc 2, ← Nat.add_mul, ← Nat.add_mul, this]
      omega
  -- Step 3: Strong induction on m: base m < 128 from `hle1`; step m ≥ 128 via `p = 64, q = m - 64`
  rcases hex64 with ⟨n64, hn64, hl64⟩
  intro m
  refine Nat.strongRecOn (motive := fun m => 1 ≤ m → ∃ net : List (Nat × Nat), IsSortingNet (2 ^ m) net ∧
      4 * den * net.length + 4 * num * m * 2 ^ m ≤ den * m * m * 2 ^ m + 260 * den * 2 ^ m) m (fun m ih hm1 => ?_)
  by_cases hm128 : m < 128
  · rcases hle1 m hm1 with ⟨net, hnet, hlen⟩
    refine ⟨net, hnet, ?_⟩
    have h1 : 4 * den * net.length ≤ den * m * m * 2 ^ m + 4 * den * 2 ^ m := by
      have := Nat.mul_le_mul_left den hlen
      rw [← Nat.mul_assoc den 4, Nat.mul_comm den 4, ← Nat.mul_assoc den,
          Nat.mul_add den, Nat.add_mul, ← Nat.mul_assoc den m m, Nat.mul_comm den 4] at this
      exact this
    have h2 : 4 * num * m ≤ 256 * den := by
      have h2a : 2 * num * m ≤ den * m := Nat.mul_le_mul_right m hnd
      have h2b : den * m ≤ den * 128 := Nat.mul_le_mul_left den (by omega)
      have h2c : 4 * num * m = 2 * (2 * num * m) := by rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2 2, show 2 * 2 = 4 by decide]
      omega
    have h3 : 4 * num * m * 2 ^ m ≤ 256 * den * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h2
    have h260 : 4 * den * 2 ^ m + 256 * den * 2 ^ m = 260 * den * 2 ^ m := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    omega
  · let q := m - 64
    have hq64 : 64 ≤ q := by omega
    rcases ih q (by omega) (by omega) with ⟨nQ, hQ, hlQ⟩
    rcases rectSplit_step 64 q (by omega) hq64 n64 nQ (Y 64) hn64 hQ (hY_sorts 64 (by omega)) with ⟨net, hnet, hlen⟩
    refine ⟨net, by rw [show 64 + q = m by omega] at hnet; exact hnet, ?_⟩
    rw [show 64 + q = m by omega] at hlen
    have hpow_64q : 2 ^ 64 * 2 ^ q = 2 ^ m := by rw [← Nat.pow_add, show 64 + q = m by omega]
    have hpow_q64 : 2 ^ (q - 64) * 4 ^ 64 = 2 ^ m := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    have hpow_64_4 : 2 ^ (q - 64) * 2 ^ 64 = 2 ^ q := by rw [← Nat.pow_add, show q - 64 + 64 = q by omega]
    have h1 : 4 * den * (2 ^ 64 * nQ.length) + 4 * num * q * 2 ^ m ≤ den * q * q * 2 ^ m + 260 * den * 2 ^ m := by
      have := Nat.mul_le_mul_right (2 ^ 64) hlQ
      simp only [Nat.add_mul] at this
      have e1 : 4 * den * nQ.length * 2 ^ 64 = 4 * den * (2 ^ 64 * nQ.length) := by rw [Nat.mul_assoc, Nat.mul_comm nQ.length]
      have e2 : 4 * num * q * 2 ^ q * 2 ^ 64 = 4 * num * q * 2 ^ m := by rw [Nat.mul_assoc (4 * num * q), Nat.mul_comm (2 ^ q), hpow_64q]
      have e3 : den * q * q * 2 ^ q * 2 ^ 64 = den * q * q * 2 ^ m := by rw [Nat.mul_assoc (den * q * q), Nat.mul_comm (2 ^ q), hpow_64q]
      have e4 : 260 * den * 2 ^ q * 2 ^ 64 = 260 * den * 2 ^ m := by rw [Nat.mul_assoc (260 * den), Nat.mul_comm (2 ^ q), hpow_64q]
      omega
    have h2 : 4 * den * (2 ^ q * n64.length + 2 ^ (q - 64) * (Y 64).length) + 4 * num * 64 * 2 ^ m ≤ 4 * 3072 * den * 2 ^ m := by
      have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (2 ^ (q - 64)) hl64)
      simp only [Nat.mul_add, Nat.add_mul] at this
      have e1 : 4 * (den * (n64.length * 2 ^ 64) * 2 ^ (q - 64)) = 4 * den * (2 ^ q * n64.length) := by
        rw [Nat.mul_assoc den, Nat.mul_assoc n64.length, Nat.mul_comm (2 ^ 64), hpow_64_4, Nat.mul_comm n64.length, ← Nat.mul_assoc]
      have e2 : 4 * (den * (Y 64).length * 2 ^ (q - 64)) = 4 * den * (2 ^ (q - 64) * (Y 64).length) := by
        rw [Nat.mul_assoc den, Nat.mul_comm (Y 64).length, ← Nat.mul_assoc]
      have e3 : 4 * (64 * num * 4 ^ 64 * 2 ^ (q - 64)) = 4 * num * 64 * 2 ^ m := by
        rw [Nat.mul_assoc (64 * num), Nat.mul_comm (4 ^ 64), hpow_q64, ← Nat.mul_assoc, Nat.mul_comm 64 num, Nat.mul_assoc 4 num 64]
      have e4 : 4 * (3072 * den * 4 ^ 64 * 2 ^ (q - 64)) = 4 * 3072 * den * 2 ^ m := by
        rw [Nat.mul_assoc (3072 * den), Nat.mul_comm (4 ^ 64), hpow_q64, ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [Nat.mul_add (4 * den)]
      omega
    have halg : den * q * q * 2 ^ m + 4 * 3072 * den * 2 ^ m + 2 * den * ((q - 64) * 64 * 2 ^ m) =
        den * m * m * 2 ^ m := by
      have hq_id : q * q + 4 * 3072 + 2 * ((q - 64) * 64) = (64 + q) * (64 + q) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [show 64 + q = m by omega] at hq_id
      have c1 : den * (q * q) * 2 ^ m = den * q * q * 2 ^ m := by rw [Nat.mul_assoc den q q]
      have c2 : den * (4 * 3072) * 2 ^ m = 4 * 3072 * den * 2 ^ m := by rw [Nat.mul_comm den (4 * 3072)]
      have c3 : den * (2 * ((q - 64) * 64)) * 2 ^ m = 2 * den * ((q - 64) * 64 * 2 ^ m) := by
        rw [← Nat.mul_assoc den 2, Nat.mul_comm den 2, Nat.mul_assoc (2 * den)]
      calc den * q * q * 2 ^ m + 4 * 3072 * den * 2 ^ m + 2 * den * ((q - 64) * 64 * 2 ^ m)
          = den * (q * q + 4 * 3072 + 2 * ((q - 64) * 64)) * 2 ^ m := by
            rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, c1, c2, c3]
        _ = den * (m * m) * 2 ^ m := by rw [hq_id]
        _ = den * m * m * 2 ^ m := by rw [Nat.mul_assoc den m m]
    have hlen_d : 4 * den * net.length ≤ 4 * den * (2 ^ 64 * nQ.length) +
        4 * den * (2 ^ q * n64.length + 2 ^ (q - 64) * (Y 64).length) + 2 * den * ((q - 64) * 64 * 2 ^ m) := by
      have h := Nat.mul_le_mul_left (2 * den) hlen
      rw [Nat.mul_add, ← Nat.mul_assoc (2 * den) 2, show 2 * den * 2 = 4 * den by omega,
          ← Nat.mul_assoc (2 * den) 2, show 2 * den * 2 = 4 * den by omega] at h
      rw [Nat.add_assoc (2 ^ 64 * nQ.length), Nat.mul_add (4 * den)] at h
      exact h
    have hm_num : 4 * num * m * 2 ^ m = 4 * num * q * 2 ^ m + 4 * num * 64 * 2 ^ m := by
      rw [← Nat.add_mul, ← Nat.mul_add, show q + 64 = m by omega]
    omega

end AsymptoticBound
