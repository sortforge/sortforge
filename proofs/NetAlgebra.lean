module

public import PeriodicMerge
public import YoungCornerSort

/-!
# Comparator Network Algebra: Band Restriction, Reflection Duality, and `cell` Layout

Pure-core Lean 4.35 shared lemmas for `CornerLift` and `TerminalCaps`.
-/

@[expose] public section

namespace NetAlgebra

open YoungCornerSort

/-! ### 1. Band Restriction -/

def bandFilter (lo hi : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter (fun g => decide (lo ≤ g.1 ∧ g.2 < hi))

theorem applyCE_band_noop (lo hi a b : Nat) (_hab : a < b) (v : Nat → Bool)
    (hlo : ∀ w, w < lo → v w = false) (hhi : ∀ w, hi ≤ w → v w = true)
    (hout : ¬ (lo ≤ a ∧ b < hi)) : applyCE a b v = v := by
  funext w; unfold applyCE
  by_cases ha : a < lo
  · have hva : v a = false := hlo a ha
    by_cases hwa : w = a
    · simp [hwa, hva]
    · simp only [hwa, ↓reduceIte]; by_cases hwb : w = b <;> simp [hwb, hva]
  · have hbh : hi ≤ b := by omega
    have hvb : v b = true := hhi b hbh
    by_cases hwa : w = a
    · simp [hwa, hvb]
    · simp only [hwa, ↓reduceIte]; by_cases hwb : w = b <;> simp [hwb, hvb]

theorem applyCEs_bandFilter (lo hi : Nat) (net : List (Nat × Nat))
    (hstd : ∀ g ∈ net, g.1 < g.2) (v : Nat → Bool)
    (hlo : ∀ w, w < lo → v w = false) (hhi : ∀ w, hi ≤ w → v w = true) :
    applyCEs net v = applyCEs (bandFilter lo hi net) v := by
  induction net generalizing v with
  | nil => rfl
  | cons g rest ih =>
    have hg := hstd g (List.mem_cons_self ..)
    have hrest := fun q hq => hstd q (List.mem_cons_of_mem _ hq)
    simp only [bandFilter, List.filter_cons]
    by_cases hin : lo ≤ g.1 ∧ g.2 < hi
    · simp only [decide_eq_true hin, applyCEs]
      exact ih hrest (applyCE g.1 g.2 v)
        (fun w hw => by unfold applyCE; simp [show w ≠ g.1 by omega, show w ≠ g.2 by omega, hlo w hw])
        (fun w hw => by unfold applyCE; simp [show w ≠ g.1 by omega, show w ≠ g.2 by omega, hhi w hw])
    · simp only [decide_eq_false hin, applyCEs]
      rw [applyCE_band_noop lo hi g.1 g.2 hg v hlo hhi hin]
      exact ih hrest v hlo hhi

theorem bandFilter_append (lo hi : Nat) (xs ys : List (Nat × Nat)) :
    bandFilter lo hi (xs ++ ys) = bandFilter lo hi xs ++ bandFilter lo hi ys := by
  simp [bandFilter, List.filter_append]

/-! ### 2. Reflection Duality -/

def reflectNet (N : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map (fun g => (N - 1 - g.2, N - 1 - g.1))

theorem reflectNet_length (N : Nat) (net : List (Nat × Nat)) : (reflectNet N net).length = net.length := by
  simp [reflectNet]

theorem reflectNet_append (N : Nat) (xs ys : List (Nat × Nat)) :
    reflectNet N (xs ++ ys) = reflectNet N xs ++ reflectNet N ys := by
  simp [reflectNet, List.map_append]

theorem reflectNet_valid (N : Nat) (net : List (Nat × Nat))
    (hv : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) : ∀ g ∈ reflectNet N net, g.1 < g.2 ∧ g.2 < N := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
  have := hv p hp; omega

theorem reflectNet_invol (N : Nat) (net : List (Nat × Nat))
    (hv : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) : reflectNet N (reflectNet N net) = net := by
  induction net with
  | nil => rfl
  | cons g rest ih =>
    have hg := hv g (List.mem_cons_self ..)
    change (N - 1 - (N - 1 - g.1), N - 1 - (N - 1 - g.2)) :: reflectNet N (reflectNet N rest) = g :: rest
    rw [ih fun q hq => hv q (List.mem_cons_of_mem _ hq)]
    congr 1; ext <;> dsimp <;> omega

theorem applyCEs_reflectNet (N : Nat) (net : List (Nat × Nat))
    (hv : ∀ g ∈ net, g.1 < g.2 ∧ g.2 < N) (v : Nat → Bool) :
    ∀ w, w < N → applyCEs (reflectNet N net) (fun i => !v (N - 1 - i)) w = !applyCEs net v (N - 1 - w) := by
  induction net generalizing v with
  | nil => intro w _; rfl
  | cons g rest ih =>
    have hg := hv g (List.mem_cons_self ..)
    have hrest := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    intro w hw
    change applyCEs (reflectNet N rest)
      (applyCE (N - 1 - g.2) (N - 1 - g.1) (fun i => !v (N - 1 - i))) w =
      !applyCEs rest (applyCE g.1 g.2 v) (N - 1 - w)
    have hstep : ∀ i, i < N →
        applyCE (N - 1 - g.2) (N - 1 - g.1) (fun j => !v (N - 1 - j)) i = !(applyCE g.1 g.2 v (N - 1 - i)) := by
      intro i hi; unfold applyCE
      by_cases h1 : i = N - 1 - g.2
      · simp only [h1, ↓reduceIte, show g.2 ≠ g.1 by omega,
          show N - 1 - (N - 1 - g.2) = g.2 by omega, show N - 1 - (N - 1 - g.1) = g.1 by omega]
        cases v g.1 <;> cases v g.2 <;> rfl
      · by_cases h2 : i = N - 1 - g.1
        · simp only [h2, ↓reduceIte, show N - 1 - g.1 ≠ N - 1 - g.2 by omega,
            show N - 1 - (N - 1 - g.2) = g.2 by omega, show N - 1 - (N - 1 - g.1) = g.1 by omega]
          cases v g.1 <;> cases v g.2 <;> rfl
        · simp only [h1, h2, ↓reduceIte, show N - 1 - i ≠ g.1 by omega, show N - 1 - i ≠ g.2 by omega]
    rw [applyCEs_congr N (reflectNet N rest) _ _
        (fun q hq => ⟨Nat.lt_trans (reflectNet_valid N rest hrest q hq).1 (reflectNet_valid N rest hrest q hq).2,
                      (reflectNet_valid N rest hrest q hq).2⟩) hstep w hw]
    exact ih hrest (applyCE g.1 g.2 v) w hw

theorem isSorted_dual (N : Nat) (v : Nat → Bool) (hs : IsSorted N (fun w => !v (N - 1 - w))) :
    IsSorted N v := by
  intro i j hij hj hi
  cases hvj : v j with
  | true => rfl
  | false =>
    have h1 : (fun w => !v (N - 1 - w)) (N - 1 - j) = true := by
      simp [show N - 1 - (N - 1 - j) = j by omega, hvj]
    have h2 := hs (N - 1 - j) (N - 1 - i) (by omega) (by omega) h1
    simp [show N - 1 - (N - 1 - i) = i by omega, hi] at h2

/-! ### 3. Recursive Parity-Split Square Layout `cell` -/

def cell : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | 1, i, j => 2 * i + j
  | 2, i, j => 4 * i + j
  | 3, i, j => 8 * i + j
  | r + 4, i, j => 4 * cell (r + 3) (i / 2) (j / 2) + 2 * (j % 2) + i % 2

theorem cell_lt (r : Nat) (hr : 3 ≤ r) : ∀ i j, i < 2 ^ r → j < 2 ^ r → cell r i j < 4 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro i j hi hj; simp only [cell]; omega
    | m + 3 =>
      intro i j hi hj; simp only [cell]
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 ^ (m + 4) = 4 * 4 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hc := ih (by omega) (i / 2) (j / 2) (by omega) (by omega)
      omega

theorem cell_inj (r : Nat) (hr : 3 ≤ r) :
    ∀ i1 j1 i2 j2, i1 < 2 ^ r → j1 < 2 ^ r → i2 < 2 ^ r → j2 < 2 ^ r →
      cell r i1 j1 = cell r i2 j2 → i1 = i2 ∧ j1 = j2 := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro i1 j1 i2 j2 _ _ _ _ h; simp only [cell] at h; omega
    | m + 3 =>
      intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 h; simp only [cell] at h
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv : cell (m + 3) (i1 / 2) (j1 / 2) = cell (m + 3) (i2 / 2) (j2 / 2) := by omega
      have hij := ih (by omega) (i1 / 2) (j1 / 2) (i2 / 2) (j2 / 2) (by omega) (by omega) (by omega) (by omega) hdiv
      omega

theorem cell_surj (r : Nat) (hr : 3 ≤ r) :
    ∀ w, w < 4 ^ r → ∃ i j, i < 2 ^ r ∧ j < 2 ^ r ∧ cell r i j = w := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro w hw; exact ⟨w / 8, w % 8, by omega, by omega, by simp only [cell]; omega⟩
    | m + 3 =>
      intro w hw
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 ^ (m + 4) = 4 * 4 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      rcases ih (by omega) (w / 4) (by omega) with ⟨i', j', hi', hj', hc⟩
      refine ⟨2 * i' + w % 2, 2 * j' + (w % 4) / 2, by omega, by omega, ?_⟩
      simp only [cell, show (2 * i' + w % 2) / 2 = i' by omega, show (2 * j' + (w % 4) / 2) / 2 = j' by omega,
        show (2 * i' + w % 2) % 2 = w % 2 by omega, show (2 * j' + (w % 4) / 2) % 2 = (w % 4) / 2 by omega, hc]
      omega

theorem cell_mono_row (r : Nat) (hr : 3 ≤ r) :
    ∀ i j1 j2, i < 2 ^ r → j1 < j2 → j2 < 2 ^ r → cell r i j1 < cell r i j2 := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro i j1 j2 _ _ _; simp only [cell]; omega
    | m + 3 =>
      intro i j1 j2 hi hj12 hj2; simp only [cell]
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hdiv : j1 / 2 < j2 / 2
      · have := ih (by omega) (i / 2) (j1 / 2) (j2 / 2) (by omega) hdiv (by omega); omega
      · have heq : j1 / 2 = j2 / 2 := by omega
        rw [heq]; omega

theorem cell_mono_col (r : Nat) (hr : 3 ≤ r) :
    ∀ i1 i2 j, i1 < i2 → i2 < 2 ^ r → j < 2 ^ r → cell r i1 j < cell r i2 j := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro i1 i2 j _ _ _; simp only [cell]; omega
    | m + 3 =>
      intro i1 i2 j hi12 hi2 hj; simp only [cell]
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hdiv : i1 / 2 < i2 / 2
      · have := ih (by omega) (i1 / 2) (i2 / 2) (j / 2) hdiv (by omega) (by omega); omega
      · have heq : i1 / 2 = i2 / 2 := by omega
        rw [heq]; omega

theorem cell_reflect (r : Nat) (hr : 3 ≤ r) :
    ∀ i j, i < 2 ^ r → j < 2 ^ r → cell r (2 ^ r - 1 - i) (2 ^ r - 1 - j) = 4 ^ r - 1 - cell r i j := by
  induction r with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 => omega
    | 2 => intro i j hi hj; simp only [cell]; omega
    | m + 3 =>
      intro i j hi hj; simp only [cell]
      have h2 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 ^ (m + 4) = 4 * 4 ^ (m + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hc := ih (by omega) (i / 2) (j / 2) (by omega) (by omega)
      have hclt := cell_lt (m + 3) (by omega) (i / 2) (j / 2) (by omega) (by omega)
      rw [show (2 ^ (m + 4) - 1 - i) / 2 = 2 ^ (m + 3) - 1 - i / 2 by omega,
          show (2 ^ (m + 4) - 1 - j) / 2 = 2 ^ (m + 3) - 1 - j / 2 by omega,
          show (2 ^ (m + 4) - 1 - i) % 2 = 1 - i % 2 by omega,
          show (2 ^ (m + 4) - 1 - j) % 2 = 1 - j % 2 by omega, hc]
      omega

end NetAlgebra
