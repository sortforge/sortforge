module

/-
  BinaryMerge.lean — General `F(2, 2^p)` binary merger (`binaryNet`),
  recursive `cleanupNet` for `2^a` sorted columns with skew `2^p`,
  and `smallSort` for `n ∈ {1, 2, 4}`.
-/

public import NetAlgebra
public import PeriodicMerge
public import YoungCornerSort

@[expose] public section

namespace BinaryMerge

open NetAlgebra PeriodicMerge YoungCornerSort

/-! ### 1. Single Half-Skew Binary Step `binaryStep R h` -/

def binaryStep (R h : Nat) : List (Nat × Nat) :=
  (List.range (R - h)).map fun i => (2 * i + 1, 2 * (i + h))
theorem binaryStep_length (R h : Nat) : (binaryStep R h).length = R - h := by simp [binaryStep]
theorem binaryStep_valid (R h : Nat) (hh : 0 < h) :
    ∀ g ∈ binaryStep R h, g.1 < g.2 ∧ g.2 < 2 * R := by
  intro g hg; unfold binaryStep at hg; rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
  have := List.mem_range.mp hi; exact ⟨by omega, by omega⟩

/-- All gates in `binaryStep R h` are pairwise wire-disjoint. -/
theorem applyCEs_binaryStep (R h : Nat) (hh : 0 < h) (v : Nat → Bool) (w : Nat) :
    YoungCornerSort.applyCEs (binaryStep R h) v w =
      if w % 2 = 1 ∧ w / 2 < R - h then
        v w && v (2 * (w / 2 + h))
      else if w % 2 = 0 ∧ h ≤ w / 2 ∧ w / 2 < R then
        v (2 * (w / 2 - h) + 1) || v w
      else v w := by
  have hgen : ∀ n, n ≤ R - h → ∀ u,
      YoungCornerSort.applyCEs ((List.range n).map fun i => (2 * i + 1, 2 * (i + h))) v u =
        if u % 2 = 1 ∧ u / 2 < n then v u && v (2 * (u / 2 + h))
        else if u % 2 = 0 ∧ h ≤ u / 2 ∧ u / 2 < n + h then v (2 * (u / 2 - h) + 1) || v u
        else v u := by
    intro n; induction n with
    | zero =>
      intro _ u; simp only [List.range_zero, List.map_nil, YoungCornerSort.applyCEs]
      have h1 : ¬ (u % 2 = 1 ∧ u / 2 < 0) := by omega
      have h2 : ¬ (u % 2 = 0 ∧ h ≤ u / 2 ∧ u / 2 < 0 + h) := by omega
      simp only [h1, h2, ↓reduceIte]
    | succ m ih =>
      intro hm u
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, YoungCornerSort.applyCEs_append]
      simp only [YoungCornerSort.applyCEs, YoungCornerSort.applyCE]
      have h_a : YoungCornerSort.applyCEs ((List.range m).map fun i => (2 * i + 1, 2 * (i + h))) v (2 * m + 1) = v (2 * m + 1) := by
        rw [ih (by omega)]; simp [show (2 * m + 1) % 2 = 1 by omega, show ¬ ((2 * m + 1) / 2 < m) by omega]
      have h_b : YoungCornerSort.applyCEs ((List.range m).map fun i => (2 * i + 1, 2 * (i + h))) v (2 * (m + h)) = v (2 * (m + h)) := by
        rw [ih (by omega)]; simp [show (2 * (m + h)) % 2 = 0 by omega]
      by_cases h1 : u = 2 * m + 1
      · subst h1; simp only [↓reduceIte, h_a, h_b]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 < m + 1 by omega))]
        rw [show (2 * m + 1) / 2 + h = m + h by omega]
      · by_cases h2 : u = 2 * (m + h)
        · subst h2; simp only [h1, ↓reduceIte, h_a, h_b]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ ((2 * (m + h)) % 2 = 1 ∧ (2 * (m + h)) / 2 < m + 1) by omega)),
              ite_eq_left_of_eq_true _ _ (eq_true (show (2 * (m + h)) % 2 = 0 ∧ h ≤ (2 * (m + h)) / 2 ∧ (2 * (m + h)) / 2 < m + 1 + h by omega)),
              show (2 * (m + h)) / 2 - h = m by omega]
        · simp only [h1, h2, ↓reduceIte]; rw [ih (by omega)]
          have e1 : (u % 2 = 1 ∧ u / 2 < m) ↔ (u % 2 = 1 ∧ u / 2 < m + 1) := by omega
          have e2 : (u % 2 = 0 ∧ h ≤ u / 2 ∧ u / 2 < m + h) ↔ (u % 2 = 0 ∧ h ≤ u / 2 ∧ u / 2 < m + 1 + h) := by omega
          by_cases c1 : u % 2 = 1 ∧ u / 2 < m
          · rw [ite_eq_left_of_eq_true _ _ (eq_true c1), ite_eq_left_of_eq_true _ _ (eq_true (e1.mp c1))]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false (fun x => c1 (e1.mpr x)))]
            by_cases c2 : u % 2 = 0 ∧ h ≤ u / 2 ∧ u / 2 < m + h
            · rw [ite_eq_left_of_eq_true _ _ (eq_true c2), ite_eq_left_of_eq_true _ _ (eq_true (e2.mp c2))]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false c2), ite_eq_right_of_eq_false _ _ (eq_false (fun x => c2 (e2.mpr x)))]
  have hres := hgen (R - h) (Nat.le_refl _) w
  unfold binaryStep
  by_cases hR : h ≤ R
  · rw [show R - h + h = R by omega] at hres; exact hres
  · have h0 : R - h = 0 := by omega
    rw [h0] at hres ⊢; rw [hres]
    simp only [Nat.zero_add, show ¬ (w % 2 = 1 ∧ w / 2 < 0) by omega,
      show ¬ (w % 2 = 0 ∧ h ≤ w / 2 ∧ w / 2 < h) by omega,
      show ¬ (w % 2 = 0 ∧ h ≤ w / 2 ∧ w / 2 < R) by omega, ↓reduceIte]

theorem binaryStep_profile (R h a b : Nat) (hh : 0 < h) (ha : a ≤ R) (_hba : b ≤ a) (_hskew : a ≤ b + 2 * h) :
    ∀ w, w < 2 * R →
      YoungCornerSort.applyCEs (binaryStep R h) (ProfileInit 2 (fun c => if c = 0 then a else b)) w =
      ProfileInit 2 (fun c => if c = 0 then min a (b + h) else max b (a - h)) w := by
  intro w hw
  rw [applyCEs_binaryStep R h hh]; unfold ProfileInit
  have hmod : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hmod with hm | hm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (w % 2 = 1 ∧ w / 2 < R - h) by omega))]
    simp only [hm, ↓reduceIte, true_and]
    by_cases hhi : h ≤ w / 2 ∧ w / 2 < R
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhi)]
      simp only [show (2 * (w / 2 - h) + 1) % 2 = 1 by omega,
        show (2 * (w / 2 - h) + 1) / 2 = w / 2 - h by omega, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      by_cases c1 : b ≤ w / 2 - h <;> by_cases c2 : a ≤ w / 2 <;> simp [c1, c2] <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhi)]
      rw [decide_eq_decide]; omega
  · by_cases hlo : w / 2 < R - h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (show w % 2 = 1 ∧ w / 2 < R - h from ⟨hm, hlo⟩))]
      simp only [hm, show (2 * (w / 2 + h)) % 2 = 0 by omega,
        show (2 * (w / 2 + h)) / 2 = w / 2 + h by omega, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      by_cases c1 : b ≤ w / 2 <;> by_cases c2 : a ≤ w / 2 + h <;> simp [c1, c2] <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (w % 2 = 1 ∧ w / 2 < R - h) by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (w % 2 = 0 ∧ h ≤ w / 2 ∧ w / 2 < R) by omega))]
      simp only [hm, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; rw [decide_eq_decide]; omega

/-! ### 2. Full `F(2, 2^p)` Binary Merger `binaryNet R p` -/

def binaryNet (R : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | p + 1 => binaryStep R (2 ^ p) ++ binaryNet R p
theorem binaryNet_length (R : Nat) : ∀ p, 2 ^ p ≤ R → (binaryNet R p).length + (2 ^ p - 1) = R * p := by
  intro p; induction p with
  | zero => intro _; simp [binaryNet]
  | succ m ih =>
    intro hm
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have h1 := ih (by omega)
    simp only [binaryNet, List.length_append, binaryStep_length, Nat.mul_succ]; omega
theorem binaryNet_valid (R : Nat) : ∀ p, ∀ g ∈ binaryNet R p, g.1 < g.2 ∧ g.2 < 2 * R := by
  intro p; induction p with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg; simp only [binaryNet, List.mem_append] at hg
    rcases hg with h1 | h2
    · exact binaryStep_valid R (2 ^ m) (Nat.pow_pos (by omega)) g h1
    · exact ih g h2

theorem binaryNet_sorts (R : Nat) : ∀ p a b, a ≤ R → b ≤ a → a ≤ b + 2 ^ p →
    ∀ w, w < 2 * R →
      YoungCornerSort.applyCEs (binaryNet R p) (ProfileInit 2 (fun c => if c = 0 then a else b)) w =
      decide (a + b ≤ w) := by
  intro p; induction p with
  | zero =>
    intro a b _ hba hskew w hw
    simp only [binaryNet, YoungCornerSort.applyCEs, Nat.pow_zero] at hskew ⊢
    unfold ProfileInit
    have : w % 2 = 0 ∨ w % 2 = 1 := by omega
    rcases this with hm | hm <;> simp [hm, decide_eq_decide] <;> omega
  | succ m ih =>
    intro a b ha hba hskew w hw
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hskew
    simp only [binaryNet, YoungCornerSort.applyCEs_append]
    have hstep := binaryStep_profile R (2 ^ m) a b (Nat.pow_pos (by omega)) ha hba hskew
    have hcongr := YoungCornerSort.applyCEs_congr (2 * R) (binaryNet R m) _ _
      (fun g hg => ⟨Nat.lt_trans (binaryNet_valid R m g hg).1 (binaryNet_valid R m g hg).2, (binaryNet_valid R m g hg).2⟩) hstep w hw
    rw [hcongr, ih (min a (b + 2 ^ m)) (max b (a - 2 ^ m)) (by omega) (by omega) (by omega) w hw]
    rw [decide_eq_decide]; omega

/-! ### 3. Recursive `cleanupNet` for `2^a` Sorted Columns with Skew `2^p` -/

def cleanupNet : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | a + 1, R, p =>
    mapCopies 2 (fun c i => 2 * i + c) (cleanupNet a R p) ++ binaryNet (R * 2 ^ a) p

theorem cleanupNet_valid : ∀ a R p, ∀ g ∈ cleanupNet a R p, g.1 < g.2 ∧ g.2 < 2 ^ a * R := by
  intro a; induction a with
  | zero => intro R p g hg; cases hg
  | succ m ih =>
    intro R p g hg; simp only [cleanupNet, List.mem_append] at hg
    rcases hg with h1 | h2
    · unfold mapCopies relabelNet at h1
      rcases List.mem_flatMap.mp h1 with ⟨c, hc, hmem⟩
      rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
      have hcr := List.mem_range.mp hc
      have hev := ih R p e he
      have : 2 ^ (m + 1) * R = 2 * (2 ^ m * R) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      dsimp only; exact ⟨by omega, by omega⟩
    · have hv := binaryNet_valid (R * 2 ^ m) p g h2
      have : 2 ^ (m + 1) * R = 2 * (R * 2 ^ m) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc, Nat.mul_comm (2 ^ m) R]
      exact ⟨hv.1, by omega⟩

theorem cleanupNet_length : ∀ a R p, 2 ^ p ≤ R →
    (cleanupNet a R p).length + (2 ^ a - 1) * (2 ^ p - 1) = a * p * R * 2 ^ (a - 1) := by
  intro a; induction a with
  | zero => intro R p _; simp [cleanupNet]
  | succ m ih =>
    intro R p hp
    have h1 := ih R p hp
    have hpow_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    have hb := binaryNet_length (R * 2 ^ m) p (Nat.le_trans hp (Nat.le_mul_of_pos_right R hpow_pos))
    have hmc : (mapCopies 2 (fun c i => 2 * i + c) (cleanupNet m R p)).length = 2 * (cleanupNet m R p).length := by
      unfold mapCopies relabelNet; simp [List.range_succ]; omega
    simp only [cleanupNet, List.length_append, hmc]
    cases m with
    | zero =>
      simp only [cleanupNet, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one,
        Nat.sub_self, Nat.pow_one] at hb ⊢
      rw [show 2 - 1 = 1 by decide, Nat.one_mul, Nat.one_mul, Nat.mul_comm p R]; exact hb
    | succ k =>
      have h2p : 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by rw [Nat.pow_succ]; omega
      have h2m : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmul : R * 2 ^ (k + 1) * p = p * R * 2 ^ (k + 1) := by
        rw [Nat.mul_comm (R * 2 ^ (k + 1)) p, Nat.mul_assoc]
      have hrhs : (k + 2) * p * R * 2 ^ (k + 1) = 2 * ((k + 1) * p * R * 2 ^ k) + R * 2 ^ (k + 1) * p := by
        rw [hmul, show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
        congr 1; rw [h2m, Nat.mul_comm 2 (2 ^ k), ← Nat.mul_assoc, Nat.mul_comm _ 2]
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega, h2p, Nat.add_mul, Nat.one_mul, hrhs]
      have h1' : 2 * (cleanupNet (k + 1) R p).length + 2 * ((2 ^ (k + 1) - 1) * (2 ^ p - 1)) =
          2 * ((k + 1) * p * R * 2 ^ k) := by rw [show k + 1 - 1 = k by omega] at h1; omega
      have : 2 * (2 ^ (k + 1) - 1) * (2 ^ p - 1) = 2 * ((2 ^ (k + 1) - 1) * (2 ^ p - 1)) := Nat.mul_assoc _ _ _
      omega

private theorem sumRange_even_odd (f : Nat → Nat) : ∀ n,
    sumRange (fun j => f (2 * j)) n + sumRange (fun j => f (2 * j + 1)) n = sumRange f (2 * n) := by
  intro n; induction n with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]; simp only [sumRange]; omega

private theorem sumRange_even_odd_diff (f : Nat → Nat) : ∀ n,
    (∀ i j, i ≤ j → j < 2 * n → f j ≤ f i) →
    sumRange (fun j => f (2 * j + 1)) n ≤ sumRange (fun j => f (2 * j)) n ∧
    (0 < n → sumRange (fun j => f (2 * j)) n ≤ sumRange (fun j => f (2 * j + 1)) n + (f 0 - f (2 * n - 1))) := by
  intro n; induction n with
  | zero => intro _; exact ⟨Nat.le_refl 0, fun h => by omega⟩
  | succ m ih =>
    intro hmono
    have h1 := ih fun i j hij hj => hmono i j hij (by omega)
    have hlast := hmono (2 * m) (2 * m + 1) (by omega) (by omega)
    refine ⟨by simp only [sumRange]; omega, fun _ => ?_⟩
    cases m with
    | zero => rw [show 2 * (0 + 1) - 1 = 1 by decide]; simp only [sumRange, Nat.mul_zero, Nat.zero_add]; omega
    | succ k =>
      have hmid := hmono (2 * k + 1) (2 * (k + 1)) (by omega) (by omega)
      have h0 := hmono 0 (2 * k + 1) (by omega) (by omega)
      have h0e := hmono 0 (2 * (k + 1) + 1) (by omega) (by omega)
      have h2 := h1.2 (by omega)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h2
      rw [show 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 by omega]
      simp only [sumRange] at h2 ⊢; omega

theorem cleanupNet_sorts : ∀ a R p z, IsMonotoneProfile (2 ^ a) (2 ^ p) R z →
    ∀ w, w < 2 ^ a * R →
      YoungCornerSort.applyCEs (cleanupNet a R p) (ProfileInit (2 ^ a) z) w =
      decide (sumRange z (2 ^ a) ≤ w) := by
  intro a; induction a with
  | zero =>
    intro R p z hz w hw
    simp only [cleanupNet, YoungCornerSort.applyCEs, Nat.pow_zero, sumRange, Nat.zero_add]
    unfold ProfileInit; simp [Nat.mod_one]
  | succ m ih =>
    intro R p z hz w hw
    simp only [cleanupNet, YoungCornerSort.applyCEs_append]
    have h2pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have h2pow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmap := (applyCEs_mapCopies 2 (2 ^ m * R) (fun c i => 2 * i + c)
      (fun c1 i1 c2 i2 h1 _ h2 _ heq => ⟨by omega, by omega⟩)
      (cleanupNet m R p)
      (fun g hg => ⟨Nat.lt_trans (cleanupNet_valid m R p g hg).1 (cleanupNet_valid m R p g hg).2, (cleanupNet_valid m R p g hg).2⟩)
      (ProfileInit (2 ^ (m + 1)) z)).1
    let ze := fun j => z (2 * j)
    let zo := fun j => z (2 * j + 1)
    have hze : IsMonotoneProfile (2 ^ m) (2 ^ p) R ze :=
      ⟨fun c1 c2 h12 h2 => hz.1 (2 * c1) (2 * c2) (by omega) (by rw [h2pow]; omega),
       fun _ => hz.2.1 (by rw [h2pow]; omega),
       fun _ => Nat.le_trans (hz.2.2 (by rw [h2pow]; omega))
         (Nat.add_le_add_right (hz.1 (2 * (2 ^ m - 1)) (2 ^ (m + 1) - 1) (by rw [h2pow]; omega) (by rw [h2pow]; omega)) _)⟩
    have hzo : IsMonotoneProfile (2 ^ m) (2 ^ p) R zo :=
      ⟨fun c1 c2 h12 h2 => hz.1 (2 * c1 + 1) (2 * c2 + 1) (by omega) (by rw [h2pow]; omega),
       fun _ => Nat.le_trans (hz.1 0 1 (by omega) (by rw [h2pow]; omega)) (hz.2.1 (by rw [h2pow]; omega)),
       fun _ => Nat.le_trans (hz.1 0 1 (by omega) (by rw [h2pow]; omega))
         (Nat.le_trans (hz.2.2 (by rw [h2pow]; omega))
           (by dsimp only [zo]; rw [show 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 by rw [h2pow]; omega]; exact Nat.le_refl _))⟩
    have hprof_eq : ∀ q, q < 2 →
        (fun x => ProfileInit (2 ^ (m + 1)) z (2 * x + q)) = ProfileInit (2 ^ m) (if q = 0 then ze else zo) := fun q hq => by
      funext x; unfold ProfileInit
      have hdiv : (2 * x + q) / 2 ^ (m + 1) = x / 2 ^ m := by
        rw [h2pow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, Nat.add_zero]
      have hmod : (2 * x + q) % 2 ^ (m + 1) = 2 * (x % 2 ^ m) + q := by
        have h1 := Nat.div_add_mod x (2 ^ m)
        have h2 := Nat.div_add_mod (2 * x + q) (2 ^ (m + 1))
        rw [hdiv] at h2; rw [h2pow] at h2 ⊢; rw [Nat.mul_assoc] at h2; omega
      rw [hdiv, hmod]; split
      · next hq0 => rw [hq0]; rfl
      · next hq0 => have hq1 : q = 1 := (by omega); rw [hq1]
    have hcomm : 2 * (R * 2 ^ m) = 2 ^ (m + 1) * R := by rw [h2pow, Nat.mul_comm R (2 ^ m), Nat.mul_assoc]
    have hafter : ∀ u, u < 2 * (R * 2 ^ m) →
        YoungCornerSort.applyCEs (mapCopies 2 (fun c i => 2 * i + c) (cleanupNet m R p)) (ProfileInit (2 ^ (m + 1)) z) u =
        ProfileInit 2 (fun c => if c = 0 then sumRange ze (2 ^ m) else sumRange zo (2 ^ m)) u := fun u hu => by
      have hu' : u / 2 < 2 ^ m * R := by rw [Nat.mul_comm R (2 ^ m)] at hu; omega
      have hmod : u % 2 < 2 := Nat.mod_lt u (by omega)
      have heq := hmap (u % 2) (u / 2) hmod hu'
      rw [show 2 * (u / 2) + u % 2 = u by omega] at heq
      rw [heq, hprof_eq (u % 2) hmod]; unfold ProfileInit
      by_cases h0 : u % 2 = 0
      · simp only [h0, ↓reduceIte]; exact ih R p ze hze (u / 2) hu'
      · simp only [h0, ↓reduceIte]; exact ih R p zo hzo (u / 2) hu'
    have hcongr := YoungCornerSort.applyCEs_congr (2 * (R * 2 ^ m)) (binaryNet (R * 2 ^ m) p) _ _
      (fun g hg => ⟨Nat.lt_trans (binaryNet_valid _ p g hg).1 (binaryNet_valid _ p g hg).2, (binaryNet_valid _ p g hg).2⟩)
      hafter w (by rw [hcomm]; exact hw)
    have hdiff := sumRange_even_odd_diff z (2 ^ m) (fun i j hij hj => hz.1 i j hij (by rw [h2pow]; omega))
    have hsum := sumRange_even_odd z (2 ^ m)
    have hze_le : sumRange ze (2 ^ m) ≤ R * 2 ^ m := by
      have := sumRange_mono ze (fun _ => R) (2 ^ m) (fun c hc => Nat.le_trans (hze.1 0 c (Nat.zero_le _) hc) (hze.2.1 h2pos))
      rwa [sumRange_const, Nat.mul_comm] at this
    have hskew : sumRange ze (2 ^ m) ≤ sumRange zo (2 ^ m) + 2 ^ p := by
      have hmon0 := hz.1 0 (2 ^ (m + 1) - 1) (Nat.zero_le _) (by rw [h2pow]; omega)
      have := hdiff.2 h2pos; have := hz.2.2 (by rw [h2pow]; omega); rw [h2pow] at this hmon0
      dsimp only [ze, zo]; omega
    rw [hcongr, binaryNet_sorts (R * 2 ^ m) p (sumRange ze (2 ^ m)) (sumRange zo (2 ^ m)) hze_le hdiff.1 hskew w (by rw [hcomm]; exact hw), hsum, ← h2pow]

/-! ### 4. Small Sorting Networks (`n = 1, 2, 4`) -/

def smallSort : Nat → List (Nat × Nat)
  | 0 => []
  | 1 => []
  | n + 2 => smallSort (n + 1) ++ (List.range (n + 1)).map fun k => (n - k, n + 1 - k)

theorem smallSort_1_sorts : IsSortingNet 1 (smallSort 1) ∧ (smallSort 1).length = 0 :=
  ⟨⟨fun g hg => (by cases hg), fun _ i j hij hj hi => by have h : i = j := (by omega); subst h; exact hi⟩, rfl⟩

theorem smallSort_2_sorts : IsSortingNet 2 (smallSort 2) ∧ (smallSort 2).length = 1 := by
  refine ⟨⟨by decide, fun v i j hij hj hi => ?_⟩, by decide⟩
  have h2 : smallSort 2 = [(0, 1)] := by decide
  rw [h2] at hi ⊢; simp only [YoungCornerSort.applyCEs, YoungCornerSort.applyCE] at hi ⊢
  have : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (revert hi; cases v 0 <;> cases v 1 <;> decide)

theorem smallSort_4_sorts : IsSortingNet 4 (smallSort 4) ∧ (smallSort 4).length = 6 := by
  have hdec : (List.range 16).all (fun m =>
      let v : Nat → Bool := fun w => Nat.testBit m w
      let out := YoungCornerSort.applyCEs (smallSort 4) v
      (List.range 3).all fun i => !out i || out (i + 1)) = true := by decide
  have hwf : ∀ g ∈ smallSort 4, g.1 < g.2 ∧ g.2 < 4 := by decide
  refine ⟨⟨hwf, fun v => ?_⟩, by decide⟩
  let m := (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) + (if v 3 then 8 else 0)
  have hm : m < 16 := by dsimp [m]; split <;> split <;> split <;> split <;> omega
  have hcheck := List.all_eq_true.mp hdec m (List.mem_range.mpr hm)
  have hveq : ∀ w, w < 4 → v w = Nat.testBit m w := fun w hw => by
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> (dsimp [m]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> decide)
  have hout := YoungCornerSort.applyCEs_congr 4 (smallSort 4) _ _ (fun g hg => ⟨Nat.lt_trans (hwf g hg).1 (hwf g hg).2, (hwf g hg).2⟩) hveq
  have hstep : ∀ i, i < 3 → YoungCornerSort.applyCEs (smallSort 4) v i = true →
      YoungCornerSort.applyCEs (smallSort 4) v (i + 1) = true := fun i hi hv => by
    have h1 := List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)
    rw [hout i (by omega)] at hv; rw [hout (i + 1) (by omega)]; simp [hv] at h1; exact h1
  intro i j hij hj hi
  have hrec : ∀ d, i + d < 4 → YoungCornerSort.applyCEs (smallSort 4) v (i + d) = true := by
    intro d; induction d with
    | zero => intro _; exact hi
    | succ k ih => intro hk; exact hstep (i + k) (by omega) (ih (by omega))
  have h := hrec (j - i) (by omega); rwa [show i + (j - i) = j by omega] at h

end BinaryMerge
