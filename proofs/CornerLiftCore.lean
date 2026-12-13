module

public import PeriodicMerge
public import YoungCornerSort
public import NetAlgebra

/-!
# Corner Lift Core: Quadratic Rounding (Lemma 1) and Forced Partner (Lemma 2)

Pure-core Lean 4.35 formalization of Section 2 of `paper/corner_lift.tex`:
- Parity-corner constraint polytope `InQ` and relaxed slice polytope `InQPlus`
- Quadratic scaling inequality `2 * (T(s*u + 2) - s * T(u + 2)) = (s - 1) * (s * u^2 - 2)`
- Exact projection duality `L - proj s i x = proj s (s - 1 - i) (s * L - x)`
- Lemma 1 (`lemma1_round`): `InQ (b*s) (s*L) → InQPlus b L (proj s i)`
- Lemma 2 (`lemma2_partner_low`, `lemma2_partner_high`): forced zero-imbalance partner
-/

@[expose] public section

namespace CornerLift

open PeriodicMerge

def tri (h : Nat) : Nat := h * (h - 1) / 2

def quadAbs (A B C D : Nat) : Nat :=
  if B + C ≤ A + D then A + D - B - C else B + C - A - D

def InQ (d R A B C D : Nat) : Prop :=
  D ≤ B ∧ B ≤ A ∧ D ≤ C ∧ C ≤ A ∧ A ≤ R ∧
  A - B ≤ d ∧ A - C ≤ d ∧ B - D ≤ d ∧ C - D ≤ d ∧
  tri (quadAbs A B C D) ≤ D ∧ tri (quadAbs A B C D) ≤ R - A

def InQPlus (b L a b' c e : Nat) : Prop :=
  e ≤ b' ∧ b' ≤ a ∧ e ≤ c ∧ c ≤ a ∧ a ≤ L ∧
  a - b' ≤ b ∧ a - c ≤ b ∧ b' - e ≤ b ∧ c - e ≤ b ∧
  ((e = 0 ∧ a + 2 = b' + c) ∨ tri (quadAbs a b' c e) ≤ e) ∧
  ((a = L ∧ a + e = b' + c + 2) ∨ tri (quadAbs a b' c e) ≤ L - a)

def proj (s i x : Nat) : Nat := (x + s - 1 - i) / s

theorem two_mul_tri (h : Nat) : 2 * tri h = h * (h - 1) := by
  unfold tri
  have heven : 2 ∣ h * (h - 1) := by
    by_cases hp : h % 2 = 0
    · exact ⟨(h / 2) * (h - 1), by rw [← Nat.mul_assoc, show 2 * (h / 2) = h by omega]⟩
    · exact ⟨h * ((h - 1) / 2), by rw [Nat.mul_left_comm, show 2 * ((h - 1) / 2) = h - 1 by omega]⟩
  exact Nat.mul_div_cancel' heven

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have hmul : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  omega

/-- **Quadratic parity-corner scaling identity:**
    `2 * T(s*u + 2) = 2 * s * T(u + 2) + (s - 1) * (s * u^2 - 2)` for `s ≥ 2, u ≥ 1`. -/
theorem tri_scale_identity (s u : Nat) (hs : 2 ≤ s) (hu : 1 ≤ u) :
    2 * tri (s * u + 2) = 2 * s * tri (u + 2) + (s - 1) * (s * u ^ 2 - 2) := by
  have hu2 : 1 ≤ u * u := Nat.mul_le_mul hu hu
  have hsu2 : 2 ≤ s * (u * u) := Nat.le_trans hs (by simpa using Nat.mul_le_mul_left s hu2)
  have hL := two_mul_tri (s * u + 2)
  have hR := two_mul_tri (u + 2)
  have hR' : 2 * s * tri (u + 2) = s * ((u + 2) * (u + 1)) := by
    rw [show 2 * s * tri (u + 2) = s * (2 * tri (u + 2)) by rw [Nat.mul_comm 2 s, Nat.mul_assoc], hR]; rfl
  rw [hL, hR', Nat.pow_two, show s * u + 2 - 1 = s * u + 1 by omega]
  have h1 : (s * u + 2) * (s * u + 1) = s * (s * (u * u)) + 3 * (s * u) + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have e1 : s * u * (s * u) = s * (s * (u * u)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm u s u, ← Nat.mul_assoc]
    omega
  have h2 : s * ((u + 2) * (u + 1)) = s * (u * u) + 3 * (s * u) + 2 * s := by
    have : (u + 2) * (u + 1) = u * u + 3 * u + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_add, Nat.mul_add]
    have : s * (3 * u) = 3 * (s * u) := by rw [Nat.mul_left_comm]
    omega
  have h3 : (s - 1) * (s * (u * u) - 2) + 2 * (s - 1) + s * (u * u) = s * (s * (u * u)) := by
    have e1 : (s - 1) * (s * (u * u) - 2) + (s - 1) * 2 = (s - 1) * (s * (u * u)) := by
      rw [← Nat.mul_add, show s * (u * u) - 2 + 2 = s * (u * u) by omega]
    have e2 : (s - 1) * (s * (u * u)) + s * (u * u) = s * (s * (u * u)) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, show s - 1 + 1 = s by omega]
    have e3 : 2 * (s - 1) = (s - 1) * 2 := Nat.mul_comm _ _
    omega
  omega

theorem tri_scale_le (s u : Nat) (hs : 2 ≤ s) (hu : 1 ≤ u) :
    s * tri (u + 2) ≤ tri (s * u + 2) := by
  have h := tri_scale_identity s u hs hu
  rw [Nat.mul_assoc] at h; omega

theorem proj_mono (s i : Nat) {x y : Nat} (h : x ≤ y) : proj s i x ≤ proj s i y :=
  Nat.div_le_div_right (by omega)

theorem proj_add_mul (s i x k : Nat) (hs : 0 < s) (hi : i < s) :
    proj s i (x + k * s) = proj s i x + k := by
  unfold proj
  rw [show x + k * s + s - 1 - i = (x + s - 1 - i) + k * s by omega, Nat.add_mul_div_right _ _ hs]

theorem proj_bounds (s i x : Nat) (hs : 0 < s) (hi : i < s) :
    s * proj s i x + i < x + s ∧ x ≤ s * proj s i x + i := by
  unfold proj
  have hmod := Nat.div_add_mod (x + s - 1 - i) s
  have hlt := Nat.mod_lt (x + s - 1 - i) hs
  omega

theorem proj_eq_of_bounds (s j x q : Nat) (hs : 0 < s) (hj : j < s)
    (h1 : s * q + j < x + s) (h2 : x ≤ s * q + j) : proj s j x = q := by
  have hb := proj_bounds s j x hs hj
  have hl1 : s * proj s j x < s * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hl2 : s * q < s * (proj s j x + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have := Nat.lt_of_mul_lt_mul_left hl1; have := Nat.lt_of_mul_lt_mul_left hl2; omega

theorem proj_mul_eq (s i L : Nat) (hs : 0 < s) (hi : i < s) : proj s i (s * L) = L := by
  have h := proj_add_mul s i 0 L hs hi
  have h0 : proj s i 0 = 0 := Nat.div_eq_of_lt (by omega)
  simpa [Nat.mul_comm, h0] using h

/-- **Exact projection duality:** `L - proj s i x = proj s (s - 1 - i) (s * L - x)`. -/
theorem proj_dual (s i L x : Nat) (hs : 0 < s) (hi : i < s) (hx : x ≤ s * L) :
    L - proj s i x = proj s (s - 1 - i) (s * L - x) := by
  have h1 := proj_bounds s i x hs hi
  have h2 := proj_bounds s (s - 1 - i) (s * L - x) hs (by omega)
  have hsum : s * (proj s i x + proj s (s - 1 - i) (s * L - x)) = s * L := by
    rw [Nat.mul_add]
    have hlt1 : s * (proj s i x + proj s (s - 1 - i) (s * L - x)) < s * (L + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hlt2 : s * L < s * (proj s i x + proj s (s - 1 - i) (s * L - x) + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt1
    have := Nat.lt_of_mul_lt_mul_left hlt2
    rw [← Nat.mul_add]; congr 1; omega
  have hL := Nat.eq_of_mul_eq_mul_left hs hsum
  omega

theorem inQ_dual {d R A B C D : Nat} (hQ : InQ d R A B C D) :
    InQ d R (R - D) (R - C) (R - B) (R - A) := by
  rcases hQ with ⟨hDB, hBA, hDC, hCA, hAR, hABd, hACd, hBDd, hCDd, hlo, hhi⟩
  have hqa : quadAbs (R - D) (R - C) (R - B) (R - A) = quadAbs A B C D := by
    unfold quadAbs; split <;> split <;> omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hqa]; exact hhi
  · rw [hqa, show R - (R - D) = D by omega]; exact hlo

private theorem lemma1_low_bound (s i b L A B C D : Nat) (hs : 2 ≤ s) (hi : i < s)
    (hQ : InQ (b * s) (s * L) A B C D) :
    (proj s i D = 0 ∧ proj s i A + 2 = proj s i B + proj s i C) ∨
    tri (quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D)) ≤ proj s i D := by
  have hs0 : 0 < s := by omega
  have hA := proj_bounds s i A hs0 hi
  have hB := proj_bounds s i B hs0 hi
  have hC := proj_bounds s i C hs0 hi
  have hD := proj_bounds s i D hs0 hi
  rcases hQ with ⟨hDB, hBA, hDC, hCA, hAR, _, _, _, _, hlo, _⟩
  have h_le_e : ∀ m, s * m ≤ D → m ≤ proj s i D := by
    intro m hm
    have hlt : s * m < s * (proj s i D + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
  by_cases hh : quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) ≤ 1
  · right
    have h01 : quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) = 0 ∨
               quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) = 1 := by omega
    rcases h01 with hq | hq <;> rw [hq] <;> simp [tri]
  · by_cases hh2 : quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) = 2
    · by_cases he0 : proj s i D = 0
      · by_cases hpos : proj s i B + proj s i C ≤ proj s i A + proj s i D
        · have habc : proj s i A = proj s i B + proj s i C + 2 := by
            unfold quadAbs at hh2; simp only [hpos, ↓reduceIte] at hh2; omega
          have hmul : s * proj s i A = s * proj s i B + s * proj s i C + 2 * s := by
            rw [habc, Nat.mul_add, Nat.mul_add, Nat.mul_comm s 2]
          have hΔ : D + 2 ≤ quadAbs A B C D := by
            unfold quadAbs
            have hD0 : s * proj s i D = 0 := by rw [he0, Nat.mul_zero]
            split <;> omega
          have htd : D < tri (D + 2) := by
            have h2 := two_mul_tri (D + 2)
            rw [show D + 2 - 1 = D + 1 by omega] at h2
            have : (D + 2) * (D + 1) = D * D + 3 * D + 2 := by
              simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
            omega
          have := tri_mono hΔ; omega
        · left; refine ⟨he0, ?_⟩
          unfold quadAbs at hh2; simp only [hpos, ↓reduceIte] at hh2; omega
      · right; rw [hh2]; change 1 ≤ proj s i D; omega
    · right
      have hge3 : 3 ≤ quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) := by omega
      have hu : 1 ≤ quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) - 2 := by omega
      have hsu : s * quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) =
          s * (quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) - 2) + 2 * s := by
        rw [← Nat.mul_comm s 2, ← Nat.mul_add]; congr 1; omega
      have hΔ : s * (quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) - 2) + 2 ≤ quadAbs A B C D := by
        generalize hq_eq : quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) = q at hge3 hu hsu ⊢
        by_cases hpos : proj s i B + proj s i C ≤ proj s i A + proj s i D
        · have hq : q = proj s i A + proj s i D - proj s i B - proj s i C := by
            rw [← hq_eq]; unfold quadAbs; simp [hpos]
          have hmul : s * proj s i A + s * proj s i D = s * proj s i B + s * proj s i C + s * q := by
            rw [hq, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
          unfold quadAbs; split <;> omega
        · have hq : q = proj s i B + proj s i C - proj s i A - proj s i D := by
            rw [← hq_eq]; unfold quadAbs; simp [hpos]
          have hmul : s * proj s i B + s * proj s i C = s * proj s i A + s * proj s i D + s * q := by
            rw [hq, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
          unfold quadAbs; split <;> omega
      have hsc := tri_scale_le s (quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) - 2) hs hu
      rw [show quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) - 2 + 2 =
          quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) by omega] at hsc
      exact h_le_e _ (Nat.le_trans hsc (Nat.le_trans (tri_mono hΔ) hlo))

/-- **Lemma 1 (Rounding a quadratic corner):**
    If `z ∈ Q(bs, sL)` with `s ≥ 2`, then `p_i(z) ∈ Q^+(b, L)` for every `0 ≤ i < s`. -/
theorem lemma1_round (s i b L A B C D : Nat) (hs : 2 ≤ s) (hi : i < s)
    (hQ : InQ (b * s) (s * L) A B C D) :
    InQPlus b L (proj s i A) (proj s i B) (proj s i C) (proj s i D) := by
  have hs0 : 0 < s := by omega
  rcases hQ with ⟨hDB, hBA, hDC, hCA, hAR, hABd, hACd, hBDd, hCDd, hlo, hhi⟩
  have hQ' : InQ (b * s) (s * L) A B C D := ⟨hDB, hBA, hDC, hCA, hAR, hABd, hACd, hBDd, hCDd, hlo, hhi⟩
  have hleL : proj s i A ≤ L := by
    have := proj_mono s i hAR; rwa [proj_mul_eq s i L hs0 hi] at this
  have hdiff : ∀ x y, x ≤ y + b * s → proj s i x - proj s i y ≤ b := by
    intro x y hxy; have := proj_mono s i hxy; rw [proj_add_mul s i y b hs0 hi] at this; omega
  have hlow := lemma1_low_bound s i b L A B C D hs hi hQ'
  have hdual := lemma1_low_bound s (s - 1 - i) b L (s * L - D) (s * L - C) (s * L - B) (s * L - A)
    hs (by omega) (inQ_dual hQ')
  rw [← proj_dual s i L D hs0 hi (by omega), ← proj_dual s i L C hs0 hi (by omega),
      ← proj_dual s i L B hs0 hi (by omega), ← proj_dual s i L A hs0 hi hAR] at hdual
  have hqa_dual : quadAbs (L - proj s i D) (L - proj s i C) (L - proj s i B) (L - proj s i A) =
      quadAbs (proj s i A) (proj s i B) (proj s i C) (proj s i D) := by
    have h1 := proj_mono s i hDB; have h2 := proj_mono s i hBA
    have h3 := proj_mono s i hDC; have h4 := proj_mono s i hCA
    unfold quadAbs; split <;> split <;> omega
  rw [hqa_dual] at hdual
  refine ⟨proj_mono s i hDB, proj_mono s i hBA, proj_mono s i hDC, proj_mono s i hCA, hleL,
    hdiff A B (by omega), hdiff A C (by omega), hdiff B D (by omega), hdiff C D (by omega), hlow, ?_⟩
  rcases hdual with ⟨hL0, heq⟩ | htr
  · left; have := proj_mono s i hDB; have := proj_mono s i hBA; have := proj_mono s i hDC; exact ⟨by omega, by omega⟩
  · right; exact htr

/-- **Lemma 2 (Forced partner, low end):**
    When slice `i` hits the relaxed low corner `(a, u, v, 0)` with `u + v = a + 2`,
    its partner at distance `t = s / 2` is uniquely forced and has zero imbalance. -/
theorem lemma2_partner_low (t i b L A B C D : Nat) (ht : 1 ≤ t) (hi : i < 2 * t)
    (hQ : InQ (b * (2 * t)) (2 * t * L) A B C D)
    (he0 : proj (2 * t) i D = 0)
    (himb : proj (2 * t) i A + 2 = proj (2 * t) i B + proj (2 * t) i C) :
    (i < t → proj (2 * t) (i + t) A = proj (2 * t) i A ∧
             proj (2 * t) (i + t) B + 1 = proj (2 * t) i B ∧
             proj (2 * t) (i + t) C + 1 = proj (2 * t) i C ∧
             proj (2 * t) (i + t) D = 0) ∧
    (t ≤ i → proj (2 * t) (i - t) A = proj (2 * t) i A + 1 ∧
             proj (2 * t) (i - t) B = proj (2 * t) i B ∧
             proj (2 * t) (i - t) C = proj (2 * t) i C ∧
             proj (2 * t) (i - t) D = 1) := by
  have hs0 : 0 < 2 * t := by omega
  have hA := proj_bounds (2 * t) i A hs0 hi
  have hB := proj_bounds (2 * t) i B hs0 hi
  have hC := proj_bounds (2 * t) i C hs0 hi
  have hD := proj_bounds (2 * t) i D hs0 hi
  have hD0 : 2 * t * proj (2 * t) i D = 0 := by rw [he0, Nat.mul_zero]
  have hBA := proj_mono (2 * t) i hQ.2.1
  have hCA := proj_mono (2 * t) i hQ.2.2.2.1
  have hsu : 2 * t * proj (2 * t) i B = 2 * t * (proj (2 * t) i B - 1) + 2 * t := by
    conv => lhs; rw [show proj (2 * t) i B = (proj (2 * t) i B - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hsv : 2 * t * proj (2 * t) i C = 2 * t * (proj (2 * t) i C - 1) + 2 * t := by
    conv => lhs; rw [show proj (2 * t) i C = (proj (2 * t) i C - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hsum : 2 * t * proj (2 * t) i A + 2 * (2 * t) =
      2 * t * proj (2 * t) i B + 2 * t * proj (2 * t) i C := by
    rw [← Nat.mul_comm (2 * t) 2, ← Nat.mul_add, ← Nat.mul_add]; congr 1
  have htri_gt : D < tri (t + 2) := by
    have h2t := two_mul_tri (t + 2)
    rw [show t + 2 - 1 = t + 1 by omega] at h2t
    have hmul : (t + 2) * (t + 1) = t * t + 3 * t + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    have htt : t ≤ t * t := Nat.le_mul_self t
    omega
  have hoff_lt : (2 * t * proj (2 * t) i A + i - A) +
      (B - (2 * t * (proj (2 * t) i B - 1) + i + 1)) +
      (C - (2 * t * (proj (2 * t) i C - 1) + i + 1)) + (i - D) < t := by
    have hΔ : 2 + (2 * t * proj (2 * t) i A + i - A) +
        (B - (2 * t * (proj (2 * t) i B - 1) + i + 1)) +
        (C - (2 * t * (proj (2 * t) i C - 1) + i + 1)) + (i - D) ≤ quadAbs A B C D := by
      unfold quadAbs; split <;> omega
    exact Nat.lt_of_not_ge fun hge => by
      have htr := tri_mono (show t + 2 ≤ quadAbs A B C D by omega)
      have hlo := hQ.2.2.2.2.2.2.2.2.2.1
      omega
  constructor
  · intro hilt
    refine ⟨proj_eq_of_bounds (2 * t) (i + t) A _ hs0 (by omega) (by omega) (by omega), ?_, ?_,
            proj_eq_of_bounds (2 * t) (i + t) D 0 hs0 (by omega) (by omega) (by omega)⟩
    · have := proj_eq_of_bounds (2 * t) (i + t) B (proj (2 * t) i B - 1) hs0 (by omega) (by omega) (by omega); omega
    · have := proj_eq_of_bounds (2 * t) (i + t) C (proj (2 * t) i C - 1) hs0 (by omega) (by omega) (by omega); omega
  · intro hige
    have ha1 : 2 * t * (proj (2 * t) i A + 1) = 2 * t * proj (2 * t) i A + 2 * t := by
      rw [Nat.mul_add, Nat.mul_one]
    refine ⟨proj_eq_of_bounds (2 * t) (i - t) A (proj (2 * t) i A + 1) hs0 (by omega) (by omega) (by omega),
            proj_eq_of_bounds (2 * t) (i - t) B _ hs0 (by omega) (by omega) (by omega),
            proj_eq_of_bounds (2 * t) (i - t) C _ hs0 (by omega) (by omega) (by omega),
            proj_eq_of_bounds (2 * t) (i - t) D 1 hs0 (by omega) (by omega) (by omega)⟩

/-- **Lemma 2 (Forced partner, high end, by projection duality):** -/
theorem lemma2_partner_high (t i b L A B C D : Nat) (ht : 1 ≤ t) (hi : i < 2 * t)
    (hQ : InQ (b * (2 * t)) (2 * t * L) A B C D)
    (haL : proj (2 * t) i A = L)
    (himb : L + proj (2 * t) i D = proj (2 * t) i B + proj (2 * t) i C + 2) :
    (i < t → proj (2 * t) (i + t) A + 1 = L ∧ proj (2 * t) (i + t) B = proj (2 * t) i B ∧
             proj (2 * t) (i + t) C = proj (2 * t) i C ∧ proj (2 * t) (i + t) D + 1 = proj (2 * t) i D) ∧
    (t ≤ i → proj (2 * t) (i - t) A = L ∧ proj (2 * t) (i - t) B = proj (2 * t) i B + 1 ∧
             proj (2 * t) (i - t) C = proj (2 * t) i C + 1 ∧ proj (2 * t) (i - t) D = proj (2 * t) i D) := by
  have hs0 : 0 < 2 * t := by omega
  have hleA : A ≤ 2 * t * L := hQ.2.2.2.2.1
  have hleB : B ≤ 2 * t * L := Nat.le_trans hQ.2.1 hleA
  have hleC : C ≤ 2 * t * L := Nat.le_trans hQ.2.2.2.1 hleA
  have hleD : D ≤ 2 * t * L := Nat.le_trans hQ.1 hleB
  have hle_u : proj (2 * t) i B ≤ L := by have := proj_mono (2 * t) i hQ.2.1; omega
  have hle_v : proj (2 * t) i C ≤ L := by have := proj_mono (2 * t) i hQ.2.2.2.1; omega
  have hle_e : proj (2 * t) i D ≤ L := Nat.le_trans (proj_mono (2 * t) i hQ.1) hle_u
  have hdual := lemma2_partner_low t (2 * t - 1 - i) b L (2 * t * L - D) (2 * t * L - C)
    (2 * t * L - B) (2 * t * L - A) ht (by omega) (inQ_dual hQ)
    (by rw [← proj_dual (2 * t) i L A hs0 hi hleA, haL]; omega)
    (by rw [← proj_dual (2 * t) i L D hs0 hi hleD, ← proj_dual (2 * t) i L C hs0 hi hleC,
            ← proj_dual (2 * t) i L B hs0 hi hleB]; omega)
  have hle_j : ∀ j, j < 2 * t → proj (2 * t) j A ≤ L ∧ proj (2 * t) j B ≤ L ∧
      proj (2 * t) j C ≤ L ∧ proj (2 * t) j D ≤ L := fun j hj => by
    have hA' : proj (2 * t) j A ≤ L := by
      have := proj_mono (2 * t) j hleA; rwa [proj_mul_eq (2 * t) j L hs0 hj] at this
    exact ⟨hA', Nat.le_trans (proj_mono (2 * t) j hQ.2.1) hA',
           Nat.le_trans (proj_mono (2 * t) j hQ.2.2.2.1) hA',
           Nat.le_trans (proj_mono (2 * t) j (Nat.le_trans hQ.1 hQ.2.1)) hA'⟩
  constructor
  · intro hilt
    have h2 := hdual.2 (by omega)
    rw [show 2 * t - 1 - i - t = 2 * t - 1 - (i + t) by omega,
        ← proj_dual (2 * t) (i + t) L D hs0 (by omega) hleD, ← proj_dual (2 * t) (i + t) L C hs0 (by omega) hleC,
        ← proj_dual (2 * t) (i + t) L B hs0 (by omega) hleB, ← proj_dual (2 * t) (i + t) L A hs0 (by omega) hleA,
        ← proj_dual (2 * t) i L D hs0 hi hleD, ← proj_dual (2 * t) i L C hs0 hi hleC,
        ← proj_dual (2 * t) i L B hs0 hi hleB] at h2
    have := hle_j (i + t) (by omega); omega
  · intro hige
    have h1 := hdual.1 (by omega)
    rw [show 2 * t - 1 - i + t = 2 * t - 1 - (i - t) by omega,
        ← proj_dual (2 * t) (i - t) L D hs0 (by omega) hleD, ← proj_dual (2 * t) (i - t) L C hs0 (by omega) hleC,
        ← proj_dual (2 * t) (i - t) L B hs0 (by omega) hleB, ← proj_dual (2 * t) (i - t) L A hs0 (by omega) hleA,
        ← proj_dual (2 * t) i L D hs0 hi hleD, ← proj_dual (2 * t) i L C hs0 hi hleC,
        ← proj_dual (2 * t) i L B hs0 hi hleB] at h1
    have := hle_j (i - t) (by omega); omega

end CornerLift
