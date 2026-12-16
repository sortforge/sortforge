module

public import ReserveLiftAtanh44

/-!
# `ReserveLiftLog44Core`: 44-Bit `logUnit44`, `ln2_44`, and `logUnitTight44`

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines the 9-term 44-bit outward-rounded unit log (`logUnit44`), `ln2_44`, and
`logUnitTight44` on `[1, 2]`, and proves their soundness against `DarbouxLog.ln`.
-/

@[expose] public section

namespace ReserveLiftLog44

open DarbouxLog SubtreeBudgetLog ReserveLiftAtanh44

def U44 : Nat := 1 <<< 44
def UE64 : Nat := 1 <<< 64
def A_DEN : Nat := 1 <<< 24
def V_DEN : Nat := 1 <<< 32

def logUnit44 (n d : Nat) : Nat × Nat :=
  let a := n - d
  let b := n + d
  let aa := a * a
  let bb := b * b
  let lo1 := (U44 * a) / b
  let hi1 := (U44 * a + b - 1) / b
  let lo3 := (lo1 * aa) / bb
  let hi3 := (hi1 * aa + bb - 1) / bb
  let lo5 := (lo3 * aa) / bb
  let hi5 := (hi3 * aa + bb - 1) / bb
  let lo7 := (lo5 * aa) / bb
  let hi7 := (hi5 * aa + bb - 1) / bb
  let lo9 := (lo7 * aa) / bb
  let hi9 := (hi7 * aa + bb - 1) / bb
  let lo11 := (lo9 * aa) / bb
  let hi11 := (hi9 * aa + bb - 1) / bb
  let lo13 := (lo11 * aa) / bb
  let hi13 := (hi11 * aa + bb - 1) / bb
  let lo15 := (lo13 * aa) / bb
  let hi15 := (hi13 * aa + bb - 1) / bb
  let lo17 := (lo15 * aa) / bb
  let hi17 := (hi15 * aa + bb - 1) / bb
  let hi19 := (hi17 * aa + bb - 1) / bb
  let low := (2 * lo1) / 1 + (2 * lo3) / 3 + (2 * lo5) / 5 + (2 * lo7) / 7 +
    (2 * lo9) / 9 + (2 * lo11) / 11 + (2 * lo13) / 13 + (2 * lo15) / 15 + (2 * lo17) / 17
  let high := (2 * hi1 + 0) / 1 + (2 * hi3 + 2) / 3 + (2 * hi5 + 4) / 5 + (2 * hi7 + 6) / 7 +
    (2 * hi9 + 8) / 9 + (2 * hi11 + 10) / 11 + (2 * hi13 + 12) / 13 +
    (2 * hi15 + 14) / 15 + (2 * hi17 + 16) / 17 + hi19
  (low, high)

def ln2_44 : Nat × Nat :=
  let a := logUnit44 4 3
  let b := logUnit44 9 8
  (2 * a.1 + b.1, 2 * a.2 + b.2)

def logUnitTight44 (n d : Nat) : Int × Int :=
  if 2 * n ≤ 3 * d then
    let p := logUnit44 n d
    (p.1, p.2)
  else
    let p := logUnit44 (2 * d) n
    ((ln2_44.1 : Int) - (p.2 : Int), (ln2_44.2 : Int) - (p.1 : Int))

theorem nat_div_le_rat (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : Rat) ≤ (a : Rat) / (b : Rat) := by
  rw [rat_le_div_iff (rat_natCast_pos hb)]
  have := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self a b)
  rwa [Rat.natCast_mul] at this

theorem rat_le_nat_ceil_div (a b : Nat) (hb : 0 < b) :
    (a : Rat) / (b : Rat) ≤ (((a + b - 1) / b : Nat) : Rat) := by
  rw [rat_div_le_iff (rat_natCast_pos hb)]
  have hmod := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at hmod
  have hlt := Nat.mod_lt (a + b - 1) hb
  have := Rat.natCast_le_natCast.mpr (show a ≤ ((a + b - 1) / b) * b by omega)
  rwa [Rat.natCast_mul] at this

theorem rat_mul_div_assoc (x y z : Rat) : (x * y) / z = x * (y / z) := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

private theorem rat_inv_mul_self {r : Rat} (hr : 0 < r) : (r * r)⁻¹ = r⁻¹ * r⁻¹ := by
  have hr0 : r ≠ 0 := by grind
  have hrr0 : r * r ≠ 0 := by have := rat_mul_pos hr hr; grind
  have hmul : (r * r) * (r⁻¹ * r⁻¹) = 1 := by
    calc (r * r) * (r⁻¹ * r⁻¹) = (r * r⁻¹) * (r * r⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel r hr0]
      _ = 1 := by grind
  have h1 := congrArg (fun x => (r * r)⁻¹ * x) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hrr0, Rat.one_mul, Rat.mul_one] at h1
  exact h1.symm

private theorem ratio_eq_atanh_arg {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) :
    (n : Rat) / (d : Rat) = (1 + ((n - d : Nat) : Rat) / ((n + d : Nat) : Rat)) /
      (1 - ((n - d : Nat) : Rat) / ((n + d : Nat) : Rat)) := by
  have hb : 0 < n + d := by omega
  have ha_rat : ((n - d : Nat) : Rat) = (n : Rat) - (d : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) (show n - d + d = n by omega)
    rw [Rat.natCast_add] at this; grind
  have hb_rat : ((n + d : Nat) : Rat) = (n : Rat) + (d : Rat) := Rat.natCast_add n d
  have h1 : (1 : Rat) = ((n + d : Nat) : Rat) / ((n + d : Nat) : Rat) := by
    rw [Rat.div_def, Rat.mul_inv_cancel _ (by have := rat_natCast_pos hb; grind)]
  have h1y : 1 + ((n - d : Nat) : Rat) / ((n + d : Nat) : Rat) = (2 * (n : Rat)) / ((n + d : Nat) : Rat) := by
    rw [h1, rat_div_add_div]; congr 1; grind
  have h1my : 1 - ((n - d : Nat) : Rat) / ((n + d : Nat) : Rat) = (2 * (d : Rat)) / ((n + d : Nat) : Rat) := by
    rw [h1, rat_div_sub_div]; congr 1; grind
  rw [h1y, h1my, rat_div_div_cancel (by have := rat_natCast_pos hb; grind)
    (by have := rat_natCast_pos hd; grind)]
  exact (rat_mul_div_mul_left (by grind : (2 : Rat) ≠ 0) (by have := rat_natCast_pos hd; grind)).symm

private theorem step_lo {a b lo k : Nat} (hb : 0 < b)
    (hlo : (lo : Rat) ≤ (U44 : Rat) * ((a : Rat) / (b : Rat)) ^ k) :
    (((lo * (a * a)) / (b * b) : Nat) : Rat) ≤ (U44 : Rat) * ((a : Rat) / (b : Rat)) ^ (k + 2) := by
  let y : Rat := (a : Rat) / (b : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hb)
  have h1 := nat_div_le_rat (lo * (a * a)) (b * b) (Nat.mul_pos hb hb)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, rat_mul_div_assoc] at h1
  have hy2 : ((a : Rat) * (a : Rat)) / ((b : Rat) * (b : Rat)) = y ^ 2 := by
    show ((a : Rat) * (a : Rat)) * ((b : Rat) * (b : Rat))⁻¹ = ((a : Rat) * (b : Rat)⁻¹) ^ 2
    rw [rat_inv_mul_self (rat_natCast_pos hb)]; grind
  rw [hy2] at h1
  have h3 := rat_mul_le_mul_of_nonneg_right hlo (rat_pow_nonneg hy0 2)
  have h4 : (U44 : Rat) * y ^ k * y ^ 2 = (U44 : Rat) * y ^ (k + 2) := by
    rw [Rat.pow_succ, Rat.pow_succ]; grind
  grind

private theorem step_hi {a b hi k : Nat} (hb : 0 < b)
    (hhi : (U44 : Rat) * ((a : Rat) / (b : Rat)) ^ k ≤ (hi : Rat)) :
    (U44 : Rat) * ((a : Rat) / (b : Rat)) ^ (k + 2) ≤
      (((hi * (a * a) + b * b - 1) / (b * b) : Nat) : Rat) := by
  let y : Rat := (a : Rat) / (b : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hb)
  have h1 := rat_le_nat_ceil_div (hi * (a * a)) (b * b) (Nat.mul_pos hb hb)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, rat_mul_div_assoc] at h1
  have hy2 : ((a : Rat) * (a : Rat)) / ((b : Rat) * (b : Rat)) = y ^ 2 := by
    show ((a : Rat) * (a : Rat)) * ((b : Rat) * (b : Rat))⁻¹ = ((a : Rat) * (b : Rat)⁻¹) ^ 2
    rw [rat_inv_mul_self (rat_natCast_pos hb)]; grind
  rw [hy2] at h1
  have h3 := rat_mul_le_mul_of_nonneg_right hhi (rat_pow_nonneg hy0 2)
  have h4 : (U44 : Rat) * y ^ k * y ^ 2 = (U44 : Rat) * y ^ (k + 2) := by
    rw [Rat.pow_succ, Rat.pow_succ]; grind
  grind

private theorem term_lo {y : Rat} {lo j k : Nat} (hj : 0 < j) (hlo : (lo : Rat) ≤ (U44 : Rat) * y ^ k) :
    (((2 * lo) / j : Nat) : Rat) ≤ (U44 : Rat) * (2 * (y ^ k / (j : Rat))) := by
  have h1 := nat_div_le_rat (2 * lo) j hj; rw [Rat.natCast_mul] at h1
  have h2 := rat_div_le_div_of_pos_right (Rat.mul_le_mul_of_nonneg_left hlo (by grind : (0 : Rat) ≤ 2))
    (rat_natCast_pos hj)
  have h3 : (2 : Rat) * ((U44 : Rat) * y ^ k) / (j : Rat) = (U44 : Rat) * (2 * (y ^ k / (j : Rat))) := by
    rw [Rat.div_def, Rat.div_def]; grind
  grind

private theorem term_hi {y : Rat} {hi j k : Nat} (hj : 0 < j) (hhi : (U44 : Rat) * y ^ k ≤ (hi : Rat)) :
    (U44 : Rat) * (2 * (y ^ k / (j : Rat))) ≤ (((2 * hi + j - 1) / j : Nat) : Rat) := by
  have h1 := rat_le_nat_ceil_div (2 * hi) j hj; rw [Rat.natCast_mul] at h1
  have h2 := rat_div_le_div_of_pos_right (Rat.mul_le_mul_of_nonneg_left hhi (by grind : (0 : Rat) ≤ 2))
    (rat_natCast_pos hj)
  have h3 : (2 : Rat) * ((U44 : Rat) * y ^ k) / (j : Rat) = (U44 : Rat) * (2 * (y ^ k / (j : Rat))) := by
    rw [Rat.div_def, Rat.div_def]; grind
  grind

private theorem sum9_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Rat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5)
    (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 := by
  grind

private theorem atanhPoly9_mul (y U : Rat) :
    atanhPoly9 y * U =
      U * (2 * (y ^ 1 / ((1 : Nat) : Rat))) + U * (2 * (y ^ 3 / ((3 : Nat) : Rat))) +
      U * (2 * (y ^ 5 / ((5 : Nat) : Rat))) + U * (2 * (y ^ 7 / ((7 : Nat) : Rat))) +
      U * (2 * (y ^ 9 / ((9 : Nat) : Rat))) + U * (2 * (y ^ 11 / ((11 : Nat) : Rat))) +
      U * (2 * (y ^ 13 / ((13 : Nat) : Rat))) + U * (2 * (y ^ 15 / ((15 : Nat) : Rat))) +
      U * (2 * (y ^ 17 / ((17 : Nat) : Rat))) := by
  unfold atanhPoly9; simp only [Rat.pow_one]; grind

private theorem logUnit44_lo {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) (hn3 : 2 * n ≤ 3 * d) :
    QReal.ofRat (((logUnit44 n d).1 : Rat) / (U44 : Rat)) ≤ ln ((n : Rat) / (d : Rat)) := by
  let a := n - d; let b := n + d
  have hb : 0 < b := by omega
  let y : Rat := (a : Rat) / (b : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hb)
  have hy1 : y ≤ 1 / 5 := by
    rw [rat_div_le_iff (rat_natCast_pos hb)]
    have := Rat.natCast_le_natCast.mpr (show 5 * a ≤ b by omega)
    rw [Rat.natCast_mul] at this; grind
  rw [ratio_eq_atanh_arg hd hdn]
  refine QReal.le_trans ?_ (atanhPoly9_le_ln hy0 hy1)
  refine QReal.ofRat_le_ofRat.mpr ?_
  rw [rat_div_le_iff (rat_natCast_pos (by decide : 0 < U44))]
  let lo1 := (U44 * a) / b; let lo3 := (lo1 * (a * a)) / (b * b)
  let lo5 := (lo3 * (a * a)) / (b * b); let lo7 := (lo5 * (a * a)) / (b * b)
  let lo9 := (lo7 * (a * a)) / (b * b); let lo11 := (lo9 * (a * a)) / (b * b)
  let lo13 := (lo11 * (a * a)) / (b * b); let lo15 := (lo13 * (a * a)) / (b * b)
  let lo17 := (lo15 * (a * a)) / (b * b)
  have hl1 : (lo1 : Rat) ≤ (U44 : Rat) * y ^ 1 := by
    have := nat_div_le_rat (U44 * a) b hb
    rw [Rat.natCast_mul, rat_mul_div_assoc] at this; simpa using this
  have hl3 := step_lo hb hl1; have hl5 := step_lo hb hl3; have hl7 := step_lo hb hl5
  have hl9 := step_lo hb hl7; have hl11 := step_lo hb hl9; have hl13 := step_lo hb hl11
  have hl15 := step_lo hb hl13; have hl17 := step_lo hb hl15
  have hlog : (logUnit44 n d).1 = (2 * lo1) / 1 + (2 * lo3) / 3 + (2 * lo5) / 5 + (2 * lo7) / 7 +
      (2 * lo9) / 9 + (2 * lo11) / 11 + (2 * lo13) / 13 + (2 * lo15) / 15 + (2 * lo17) / 17 := rfl
  have hcast : (((logUnit44 n d).1 : Nat) : Rat) =
      (((2 * lo1) / 1 : Nat) : Rat) + (((2 * lo3) / 3 : Nat) : Rat) +
      (((2 * lo5) / 5 : Nat) : Rat) + (((2 * lo7) / 7 : Nat) : Rat) +
      (((2 * lo9) / 9 : Nat) : Rat) + (((2 * lo11) / 11 : Nat) : Rat) +
      (((2 * lo13) / 13 : Nat) : Rat) + (((2 * lo15) / 15 : Nat) : Rat) +
      (((2 * lo17) / 17 : Nat) : Rat) := by
    simp only [hlog, Rat.natCast_add]
  rw [hcast, atanhPoly9_mul]
  exact sum9_le (term_lo (j := 1) (by decide) hl1) (term_lo (j := 3) (by decide) hl3)
    (term_lo (j := 5) (by decide) hl5) (term_lo (j := 7) (by decide) hl7)
    (term_lo (j := 9) (by decide) hl9) (term_lo (j := 11) (by decide) hl11)
    (term_lo (j := 13) (by decide) hl13) (term_lo (j := 15) (by decide) hl15)
    (term_lo (j := 17) (by decide) hl17)

private theorem logUnit44_hi {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) (hn3 : 2 * n ≤ 3 * d) :
    ln ((n : Rat) / (d : Rat)) ≤ QReal.ofRat (((logUnit44 n d).2 : Rat) / (U44 : Rat)) := by
  let a := n - d; let b := n + d
  have hb : 0 < b := by omega
  let y : Rat := (a : Rat) / (b : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hb)
  have hy1 : y ≤ 1 / 5 := by
    rw [rat_div_le_iff (rat_natCast_pos hb)]
    have := Rat.natCast_le_natCast.mpr (show 5 * a ≤ b by omega)
    rw [Rat.natCast_mul] at this; grind
  rw [ratio_eq_atanh_arg hd hdn]
  refine QReal.le_trans (ln_le_atanhPoly9_add hy0 hy1) (QReal.ofRat_le_ofRat.mpr ?_)
  rw [rat_le_div_iff (rat_natCast_pos (by decide : 0 < U44))]
  let hi1 := (U44 * a + b - 1) / b; let hi3 := (hi1 * (a * a) + b * b - 1) / (b * b)
  let hi5 := (hi3 * (a * a) + b * b - 1) / (b * b); let hi7 := (hi5 * (a * a) + b * b - 1) / (b * b)
  let hi9 := (hi7 * (a * a) + b * b - 1) / (b * b); let hi11 := (hi9 * (a * a) + b * b - 1) / (b * b)
  let hi13 := (hi11 * (a * a) + b * b - 1) / (b * b); let hi15 := (hi13 * (a * a) + b * b - 1) / (b * b)
  let hi17 := (hi15 * (a * a) + b * b - 1) / (b * b); let hi19 := (hi17 * (a * a) + b * b - 1) / (b * b)
  have hh1 : (U44 : Rat) * y ^ 1 ≤ (hi1 : Rat) := by
    have := rat_le_nat_ceil_div (U44 * a) b hb
    rw [Rat.natCast_mul, rat_mul_div_assoc] at this; simpa using this
  have hh3 := step_hi hb hh1; have hh5 := step_hi hb hh3; have hh7 := step_hi hb hh5
  have hh9 := step_hi hb hh7; have hh11 := step_hi hb hh9; have hh13 := step_hi hb hh11
  have hh15 := step_hi hb hh13; have hh17 := step_hi hb hh15; have hh19 := step_hi hb hh17
  have hlog : (logUnit44 n d).2 =
      (2 * hi1 + 1 - 1) / 1 + (2 * hi3 + 3 - 1) / 3 + (2 * hi5 + 5 - 1) / 5 +
      (2 * hi7 + 7 - 1) / 7 + (2 * hi9 + 9 - 1) / 9 + (2 * hi11 + 11 - 1) / 11 +
      (2 * hi13 + 13 - 1) / 13 + (2 * hi15 + 15 - 1) / 15 + (2 * hi17 + 17 - 1) / 17 + hi19 := rfl
  have hcast : (((logUnit44 n d).2 : Nat) : Rat) =
      (((2 * hi1 + 1 - 1) / 1 : Nat) : Rat) + (((2 * hi3 + 3 - 1) / 3 : Nat) : Rat) +
      (((2 * hi5 + 5 - 1) / 5 : Nat) : Rat) + (((2 * hi7 + 7 - 1) / 7 : Nat) : Rat) +
      (((2 * hi9 + 9 - 1) / 9 : Nat) : Rat) + (((2 * hi11 + 11 - 1) / 11 : Nat) : Rat) +
      (((2 * hi13 + 13 - 1) / 13 : Nat) : Rat) + (((2 * hi15 + 15 - 1) / 15 : Nat) : Rat) +
      (((2 * hi17 + 17 - 1) / 17 : Nat) : Rat) + (hi19 : Rat) := by
    simp only [hlog, Rat.natCast_add]
  rw [hcast, Rat.add_mul, atanhPoly9_mul, Rat.mul_comm (y ^ 19) (U44 : Rat)]
  have h9 := sum9_le (term_hi (j := 1) (by decide) hh1) (term_hi (j := 3) (by decide) hh3)
    (term_hi (j := 5) (by decide) hh5) (term_hi (j := 7) (by decide) hh7)
    (term_hi (j := 9) (by decide) hh9) (term_hi (j := 11) (by decide) hh11)
    (term_hi (j := 13) (by decide) hh13) (term_hi (j := 15) (by decide) hh15)
    (term_hi (j := 17) (by decide) hh17)
  exact (by grind : ∀ a b c d : Rat, a ≤ c → b ≤ d → a + b ≤ c + d) _ _ _ _ h9 hh19

theorem logUnit44_sound {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) (hn3 : 2 * n ≤ 3 * d) :
    QReal.ofRat (((logUnit44 n d).1 : Rat) / (U44 : Rat)) ≤ ln ((n : Rat) / (d : Rat)) ∧
    ln ((n : Rat) / (d : Rat)) ≤ QReal.ofRat (((logUnit44 n d).2 : Rat) / (U44 : Rat)) :=
  ⟨logUnit44_lo hd hdn hn3, logUnit44_hi hd hdn hn3⟩

theorem ln2_44_sound :
    QReal.ofRat ((ln2_44.1 : Rat) / (U44 : Rat)) ≤ ln 2 ∧
    ln 2 ≤ QReal.ofRat ((ln2_44.2 : Rat) / (U44 : Rat)) := by
  have ha := logUnit44_sound (n := 4) (d := 3) (by decide) (by decide) (by decide)
  have hb := logUnit44_sound (n := 9) (d := 8) (by decide) (by decide) (by decide)
  have h2 : ln (2 : Rat) = (2 : Rat) • ln (((4 : Nat) : Rat) / ((3 : Nat) : Rat)) +
      ln (((9 : Nat) : Rat) / ((8 : Nat) : Rat)) := by
    rw [show ln (2 : Rat) = ln ((((4 : Nat) : Rat) / ((3 : Nat) : Rat)) ^ 2 *
        (((9 : Nat) : Rat) / ((8 : Nat) : Rat))) by congr 1; grind]
    rw [ln_mul (rat_pow_pos (by grind) 2) (by grind), ln_pow (by grind) 2]; rfl
  rw [h2]
  have h1 := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) ha.1) hb.1
  have h2' := QReal.add_le_add (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 2) ha.2) hb.2
  rw [← qreal_ofRat_mul, ← QReal.ofRat_add] at h1 h2'
  have heq1 : ((ln2_44.1 : Rat) / (U44 : Rat)) =
      2 * (((logUnit44 4 3).1 : Rat) / (U44 : Rat)) + ((logUnit44 9 8).1 : Rat) / (U44 : Rat) := by
    unfold ln2_44; rw [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  have heq2 : ((ln2_44.2 : Rat) / (U44 : Rat)) =
      2 * (((logUnit44 4 3).2 : Rat) / (U44 : Rat)) + ((logUnit44 9 8).2 : Rat) / (U44 : Rat) := by
    unfold ln2_44; rw [Rat.natCast_add, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  exact ⟨by rwa [heq1], by rwa [heq2]⟩

theorem logUnitTight44_sound {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) (hn2 : n ≤ 2 * d) :
    QReal.ofRat (((logUnitTight44 n d).1 : Rat) / (U44 : Rat)) ≤ ln ((n : Rat) / (d : Rat)) ∧
    ln ((n : Rat) / (d : Rat)) ≤ QReal.ofRat (((logUnitTight44 n d).2 : Rat) / (U44 : Rat)) := by
  unfold logUnitTight44
  split
  · rename_i hle
    simpa [Rat.intCast_natCast] using logUnit44_sound hd hdn hle
  · rename_i hgt
    have hn : 0 < n := by omega
    have hp := logUnit44_sound hn hn2 (by omega : 2 * (2 * d) ≤ 3 * n)
    have hln2 := ln2_44_sound
    have hid : ln ((n : Rat) / (d : Rat)) = ln 2 - ln (((2 * d : Nat) : Rat) / (n : Rat)) := by
      have hr : (n : Rat) / (d : Rat) = (2 : Rat) / (((2 * d : Nat) : Rat) / (n : Rat)) := by
        rw [Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]
        have hn0 : (n : Rat) ≠ 0 := by have := rat_natCast_pos hn; grind
        have hd0 : (d : Rat) ≠ 0 := by have := rat_natCast_pos hd; grind
        have hmul : (n : Rat) * (d : Rat)⁻¹ * ((2 : Rat) * (d : Rat) * (n : Rat)⁻¹) = 2 := by
          calc _ = 2 * ((n : Rat) * (n : Rat)⁻¹) * ((d : Rat) * (d : Rat)⁻¹) := by grind
            _ = 2 * 1 * 1 := by rw [Rat.mul_inv_cancel _ hn0, Rat.mul_inv_cancel _ hd0]
            _ = 2 := by grind
        have hq0 : (2 : Rat) * (d : Rat) * (n : Rat)⁻¹ ≠ 0 := by
          have := rat_mul_pos (rat_mul_pos (by grind : (0 : Rat) < 2) (rat_natCast_pos hd))
            (rat_inv_pos (rat_natCast_pos hn)); grind
        have := congrArg (fun x => x * ((2 : Rat) * (d : Rat) * (n : Rat)⁻¹)⁻¹) hmul
        rw [Rat.mul_assoc ((n : Rat) * (d : Rat)⁻¹), Rat.mul_inv_cancel _ hq0, Rat.mul_one] at this
        exact this
      rw [hr, ln_div (by grind) (rat_div_pos (rat_natCast_pos (by omega)) (rat_natCast_pos hn))]
    rw [hid]
    have h1 := qreal_sub_le_sub hln2.1 hp.2
    have h2 := qreal_sub_le_sub hln2.2 hp.1
    rw [← QReal.ofRat_sub] at h1 h2
    have heq1 : ((((ln2_44.1 : Int) - ((logUnit44 (2 * d) n).2 : Int) : Int) : Rat) / (U44 : Rat)) =
        (ln2_44.1 : Rat) / (U44 : Rat) - ((logUnit44 (2 * d) n).2 : Rat) / (U44 : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast, rat_div_sub_div]
    have heq2 : ((((ln2_44.2 : Int) - ((logUnit44 (2 * d) n).1 : Int) : Int) : Rat) / (U44 : Rat)) =
        (ln2_44.2 : Rat) / (U44 : Rat) - ((logUnit44 (2 * d) n).1 : Rat) / (U44 : Rat) := by
      rw [Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast, rat_div_sub_div]
    exact ⟨by rwa [heq1], by rwa [heq2]⟩

end ReserveLiftLog44

end
