module

public import SubtreeBudgetAtanh

/-!
# `SubtreeBudgetNegLog`: Executable Integer `logUnit` / `negLog` and Soundness

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines the outward-rounded integer routines `logUnit` and `negLog` at grid `S_grid = 2^30`,
scale `U_scale = 2^28`, and proves their exact soundness against `DarbouxLog.ln`.
-/

@[expose] public section

namespace SubtreeBudgetNegLog

open DarbouxLog SubtreeBudgetLog SubtreeBudgetAtanh

def S_grid : Nat := 2 ^ 30
def U_scale : Nat := 2 ^ 28

def logUnit (n d : Nat) : Nat × Nat :=
  let a := n - d
  let b := n + d
  let aa := a * a
  let bb := b * b
  let lo1 := (U_scale * a) / b
  let hi1 := (U_scale * a + b - 1) / b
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
  let hi13 := (hi11 * aa + bb - 1) / bb
  let low := (2 * lo1) / 1 + (2 * lo3) / 3 + (2 * lo5) / 5 + (2 * lo7) / 7 + (2 * lo9) / 9 + (2 * lo11) / 11
  let high := (2 * hi1 + 0) / 1 + (2 * hi3 + 2) / 3 + (2 * hi5 + 4) / 5 + (2 * hi7 + 6) / 7 +
    (2 * hi9 + 8) / 9 + (2 * hi11 + 10) / 11 + hi13
  (low, high)

def ln2Bounds : Nat × Nat := logUnit 2 1

def shiftCount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if S_grid ≤ x then 0 else 1 + shiftCount fuel (2 * x)

def negLog (x : Nat) : Int × Int :=
  let k := shiftCount 31 x
  let p := logUnit (x * 2 ^ k) S_grid
  ((k : Int) * (ln2Bounds.1 : Int) - (p.2 : Int),
   (k : Int) * (ln2Bounds.2 : Int) - (p.1 : Int))

private theorem nat_div_le_rat (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : Rat) ≤ (a : Rat) / (b : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  rw [rat_le_div_iff hb']
  have hle : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have := Rat.natCast_le_natCast.mpr hle
  rwa [Rat.natCast_mul] at this

private theorem rat_le_nat_ceil_div (a b : Nat) (hb : 0 < b) :
    (a : Rat) / (b : Rat) ≤ (((a + b - 1) / b : Nat) : Rat) := by
  have hb' : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  rw [rat_div_le_iff hb']
  have hmod := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm] at hmod
  have hlt := Nat.mod_lt (a + b - 1) hb
  have hle : a ≤ ((a + b - 1) / b) * b := by omega
  have := Rat.natCast_le_natCast.mpr hle
  rwa [Rat.natCast_mul] at this

private theorem rat_mul_div_assoc (x y z : Rat) : (x * y) / z = x * (y / z) := by
  rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]

theorem logUnit_sound {n d : Nat} (hd : 0 < d) (hdn : d ≤ n) (hn2 : n ≤ 2 * d) :
    QReal.ofRat (((logUnit n d).1 : Rat) / (U_scale : Rat)) ≤ ln ((n : Rat) / (d : Rat)) ∧
    ln ((n : Rat) / (d : Rat)) ≤ QReal.ofRat (((logUnit n d).2 : Rat) / (U_scale : Rat)) := by
  let a := n - d
  let b := n + d
  have hb : 0 < b := by omega
  have hbb : 0 < b * b := Nat.mul_pos hb hb
  let y : Rat := (a : Rat) / (b : Rat)
  have hy0 : 0 ≤ y := rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_pos hb)
  have hy1 : y ≤ 1 / 3 := by
    rw [rat_div_le_iff (rat_natCast_pos hb)]
    have hle : 3 * a ≤ b := by omega
    have := Rat.natCast_le_natCast.mpr hle
    rw [Rat.natCast_mul] at this; grind
  have hratio : (n : Rat) / (d : Rat) = (1 + y) / (1 - y) := by
    have ha_rat : (a : Rat) = (n : Rat) - (d : Rat) := by
      have : a + d = n := by omega
      have := congrArg (fun k : Nat => (k : Rat)) this
      rw [Rat.natCast_add] at this; grind
    have hb_rat : (b : Rat) = (n : Rat) + (d : Rat) := by
      show ((n + d : Nat) : Rat) = _; rw [Rat.natCast_add]
    have h1y : 1 + y = (2 * (n : Rat)) / (b : Rat) := by
      rw [show y = (a : Rat) / (b : Rat) from rfl,
          show (1 : Rat) = (b : Rat) / (b : Rat) by
            rw [Rat.div_def, Rat.mul_inv_cancel (b : Rat) (by have := rat_natCast_pos hb; grind)],
          rat_div_add_div]; congr 1; grind
    have h1my : 1 - y = (2 * (d : Rat)) / (b : Rat) := by
      rw [show y = (a : Rat) / (b : Rat) from rfl,
          show (1 : Rat) = (b : Rat) / (b : Rat) by
            rw [Rat.div_def, Rat.mul_inv_cancel (b : Rat) (by have := rat_natCast_pos hb; grind)],
          rat_div_sub_div]; congr 1; grind
    rw [h1y, h1my, rat_div_div_cancel (by have := rat_natCast_pos hb; grind)
      (by have := rat_natCast_pos hd; grind)]
    exact (rat_mul_div_mul_left (by grind : (2 : Rat) ≠ 0) (by have := rat_natCast_pos hd; grind)).symm
  rw [hratio]
  have hlow_rat := atanhPoly_le_ln hy0 hy1
  have hhi_rat := ln_le_atanhPoly_add hy0 hy1
  have hUpos : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hlo0 : (((U_scale * a) / b : Nat) : Rat) ≤ (U_scale : Rat) * y := by
    have := nat_div_le_rat (U_scale * a) b hb
    rwa [Rat.natCast_mul, rat_mul_div_assoc] at this
  have hhi0 : (U_scale : Rat) * y ≤ (((U_scale * a + b - 1) / b : Nat) : Rat) := by
    have := rat_le_nat_ceil_div (U_scale * a) b hb
    rwa [Rat.natCast_mul, rat_mul_div_assoc] at this
  have hinv2 : ((b : Rat) * (b : Rat))⁻¹ = (b : Rat)⁻¹ * (b : Rat)⁻¹ := by
    have hb0 : (b : Rat) ≠ 0 := by have := rat_natCast_pos hb; grind
    have hbb0 : (b : Rat) * (b : Rat) ≠ 0 := by
      have := rat_mul_pos (rat_natCast_pos hb) (rat_natCast_pos hb); grind
    have hmul : ((b : Rat) * (b : Rat)) * ((b : Rat)⁻¹ * (b : Rat)⁻¹) = 1 := by
      calc ((b : Rat) * (b : Rat)) * ((b : Rat)⁻¹ * (b : Rat)⁻¹)
          = ((b : Rat) * (b : Rat)⁻¹) * ((b : Rat) * (b : Rat)⁻¹) := by grind
        _ = 1 * 1 := by rw [Rat.mul_inv_cancel (b : Rat) hb0]
        _ = 1 := by grind
    have h1 := congrArg (fun x => ((b : Rat) * (b : Rat))⁻¹ * x) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hbb0, Rat.one_mul, Rat.mul_one] at h1
    exact h1.symm
  have hstep_lo : ∀ (lo k : Nat), (lo : Rat) ≤ (U_scale : Rat) * y ^ k →
      (((lo * (a * a)) / (b * b) : Nat) : Rat) ≤ (U_scale : Rat) * y ^ (k + 2) := by
    intro lo k hlo
    have h1 := nat_div_le_rat (lo * (a * a)) (b * b) hbb
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at h1
    have hy2 : ((a : Rat) * (a : Rat)) / ((b : Rat) * (b : Rat)) = y ^ 2 := by
      show ((a : Rat) * (a : Rat)) * ((b : Rat) * (b : Rat))⁻¹ = ((a : Rat) * (b : Rat)⁻¹) ^ 2
      rw [hinv2]; grind
    have h2 : ((lo : Rat) * ((a : Rat) * (a : Rat))) / ((b : Rat) * (b : Rat)) = (lo : Rat) * y ^ 2 := by
      rw [rat_mul_div_assoc, hy2]
    rw [h2] at h1
    have h3 := rat_mul_le_mul_of_nonneg_right hlo (rat_pow_nonneg hy0 2)
    have h4 : (U_scale : Rat) * y ^ k * y ^ 2 = (U_scale : Rat) * y ^ (k + 2) := by
      rw [Rat.pow_succ, Rat.pow_succ]; grind
    grind
  have hstep_hi : ∀ (hi k : Nat), (U_scale : Rat) * y ^ k ≤ (hi : Rat) →
      (U_scale : Rat) * y ^ (k + 2) ≤ (((hi * (a * a) + b * b - 1) / (b * b) : Nat) : Rat) := by
    intro hi k hhi
    have h1 := rat_le_nat_ceil_div (hi * (a * a)) (b * b) hbb
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul] at h1
    have hy2 : ((a : Rat) * (a : Rat)) / ((b : Rat) * (b : Rat)) = y ^ 2 := by
      show ((a : Rat) * (a : Rat)) * ((b : Rat) * (b : Rat))⁻¹ = ((a : Rat) * (b : Rat)⁻¹) ^ 2
      rw [hinv2]; grind
    have h2 : ((hi : Rat) * ((a : Rat) * (a : Rat))) / ((b : Rat) * (b : Rat)) = (hi : Rat) * y ^ 2 := by
      rw [rat_mul_div_assoc, hy2]
    rw [h2] at h1
    have h3 := rat_mul_le_mul_of_nonneg_right hhi (rat_pow_nonneg hy0 2)
    have h4 : (U_scale : Rat) * y ^ k * y ^ 2 = (U_scale : Rat) * y ^ (k + 2) := by
      rw [Rat.pow_succ, Rat.pow_succ]; grind
    grind
  have hterm_lo : ∀ (lo j k : Nat), 0 < j → (lo : Rat) ≤ (U_scale : Rat) * y ^ k →
      (((2 * lo) / j : Nat) : Rat) ≤ (U_scale : Rat) * (2 * (y ^ k / (j : Rat))) := by
    intro lo j k hj hlo
    have h1 := nat_div_le_rat (2 * lo) j hj
    rw [Rat.natCast_mul] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left hlo (by grind : (0 : Rat) ≤ 2)
    have h3 := rat_div_le_div_of_pos_right h2 (rat_natCast_pos hj)
    have h4 : (2 : Rat) * ((U_scale : Rat) * y ^ k) / (j : Rat) =
        (U_scale : Rat) * (2 * (y ^ k / (j : Rat))) := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  have hterm_hi : ∀ (hi j k : Nat), 0 < j → (U_scale : Rat) * y ^ k ≤ (hi : Rat) →
      (U_scale : Rat) * (2 * (y ^ k / (j : Rat))) ≤ (((2 * hi + j - 1) / j : Nat) : Rat) := by
    intro hi j k hj hhi
    have h1 := rat_le_nat_ceil_div (2 * hi) j hj
    rw [Rat.natCast_mul] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_left hhi (by grind : (0 : Rat) ≤ 2)
    have h3 := rat_div_le_div_of_pos_right h2 (rat_natCast_pos hj)
    have h4 : (2 : Rat) * ((U_scale : Rat) * y ^ k) / (j : Rat) =
        (U_scale : Rat) * (2 * (y ^ k / (j : Rat))) := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  let lo1 := (U_scale * a) / b
  let hi1 := (U_scale * a + b - 1) / b
  let lo3 := (lo1 * (a * a)) / (b * b)
  let hi3 := (hi1 * (a * a) + b * b - 1) / (b * b)
  let lo5 := (lo3 * (a * a)) / (b * b)
  let hi5 := (hi3 * (a * a) + b * b - 1) / (b * b)
  let lo7 := (lo5 * (a * a)) / (b * b)
  let hi7 := (hi5 * (a * a) + b * b - 1) / (b * b)
  let lo9 := (lo7 * (a * a)) / (b * b)
  let hi9 := (hi7 * (a * a) + b * b - 1) / (b * b)
  let lo11 := (lo9 * (a * a)) / (b * b)
  let hi11 := (hi9 * (a * a) + b * b - 1) / (b * b)
  let hi13 := (hi11 * (a * a) + b * b - 1) / (b * b)
  have hlog1 : (logUnit n d).1 =
      (2 * lo1) / 1 + (2 * lo3) / 3 + (2 * lo5) / 5 + (2 * lo7) / 7 + (2 * lo9) / 9 + (2 * lo11) / 11 := rfl
  have hlog2 : (logUnit n d).2 =
      (2 * hi1 + 0) / 1 + (2 * hi3 + 2) / 3 + (2 * hi5 + 4) / 5 + (2 * hi7 + 6) / 7 +
      (2 * hi9 + 8) / 9 + (2 * hi11 + 10) / 11 + hi13 := rfl
  have hl1 : (lo1 : Rat) ≤ (U_scale : Rat) * y ^ 1 := by simpa using hlo0
  have hh1 : (U_scale : Rat) * y ^ 1 ≤ (hi1 : Rat) := by simpa using hhi0
  have hl3 := hstep_lo lo1 1 hl1; have hh3 := hstep_hi hi1 1 hh1
  have hl5 := hstep_lo lo3 3 hl3; have hh5 := hstep_hi hi3 3 hh3
  have hl7 := hstep_lo lo5 5 hl5; have hh7 := hstep_hi hi5 5 hh5
  have hl9 := hstep_lo lo7 7 hl7; have hh9 := hstep_hi hi7 7 hh7
  have hl11 := hstep_lo lo9 9 hl9; have hh11 := hstep_hi hi9 9 hh9
  have hh13 := hstep_hi hi11 11 hh11
  have t1l := hterm_lo lo1 1 1 (by decide) hl1; have t3l := hterm_lo lo3 3 3 (by decide) hl3
  have t5l := hterm_lo lo5 5 5 (by decide) hl5; have t7l := hterm_lo lo7 7 7 (by decide) hl7
  have t9l := hterm_lo lo9 9 9 (by decide) hl9; have t11l := hterm_lo lo11 11 11 (by decide) hl11
  have t1h := hterm_hi hi1 1 1 (by decide) hh1; have t3h := hterm_hi hi3 3 3 (by decide) hh3
  have t5h := hterm_hi hi5 5 5 (by decide) hh5; have t7h := hterm_hi hi7 7 7 (by decide) hh7
  have t9h := hterm_hi hi9 9 9 (by decide) hh9; have t11h := hterm_hi hi11 11 11 (by decide) hh11
  have hsum_lo : ∀ (a1 a3 a5 a7 a9 a11 b1 b3 b5 b7 b9 b11 : Rat),
      a1 ≤ b1 → a3 ≤ b3 → a5 ≤ b5 → a7 ≤ b7 → a9 ≤ b9 → a11 ≤ b11 →
      a1 + a3 + a5 + a7 + a9 + a11 ≤ b1 + b3 + b5 + b7 + b9 + b11 := by intros; grind
  have hsum_hi : ∀ (a1 a3 a5 a7 a9 a11 a13 b1 b3 b5 b7 b9 b11 b13 : Rat),
      a1 ≤ b1 → a3 ≤ b3 → a5 ≤ b5 → a7 ≤ b7 → a9 ≤ b9 → a11 ≤ b11 → a13 ≤ b13 →
      a1 + a3 + a5 + a7 + a9 + a11 + a13 ≤ b1 + b3 + b5 + b7 + b9 + b11 + b13 := by intros; grind
  constructor
  · refine QReal.le_trans ?_ hlow_rat
    refine QReal.ofRat_le_ofRat.mpr ?_
    rw [hlog1, rat_div_le_iff hUpos]; simp only [Rat.natCast_add]
    have hrhs : atanhPoly y * (U_scale : Rat) =
        (U_scale : Rat) * (2 * (y ^ 1 / ((1 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 3 / ((3 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 5 / ((5 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 7 / ((7 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 9 / ((9 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 11 / ((11 : Nat) : Rat))) := by
      unfold atanhPoly; simp only [Rat.pow_one]; grind
    rw [hrhs]
    exact hsum_lo _ _ _ _ _ _ _ _ _ _ _ _ t1l t3l t5l t7l t9l t11l
  · refine QReal.le_trans hhi_rat ?_
    refine QReal.ofRat_le_ofRat.mpr ?_
    rw [hlog2, rat_le_div_iff hUpos]
    have hs1 : 2 * hi1 + 0 = 2 * hi1 + 1 - 1 := by omega
    have hs3 : 2 * hi3 + 2 = 2 * hi3 + 3 - 1 := by omega
    have hs5 : 2 * hi5 + 4 = 2 * hi5 + 5 - 1 := by omega
    have hs7 : 2 * hi7 + 6 = 2 * hi7 + 7 - 1 := by omega
    have hs9 : 2 * hi9 + 8 = 2 * hi9 + 9 - 1 := by omega
    have hs11 : 2 * hi11 + 10 = 2 * hi11 + 11 - 1 := by omega
    rw [hs1, hs3, hs5, hs7, hs9, hs11]
    simp only [Rat.natCast_add]
    have hlhs : (atanhPoly y + y ^ 13) * (U_scale : Rat) =
        (U_scale : Rat) * (2 * (y ^ 1 / ((1 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 3 / ((3 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 5 / ((5 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 7 / ((7 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 9 / ((9 : Nat) : Rat))) +
        (U_scale : Rat) * (2 * (y ^ 11 / ((11 : Nat) : Rat))) +
        (U_scale : Rat) * y ^ 13 := by
      unfold atanhPoly; simp only [Rat.pow_one]; grind
    rw [hlhs]
    exact hsum_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1h t3h t5h t7h t9h t11h hh13

theorem shiftCount_spec {x : Nat} (hx0 : 0 < x) (hx1 : x ≤ S_grid) :
    S_grid ≤ x * 2 ^ shiftCount 31 x ∧ x * 2 ^ shiftCount 31 x ≤ 2 * S_grid := by
  suffices ∀ fuel x, 0 < x → x ≤ 2 * S_grid → S_grid ≤ x * 2 ^ fuel →
      S_grid ≤ x * 2 ^ shiftCount fuel x ∧ x * 2 ^ shiftCount fuel x ≤ 2 * S_grid by
    refine this 31 x hx0 (by omega) ?_
    have h1 : S_grid ≤ 1 * 2 ^ 31 := by decide
    have h2 := Nat.mul_le_mul_right (2 ^ 31) hx0
    exact Nat.le_trans h1 h2
  intro fuel
  induction fuel with
  | zero =>
    intro x _ hx2 hge; simp only [shiftCount, Nat.pow_zero, Nat.mul_one] at *; omega
  | succ f ih =>
    intro x hx0 hx2 hge
    unfold shiftCount
    split
    · simp only [Nat.pow_zero, Nat.mul_one]; omega
    · rename_i hlt
      have hge' : S_grid ≤ (2 * x) * 2 ^ f := by
        have : (2 * x) * 2 ^ f = x * 2 ^ (f + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm 2 x, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ f)]
        omega
      have ⟨ha, hb⟩ := ih (2 * x) (by omega) (by omega) hge'
      have heq : x * 2 ^ (1 + shiftCount f (2 * x)) = (2 * x) * 2 ^ shiftCount f (2 * x) := by
        rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm 2 x, Nat.mul_assoc]
      omega

theorem negLog_sound {x : Nat} (hx0 : 0 < x) (hx1 : x ≤ S_grid) :
    QReal.ofRat (((negLog x).1 : Rat) / (U_scale : Rat)) ≤ -ln ((x : Rat) / (S_grid : Rat)) ∧
    -ln ((x : Rat) / (S_grid : Rat)) ≤ QReal.ofRat (((negLog x).2 : Rat) / (U_scale : Rat)) := by
  let k := shiftCount 31 x
  have ⟨hs1, hs2⟩ := shiftCount_spec hx0 hx1
  have hSpos : 0 < S_grid := by decide
  have hUpos : (0 : Rat) < (U_scale : Rat) := rat_natCast_pos (by decide)
  have hp := logUnit_sound hSpos hs1 hs2
  have hln2 := logUnit_sound (n := 2) (d := 1) (by decide) (by decide) (by decide)
  rw [show ((2 : Nat) : Rat) / ((1 : Nat) : Rat) = 2 by grind] at hln2
  have hident : -ln ((x : Rat) / (S_grid : Rat)) =
      (k : Rat) • ln 2 - ln (((x * 2 ^ k : Nat) : Rat) / (S_grid : Rat)) := by
    have hx_pos : (0 : Rat) < (x : Rat) := rat_natCast_pos hx0
    have hSr : (0 : Rat) < (S_grid : Rat) := rat_natCast_pos hSpos
    have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have hrat : ((x * 2 ^ k : Nat) : Rat) / (S_grid : Rat) =
        ((x : Rat) / (S_grid : Rat)) * ((2 : Rat) ^ k) := by
      rw [Rat.natCast_mul, Rat.natCast_pow, Rat.div_def, Rat.div_def]; grind
    rw [hrat, ln_mul (rat_div_pos hx_pos hSr) (rat_pow_pos (by grind : (0 : Rat) < 2) k),
        ln_pow (by grind) k]
    simp only [QReal.sub_eq_add_neg, QReal.neg_add]
    rw [QReal.add_comm (-ln ((x : Rat) / (S_grid : Rat))), ← QReal.add_assoc,
        QReal.add_neg_cancel, QReal.zero_add]
  rw [hident]
  have hk_nonneg : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
  have hk1 := QReal.smul_le_smul_of_nonneg hk_nonneg hln2.1
  have hk2 := QReal.smul_le_smul_of_nonneg hk_nonneg hln2.2
  rw [← qreal_ofRat_mul] at hk1 hk2
  have hneg1 := qreal_neg_le_neg hp.2
  have hneg2 := qreal_neg_le_neg hp.1
  have h1 := QReal.add_le_add hk1 hneg1
  have h2 := QReal.add_le_add hk2 hneg2
  rw [← QReal.ofRat_neg, ← QReal.ofRat_add] at h1 h2
  have heq1 : (((negLog x).1 : Rat) / (U_scale : Rat)) =
      (k : Rat) * ((ln2Bounds.1 : Rat) / (U_scale : Rat)) + -(((logUnit (x * 2 ^ k) S_grid).2 : Rat) / (U_scale : Rat)) := by
    unfold negLog; dsimp only [k]; rw [Rat.intCast_sub, Rat.intCast_mul]
    simp only [Rat.intCast_natCast, Rat.div_def]; grind
  have heq2 : (((negLog x).2 : Rat) / (U_scale : Rat)) =
      (k : Rat) * ((ln2Bounds.2 : Rat) / (U_scale : Rat)) + -(((logUnit (x * 2 ^ k) S_grid).1 : Rat) / (U_scale : Rat)) := by
    unfold negLog; dsimp only [k]; rw [Rat.intCast_sub, Rat.intCast_mul]
    simp only [Rat.intCast_natCast, Rat.div_def]; grind
  exact ⟨by rwa [heq1], by rwa [heq2]⟩

end SubtreeBudgetNegLog

end
