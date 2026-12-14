module

public import PolarSweepTreeEnt

/-!
# `PolarSweepTreeTail`: Dyadic Tail Bit-Length & Tail Score Function

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms).
Defines `tailBitLen` and `scoreTail` and proves their exact bounds, monotonicity, doubling,
and squaring inequalities for `PolarSweepTreeScore`.
-/

@[expose] public section

namespace PolarSweepTreeTail

open DarbouxLog SubtreeBudgetLog PolarSweepTreeVar PolarSweepTreeQ PolarSweepTreeEnt

def tailBitLen (a : Rat) : Nat :=
  if a ≤ 0 then 0 else Nat.log2 (a.den / a.num.toNat)

theorem rat_natCast_pow_two (k : Nat) : ((2 ^ k : Nat) : Rat) = (2 : Rat) ^ k := by
  induction k with | zero => rfl | succ n ih => rw [Nat.pow_succ, Rat.natCast_mul, Rat.pow_succ, ih]; rfl

theorem tailBitLen_spec {a : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((2 ^ tailBitLen a : Nat) : Rat) * a ≤ 1 ∧ 1 < ((2 ^ (tailBitLen a + 1) : Nat) : Rat) * a := by
  have hna : ¬(a ≤ 0) := by grind
  unfold tailBitLen; simp only [hna, ↓reduceIte]
  have hnum_pos : (0 : Int) < a.num := by
    rw [Rat.lt_iff] at ha0; simp only [Rat.den_ofNat, Rat.num_ofNat, Int.zero_mul] at ha0; omega
  have hnum_le : a.num ≤ (a.den : Int) := by
    rw [Rat.le_iff] at ha1; simp only [Rat.den_ofNat, Rat.num_ofNat, Int.one_mul] at ha1; omega
  have hn_pos : 0 < a.num.toNat := by omega
  have hn_le : a.num.toNat ≤ a.den := by omega
  have hq_pos : 0 < a.den / a.num.toNat := Nat.div_pos hn_le hn_pos
  let q := a.den / a.num.toNat; let k := Nat.log2 q
  change ((2 ^ k : Nat) : Rat) * a ≤ 1 ∧ 1 < ((2 ^ (k + 1) : Nat) : Rat) * a
  have hlo : 2 ^ k ≤ q := Nat.log2_self_le (by omega)
  have hhi : q < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
  have hdiv_lo : q * a.num.toNat ≤ a.den := Nat.div_mul_le_self a.den a.num.toNat
  have hdiv_hi : a.den < (q + 1) * a.num.toNat := by
    have h1 := Nat.div_add_mod a.den a.num.toNat; have h2 := Nat.mod_lt a.den hn_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a.num.toNat q] at *; omega
  have h1 : 2 ^ k * a.num.toNat ≤ a.den := Nat.le_trans (Nat.mul_le_mul_right _ hlo) hdiv_lo
  have h2 : a.den < 2 ^ (k + 1) * a.num.toNat := Nat.lt_of_lt_of_le hdiv_hi (Nat.mul_le_mul_right _ (by omega))
  have ha_eq : a = ((a.num.toNat : Nat) : Rat) / (a.den : Rat) := by
    conv => lhs; rw [rat_eq_num_div_den a]
    congr 1; rw [show a.num = ((a.num.toNat : Nat) : Int) by omega]; rfl
  have hd_pos : (0 : Rat) < (a.den : Rat) := rat_natCast_pos (Nat.pos_of_ne_zero a.den_nz)
  rw [ha_eq]; simp only [show ∀ c : Rat, c * (((a.num.toNat : Nat) : Rat) / (a.den : Rat)) = (c * ((a.num.toNat : Nat) : Rat)) / (a.den : Rat) from
    fun c => by rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]]
  constructor
  · rw [rat_div_le_iff hd_pos, Rat.one_mul, ← Rat.natCast_mul]; exact Rat.natCast_le_natCast.mpr h1
  · have hlt : (a.den : Rat) < ((2 ^ (k + 1) * a.num.toNat : Nat) : Rat) := Rat.natCast_lt_natCast.mpr h2
    rw [Rat.natCast_mul] at hlt
    have := Rat.mul_lt_mul_of_pos_right hlt (rat_inv_pos hd_pos)
    rwa [Rat.mul_inv_cancel _ (by grind), ← Rat.div_def] at this

theorem tailBitLen_anti {a' a : Rat} (h0 : 0 < a') (hle : a' ≤ a) (h1 : a ≤ 1) :
    tailBitLen a ≤ tailBitLen a' :=
  Classical.byContradiction fun hlt => by
    have hpow : ((2 ^ (tailBitLen a' + 1) : Nat) : Rat) ≤ ((2 ^ tailBitLen a : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have ⟨ha_le, _⟩ := tailBitLen_spec (by grind) h1
    have ⟨_, ha'_gt⟩ := tailBitLen_spec h0 (by grind)
    have hm1 := rat_mul_le_mul_of_nonneg_right hpow (by grind : 0 ≤ a')
    have hm2 := Rat.mul_le_mul_of_nonneg_left hle (rat_natCast_nonneg (2 ^ tailBitLen a))
    grind

theorem tailBitLen_double {a a' : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha'0 : 0 < a') (ha'le : a' ≤ 2 * a) (ha'1 : a' ≤ 1) :
    tailBitLen a - 1 ≤ tailBitLen a' :=
  Classical.byContradiction fun hlt => by
    have hpow : ((2 ^ (tailBitLen a' + 2) : Nat) : Rat) ≤ ((2 ^ tailBitLen a : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have ⟨ha_le, _⟩ := tailBitLen_spec ha0 ha1; have ⟨_, ha'_gt⟩ := tailBitLen_spec ha'0 ha'1
    have h2 : ((2 ^ (tailBitLen a' + 2) : Nat) : Rat) = 2 * ((2 ^ (tailBitLen a' + 1) : Nat) : Rat) := by
      rw [Nat.pow_succ, Rat.natCast_mul]; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left ha'le (rat_natCast_nonneg (2 ^ (tailBitLen a' + 1)))
    have hm2 := rat_mul_le_mul_of_nonneg_right hpow (by grind : 0 ≤ a)
    have hmul_eq : ((2 ^ (tailBitLen a' + 1) : Nat) : Rat) * (2 * a) = ((2 ^ (tailBitLen a' + 2) : Nat) : Rat) * a := by
      rw [h2]; grind
    grind

theorem tailBitLen_sq {a : Rat} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    2 * tailBitLen a ≤ tailBitLen (a * a) :=
  Classical.byContradiction fun hlt => by
    have hpow : ((2 ^ (tailBitLen (a * a) + 1) : Nat) : Rat) ≤ ((2 ^ (2 * tailBitLen a) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have ha2_0 : 0 < a * a := rat_mul_pos ha0 ha0
    have ha2_1 : a * a ≤ 1 := by have := rat_mul_le_mul_of_nonneg_right ha1 (by grind : 0 ≤ a); grind
    have ⟨ha_le, _⟩ := tailBitLen_spec ha0 ha1; have ⟨_, ha2_gt⟩ := tailBitLen_spec ha2_0 ha2_1
    have hsq : ((2 ^ (2 * tailBitLen a) : Nat) : Rat) * (a * a) =
        (((2 ^ tailBitLen a : Nat) : Rat) * a) * (((2 ^ tailBitLen a : Nat) : Rat) * a) := by
      rw [show 2 * tailBitLen a = tailBitLen a + tailBitLen a by omega, Nat.pow_add, Rat.natCast_mul]; grind
    have hsq1 : (((2 ^ tailBitLen a : Nat) : Rat) * a) * (((2 ^ tailBitLen a : Nat) : Rat) * a) ≤ 1 := by
      have hnn := rat_mul_nonneg (rat_natCast_nonneg (2 ^ tailBitLen a)) (by grind : 0 ≤ a)
      have := rat_mul_le_mul_of_nonneg_right ha_le hnn; grind
    have hm := rat_mul_le_mul_of_nonneg_right hpow (by grind : 0 ≤ a * a); grind

theorem tailBitLen_ge_five {a : Rat} (ha0 : 0 < a) (ha : a < 1 / 32) : 5 ≤ tailBitLen a :=
  Classical.byContradiction fun hlt => by
    have hpow : ((2 ^ (tailBitLen a + 1) : Nat) : Rat) ≤ 32 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : tailBitLen a + 1 ≤ 5))
      simpa using this
    have ⟨_, hgt⟩ := tailBitLen_spec ha0 (by grind)
    have := rat_mul_le_mul_of_nonneg_right hpow (by grind : 0 ≤ a); grind

theorem tailBitLen_lt_h {h : Nat} {a : Rat} (ha : 1 / ((2 ^ h : Nat) : Rat) < a) (ha1 : a ≤ 1) :
    tailBitLen a < h :=
  Classical.byContradiction fun hge => by
    have hpow : ((2 ^ h : Nat) : Rat) ≤ ((2 ^ tailBitLen a : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    have h2h : (0 : Rat) < ((2 ^ h : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
    have ha0 : 0 < a := by have := rat_div_pos (by grind : (0 : Rat) < 1) h2h; grind
    have ⟨hle, _⟩ := tailBitLen_spec ha0 ha1
    have hm1 := Rat.mul_lt_mul_of_pos_left ha h2h
    rw [show ((2 ^ h : Nat) : Rat) * (1 / ((2 ^ h : Nat) : Rat)) = 1 by
      rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (by grind)]] at hm1
    have hm2 := rat_mul_le_mul_of_nonneg_right hpow (by grind : 0 ≤ a); grind

def scoreTail (h : Nat) (a : Rat) : QReal :=
  if a ≤ 0 then ln ((2 * h : Nat) : Rat) - ln 2
  else ln ((min (2 * h) (max 2 (tailBitLen a)) : Nat) : Rat) - ln 2

theorem scoreTail_bounds {m h : Nat} (hh4 : 4 ≤ h) (hhm : h ≤ 2 ^ (m + 1)) (a : Rat) :
    0 ≤ scoreTail h a ∧ scoreTail h a ≤ ((m + 1 : Nat) : Rat) • ln 2 := by
  have htop : ln ((2 * h : Nat) : Rat) - ln 2 ≤ ((m + 1 : Nat) : Rat) • ln 2 := by
    rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl, ln_mul (by grind) (rat_natCast_pos (by omega)),
        QReal.sub_eq_add_neg, QReal.add_comm (ln 2), QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero]
    have hle := ln_mono (rat_natCast_pos (by omega)) (Rat.natCast_le_natCast.mpr hhm)
    rwa [rat_natCast_pow_two, ln_pow (by grind) (m + 1)] at hle
  unfold scoreTail; split
  · exact ⟨qreal_sub_nonneg_iff.mpr (ln_mono (by grind) (Rat.natCast_le_natCast.mpr (by omega : 2 ≤ 2 * h))), htop⟩
  · have hge2 : 2 ≤ min (2 * h) (max 2 (tailBitLen a)) := by omega
    have hle2h : min (2 * h) (max 2 (tailBitLen a)) ≤ 2 * h := Nat.min_le_left _ _
    exact ⟨qreal_sub_nonneg_iff.mpr (ln_mono (by grind) (Rat.natCast_le_natCast.mpr hge2)),
      QReal.le_trans (qreal_sub_le_sub (ln_mono (rat_natCast_pos (by omega)) (Rat.natCast_le_natCast.mpr hle2h)) (QReal.le_refl _)) htop⟩

theorem scoreTail_anti {h : Nat} (hh4 : 4 ≤ h) {a' a : Rat} (_h0 : 0 ≤ a') (hle : a' ≤ a) (h1 : a ≤ 1) :
    scoreTail h a ≤ scoreTail h a' := by
  unfold scoreTail; by_cases ha' : a' ≤ 0
  · simp only [ha', ↓reduceIte]; split
    · exact QReal.le_refl _
    · have hge : 2 ≤ min (2 * h) (max 2 (tailBitLen a)) := by omega
      exact qreal_sub_le_sub (ln_mono (rat_natCast_pos (by omega)) (Rat.natCast_le_natCast.mpr (Nat.min_le_left _ _))) (QReal.le_refl _)
  · have hna : ¬(a ≤ 0) := by grind
    simp only [ha', hna, ↓reduceIte]
    have hk := tailBitLen_anti (by grind) hle h1
    have hm : min (2 * h) (max 2 (tailBitLen a)) ≤ min (2 * h) (max 2 (tailBitLen a')) := by omega
    have hpos : 0 < min (2 * h) (max 2 (tailBitLen a)) := by omega
    exact qreal_sub_le_sub (ln_mono (rat_natCast_pos hpos) (Rat.natCast_le_natCast.mpr hm)) (QReal.le_refl _)

theorem scoreTail_double {h : Nat} (hh4 : 4 ≤ h) {a a' : Rat}
    (ha0 : 0 ≤ a) (ha : a < 1 / 32) (ha'0 : 0 ≤ a') (ha'le : a' ≤ 2 * a) (ha'1 : a' ≤ 1) :
    scoreTail h a - ln (5 / 4) ≤ scoreTail h a' := by
  have hln54 : (0 : QReal) ≤ ln (5 / 4) := ln_nonneg (by grind)
  by_cases ha'z : a' ≤ 0
  · have h1 := scoreTail_anti hh4 ha'0 (by grind : a' ≤ a) (by grind)
    have h2 := QReal.add_le_add (QReal.le_refl (scoreTail h a)) (qreal_neg_le_neg hln54)
    rw [qreal_neg_zero, QReal.add_zero] at h2
    exact QReal.le_trans h2 h1
  · have haz : ¬(a ≤ 0) := by grind
    have hk5 : 5 ≤ tailBitLen a := tailBitLen_ge_five (by grind) ha
    have hk' : tailBitLen a - 1 ≤ tailBitLen a' := tailBitLen_double (by grind) (by grind) (by grind) ha'le ha'1
    unfold scoreTail; simp only [haz, ha'z, ↓reduceIte]
    let M := min (2 * h) (max 2 (tailBitLen a)); let M' := min (2 * h) (max 2 (tailBitLen a'))
    change ln (M : Rat) - ln 2 - ln (5 / 4) ≤ ln (M' : Rat) - ln 2
    have hM'4 : 4 ≤ M' := by dsimp only [M']; omega
    have hMle : M ≤ M' + 1 := by dsimp only [M, M']; omega
    have hrat : (M : Rat) ≤ (5 / 4 : Rat) * (M' : Rat) := by
      have h1 : (M : Rat) ≤ (M' : Rat) + 1 := by have := Rat.natCast_le_natCast.mpr hMle; simpa [Rat.natCast_add] using this
      have h4 : (4 : Rat) ≤ (M' : Rat) := Rat.natCast_le_natCast.mpr hM'4
      grind
    have hln := ln_mono (rat_natCast_pos (by dsimp only [M]; omega)) hrat
    rw [ln_mul (by grind) (rat_natCast_pos (by omega))] at hln
    have hsub := qreal_sub_le_sub hln (QReal.le_refl (ln 2 + ln (5 / 4)))
    have hrew1 : ln (M : Rat) - (ln 2 + ln (5 / 4)) = (ln (M : Rat) - ln 2) - ln (5 / 4) := by
      simp only [QReal.sub_eq_add_neg, QReal.neg_add]; ac_rfl
    have hrew2 : (ln (5 / 4) + ln (M' : Rat)) - (ln 2 + ln (5 / 4)) = ln (M' : Rat) - ln 2 := by
      simp only [QReal.sub_eq_add_neg, QReal.neg_add]
      have : (ln (5 / 4) + ln (M' : Rat)) + (-ln 2 + -ln (5 / 4)) = (ln (M' : Rat) + -ln 2) + (ln (5 / 4) + -ln (5 / 4)) := by ac_rfl
      rw [this, QReal.add_neg_cancel, QReal.add_zero]
    rwa [hrew1, hrew2] at hsub

theorem scoreTail_sq {h : Nat} (hh4 : 4 ≤ h) {a : Rat}
    (ha_lo : 1 / ((2 ^ h : Nat) : Rat) < a) (ha_hi : a < 1 / 32) :
    scoreTail h a + ln 2 ≤ scoreTail h (a * a) := by
  have ha0 : 0 < a := by have := rat_div_pos (by grind : (0 : Rat) < 1) (rat_natCast_pos (Nat.pow_pos (by decide : 0 < 2) (n := h))); grind
  have ha2_0 : 0 < a * a := rat_mul_pos ha0 ha0
  have hk5 : 5 ≤ tailBitLen a := tailBitLen_ge_five ha0 ha_hi
  have hkh : tailBitLen a < h := tailBitLen_lt_h ha_lo (by grind)
  have hksq : 2 * tailBitLen a ≤ tailBitLen (a * a) := tailBitLen_sq ha0 (by grind)
  unfold scoreTail; simp only [show ¬(a ≤ 0) by grind, show ¬(a * a ≤ 0) by grind, ↓reduceIte]
  have hM : min (2 * h) (max 2 (tailBitLen a)) = tailBitLen a := by omega
  have hM' : 2 * tailBitLen a ≤ min (2 * h) (max 2 (tailBitLen (a * a))) := by omega
  rw [hM]
  have hln := ln_mono (rat_natCast_pos (by omega : 0 < 2 * tailBitLen a)) (Rat.natCast_le_natCast.mpr hM')
  rw [Rat.natCast_mul, show ((2 : Nat) : Rat) = 2 from rfl, ln_mul (by grind) (rat_natCast_pos (by omega))] at hln
  have hsub := qreal_sub_le_sub hln (QReal.le_refl (ln 2))
  have hrew : (ln 2 + ln (tailBitLen a : Rat)) - ln 2 = (ln (tailBitLen a : Rat) - ln 2) + ln 2 := by
    simp only [QReal.sub_eq_add_neg]; ac_rfl
  rwa [hrew] at hsub

end PolarSweepTreeTail

end
