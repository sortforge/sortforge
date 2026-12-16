module

public import PolarSweepBern
public import ReserveLiftHoeffding

/-!
# `ReserveLiftOpeningProb`: Rational Ceiling & Exact Bernoulli McDiarmid Inequality

Pure core Lean 4.35.0. Built on `ReserveLiftHoeffding`:
1. `ratCeilNat` and `ratCeilNat_le_iff`.
2. `bernExpect_mgf_bound_exact` and `bern_mcdiarmid` (`ln Pr[f ≥ μ + s] ≤ -2 s² / n`).
-/

@[expose] public section

namespace ReserveLiftOpeningProb

open DarbouxLog SubtreeBudgetLog SubtreeBudgetComb SubtreeBudgetWords
open PolarSweepConc PolarSweepBern ReserveLiftOpenMean ReserveLiftHoeffding

/-! ### Section 1: Exact Rational Ceiling Helper -/

def ratCeilNat (q : Rat) : Nat :=
  let f := ratFloorNat q
  if (f : Rat) = q then f else f + 1

theorem ratCeilNat_spec {q : Rat} (hq : 0 ≤ q) :
    q ≤ (ratCeilNat q : Rat) ∧ (ratCeilNat q : Rat) < q + 1 := by
  have ⟨h1, h2⟩ := ratFloorNat_spec hq
  unfold ratCeilNat; dsimp only
  split
  · rename_i heq; rw [heq]; exact ⟨Rat.le_refl, by grind⟩
  · rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]; exact ⟨by grind, by grind⟩

theorem ratCeilNat_le_iff {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    ratCeilNat q ≤ n ↔ q ≤ (n : Rat) := by
  have ⟨h1, h2⟩ := ratCeilNat_spec hq
  constructor
  · intro h; exact Rat.le_trans h1 (Rat.natCast_le_natCast.mpr h)
  · intro h
    by_cases hlt : n < ratCeilNat q
    · exfalso; have h3 := Rat.natCast_le_natCast.mpr (show n + 1 ≤ ratCeilNat q by omega)
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl] at h3; grind
    · omega

/-! ### Section 2: Exact Bernoulli MGF & McDiarmid Tail Bounds -/

def flipBit {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !x i else x j

private theorem bern_mgf_step_ordered {p r lam μ0 μ1 M0 M1 : Rat} {B : QReal}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r) (hlam : ln r ≤ QReal.ofRat lam)
    (hM0 : 0 < M0) (hM1 : 0 < M1) (hμ0 : μ0 ≤ μ1) (hμ1 : μ1 - μ0 ≤ 1)
    (h0 : ln M0 ≤ μ0 • ln r + B) (h1 : ln M1 ≤ μ1 • ln r + B) :
    ln ((1 - p) * M0 + p * M1) ≤ ((1 - p) * μ0 + p * μ1) • ln r + B + QReal.ofRat (lam ^ 2 / 8) := by
  let a := μ1 - μ0; let w1 := 1 - a + a * r
  have ha0 : 0 ≤ a := by dsimp only [a]; grind
  have ha1 : a ≤ 1 := hμ1
  have hw1 : 0 < w1 := by have := rat_mul_nonneg ha0 (by grind : 0 ≤ r - 1); dsimp only [w1]; grind
  have hq1 : ln (M1 / w1) ≤ μ0 • ln r + B := by
    have hconv := ln_convex_comb_ge ha0 ha1 (by grind : 0 < r)
    rw [ln_div hM1 hw1]
    have hs := qreal_sub_le_sub h1 hconv
    have hrew : μ1 • ln r + B - a • ln r = μ0 • ln r + B := by
      rw [show μ1 = μ0 + a by dsimp only [a]; grind, QReal.add_smul, QReal.sub_eq_add_neg]
      have : (μ0 • ln r + a • ln r) + B + -(a • ln r) = (μ0 • ln r + B) + (a • ln r + -(a • ln r)) := by ac_rfl
      rw [this, QReal.add_neg_cancel, QReal.add_zero]
    rwa [hrew] at hs
  let qMax := if M1 / w1 ≤ M0 then M0 else M1 / w1
  have hqMax_pos : 0 < qMax := by
    dsimp only [qMax]; split
    · exact hM0
    · exact rat_div_pos hM1 hw1
  have hqMax_ln : ln qMax ≤ μ0 • ln r + B := by
    dsimp only [qMax]; split
    · exact h0
    · exact hq1
  have hM0_le : M0 ≤ qMax := by dsimp only [qMax]; split <;> grind
  have hM1_le : M1 ≤ qMax * w1 := (rat_div_le_iff hw1).mp (by dsimp only [qMax]; split <;> grind)
  have hmix_pos : 0 < (1 - p) * M0 + p * M1 := by
    by_cases hp : p = 0
    · rw [hp]; grind
    · have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ M0 by grind)
      have := rat_mul_pos (show 0 < p by grind) hM1; grind
  have hpa0 : 0 ≤ p * a := rat_mul_nonneg hp0 ha0
  have hpa1 : p * a ≤ 1 := by have := rat_mul_le_mul_of_nonneg_right hp1 ha0; grind
  have hmix_le : (1 - p) * M0 + p * M1 ≤ qMax * (1 - p * a + (p * a) * r) := by
    have t0 := Rat.mul_le_mul_of_nonneg_left hM0_le (show 0 ≤ 1 - p by grind)
    have t1 := Rat.mul_le_mul_of_nonneg_left hM1_le hp0; dsimp only [w1] at t1; grind
  have hwp : 0 < 1 - p * a + (p * a) * r := by have := rat_mul_nonneg hpa0 (by grind : 0 ≤ r - 1); grind
  have hln1 := ln_mono hmix_pos hmix_le; rw [ln_mul hqMax_pos hwp] at hln1
  have hstep := QReal.le_add_of_sub_le (hoeffding_step_exact hpa0 hpa1 hr hlam); rw [QReal.add_comm] at hstep
  have htot := QReal.le_trans hln1 (QReal.add_le_add hqMax_ln hstep)
  have hμ_eq : μ0 + p * a = (1 - p) * μ0 + p * μ1 := by dsimp only [a]; grind
  have hrhs : (μ0 • ln r + B) + ((p * a) • ln r + QReal.ofRat (lam ^ 2 / 8)) =
      ((1 - p) * μ0 + p * μ1) • ln r + B + QReal.ofRat (lam ^ 2 / 8) := by rw [← hμ_eq, QReal.add_smul]; ac_rfl
  rwa [hrhs] at htot

theorem bernExpect_mgf_bound_exact {n : Nat} {p r lam : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 1 ≤ r) (hlam : ln r ≤ QReal.ofRat lam) (f : (Fin n → Bool) → Nat)
    (hdiff : ∀ (x : Fin n → Bool) (i : Fin n), (f x : Rat) - (f (flipBit x i) : Rat) ≤ 1) :
    ln (bernExpect n (1 - p) (fun x => r ^ f x)) ≤
      (bernExpect n (1 - p) (fun x => (f x : Rat))) • ln r + QReal.ofRat ((n : Rat) * (lam ^ 2 / 8)) := by
  induction n with
  | zero =>
    rw [bernExpect_zero, bernExpect_zero, ln_pow (by grind) (f Fin.elim0), show ((0 : Nat) : Rat) = 0 from rfl,
        Rat.zero_mul, show QReal.ofRat 0 = 0 from rfl, QReal.add_zero]; exact QReal.le_refl _
  | succ k ih =>
    rw [bernExpect_succ, bernExpect_succ, show 1 - (1 - p) = p by grind]
    have hflip_cast : ∀ (x : Fin k → Bool) (b : Bool) (i : Fin k),
        snocWord (flipBit x i) b = flipBit (snocWord x b) i.castSucc := fun x b i => by
      funext j; unfold snocWord flipBit
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte, Fin.ext_iff, Fin.val_castSucc]; split <;> simp [i.isLt]
      · have hne : j ≠ i.castSucc := fun h => hj (by rw [h]; exact i.isLt); simp [hj, hne]
    have hflip_last : ∀ (x : Fin k → Bool) (b : Bool), snocWord x (!b) = flipBit (snocWord x b) (Fin.last k) := fun x b => by
      funext j; unfold snocWord flipBit Fin.last
      by_cases hj : j.val < k
      · simp [hj, Fin.ext_iff, show j.val ≠ k by omega]
      · have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega); rw [hjk]; simp [Fin.last]
    have hih0 := ih (fun x => f (snocWord x false)) fun x i => by rw [hflip_cast]; exact hdiff (snocWord x false) i.castSucc
    have hih1 := ih (fun x => f (snocWord x true)) fun x i => by rw [hflip_cast]; exact hdiff (snocWord x true) i.castSucc
    have h1mp0 : 0 ≤ 1 - p := by grind
    have h1mp1 : 1 - p ≤ 1 := by grind
    have hpos : ∀ b : Bool, 0 < bernExpect k (1 - p) (fun x => r ^ f (snocWord x b)) := fun b => by
      have h1 : (1 : Rat) ≤ bernExpect k (1 - p) (fun x => r ^ f (snocWord x b)) := by
        calc (1 : Rat) = bernExpect k (1 - p) (fun _ => 1) := (bernExpect_const k (1 - p) 1).symm
          _ ≤ bernExpect k (1 - p) (fun x => r ^ f (snocWord x b)) := bernExpect_mono h1mp0 h1mp1 fun x => by
            have := rat_pow_mono_exp hr (Nat.zero_le (f (snocWord x b))); rwa [Rat.pow_zero] at this
      grind
    have hrange : ∀ b1 b2 : Bool,
        bernExpect k (1 - p) (fun x => (f (snocWord x b1) : Rat)) -
        bernExpect k (1 - p) (fun x => (f (snocWord x b2) : Rat)) ≤ 1 := fun b1 b2 => by
      rw [← bernExpect_sub]
      calc bernExpect k (1 - p) (fun x => (f (snocWord x b1) : Rat) - (f (snocWord x b2) : Rat))
          ≤ bernExpect k (1 - p) (fun _ => 1) := bernExpect_mono h1mp0 h1mp1 fun x => by
            cases b1 <;> cases b2
            · grind
            · have := hdiff (snocWord x false) (Fin.last k); rw [← hflip_last] at this; exact this
            · have := hdiff (snocWord x true) (Fin.last k); rw [← hflip_last] at this; exact this
            · grind
        _ = 1 := bernExpect_const k (1 - p) 1
    have hstep : ln ((1 - p) * bernExpect k (1 - p) (fun x => r ^ f (snocWord x false)) +
        p * bernExpect k (1 - p) (fun x => r ^ f (snocWord x true))) ≤
        ((1 - p) * bernExpect k (1 - p) (fun x => (f (snocWord x false) : Rat)) +
          p * bernExpect k (1 - p) (fun x => (f (snocWord x true) : Rat))) • ln r +
        QReal.ofRat ((k : Rat) * (lam ^ 2 / 8)) + QReal.ofRat (lam ^ 2 / 8) := by
      by_cases hord : bernExpect k (1 - p) (fun x => (f (snocWord x false) : Rat)) ≤
          bernExpect k (1 - p) (fun x => (f (snocWord x true) : Rat))
      · exact bern_mgf_step_ordered hp0 hp1 hr hlam (hpos false) (hpos true) hord (hrange true false) hih0 hih1
      · have hsw := bern_mgf_step_ordered (p := 1 - p) h1mp0 h1mp1 hr hlam (hpos true) (hpos false)
          (by grind) (hrange false true) hih1 hih0
        rw [show 1 - (1 - p) = p by grind, Rat.add_comm (p * bernExpect k (1 - p) (fun x => r ^ f (snocWord x true))),
            Rat.add_comm (p * bernExpect k (1 - p) (fun x => (f (snocWord x true) : Rat)))] at hsw
        exact hsw
    refine QReal.le_trans hstep ?_
    rw [QReal.add_assoc, ← QReal.ofRat_add, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
        show (k : Rat) * (lam ^ 2 / 8) + lam ^ 2 / 8 = ((k : Rat) + 1) * (lam ^ 2 / 8) by grind]
    exact QReal.le_refl _

theorem bern_mcdiarmid {n T : Nat} {p μ s : Rat} (hn : 0 < n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (hT : μ + s ≤ (T : Rat))
    {f : (Fin n → Bool) → Nat}
    (hμ : bernExpect n (1 - p) (fun x => (f x : Rat)) ≤ μ)
    (hdiff : ∀ (x : Fin n → Bool) (i : Fin n), (f x : Rat) - (f (flipBit x i) : Rat) ≤ 1)
    (hpos : 0 < bernExpect n (1 - p) (fun x => if decide (T ≤ f x) then (1 : Rat) else 0)) :
    ln (bernExpect n (1 - p) (fun x => if decide (T ≤ f x) then (1 : Rat) else 0)) ≤
      QReal.ofRat (-2 * s ^ 2 / (n : Rat)) := by
  refine mcdiarmid_of_mgf hn hpos hs (show bernExpect n (1 - p) (fun x => (f x : Rat)) + s ≤ (T : Rat) by grind)
    fun r lam hr hlam => ?_
  have hle : bernExpect n (1 - p) (fun x => if decide (T ≤ f x) then (1 : Rat) else 0) * r ^ T ≤
      bernExpect n (1 - p) (fun x => r ^ f x) := by
    rw [Rat.mul_comm, ← bernExpect_smul]
    refine bernExpect_mono (by grind) (by grind) fun x => ?_
    by_cases htx : T ≤ f x
    · simp only [decide_eq_true htx, ↓reduceIte, Rat.mul_one]; exact rat_pow_mono_exp hr htx
    · simp only [decide_eq_false htx, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact rat_pow_nonneg (by grind) (f x)
  exact QReal.le_trans (ln_mono (rat_mul_pos hpos (rat_pow_pos (by grind) T)) hle)
    (bernExpect_mgf_bound_exact hp0 hp1 hr hlam f hdiff)

end ReserveLiftOpeningProb

end
