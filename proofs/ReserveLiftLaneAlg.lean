module

public import ReserveLiftLog44

/-!
# `ReserveLiftLaneAlg`: Rational Algebra and Single-Tilt Soundness for Lane Rows

Pure core Lean 4.35.0 (zero Mathlib, zero custom axioms).
Defines quantized tilt validation (`tiltValid`), 44-bit outward-rounded tilt evaluation
(`evalTilt`), linear-step coverage (`tiltCovers`), and proves `evalTilt_sound` and
`tiltCovers_sound`.
-/

@[expose] public section

namespace ReserveLiftLaneCheck

open DarbouxLog SubtreeBudgetLog ReserveLiftAtanh44 ReserveLiftLog44

/-- Validate quantized tilt parameters `a = aNum / A_DEN ∈ (0, 2]` and `v = vNum / V_DEN ∈ (0, 1)`. -/
def tiltValid (aNum vNum : Nat) : Bool :=
  decide (0 < aNum) && decide (aNum ≤ 2 * A_DEN) &&
  decide (0 < vNum) && decide (vNum < V_DEN)

/-- Evaluate outward-rounded `(base, slope)` in `1 / U44` units for a single tilt `(aNum, vNum)`. -/
def evalTilt (w b aNum vNum : Nat) : Int × Int :=
  let eInt := expUp44 (aNum * b) (A_DEN * w)
  let em1 := eInt - U44
  let e2m1 := 2 * eInt - U44
  let cNum := V_DEN * U44 * e2m1 + vNum * em1 * em1
  let cDen := V_DEN * U44 * U44
  let laLo := (logRatio44 aNum A_DEN).1
  let lcHi := (logRatio44 cNum cDen).2
  let lvLo := (logRatio44 vNum V_DEN).1
  (2 * (b : Int) * ((U44 : Int) + laLo) - (w : Int) * lcHi, lvLo)

/-- Test whether `(base, slope)` covers step `rem = i - j` with gap `d = b - oj`. -/
def tiltCovers (m HU rem b oj : Nat) (base slope : Int) : Bool :=
  decide ((((rem * HU : Nat) : Int)) ≤ (m : Int) * (base + ((b - oj : Nat) : Int) * slope))

/-- Semantic witness exported by a validated `(base, slope)` pair at `(w, b)`. -/
def TiltWitness (w b : Nat) (p : Int × Int) : Prop :=
  ∃ a v e_hi : Rat,
    0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
    QReal.ofRat (a * (b : Rat) / (w : Rat)) ≤ ln e_hi ∧
    ∀ d : Nat,
      QReal.ofRat (((p.1 + (d : Int) * p.2 : Int) : Rat) / (U44 : Rat)) ≤
        (2 * (b : Rat)) • (QReal.ofRat 1 + ln a) -
          (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) +
          (d : Rat) • ln v

private theorem rat_inv_mul_eq {x y : Rat} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  have hxy : x * y ≠ 0 := by grind
  have hmul : (x * y) * (x⁻¹ * y⁻¹) = 1 := by
    calc (x * y) * (x⁻¹ * y⁻¹) = (x * x⁻¹) * (y * y⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hx, Rat.mul_inv_cancel _ hy]
      _ = 1 := by grind
  have := congrArg (fun z => (x * y)⁻¹ * z) hmul
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hxy, Rat.one_mul, Rat.mul_one] at this
  exact this.symm

private theorem rat_div_mul_div_eq {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    ((a : Rat) / (b : Rat)) * (c : Rat) / (d : Rat) =
      ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) := by
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def]
  have hb0 : (b : Rat) ≠ 0 := by have := rat_natCast_pos hb; grind
  have hd0 : (d : Rat) ≠ 0 := by have := rat_natCast_pos hd; grind
  rw [rat_inv_mul_eq hb0 hd0]; grind

private theorem cNum_rat_eq {eInt U vNum V : Nat} (hU : 0 < U) (hV : 0 < V) (he : U < eInt) :
    let e_hi : Rat := (eInt : Rat) / (U : Rat)
    let v : Rat := (vNum : Rat) / (V : Rat)
    2 * e_hi - 1 + v * (e_hi - 1) ^ 2 =
      ((V * U * (2 * eInt - U) + vNum * (eInt - U) * (eInt - U) : Nat) : Rat) /
        ((V * U * U : Nat) : Rat) := by
  intro e_hi v
  have hU0 : (U : Rat) ≠ 0 := by have := rat_natCast_pos hU; grind
  have hV0 : (V : Rat) ≠ 0 := by have := rat_natCast_pos hV; grind
  have hden0 : (V : Rat) * (U : Rat) * (U : Rat) ≠ 0 := by grind
  have hsub1 : ((eInt - U : Nat) : Rat) = (eInt : Rat) - (U : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (by omega : U ≤ eInt))
    rw [Rat.natCast_add] at this; grind
  have hsub2 : ((2 * eInt - U : Nat) : Rat) = 2 * (eInt : Rat) - (U : Rat) := by
    have := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel (by omega : U ≤ 2 * eInt))
    rw [Rat.natCast_add, Rat.natCast_mul, show ((2 : Nat) : Rat) = (2 : Rat) from rfl] at this; grind
  have heU : e_hi * (U : Rat) = (eInt : Rat) := rat_div_mul_cancel hU0
  have hvV : v * (V : Rat) = (vNum : Rat) := rat_div_mul_cancel hV0
  have h1 : (2 * e_hi - 1) * (U : Rat) = 2 * (eInt : Rat) - (U : Rat) := by
    calc (2 * e_hi - 1) * (U : Rat) = 2 * (e_hi * (U : Rat)) - (U : Rat) := by grind
      _ = 2 * (eInt : Rat) - (U : Rat) := by rw [heU]
  have h2 : (e_hi - 1) * (U : Rat) = (eInt : Rat) - (U : Rat) := by
    calc (e_hi - 1) * (U : Rat) = e_hi * (U : Rat) - (U : Rat) := by grind
      _ = (eInt : Rat) - (U : Rat) := by rw [heU]
  have hmul : (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) * ((V : Rat) * (U : Rat) * (U : Rat)) =
      (V : Rat) * (U : Rat) * (2 * (eInt : Rat) - (U : Rat)) +
        (vNum : Rat) * ((eInt : Rat) - (U : Rat)) * ((eInt : Rat) - (U : Rat)) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    calc _ = (V : Rat) * (U : Rat) * ((2 * e_hi - 1) * (U : Rat)) +
            (v * (V : Rat)) * ((e_hi - 1) * (U : Rat)) * ((e_hi - 1) * (U : Rat)) := by grind
      _ = _ := by rw [h1, h2, hvV]
  rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
      Rat.natCast_mul, Rat.natCast_mul, hsub1, hsub2, Rat.div_def]
  have := congrArg (fun x => x * ((V : Rat) * (U : Rat) * (U : Rat))⁻¹) hmul
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hden0, Rat.mul_one] at this
  exact this

private theorem base_rat_eq {b w U d : Nat} (hU : 0 < U) (laLo lcHi lvLo : Int) :
    (((2 * (b : Int) * ((U : Int) + laLo) - (w : Int) * lcHi + (d : Int) * lvLo : Int) : Rat) / (U : Rat)) =
      (2 * (b : Rat)) * (1 + (laLo : Rat) / (U : Rat)) -
        (w : Rat) * ((lcHi : Rat) / (U : Rat)) +
        (d : Rat) * ((lvLo : Rat) / (U : Rat)) := by
  have hU0 : (U : Rat) ≠ 0 := by have := rat_natCast_pos hU; grind
  have h1 : (U : Rat) * (U : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hU0
  rw [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
      Rat.intCast_mul, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_natCast,
      Rat.intCast_natCast, Rat.intCast_natCast, show ((2 : Int) : Rat) = (2 : Rat) from rfl,
      Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
  calc _ = 2 * (b : Rat) * ((U : Rat) * (U : Rat)⁻¹ + (laLo : Rat) * (U : Rat)⁻¹) -
          (w : Rat) * ((lcHi : Rat) * (U : Rat)⁻¹) +
          (d : Rat) * ((lvLo : Rat) * (U : Rat)⁻¹) := by grind
    _ = _ := by rw [h1]

private theorem tiltCovers_rat {m H U rem : Nat} {val : Int} (hm : 0 < m) (hU : 0 < U)
    (hle : (((rem * (H * U) : Nat) : Int)) ≤ (m : Int) * val) :
    (((rem * H : Nat) : Rat) / (m : Rat)) ≤ (val : Rat) / (U : Rat) := by
  have hr : (((rem * (H * U) : Nat) : Rat)) ≤ (m : Rat) * (val : Rat) := by
    have := Rat.intCast_le_intCast.mpr hle
    rwa [Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_natCast] at this
  rw [Rat.natCast_mul, Rat.natCast_mul] at hr
  have hmU : (0 : Rat) < (m : Rat) * (U : Rat) := rat_mul_pos (rat_natCast_pos hm) (rat_natCast_pos hU)
  have hdiv := rat_div_le_div_of_pos_right hr hmU
  have hm0 : (m : Rat) ≠ 0 := by have := rat_natCast_pos hm; grind
  have hU0 : (U : Rat) ≠ 0 := by have := rat_natCast_pos hU; grind
  rw [Rat.div_def, Rat.div_def, rat_inv_mul_eq hm0 hU0] at hdiv
  have hl : (rem : Rat) * ((H : Rat) * (U : Rat)) * ((m : Rat)⁻¹ * (U : Rat)⁻¹) =
      ((rem * H : Nat) : Rat) / (m : Rat) := by
    rw [Rat.natCast_mul, Rat.div_def]
    calc _ = (rem : Rat) * (H : Rat) * (m : Rat)⁻¹ * ((U : Rat) * (U : Rat)⁻¹) := by grind
      _ = (rem : Rat) * (H : Rat) * (m : Rat)⁻¹ * 1 := by rw [Rat.mul_inv_cancel _ hU0]
      _ = _ := by grind
  have hr2 : (m : Rat) * (val : Rat) * ((m : Rat)⁻¹ * (U : Rat)⁻¹) = (val : Rat) / (U : Rat) := by
    rw [Rat.div_def]
    calc _ = ((m : Rat) * (m : Rat)⁻¹) * ((val : Rat) * (U : Rat)⁻¹) := by grind
      _ = 1 * ((val : Rat) * (U : Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ hm0]
      _ = _ := by grind
  rw [hl, hr2] at hdiv; exact hdiv

private theorem nat_div_lt_one {vNum V : Nat} (hv1 : vNum < V) : (vNum : Rat) / (V : Rat) < 1 := by
  have hV : 0 < V := by omega
  have hle : (vNum : Rat) / (V : Rat) ≤ 1 := by
    rw [rat_div_le_iff (rat_natCast_pos hV), Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr (by omega)
  have hne : (vNum : Rat) / (V : Rat) ≠ 1 := by
    intro heq
    have := congrArg (fun x => x * (V : Rat)) heq
    rw [rat_div_mul_cancel (by have := rat_natCast_pos hV; grind), Rat.one_mul] at this
    have hlt := Rat.natCast_lt_natCast.mpr hv1; grind
  grind

theorem evalTilt_sound {w b aNum vNum : Nat}
    (hw : 0 < w) (hb : 0 < b) (hb6 : b < 6 * w) (ht : tiltValid aNum vNum = true) :
    TiltWitness w b (evalTilt w b aNum vNum) := by
  unfold tiltValid at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rcases ht with ⟨⟨⟨ha0, ha2⟩, hv0⟩, hv1⟩
  have hA : 0 < A_DEN := by decide
  have hV : 0 < V_DEN := by decide
  have hU : 0 < U44 := by decide
  let a : Rat := (aNum : Rat) / (A_DEN : Rat)
  let v : Rat := (vNum : Rat) / (V_DEN : Rat)
  have ha_pos : 0 < a := rat_div_pos (rat_natCast_pos ha0) (rat_natCast_pos hA)
  have ha_le2 : a ≤ 2 := by
    rw [show a = (aNum : Rat) / (A_DEN : Rat) from rfl, rat_div_le_iff (rat_natCast_pos hA)]
    have := Rat.natCast_le_natCast.mpr ha2
    rwa [Rat.natCast_mul, show ((2 : Nat) : Rat) = (2 : Rat) from rfl] at this
  have htNum_pos : 0 < aNum * b := Nat.mul_pos ha0 hb
  have htDen_pos : 0 < A_DEN * w := Nat.mul_pos hA hw
  have ht_lt : aNum * b < 2 * (A_DEN * w) * (1 <<< 20) := by
    have h1 : aNum * b ≤ (2 * A_DEN) * (6 * w) := Nat.mul_le_mul ha2 (by omega)
    have h2 : (2 * A_DEN) * (6 * w) = 12 * (A_DEN * w) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm A_DEN 6 w, ← Nat.mul_assoc]
    have h3 : 12 < 2 * (1 <<< 20) := by decide
    have h4 : 12 * (A_DEN * w) < (2 * (1 <<< 20)) * (A_DEN * w) := Nat.mul_lt_mul_of_pos_right h3 htDen_pos
    have h5 : (2 * (1 <<< 20)) * (A_DEN * w) = 2 * (A_DEN * w) * (1 <<< 20) := by
      rw [Nat.mul_assoc, Nat.mul_comm (1 <<< 20) (A_DEN * w), ← Nat.mul_assoc]
    omega
  have hexp := expUp44_sound htDen_pos ht_lt
  let eInt := expUp44 (aNum * b) (A_DEN * w)
  have he_gt : U44 < eInt := hexp.1 htNum_pos
  let e_hi : Rat := (eInt : Rat) / (U44 : Rat)
  have he_ln : QReal.ofRat (a * (b : Rat) / (w : Rat)) ≤ ln e_hi := by
    rw [show a = (aNum : Rat) / (A_DEN : Rat) from rfl, rat_div_mul_div_eq hA hw]; exact hexp.2
  let cNum := V_DEN * U44 * (2 * eInt - U44) + vNum * (eInt - U44) * (eInt - U44)
  let cDen := V_DEN * U44 * U44
  have hcNum_pos : 0 < cNum := by
    have h1 := Nat.mul_pos (Nat.mul_pos hV hU) (show 0 < 2 * eInt - U44 by omega); omega
  have hcDen_pos : 0 < cDen := Nat.mul_pos (Nat.mul_pos hV hU) hU
  have hc_eq : 2 * e_hi - 1 + v * (e_hi - 1) ^ 2 = (cNum : Rat) / (cDen : Rat) := cNum_rat_eq hU hV he_gt
  refine ⟨a, v, e_hi, ha_pos, ha_le2, rat_div_pos (rat_natCast_pos hv0) (rat_natCast_pos hV),
    nat_div_lt_one hv1, he_ln, fun d => ?_⟩
  have h1 := QReal.smul_le_smul_of_nonneg (by have := rat_natCast_nonneg b; grind : (0 : Rat) ≤ 2 * (b : Rat))
    (QReal.add_le_add (QReal.le_refl (QReal.ofRat 1)) (logRatio44_sound ha0 hA).1)
  have h2 : (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) ≤
      (w : Rat) • QReal.ofRat (((logRatio44 cNum cDen).2 : Rat) / (U44 : Rat)) := by
    rw [hc_eq]; exact QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg w) (logRatio44_sound hcNum_pos hcDen_pos).2
  have h3 := QReal.smul_le_smul_of_nonneg (rat_natCast_nonneg d) (logRatio44_sound hv0 hV).1
  have hcomb := QReal.add_le_add (qreal_sub_le_sub h1 h2) h3
  rw [← QReal.ofRat_add, QReal.ofRat_smul, QReal.ofRat_smul, QReal.ofRat_smul,
      ← QReal.ofRat_sub, ← QReal.ofRat_add] at hcomb
  unfold evalTilt
  rwa [base_rat_eq hU]

theorem tiltCovers_sound {m H w b rem oj : Nat} {p : Int × Int}
    (hm : 0 < m) (hw : TiltWitness w b p)
    (hc : tiltCovers m (H * U44) rem b oj p.1 p.2 = true) :
    ∃ a v e_hi : Rat,
      0 < a ∧ a ≤ 2 ∧ 0 < v ∧ v < 1 ∧
      QReal.ofRat (a * (b : Rat) / (w : Rat)) ≤ ln e_hi ∧
      ((2 * (b : Rat)) • (QReal.ofRat 1 + ln a) -
        (w : Rat) • ln (2 * e_hi - 1 + v * (e_hi - 1) ^ 2) +
        (((b - oj : Nat) : Rat)) • ln v) ≥
        QReal.ofRat (((rem * H : Nat) : Rat) / (m : Rat)) := by
  unfold tiltCovers at hc
  simp only [decide_eq_true_eq] at hc
  rcases hw with ⟨a, v, e_hi, ha0, ha2, hv0, hv1, heln, hbd⟩
  have hrat := tiltCovers_rat hm (by decide : 0 < U44) hc
  exact ⟨a, v, e_hi, ha0, ha2, hv0, hv1, heln,
    QReal.le_trans (QReal.ofRat_le_ofRat.mpr hrat) (hbd (b - oj))⟩

end ReserveLiftLaneCheck

end
