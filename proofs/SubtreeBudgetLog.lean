module

public import DarbouxLog

/-!
# `SubtreeBudgetLog`: Entropy, Tangency, Concavity, and Residual Identities

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Defines the rational-argument entropy and subtree-budget potential functions in `QReal`
and proves their elementary analytic properties (tangency, concavity, symmetry, and
the algebraic expansion of the dual residual `B = L - a A(l) - b A(s)`).
-/

@[expose] public section

namespace SubtreeBudgetLog

open DarbouxLog

instance : Std.Associative (α := QReal) (· + ·) := ⟨QReal.add_assoc⟩
instance : Std.Commutative (α := QReal) (· + ·) := ⟨QReal.add_comm⟩

/-! ### Core Constants and Potential Functions -/

def lam : Rat := 7 / 5
def rho : Rat := 587 / 625

/-- Binary-entropy atom `h(x) = -x ln x` (with `h(0) = 0`) in `QReal`. -/
def hRat (x : Rat) : QReal :=
  if 0 < x then (-x) • ln x else 0

/-- Natural-log binary entropy `H(p) = h(p) + h(1 - p)`. -/
def HRat (p : Rat) : QReal :=
  hRat p + hRat (1 - p)

/-- Potential base `G(p) = H(p) + 2 p (1 - p)`. -/
def GRat (p : Rat) : QReal :=
  HRat p + QReal.ofRat (2 * p * (1 - p))

/-- Capacity `A(p) = G(p) + λ H(p)`. -/
def ARat (p : Rat) : QReal :=
  GRat p + lam • HRat p

/-- Joint pair entropy `J(p, d) = h(p - d) + 2 h(d) + h(1 - (p + d))`. -/
def JRat (p d : Rat) : QReal :=
  hRat (p - d) + (2 : Rat) • hRat d + hRat (1 - (p + d))

/-- Transition entropy cost `I(p, d) = H(p) - J(p, d) / 2`. -/
def IRat (p d : Rat) : QReal :=
  HRat p - (1 / 2 : Rat) • JRat p d

/-- Linear potential gain `L(p, d) = 2 G(p) - G(p - d) - G(p + d) + 2 λ I(p, d)`. -/
def LRat (p d : Rat) : QReal :=
  (2 : Rat) • GRat p - GRat (p - d) - GRat (p + d) + (2 * lam) • IRat p d

/-- Dual residual `B(p, d, a, b) = L(p, d) - a A(p - d) - b A(p + d)`. -/
def BRat (p d a b : Rat) : QReal :=
  LRat p d - a • ARat (p - d) - b • ARat (p + d)

/-! ### Basic `QReal` Linear Helpers -/

theorem qreal_neg_zero : -(0 : QReal) = 0 := by
  have := QReal.add_neg_cancel (0 : QReal)
  rwa [QReal.zero_add] at this

theorem qreal_neg_le_neg {a b : QReal} (h : a ≤ b) : -b ≤ -a := by
  have hba := QReal.add_le_add (QReal.le_refl (-b + -a)) h
  have hl : -b + -a + a = -b := by
    rw [QReal.add_assoc, QReal.add_comm (-a) a, QReal.add_neg_cancel, QReal.add_zero]
  have hr : -b + -a + b = -a := by
    rw [QReal.add_comm (-b) (-a), QReal.add_assoc, QReal.add_comm (-b) b,
        QReal.add_neg_cancel, QReal.add_zero]
  rwa [hl, hr] at hba

theorem qreal_sub_le_sub {a b c d : QReal} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  QReal.add_le_add h1 (qreal_neg_le_neg h2)

theorem qreal_sub_nonneg_iff {a b : QReal} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := QReal.add_le_add h (QReal.le_refl a)
    rw [QReal.zero_add, QReal.sub_eq_add_neg, QReal.add_assoc,
        QReal.add_comm (-a) a, QReal.add_neg_cancel, QReal.add_zero] at h1
    exact h1
  · intro h
    have h1 := QReal.add_le_add h (QReal.le_refl (-a))
    rwa [QReal.add_neg_cancel] at h1

theorem qreal_ofRat_mul (p q : Rat) : QReal.ofRat (p * q) = p • QReal.ofRat q := rfl

/-! ### Elementary Identities for `hRat` and `HRat` -/

theorem hRat_zero : hRat 0 = 0 := by unfold hRat; simp

theorem hRat_one : hRat 1 = 0 := by unfold hRat; simp [ln_one, QReal.smul_zero]

theorem HRat_zero : HRat 0 = 0 := by
  unfold HRat; rw [hRat_zero, show (1 - 0 : Rat) = 1 by grind, hRat_one, QReal.zero_add]

theorem HRat_one : HRat 1 = 0 := by
  unfold HRat; rw [hRat_one, show (1 - 1 : Rat) = 0 by grind, hRat_zero, QReal.zero_add]

theorem HRat_symm (p : Rat) : HRat (1 - p) = HRat p := by
  unfold HRat; rw [show 1 - (1 - p) = p by grind, QReal.add_comm]

theorem GRat_symm (p : Rat) : GRat (1 - p) = GRat p := by
  unfold GRat; rw [HRat_symm, show 2 * (1 - p) * (1 - (1 - p)) = 2 * p * (1 - p) by grind]

theorem ARat_symm (p : Rat) : ARat (1 - p) = ARat p := by
  unfold ARat; rw [GRat_symm, HRat_symm]

theorem JRat_symm (p d : Rat) : JRat (1 - p) d = JRat p d := by
  unfold JRat
  rw [show 1 - p - d = 1 - (p + d) by grind, show 1 - (1 - p + d) = p - d by grind]
  ac_rfl

theorem IRat_symm (p d : Rat) : IRat (1 - p) d = IRat p d := by
  unfold IRat; rw [HRat_symm, JRat_symm]

theorem LRat_symm (p d : Rat) : LRat (1 - p) d = LRat p d := by
  unfold LRat
  rw [GRat_symm, IRat_symm,
      show 1 - p - d = 1 - (p + d) by grind, show 1 - p + d = 1 - (p - d) by grind,
      GRat_symm (p + d), GRat_symm (p - d)]
  simp only [QReal.sub_eq_add_neg]; ac_rfl

theorem BRat_symm (p d a b : Rat) : BRat (1 - p) d b a = BRat p d a b := by
  unfold BRat
  rw [LRat_symm,
      show 1 - p - d = 1 - (p + d) by grind, show 1 - p + d = 1 - (p - d) by grind,
      ARat_symm (p + d), ARat_symm (p - d)]
  simp only [QReal.sub_eq_add_neg]; ac_rfl

/-! ### Analytic Bounds on `ln` and `hRat` -/

theorem ln_two_le_one : ln 2 ≤ QReal.ofRat 1 := by
  have h := ln_le_sub_one (x := (2 : Rat)) (by grind)
  rwa [show (2 - 1 : Rat) = 1 by grind] at h

theorem hRat_nonneg {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (0 : QReal) ≤ hRat x := by
  unfold hRat
  split
  · rename_i hpos
    have hln : ln x ≤ 0 := by
      have hm := ln_mono hpos h1; rwa [ln_one] at hm
    have hneg : (0 : QReal) ≤ -ln x := by
      have := qreal_neg_le_neg hln; rwa [qreal_neg_zero] at this
    have := QReal.smul_le_smul_of_nonneg h0 hneg
    rwa [QReal.smul_zero, QReal.smul_neg, ← QReal.neg_smul] at this
  · exact QReal.le_refl 0

theorem HRat_nonneg {p : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (0 : QReal) ≤ HRat p := by
  have h := QReal.add_le_add (hRat_nonneg h0 h1)
    (hRat_nonneg (x := 1 - p) (by grind) (by grind))
  rwa [QReal.zero_add] at h

/-- Tangency upper bound for `h(x) = -x ln x`: for all `x ≥ 0` and `c > 0`,
    `h(x) ≤ x (-ln c - 1) + c`. Holds even at `x = 0`. -/
theorem hRat_tangent {x c : Rat} (hx : 0 ≤ x) (hc : 0 < c) :
    hRat x ≤ x • (-ln c - QReal.ofRat 1) + QReal.ofRat c := by
  unfold hRat
  split
  · rename_i hpos
    have hcx : 0 < c / x := rat_div_pos hc hpos
    have hle := ln_le_sub_one hcx
    rw [ln_div hc hpos] at hle
    have h1 : -ln x ≤ -ln c - QReal.ofRat 1 + QReal.ofRat (c / x) := by
      have h2 := QReal.add_le_add hle (QReal.le_refl (-ln c))
      rw [QReal.sub_eq_add_neg, QReal.add_comm (ln c) (-ln x), QReal.add_assoc,
          QReal.add_neg_cancel, QReal.add_zero] at h2
      have hr : QReal.ofRat (c / x - 1) + -ln c = -ln c - QReal.ofRat 1 + QReal.ofRat (c / x) := by
        rw [QReal.ofRat_sub, QReal.sub_eq_add_neg, QReal.sub_eq_add_neg]; ac_rfl
      rwa [hr] at h2
    have hmul := QReal.smul_le_smul_of_nonneg hx h1
    rw [QReal.smul_neg, ← QReal.neg_smul, QReal.smul_add, ← qreal_ofRat_mul,
        Rat.mul_comm x (c / x), rat_div_mul_cancel (by grind)] at hmul
    exact hmul
  · have hx0 : x = 0 := by grind
    subst hx0
    rw [QReal.zero_smul, QReal.zero_add]
    exact QReal.ofRat_le_ofRat.mpr (by grind)

/-- Concavity of `hRat` on `[0, ∞)`, proved directly from `hRat_tangent`. -/
theorem hRat_concave {p0 p1 t : Rat} (h0 : 0 ≤ p0) (h1 : 0 ≤ p1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • hRat p0 + t • hRat p1 ≤ hRat ((1 - t) * p0 + t * p1) := by
  let pm := (1 - t) * p0 + t * p1
  change (1 - t) • hRat p0 + t • hRat p1 ≤ hRat pm
  have hpm0 : 0 ≤ pm := by
    have := rat_mul_nonneg (by grind : (0 : Rat) ≤ 1 - t) h0
    have := rat_mul_nonneg ht0 h1
    grind
  by_cases hpm : pm = 0
  · have ha : (1 - t) * p0 = 0 := by
      have := rat_mul_nonneg (by grind : (0 : Rat) ≤ 1 - t) h0
      have := rat_mul_nonneg ht0 h1; grind
    have hb : t * p1 = 0 := by grind
    have hterm0 : (1 - t) • hRat p0 = 0 := by
      by_cases hp : p0 = 0
      · rw [hp, hRat_zero, QReal.smul_zero]
      · have : 1 - t = 0 := by
          by_cases h1t : 1 - t = 0
          · exact h1t
          · exfalso; have := rat_mul_pos (by grind : (0 : Rat) < 1 - t) (by grind : 0 < p0); grind
        rw [this, QReal.zero_smul]
    have hterm1 : t • hRat p1 = 0 := by
      by_cases hp : p1 = 0
      · rw [hp, hRat_zero, QReal.smul_zero]
      · have : t = 0 := by
          by_cases ht' : t = 0
          · exact ht'
          · exfalso; have := rat_mul_pos (by grind : (0 : Rat) < t) (by grind : 0 < p1); grind
        rw [this, QReal.zero_smul]
    rw [hterm0, hterm1, hpm, hRat_zero, QReal.zero_add]; exact QReal.le_refl 0
  · have hpm_pos : 0 < pm := by grind
    have ht0' := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 1 - t) (hRat_tangent h0 hpm_pos)
    have ht1' := QReal.smul_le_smul_of_nonneg ht0 (hRat_tangent h1 hpm_pos)
    have hsum := QReal.add_le_add ht0' ht1'
    have hcomb :
        (1 - t) • (p0 • (-ln pm - QReal.ofRat 1) + QReal.ofRat pm) +
        t • (p1 • (-ln pm - QReal.ofRat 1) + QReal.ofRat pm) = hRat pm := by
      rw [QReal.smul_add, QReal.smul_add, QReal.smul_smul, QReal.smul_smul,
          ← qreal_ofRat_mul, ← qreal_ofRat_mul]
      have hre : ∀ u v w z : QReal, (u + v) + (w + z) = (u + w) + (v + z) := fun _ _ _ _ => by ac_rfl
      rw [hre, ← QReal.add_smul, ← QReal.ofRat_add]
      have hcoef : (1 - t) * p0 + t * p1 = pm := rfl
      have hconst : (1 - t) * pm + t * pm = pm := by grind
      rw [hcoef, hconst, QReal.smul_sub, ← qreal_ofRat_mul, show pm * 1 = pm by grind,
          QReal.sub_eq_add_neg, QReal.add_assoc, QReal.add_comm (-QReal.ofRat pm) (QReal.ofRat pm),
          QReal.add_neg_cancel, QReal.add_zero, QReal.smul_neg, ← QReal.neg_smul]
      unfold hRat; simp [hpm_pos]
    rwa [hcomb] at hsum

/-- Concavity of `HRat` on `[0, 1]`. -/
theorem HRat_concave {p0 p1 t : Rat} (h0 : 0 ≤ p0) (h01 : p0 ≤ 1)
    (h1 : 0 ≤ p1) (h11 : p1 ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • HRat p0 + t • HRat p1 ≤ HRat ((1 - t) * p0 + t * p1) := by
  have ha := hRat_concave h0 h1 ht0 ht1
  have hb := hRat_concave (p0 := 1 - p0) (p1 := 1 - p1) (by grind) (by grind) ht0 ht1
  have h1m : (1 - t) * (1 - p0) + t * (1 - p1) = 1 - ((1 - t) * p0 + t * p1) := by grind
  rw [h1m] at hb
  have hsum := QReal.add_le_add ha hb
  unfold HRat; rw [QReal.smul_add, QReal.smul_add]
  have hre : ∀ u v w z : QReal, (u + v) + (w + z) = (u + w) + (v + z) := fun _ _ _ _ => by ac_rfl
  rwa [hre]

theorem hRat_le_one_sub {x : Rat} (h0 : 0 ≤ x) : hRat x ≤ QReal.ofRat (1 - x) := by
  have ht := hRat_tangent h0 (c := (1 : Rat)) (by grind)
  rw [ln_one, QReal.sub_eq_add_neg, qreal_neg_zero, QReal.zero_add,
      QReal.smul_neg, ← qreal_ofRat_mul, show x * 1 = x by grind,
      QReal.add_comm, ← QReal.sub_eq_add_neg, ← QReal.ofRat_sub] at ht
  exact ht

/-- `ln (8 / 3) ≤ 1`, via `ln (8 / 3) = ln 2 + ln (4 / 3)` and `DarbouxLog` bounds. -/
theorem ln_eight_thirds_le_one : ln (8 / 3) ≤ QReal.ofRat 1 := by
  have hsplit : ln (8 / 3) = ln 2 + ln (1 + 1 / 3) := by
    rw [← ln_mul (by grind) (by grind)]
    congr 1; grind
  have hln2 : ln 2 ≤ QReal.ofRat (25 / 49 * (20869 / 15360)) := by
    have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 25 / 49) ln_two_upper_1245
    rw [QReal.smul_smul, show (25 / 49 : Rat) * (49 / 25) = 1 by grind, QReal.one_smul,
        ← qreal_ofRat_mul] at h1
    exact h1
  have hln43 := ln_one_add_le_cubic (t := (1 / 3 : Rat)) (by grind)
  rw [hsplit]
  refine QReal.le_trans (QReal.add_le_add hln2 hln43) ?_
  rw [← QReal.ofRat_add]
  exact QReal.ofRat_le_ofRat.mpr (by grind)

/-- `h(x) ≤ 3/8` for all `x ≥ 0` (via tangency at `c = 3/8` and `ln(8/3) ≤ 1`). -/
theorem hRat_le_three_eighths {x : Rat} (hx : 0 ≤ x) : hRat x ≤ QReal.ofRat (3 / 8) := by
  have ht := hRat_tangent hx (c := (3 / 8 : Rat)) (by grind)
  have hln : -ln (3 / 8) ≤ QReal.ofRat 1 := by
    have hinv := ln_inv (x := (8 / 3 : Rat)) (by grind)
    rw [show ((8 / 3 : Rat)⁻¹) = 3 / 8 by grind] at hinv
    rw [hinv, QReal.neg_neg]
    exact ln_eight_thirds_le_one
  have hneg : -ln (3 / 8) - QReal.ofRat 1 ≤ 0 := by
    have := qreal_sub_le_sub hln (QReal.le_refl (QReal.ofRat 1))
    rwa [QReal.sub_self] at this
  have hmul := QReal.smul_le_smul_of_nonneg hx hneg
  rw [QReal.smul_zero] at hmul
  have hsum := QReal.add_le_add hmul (QReal.le_refl (QReal.ofRat (3 / 8)))
  rw [QReal.zero_add] at hsum
  exact QReal.le_trans ht hsum

theorem HRat_le_ln_two {p : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1) : HRat p ≤ ln 2 := by
  have ht1 := hRat_tangent h0 (c := (1 / 2 : Rat)) (by grind)
  have ht2 := hRat_tangent (by grind : 0 ≤ 1 - p) (c := (1 / 2 : Rat)) (by grind)
  have hsum := QReal.add_le_add ht1 ht2
  have hln : -ln (1 / 2) = ln 2 := by
    have hinv := ln_inv (x := (2 : Rat)) (by grind)
    rw [show (2 : Rat)⁻¹ = 1 / 2 by grind] at hinv
    rw [hinv, QReal.neg_neg]
  rw [hln] at hsum
  have hrhs :
      p • (ln 2 - QReal.ofRat 1) + QReal.ofRat (1 / 2) +
      ((1 - p) • (ln 2 - QReal.ofRat 1) + QReal.ofRat (1 / 2)) = ln 2 := by
    have hre : ∀ u v w z : QReal, (u + v) + (w + z) = (u + w) + (v + z) := fun _ _ _ _ => by ac_rfl
    rw [hre, ← QReal.add_smul, ← QReal.ofRat_add,
        show p + (1 - p) = 1 by grind, show (1 / 2 : Rat) + 1 / 2 = 1 by grind,
        QReal.one_smul, QReal.sub_eq_add_neg, QReal.add_assoc,
        QReal.add_comm (-QReal.ofRat 1) (QReal.ofRat 1), QReal.add_neg_cancel, QReal.add_zero]
  rwa [hrhs] at hsum

/-- Algebraic expansion of `BRat`, matching equation (2) of `subtree_budget.tex`. -/
theorem BRat_expand (p d a b : Rat) :
    BRat p d a b =
      (24 / 5 : Rat) • HRat p - (7 / 5 : Rat) • JRat p d
      - (1 + (12 / 5 : Rat) * a) • HRat (p - d)
      - (1 + (12 / 5 : Rat) * b) • HRat (p + d)
      + QReal.ofRat (4 * d * d + 2 * a * ((p - d) * (p - d) - (p - d))
          + 2 * b * ((p + d) * (p + d) - (p + d))) := by
  unfold BRat LRat IRat ARat GRat lam
  simp only [QReal.smul_add, QReal.smul_smul, ← qreal_ofRat_mul,
             QReal.sub_eq_add_neg, QReal.neg_add, ← QReal.neg_smul]
  have h1 : (2 : Rat) • HRat p + (2 * (7 / 5) : Rat) • HRat p = (24 / 5 : Rat) • HRat p := by
    rw [← QReal.add_smul]; congr 1; grind
  have h2 : (2 * (7 / 5) * -(1 / 2) : Rat) • JRat p d = (-(7 / 5 : Rat)) • JRat p d := by
    congr 1; grind
  have h3 : (-HRat (p - d)) + (-a) • HRat (p - d) + (-(a * (7 / 5))) • HRat (p - d) =
      (-(1 + (12 / 5 : Rat) * a)) • HRat (p - d) := by
    rw [show -HRat (p - d) = (-1 : Rat) • HRat (p - d) by rw [QReal.neg_smul, QReal.one_smul],
        ← QReal.add_smul, ← QReal.add_smul]; congr 1; grind
  have h4 : (-HRat (p + d)) + (-b) • HRat (p + d) + (-(b * (7 / 5))) • HRat (p + d) =
      (-(1 + (12 / 5 : Rat) * b)) • HRat (p + d) := by
    rw [show -HRat (p + d) = (-1 : Rat) • HRat (p + d) by rw [QReal.neg_smul, QReal.one_smul],
        ← QReal.add_smul, ← QReal.add_smul]; congr 1; grind
  have hof :
      QReal.ofRat (2 * (2 * p * (1 - p)))
      + (-QReal.ofRat (2 * (p - d) * (1 - (p - d))))
      + (-QReal.ofRat (2 * (p + d) * (1 - (p + d))))
      + (-QReal.ofRat (a * (2 * (p - d) * (1 - (p - d)))))
      + (-QReal.ofRat (b * (2 * (p + d) * (1 - (p + d))))) =
      QReal.ofRat (4 * d * d + 2 * a * ((p - d) * (p - d) - (p - d))
        + 2 * b * ((p + d) * (p + d) - (p + d))) := by
    simp only [← QReal.ofRat_neg, ← QReal.ofRat_add]
    congr 1; grind
  rw [← h1, ← h2, ← h3, ← h4, ← hof]
  ac_rfl

end SubtreeBudgetLog

end
