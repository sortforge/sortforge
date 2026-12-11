module

/-!
# `DarbouxLog`: Zero-Dependency Exact Logarithm on Rationals via Darboux Sums

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero custom axioms).
Constructs an ordered `ℚ`-vector space `QReal` (Cauchy sequences of `Rat` with `+`, `-`,
`Rat`-scalar multiplication, and `≤`) and defines `ln : Rat → QReal` directly from the
Darboux sums of `1 / t` on `[1, x]`.

Proves the elementary properties needed for the entropy–variance sorting-network lower bound:
1. `ln_mul`: `ln (x * y) = ln x + ln y`
2. `ln_le_sub_one`: `ln x ≤ x - 1`
3. `le_of_ln_le`: `ln x ≤ ln y → x ≤ y`
4. `neg_ln_one_sub_ge_sum6`: `-ln (1 - x) ≥ ∑_{k=1}^6 x^k / k` (`0 ≤ x < 1`)
5. `ln_one_add_le_cubic` & `ln_one_add_ge_quad`: `t - t^2/2 ≤ ln (1 + t) ≤ t - t^2/2 + t^3/3` (`t ≥ 0`)
6. `binary_pinsker`: `((1+x)/2) ln(1+x) + ((1-x)/2) ln(1-x) ≥ x^2 / 2` (`0 ≤ x < 1`)
7. `ln_two_ge_two_thirds` & `ln_two_upper_1245`: `2/3 ≤ ln 2` and `(49/25) ln 2 ≤ 20869/15360`
-/

@[expose] public section

namespace DarbouxLog

/-! ### Part 1: Elementary `Rat` Helpers -/

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := Rat.mul_lt_mul_of_pos_left hb ha
  simpa using h

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have h := Rat.mul_le_mul_of_nonneg_left hb ha
  simpa using h

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact Rat.mul_le_mul_of_nonneg_left h hc

theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ := by
  exact Classical.byContradiction fun h => by
    have hle : a⁻¹ ≤ 0 := by grind
    have hmul : a * a⁻¹ ≤ a * 0 := Rat.mul_le_mul_of_nonneg_left hle (by grind)
    rw [Rat.mul_inv_cancel a (by grind), Rat.mul_zero] at hmul
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact rat_mul_pos ha (rat_inv_pos hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact rat_mul_nonneg ha (by have := rat_inv_pos hb; grind)

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one]

theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b)
    rwa [rat_div_mul_cancel (by grind)] at h1
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by have := rat_inv_pos hb; grind : (0 : Rat) ≤ b⁻¹)
    rw [← Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel b (by grind), Rat.mul_one] at h1
    exact h1

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c)
    rwa [rat_div_mul_cancel (by grind)] at h1
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by have := rat_inv_pos hc; grind : (0 : Rat) ≤ c⁻¹)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c (by grind), Rat.mul_one, ← Rat.div_def] at h1
    exact h1

theorem rat_div_le_div_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    c / b ≤ c / a := by
  have hb : 0 < b := by grind
  rw [rat_div_le_iff hb, Rat.div_def, Rat.mul_assoc]
  have h1 : 1 ≤ a⁻¹ * b := by
    have := Rat.mul_le_mul_of_nonneg_left hab (by have := rat_inv_pos ha; grind : (0 : Rat) ≤ a⁻¹)
    rwa [Rat.inv_mul_cancel a (by grind)] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hc
  simpa using h2

theorem rat_div_le_div_of_pos_right {a b c : Rat} (h : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right h (by have := rat_inv_pos hc; grind)

theorem rat_mul_div_mul_left {a b c : Rat} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  have hcb : c * b ≠ 0 := by
    intro h
    have h1 : c⁻¹ * (c * b) = 0 := by rw [h, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul] at h1
    exact hb h1
  have hmul : ((c * a) / (c * b)) * (c * b) = (a / b) * (c * b) := by
    rw [rat_div_mul_cancel hcb]
    calc c * a = c * ((a / b) * b) := by rw [rat_div_mul_cancel hb]
      _ = (a / b) * (c * b) := by grind
  have h2 := congrArg (· * (c * b)⁻¹) hmul
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel (c * b) hcb] using h2

theorem rat_div_add_div {a b c : Rat} : a / c + b / c = (a + b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem rat_div_sub_div {a b c : Rat} : a / c - b / c = (a - b) / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind

theorem rat_div_div {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := by
    intro h
    have h1 : b⁻¹ * (b * c) = 0 := by rw [h, Rat.mul_zero]
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.one_mul] at h1
    exact hc h1
  have hmul : ((a / b) / c) * (b * c) = (a / (b * c)) * (b * c) := by
    rw [rat_div_mul_cancel hbc]
    calc ((a / b) / c) * (b * c) = (((a / b) / c) * c) * b := by grind
      _ = (a / b) * b := by rw [rat_div_mul_cancel hc]
      _ = a := rat_div_mul_cancel hb
  have h2 := congrArg (· * (b * c)⁻¹) hmul
  simpa [Rat.mul_assoc, Rat.mul_inv_cancel (b * c) hbc] using h2

theorem rat_abs_eq (a : Rat) : a.abs = if a < 0 then -a else a := by
  unfold Rat.abs; grind

theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide

theorem rat_abs_nonneg (a : Rat) : 0 ≤ a.abs := by rw [rat_abs_eq]; grind
theorem rat_abs_neg (a : Rat) : (-a).abs = a.abs := by rw [rat_abs_eq, rat_abs_eq]; grind
theorem rat_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  rw [show a - b = -(b - a) by grind, rat_abs_neg]
theorem rat_abs_le_iff (a e : Rat) : a.abs ≤ e ↔ -e ≤ a ∧ a ≤ e := by rw [rat_abs_eq]; grind
theorem rat_abs_lt_iff (a e : Rat) : a.abs < e ↔ -e < a ∧ a < e := by rw [rat_abs_eq]; grind
theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  rw [rat_abs_eq, rat_abs_eq, rat_abs_eq]; grind
theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  rw [rat_abs_eq, rat_abs_eq, rat_abs_eq]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hpos : 0 < (-a) * (-b) := rat_mul_pos (by grind) (by grind)
    have hnot : ¬(a * b < 0) := by grind
    simp [ha, hb, hnot]; grind
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · have hpos : 0 < (-a) * b := rat_mul_pos (by grind) (by grind)
      have hlt : a * b < 0 := by grind
      simp [ha, hb, hlt]; grind
  · by_cases ha0 : a = 0
    · subst ha0; simp
    · have hpos : 0 < a * (-b) := rat_mul_pos (by grind) (by grind)
      have hlt : a * b < 0 := by grind
      simp [ha, hb, hlt]; grind
  · have hnn : 0 ≤ a * b := rat_mul_nonneg (by grind) (by grind)
    have hnot : ¬(a * b < 0) := by grind
    simp [ha, hb, hnot]

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  Rat.natCast_le_natCast.mpr (Nat.zero_le n)

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hn
  grind

theorem rat_eq_num_div_den (x : Rat) : x = (x.num : Rat) / (x.den : Rat) := by
  have h := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div] at h
  exact h.symm

theorem rat_exists_nat_gt (x : Rat) : ∃ N : Nat, x < (N : Rat) := by
  refine ⟨x.num.natAbs + 1, ?_⟩
  rw [Rat.lt_iff]
  have hd : 1 ≤ x.den := Nat.pos_of_ne_zero x.den_nz
  have h1 : x.num < ((x.num.natAbs + 1 : Nat) : Int) := by omega
  have h2 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hden : ((x.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
  have hnum : ((x.num.natAbs + 1 : Nat) : Rat).num = ((x.num.natAbs + 1 : Nat) : Int) := rfl
  rw [hden, hnum]
  omega

theorem rat_exists_div_lt {c ε : Rat} (_hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N : Nat, 0 < N ∧ c / (N : Rat) < ε := by
  obtain ⟨K, hK⟩ := rat_exists_nat_gt (c / ε)
  refine ⟨K + 1, Nat.succ_pos K, ?_⟩
  have hN : (0 : Rat) < ((K + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos K)
  have hKN : (K : Rat) < ((K + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; grind
  have hlt : c / ε < ((K + 1 : Nat) : Rat) := by grind
  have hmul := Rat.mul_lt_mul_of_pos_right hlt hε
  rw [rat_div_mul_cancel (by grind)] at hmul
  have hmul2 := Rat.mul_lt_mul_of_pos_right hmul (rat_inv_pos hN)
  rw [← Rat.div_def, Rat.mul_comm ((K + 1 : Nat) : Rat) ε, Rat.mul_assoc,
      Rat.mul_inv_cancel ((K + 1 : Nat) : Rat) (by grind), Rat.mul_one] at hmul2
  exact hmul2

theorem rat_pow_nonneg {a : Rat} (ha : 0 ≤ a) (k : Nat) : 0 ≤ a ^ k := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih => rw [Rat.pow_succ]; exact rat_mul_nonneg ih ha

theorem rat_pow_pos {a : Rat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih => rw [Rat.pow_succ]; exact rat_mul_pos ih ha

theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have hb : 0 ≤ b := by grind
    calc a ^ k * a ≤ b ^ k * a := rat_mul_le_mul_of_nonneg_right ih ha
      _ ≤ b ^ k * b := Rat.mul_le_mul_of_nonneg_left hab (rat_pow_nonneg hb k)

/-! ### Part 2: Minimal Ordered `ℚ`-Vector Space `QReal` -/

structure CSeq where
  seq : Nat → Rat
  cauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → (seq m - seq n).abs < ε

def CSeq.Equiv (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → (a.seq n - b.seq n).abs < ε

theorem CSeq.Equiv.refl (a : CSeq) : CSeq.Equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [show a.seq n - a.seq n = 0 by grind]; simpa using hε⟩

theorem CSeq.Equiv.symm {a b : CSeq} (h : CSeq.Equiv a b) : CSeq.Equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem CSeq.Equiv.trans {a b c : CSeq} (h1 : CSeq.Equiv a b) (h2 : CSeq.Equiv b c) :
    CSeq.Equiv a c := fun ε hε => by
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := rat_abs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  rw [show (a.seq n - b.seq n) + (b.seq n - c.seq n) = a.seq n - c.seq n by grind] at htri
  grind

def CSeq.const (q : Rat) : CSeq where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [show q - q = 0 by grind]; simpa using hε⟩

def CSeq.add (a b : CSeq) : CSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri := rat_abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    rw [show (a.seq m - a.seq n) + (b.seq m - b.seq n) = (a.seq m + b.seq m) - (a.seq n + b.seq n) by grind] at htri
    grind

def CSeq.neg (a : CSeq) : CSeq where
  seq := fun n => -a.seq n
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    rw [show -a.seq m - -a.seq n = -(a.seq m - a.seq n) by grind, rat_abs_neg]
    exact hN m n hm hn

def CSeq.smul (q : Rat) (a : CSeq) : CSeq where
  seq := fun n => q * a.seq n
  cauchy := fun ε hε => by
    by_cases hq : q = 0
    · subst hq; exact ⟨0, fun _ _ _ _ => by simp only [Rat.zero_mul, Rat.sub_self, rat_abs_zero]; exact hε⟩
    · have hqa : 0 < q.abs := by rw [rat_abs_eq]; grind
      obtain ⟨N, hN⟩ := a.cauchy (ε / q.abs) (rat_div_pos hε hqa)
      refine ⟨N, fun m n hm hn => ?_⟩
      rw [show q * a.seq m - q * a.seq n = q * (a.seq m - a.seq n) by grind, rat_abs_mul]
      have h := Rat.mul_lt_mul_of_pos_left (hN m n hm hn) hqa
      rwa [Rat.mul_comm q.abs (ε / q.abs), rat_div_mul_cancel (by grind)] at h

def CSeq.Le (a b : CSeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → a.seq n ≤ b.seq n + ε

theorem CSeq.Equiv.add {a1 a2 b1 b2 : CSeq} (ha : CSeq.Equiv a1 a2) (hb : CSeq.Equiv b1 b2) :
    CSeq.Equiv (CSeq.add a1 b1) (CSeq.add a2 b2) := fun ε hε => by
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := ha (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hb (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := rat_abs_add_le (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  rw [show (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) = (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) by grind] at htri
  simp only [CSeq.add]; grind

theorem CSeq.Equiv.neg {a b : CSeq} (h : CSeq.Equiv a b) : CSeq.Equiv (CSeq.neg a) (CSeq.neg b) :=
  fun ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    simp only [CSeq.neg]
    rw [show -a.seq n - -b.seq n = -(a.seq n - b.seq n) by grind, rat_abs_neg]
    exact hN n hn

theorem CSeq.Equiv.smul (q : Rat) {a b : CSeq} (h : CSeq.Equiv a b) :
    CSeq.Equiv (CSeq.smul q a) (CSeq.smul q b) := fun ε hε => by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, fun _ _ => by simp only [CSeq.smul, Rat.zero_mul, Rat.sub_self, rat_abs_zero]; exact hε⟩
  · have hqa : 0 < q.abs := by rw [rat_abs_eq]; grind
    obtain ⟨N, hN⟩ := h (ε / q.abs) (rat_div_pos hε hqa)
    refine ⟨N, fun n hn => ?_⟩
    simp only [CSeq.smul]
    rw [show q * a.seq n - q * b.seq n = q * (a.seq n - b.seq n) by grind, rat_abs_mul]
    have hm := Rat.mul_lt_mul_of_pos_left (hN n hn) hqa
    rwa [Rat.mul_comm q.abs (ε / q.abs), rat_div_mul_cancel (by grind)] at hm

theorem CSeq.Le.congr {a1 a2 b1 b2 : CSeq} (ha : CSeq.Equiv a1 a2) (hb : CSeq.Equiv b1 b2) :
    CSeq.Le a1 b1 ↔ CSeq.Le a2 b2 := by
  suffices ∀ x1 x2 y1 y2, CSeq.Equiv x1 x2 → CSeq.Equiv y1 y2 → CSeq.Le x1 y1 → CSeq.Le x2 y2 from
    ⟨this a1 a2 b1 b2 ha hb, this a2 a1 b2 b1 ha.symm hb.symm⟩
  intro x1 x2 y1 y2 hx hy hle ε hε
  have hε3 : 0 < ε / 3 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := hx (ε / 3) hε3
  obtain ⟨N2, hN2⟩ := hy (ε / 3) hε3
  obtain ⟨N3, hN3⟩ := hle (ε / 3) hε3
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := (rat_abs_lt_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
  have h2 := (rat_abs_lt_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)))
  have h3 := hN3 n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
  grind

def QReal : Type := Quot CSeq.Equiv

namespace QReal

def mk (a : CSeq) : QReal := Quot.mk CSeq.Equiv a
def ofRat (q : Rat) : QReal := mk (CSeq.const q)

def lift₂ {β : Sort _} (f : CSeq → CSeq → β)
    (h : ∀ a1 a2 b1 b2, CSeq.Equiv a1 a2 → CSeq.Equiv b1 b2 → f a1 b1 = f a2 b2) :
    QReal → QReal → β :=
  Quot.lift (fun a => Quot.lift (fun b => f a b) (fun b1 b2 hb => h a a b1 b2 (CSeq.Equiv.refl a) hb))
    (fun a1 a2 ha => funext fun y => Quot.inductionOn y fun b => h a1 a2 b b ha (CSeq.Equiv.refl b))

@[elab_as_elim]
theorem ind₂ {P : QReal → QReal → Prop} (x y : QReal) (h : ∀ a b : CSeq, P (mk a) (mk b)) : P x y :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => h a b

def add : QReal → QReal → QReal :=
  lift₂ (fun a b => mk (CSeq.add a b))
    (fun _ _ _ _ ha hb => Quot.sound (CSeq.Equiv.add ha hb))

def neg : QReal → QReal :=
  Quot.lift (fun a => mk (CSeq.neg a)) (fun _ _ h => Quot.sound (CSeq.Equiv.neg h))

def sub (x y : QReal) : QReal := add x (neg y)

def smul (q : Rat) : QReal → QReal :=
  Quot.lift (fun a => mk (CSeq.smul q a)) (fun _ _ h => Quot.sound (CSeq.Equiv.smul q h))

def le : QReal → QReal → Prop :=
  lift₂ CSeq.Le (fun _ _ _ _ ha hb => propext (CSeq.Le.congr ha hb))

instance : Add QReal := ⟨add⟩
instance : Neg QReal := ⟨neg⟩
instance : Sub QReal := ⟨sub⟩
instance : HSMul Rat QReal QReal := ⟨smul⟩
instance : LE QReal := ⟨le⟩
instance : OfNat QReal 0 := ⟨ofRat 0⟩

theorem add_def (a b : CSeq) : mk a + mk b = mk (CSeq.add a b) := rfl
theorem neg_def (a : CSeq) : -mk a = mk (CSeq.neg a) := rfl
theorem smul_def (q : Rat) (a : CSeq) : q • mk a = mk (CSeq.smul q a) := rfl
theorem le_def (a b : CSeq) : mk a ≤ mk b ↔ CSeq.Le a b := Iff.rfl
theorem sub_eq_add_neg (x y : QReal) : x - y = x + -y := rfl

theorem add_comm (x y : QReal) : x + y = y + x := by
  refine ind₂ x y fun a b => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add]; rw [show a.seq n + b.seq n - (b.seq n + a.seq n) = 0 by grind]; simpa using hε

theorem add_assoc (x y z : QReal) : (x + y) + z = x + (y + z) := by
  refine Quot.inductionOn x fun a => ind₂ y z fun b c => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add]; rw [show a.seq n + b.seq n + c.seq n - (a.seq n + (b.seq n + c.seq n)) = 0 by grind]; simpa using hε

theorem zero_add (x : QReal) : (0 : QReal) + x = x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add, CSeq.const]; rw [show 0 + a.seq n - a.seq n = 0 by grind]; simpa using hε

theorem add_zero (x : QReal) : x + (0 : QReal) = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : QReal) : x + -x = 0 := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.add, CSeq.neg, CSeq.const]
  rw [show a.seq n + -a.seq n - 0 = 0 by grind]; simpa using hε

theorem neg_add_cancel (x : QReal) : -x + x = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_self (x : QReal) : x - x = 0 := add_neg_cancel x

theorem neg_neg (x : QReal) : - -x = x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.neg]; rw [show - -a.seq n - a.seq n = 0 by grind]; simpa using hε

theorem neg_add (x y : QReal) : -(x + y) = -x + -y := by
  refine ind₂ x y fun a b => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.neg, CSeq.add]; rw [show -(a.seq n + b.seq n) - (-a.seq n + -b.seq n) = 0 by grind]; simpa using hε

theorem smul_add (q : Rat) (x y : QReal) : q • (x + y) = q • x + q • y := by
  refine ind₂ x y fun a b => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.add]; rw [show q * (a.seq n + b.seq n) - (q * a.seq n + q * b.seq n) = 0 by grind]; simpa using hε

theorem add_smul (p q : Rat) (x : QReal) : (p + q) • x = p • x + q • x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.add]; rw [show (p + q) * a.seq n - (p * a.seq n + q * a.seq n) = 0 by grind]; simpa using hε

theorem sub_smul (p q : Rat) (x : QReal) : (p - q) • x = p • x - q • x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.add, CSeq.neg]; rw [show (p - q) * a.seq n - (p * a.seq n + -(q * a.seq n)) = 0 by grind]; simpa using hε

theorem smul_sub (q : Rat) (x y : QReal) : q • (x - y) = q • x - q • y := by
  refine ind₂ x y fun a b => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.add, CSeq.neg]
  rw [show q * (a.seq n + -b.seq n) - (q * a.seq n + -(q * b.seq n)) = 0 by grind]; simpa using hε

theorem smul_smul (p q : Rat) (x : QReal) : p • (q • x) = (p * q) • x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul]; rw [show p * (q * a.seq n) - p * q * a.seq n = 0 by grind]; simpa using hε

theorem one_smul (x : QReal) : (1 : Rat) • x = x := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul]; rw [show 1 * a.seq n - a.seq n = 0 by grind]; simpa using hε

theorem zero_smul (x : QReal) : (0 : Rat) • x = 0 := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.const]; rw [show 0 * a.seq n - 0 = 0 by grind]; simpa using hε

theorem smul_zero (q : Rat) : q • (0 : QReal) = 0 := by
  refine Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.const]; rw [show q * 0 - 0 = 0 by grind]; simpa using hε

theorem neg_smul (q : Rat) (x : QReal) : (-q) • x = -(q • x) := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.neg]; rw [show -q * a.seq n - -(q * a.seq n) = 0 by grind]; simpa using hε

theorem smul_neg (q : Rat) (x : QReal) : q • (-x) = -(q • x) := by
  refine Quot.inductionOn x fun a => Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [CSeq.smul, CSeq.neg]; rw [show q * -a.seq n - -(q * a.seq n) = 0 by grind]; simpa using hε

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q := rfl
theorem ofRat_neg (p : Rat) : ofRat (-p) = -ofRat p := rfl
theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q := by
  refine Quot.sound fun ε hε => ⟨0, fun _ _ => ?_⟩
  simp only [CSeq.const, CSeq.add, CSeq.neg]; rw [show p - q - (p + -q) = 0 by grind]; simpa using hε
theorem ofRat_smul (p q : Rat) : p • ofRat q = ofRat (p * q) := rfl

theorem le_refl (x : QReal) : x ≤ x := by
  refine Quot.inductionOn x fun a ε hε => ⟨0, fun n _ => by grind⟩

theorem le_trans {x y z : QReal} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quot.inductionOn x (fun a => ind₂ y z fun b c h1 h2 => ?_) h1 h2
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem le_antisymm {x y : QReal} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine ind₂ x y (fun a b h1 h2 => Quot.sound fun ε hε => ?_) h1 h2
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [rat_abs_lt_iff]; grind

theorem add_le_add {x1 x2 y1 y2 : QReal} (hx : x1 ≤ x2) (hy : y1 ≤ y2) : x1 + y1 ≤ x2 + y2 := by
  refine Quot.inductionOn x1 (fun a1 => Quot.inductionOn x2 (fun a2 =>
    ind₂ y1 y2 fun b1 b2 hx hy => ?_)) hx hy
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := hx (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hy (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  simp only [CSeq.add]; grind

theorem neg_le_neg {x y : QReal} (h : x ≤ y) : -y ≤ -x := by
  refine ind₂ x y (fun a b h => ?_) h
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by simp only [CSeq.neg]; have := hN n hn; grind⟩

theorem sub_nonneg_iff {x y : QReal} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have h1 := add_le_add h (le_refl x)
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add h (le_refl (-x))
    rwa [add_neg_cancel] at h1

theorem le_add_of_sub_le {x y z : QReal} (h : x - y ≤ z) : x ≤ z + y := by
  have h1 := add_le_add h (le_refl y)
  rwa [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1

theorem sub_le_of_le_add {x y z : QReal} (h : x ≤ z + y) : x - y ≤ z := by
  have h1 := add_le_add h (le_refl (-y))
  rwa [add_assoc, add_neg_cancel, add_zero] at h1

theorem smul_le_smul_of_nonneg {q : Rat} (hq : 0 ≤ q) {x y : QReal} (h : x ≤ y) :
    q • x ≤ q • y := by
  refine ind₂ x y (fun a b h => ?_) h
  intro ε hε
  by_cases hq0 : q = 0
  · subst hq0; exact ⟨0, fun n _ => by simp only [CSeq.smul]; grind⟩
  · have hqp : 0 < q := by grind
    obtain ⟨N, hN⟩ := h (ε / q) (rat_div_pos hε hqp)
    refine ⟨N, fun n hn => ?_⟩
    simp only [CSeq.smul]
    have hm := Rat.mul_le_mul_of_nonneg_left (hN n hn) hq
    rw [Rat.mul_add, Rat.mul_comm q (ε / q), rat_div_mul_cancel (by grind)] at hm
    exact hm

theorem le_of_smul_le_smul_of_pos {q : Rat} (hq : 0 < q) {x y : QReal}
    (h : q • x ≤ q • y) : x ≤ y := by
  have h1 := smul_le_smul_of_nonneg (by have := rat_inv_pos hq; grind : 0 ≤ q⁻¹) h
  rwa [smul_smul, smul_smul, Rat.inv_mul_cancel q (by grind), one_smul, one_smul] at h1

theorem ofRat_le_ofRat {p q : Rat} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    exact Classical.byContradiction fun hlt => by
      have hε : 0 < (p - q) / 2 := rat_div_pos (by grind) (by decide)
      obtain ⟨N, hN⟩ := h ((p - q) / 2) hε
      have := hN N (Nat.le_refl N)
      simp only [CSeq.const] at this
      grind
  · intro h ε hε
    exact ⟨0, fun _ _ => by simp only [CSeq.const]; grind⟩

/-- Finite sums of `QReal` over a list and over `Fin n`. -/
def sumListQ {α : Type} (f : α → QReal) : List α → QReal
  | [] => 0
  | x :: xs => f x + sumListQ f xs

def sumFinQ {n : Nat} (f : Fin n → QReal) : QReal := sumListQ f (List.finRange n)

theorem sumListQ_add {α : Type} (f g : α → QReal) (l : List α) :
    sumListQ (fun x => f x + g x) l = sumListQ f l + sumListQ g l := by
  induction l with
  | nil => simp [sumListQ, add_zero]
  | cons x xs ih =>
    simp only [sumListQ, ih]
    rw [add_assoc, ← add_assoc (g x), add_comm (g x) (sumListQ f xs), add_assoc (sumListQ f xs), ← add_assoc]

theorem sumListQ_smul {α : Type} (q : Rat) (f : α → QReal) (l : List α) :
    sumListQ (fun x => q • f x) l = q • sumListQ f l := by
  induction l with
  | nil => simp [sumListQ, smul_zero]
  | cons x xs ih => simp only [sumListQ, ih, smul_add]

theorem sumListQ_mono {α : Type} (f g : α → QReal) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    sumListQ f l ≤ sumListQ g l := by
  induction l with
  | nil => exact le_refl 0
  | cons x xs ih =>
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem sumListQ_ofRat {α : Type} (f : α → Rat) (l : List α) :
    sumListQ (fun x => ofRat (f x)) l = ofRat (l.foldr (fun x acc => f x + acc) 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumListQ, ih, ofRat_add]

theorem sumFinQ_add {n : Nat} (f g : Fin n → QReal) :
    sumFinQ (fun i => f i + g i) = sumFinQ f + sumFinQ g := sumListQ_add f g _

theorem sumFinQ_smul {n : Nat} (q : Rat) (f : Fin n → QReal) :
    sumFinQ (fun i => q • f i) = q • sumFinQ f := sumListQ_smul q f _

theorem sumFinQ_mono {n : Nat} (f g : Fin n → QReal) (h : ∀ i, f i ≤ g i) :
    sumFinQ f ≤ sumFinQ g := sumListQ_mono f g _ (fun i _ => h i)

theorem sumFinQ_const {n : Nat} (c : QReal) : sumFinQ (fun _ : Fin n => c) = (n : Rat) • c := by
  suffices ∀ l : List (Fin n), sumListQ (fun _ => c) l = (l.length : Rat) • c by
    simpa [sumFinQ] using this (List.finRange n)
  intro l; induction l with
  | nil => simp [sumListQ, zero_smul]
  | cons _ xs ih =>
    simp only [sumListQ, List.length_cons, ih, Rat.natCast_add, add_smul]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, one_smul, add_comm]

end QReal

/-! ### Part 3: Darboux Integral of `1 / t` on `[a, b]` -/

def sumRange : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_add (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun j => f j + g j) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_sub (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun j => f j - g j) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_smul (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun j => c * f j) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_mono (n : Nat) (f g : Nat → Rat) (h : ∀ j, j < n → f j ≤ g j) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    grind

theorem sumRange_const (n : Nat) (c : Rat) : sumRange n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih, Rat.natCast_add]; grind

theorem sumRange_telescope (n : Nat) (F : Nat → Rat) :
    sumRange n (fun j => F (j + 1) - F j) = F n - F 0 := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ k ih => simp only [sumRange, ih]; grind

theorem sumRange_split (m n : Nat) (f : Nat → Rat) :
    sumRange (m + n) f = sumRange m f + sumRange n (fun j => f (m + j)) := by
  induction n with
  | zero => simp only [sumRange, Nat.add_zero]; grind
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [sumRange, ih]; grind

theorem sumRange_congr (n : Nat) (a b : Nat → Rat) (h : ∀ i, i < n → a i = b i) :
    sumRange n a = sumRange n b := by
  induction n with
  | zero => rfl
  | succ t ih =>
    simp only [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

theorem sumRange_mul (k m : Nat) (f : Nat → Rat) :
    sumRange (k * m) f = sumRange m (fun j => sumRange k (fun i => f (j * k + i))) := by
  induction m with
  | zero => simp [sumRange]
  | succ r ih =>
    rw [Nat.mul_succ, sumRange_split, ih, sumRange]
    congr 1
    exact sumRange_congr k _ _ (fun i _ => by rw [Nat.mul_comm r k])

/-- Lower and upper Darboux sums of `1 / t` on `[a, b]` with `M` equal subintervals. -/
def darbouxLo (a b : Rat) (M : Nat) : Rat :=
  sumRange M (fun j => (b - a) / ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a)))

def darbouxHi (a b : Rat) (M : Nat) : Rat :=
  sumRange M (fun j => (b - a) / ((M : Rat) * a + (j : Rat) * (b - a)))

theorem darboux_denom_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) (j : Nat) :
    0 < (M : Rat) * a + (j : Rat) * (b - a) := by
  have h1 : 0 < (M : Rat) * a := rat_mul_pos (rat_natCast_pos hM) ha
  have h2 : 0 ≤ (j : Rat) * (b - a) := rat_mul_nonneg (rat_natCast_nonneg j) (by grind)
  grind

theorem darbouxLo_le_darbouxHi {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) :
    darbouxLo a b M ≤ darbouxHi a b M := by
  unfold darbouxLo darbouxHi
  refine sumRange_mono M _ _ fun j _ => ?_
  refine rat_div_le_div_of_nonneg_left (by grind) (darboux_denom_pos ha hab hM j) ?_
  rw [Rat.natCast_add]; grind

theorem rat_div_div_cancel {a b c : Rat} (hc : c ≠ 0) (hb : b ≠ 0) : (a / c) / (b / c) = a / b := by
  have hbc : b / c ≠ 0 := by
    intro h
    have := congrArg (· * c) h
    rw [rat_div_mul_cancel hc, Rat.zero_mul] at this
    exact hb this
  rw [← rat_mul_div_mul_left hc hbc]
  rw [Rat.mul_comm c (a / c), rat_div_mul_cancel hc, Rat.mul_comm c (b / c), rat_div_mul_cancel hc]

theorem darbouxHi_sub_darbouxLo {a b : Rat} (_ha : 0 < a) (_hab : a ≤ b) {M : Nat} (_hM : 0 < M) :
    darbouxHi a b M - darbouxLo a b M = (b - a) / ((M : Rat) * a) - (b - a) / ((M : Rat) * b) := by
  unfold darbouxHi darbouxLo
  rw [← sumRange_sub]
  have htel := sumRange_telescope M (fun j => -((b - a) / ((M : Rat) * a + (j : Rat) * (b - a))))
  have heq : sumRange M (fun j =>
      (b - a) / ((M : Rat) * a + (j : Rat) * (b - a)) -
      (b - a) / ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a))) =
      sumRange M (fun j =>
      -((b - a) / ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a))) -
      -((b - a) / ((M : Rat) * a + (j : Rat) * (b - a)))) := by
    congr 1; funext j; grind
  rw [heq, htel]
  have h0 : (M : Rat) * a + ((0 : Nat) : Rat) * (b - a) = (M : Rat) * a := by
    rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
  have hM' : (M : Rat) * a + (M : Rat) * (b - a) = (M : Rat) * b := by grind
  rw [h0, hM']; grind

theorem darbouxHi_sub_darbouxLo_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) :
    darbouxHi a b M - darbouxLo a b M ≤ ((b - a) * (b - a)) / ((M : Rat) * a * a) := by
  rw [darbouxHi_sub_darbouxLo ha hab hM]
  have hMa : 0 < (M : Rat) * a := rat_mul_pos (rat_natCast_pos hM) ha
  have hMb : 0 < (M : Rat) * b := rat_mul_pos (rat_natCast_pos hM) (by grind)
  have hMaa : 0 < (M : Rat) * a * a := rat_mul_pos hMa ha
  -- Exact identity: (b-a)/(Ma) - (b-a)/(Mb) = (b-a)^2 / (Mab) ≤ (b-a)^2 / (Maa)
  have hexact : (b - a) / ((M : Rat) * a) - (b - a) / ((M : Rat) * b) =
      ((b - a) * (b - a)) / ((M : Rat) * a * b) := by
    have hMab : (M : Rat) * a * b ≠ 0 := by
      have := rat_mul_pos hMa (by grind : 0 < b); grind
    have hmul : ((b - a) / ((M : Rat) * a) - (b - a) / ((M : Rat) * b)) * ((M : Rat) * a * b) =
        ((b - a) * (b - a)) := by
      have t1 : (b - a) / ((M : Rat) * a) * ((M : Rat) * a * b) = (b - a) * b := by
        calc (b - a) / ((M : Rat) * a) * ((M : Rat) * a * b)
            = ((b - a) / ((M : Rat) * a) * ((M : Rat) * a)) * b := by grind
          _ = (b - a) * b := by rw [rat_div_mul_cancel (by grind)]
      have t2 : (b - a) / ((M : Rat) * b) * ((M : Rat) * a * b) = (b - a) * a := by
        calc (b - a) / ((M : Rat) * b) * ((M : Rat) * a * b)
            = ((b - a) / ((M : Rat) * b) * ((M : Rat) * b)) * a := by grind
          _ = (b - a) * a := by rw [rat_div_mul_cancel (by grind)]
      have hdist : ((b - a) / ((M : Rat) * a) - (b - a) / ((M : Rat) * b)) * ((M : Rat) * a * b) =
          (b - a) / ((M : Rat) * a) * ((M : Rat) * a * b) - (b - a) / ((M : Rat) * b) * ((M : Rat) * a * b) := by grind
      rw [hdist, t1, t2]; grind
    have h2 := congrArg (· / ((M : Rat) * a * b)) hmul
    rwa [rat_mul_div_cancel hMab] at h2
  rw [hexact]
  exact rat_div_le_div_of_nonneg_left (rat_mul_nonneg (by grind) (by grind)) hMaa
    (Rat.mul_le_mul_of_nonneg_left hab (by grind))

theorem darbouxLo_le_refine {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M k : Nat}
    (hM : 0 < M) (hk : 0 < k) : darbouxLo a b M ≤ darbouxLo a b (k * M) := by
  unfold darbouxLo
  rw [sumRange_mul]
  refine sumRange_mono M _ _ fun j _ => ?_
  have hkpos : (0 : Rat) < (k : Rat) := rat_natCast_pos hk
  have hconst : (b - a) / ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a)) =
      sumRange k (fun _ => (b - a) / (((k * M : Nat) : Rat) * a + (((j * k + k : Nat) : Rat)) * (b - a))) := by
    rw [sumRange_const]
    have hd : (M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a) ≠ 0 := by
      have := darboux_denom_pos ha hab hM (j + 1); grind
    have hscale : ((k * M : Nat) : Rat) * a + ((j * k + k : Nat) : Rat) * (b - a) =
        (k : Rat) * ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a)) := by
      simp only [Rat.natCast_mul, Rat.natCast_add]; grind
    rw [hscale, ← rat_div_div (by grind : (k : Rat) ≠ 0) hd]
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    calc (b - a) * ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a))⁻¹
        = (b - a) * ((k : Rat) * (k : Rat)⁻¹) * ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a))⁻¹ := by
            rw [Rat.mul_inv_cancel (k : Rat) (by grind), Rat.mul_one]
      _ = (k : Rat) * ((b - a) * (k : Rat)⁻¹ * ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a))⁻¹) := by grind
  rw [hconst]
  refine sumRange_mono k _ _ fun i hi => ?_
  refine rat_div_le_div_of_nonneg_left (by grind)
    (darboux_denom_pos ha hab (Nat.mul_pos hk hM) (j * k + i + 1)) ?_
  have hle : ((j * k + i + 1 : Nat) : Rat) ≤ ((j * k + k : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have := rat_mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ b - a)
  grind

theorem darbouxHi_refine_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M k : Nat}
    (hM : 0 < M) (hk : 0 < k) : darbouxHi a b (k * M) ≤ darbouxHi a b M := by
  unfold darbouxHi
  rw [sumRange_mul]
  refine sumRange_mono M _ _ fun j _ => ?_
  have hkpos : (0 : Rat) < (k : Rat) := rat_natCast_pos hk
  have hconst : (b - a) / ((M : Rat) * a + (j : Rat) * (b - a)) =
      sumRange k (fun _ => (b - a) / (((k * M : Nat) : Rat) * a + ((j * k : Nat) : Rat) * (b - a))) := by
    rw [sumRange_const]
    have hd : (M : Rat) * a + (j : Rat) * (b - a) ≠ 0 := by
      have := darboux_denom_pos ha hab hM j; grind
    have hscale : ((k * M : Nat) : Rat) * a + ((j * k : Nat) : Rat) * (b - a) =
        (k : Rat) * ((M : Rat) * a + (j : Rat) * (b - a)) := by
      simp only [Rat.natCast_mul]; grind
    rw [hscale, ← rat_div_div (by grind : (k : Rat) ≠ 0) hd]
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    calc (b - a) * ((M : Rat) * a + (j : Rat) * (b - a))⁻¹
        = (b - a) * ((k : Rat) * (k : Rat)⁻¹) * ((M : Rat) * a + (j : Rat) * (b - a))⁻¹ := by
            rw [Rat.mul_inv_cancel (k : Rat) (by grind), Rat.mul_one]
      _ = (k : Rat) * ((b - a) * (k : Rat)⁻¹ * ((M : Rat) * a + (j : Rat) * (b - a))⁻¹) := by grind
  rw [hconst]
  refine sumRange_mono k _ _ fun i _ => ?_
  refine rat_div_le_div_of_nonneg_left (by grind)
    (darboux_denom_pos ha hab (Nat.mul_pos hk hM) (j * k)) ?_
  have hle : ((j * k : Nat) : Rat) ≤ ((j * k + i : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have := rat_mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ b - a)
  grind

theorem darbouxLo_le_darbouxHi_any {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M1 M2 : Nat}
    (h1 : 0 < M1) (h2 : 0 < M2) : darbouxLo a b M1 ≤ darbouxHi a b M2 := by
  have ha1 := darbouxLo_le_refine ha hab h1 h2
  have hb1 := darbouxLo_le_darbouxHi ha hab (Nat.mul_pos h2 h1)
  have hc1 := darbouxHi_refine_le ha hab h2 h1
  rw [Nat.mul_comm M1 M2] at hc1
  grind

theorem darbouxLo_scale {a b c : Rat} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) :
    darbouxLo (c * a) (c * b) M = darbouxLo a b M := by
  unfold darbouxLo
  congr 1; funext j
  have hnum : c * b - c * a = c * (b - a) := by grind
  have hden : (M : Rat) * (c * a) + ((j + 1 : Nat) : Rat) * (c * b - c * a) =
      c * ((M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a)) := by grind
  rw [hden, hnum]
  have hd : (M : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a) ≠ 0 := by
    have := darboux_denom_pos ha hab hM (j + 1); grind
  exact rat_mul_div_mul_left (by grind) hd

def darbouxCSeq (a b : Rat) (ha : 0 < a) (hab : a ≤ b) : CSeq where
  seq := fun n => darbouxLo a b (n + 1)
  cauchy := fun ε hε => by
    have hc : 0 ≤ ((b - a) * (b - a)) / (a * a) :=
      rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (rat_mul_pos ha ha)
    obtain ⟨N, hNpos, hNlt⟩ := rat_exists_div_lt hc hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have hle1 : darbouxLo a b (m + 1) ≤ darbouxHi a b (n + 1) := darbouxLo_le_darbouxHi_any ha hab hm1 hn1
    have hle2 : darbouxLo a b (n + 1) ≤ darbouxHi a b (m + 1) := darbouxLo_le_darbouxHi_any ha hab hn1 hm1
    have hw_m := darbouxHi_sub_darbouxLo_le ha hab hm1
    have hw_n := darbouxHi_sub_darbouxLo_le ha hab hn1
    have hbound : ∀ k, N ≤ k → ((b - a) * (b - a)) / (((k + 1 : Nat) : Rat) * a * a) < ε := by
      intro k hk
      have hdiv : ((b - a) * (b - a)) / (((k + 1 : Nat) : Rat) * a * a) =
          (((b - a) * (b - a)) / (a * a)) / ((k + 1 : Nat) : Rat) := by
        rw [rat_div_div (by have := rat_mul_pos ha ha; grind) (by have := rat_natCast_pos (Nat.succ_pos k); grind)]
        congr 1; grind
      rw [hdiv]
      have hleN : (N : Rat) ≤ ((k + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNpos) hleN
      grind
    have hbm := hbound m hm
    have hbn := hbound n hn
    rw [rat_abs_lt_iff]; grind

def intInv (a b : Rat) (ha : 0 < a) (hab : a ≤ b) : QReal :=
  QReal.mk (darbouxCSeq a b ha hab)

theorem darbouxLo_le_intInv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) :
    QReal.ofRat (darbouxLo a b M) ≤ intInv a b ha hab := by
  intro ε hε
  have hc : 0 ≤ ((b - a) * (b - a)) / (a * a) :=
    rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (rat_mul_pos ha ha)
  obtain ⟨N, hNpos, hNlt⟩ := rat_exists_div_lt hc hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.const, darbouxCSeq]
  have h1 := darbouxLo_le_darbouxHi_any ha hab hM (Nat.succ_pos n)
  have h2 := darbouxHi_sub_darbouxLo_le ha hab (Nat.succ_pos n)
  have hdiv : ((b - a) * (b - a)) / (((n + 1 : Nat) : Rat) * a * a) =
      (((b - a) * (b - a)) / (a * a)) / ((n + 1 : Nat) : Rat) := by
    rw [rat_div_div (by have := rat_mul_pos ha ha; grind) (by have := rat_natCast_pos (Nat.succ_pos n); grind)]
    congr 1; grind
  have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNpos)
    (Rat.natCast_le_natCast.mpr (by omega : N ≤ n + 1))
  grind

theorem intInv_le_darbouxHi {a b : Rat} (ha : 0 < a) (hab : a ≤ b) {M : Nat} (hM : 0 < M) :
    intInv a b ha hab ≤ QReal.ofRat (darbouxHi a b M) := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  simp only [CSeq.const, darbouxCSeq]
  have h1 := darbouxLo_le_darbouxHi_any ha hab (Nat.succ_pos n) hM
  grind

theorem intInv_self {a : Rat} (ha : 0 < a) : intInv a a ha (by grind) = 0 := by
  refine Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  have h0 : darbouxLo a a (n + 1) = 0 := by
    unfold darbouxLo
    have : (fun j => (a - a) / (((n + 1 : Nat) : Rat) * a + ((j + 1 : Nat) : Rat) * (a - a))) =
        (fun _ => (0 : Rat)) := by
      funext j; rw [show a - a = 0 by grind, Rat.div_def, Rat.zero_mul]
    rw [this, sumRange_const]; grind
  simp only [darbouxCSeq, CSeq.const, h0, Rat.sub_self, rat_abs_zero]; exact hε

theorem intInv_scale {a b c : Rat} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b) :
    intInv (c * a) (c * b) (rat_mul_pos hc ha) (Rat.mul_le_mul_of_nonneg_left hab (by grind)) =
      intInv a b ha hab := by
  refine Quot.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  simp only [darbouxCSeq]
  rw [darbouxLo_scale hc ha hab (Nat.succ_pos n)]
  rw [show darbouxLo a b (n + 1) - darbouxLo a b (n + 1) = 0 by grind, rat_abs_zero]; exact hε

/-- Exact rational ratio matching: for any two positive rationals `d1, d2`, there exist positive
    naturals `p, r` with `d1 * r = d2 * p`. -/
theorem rat_exists_nat_ratio {d1 d2 : Rat} (h1 : 0 < d1) (h2 : 0 < d2) :
    ∃ p r : Nat, 0 < p ∧ 0 < r ∧ d1 * (r : Rat) = d2 * (p : Rat) := by
  have hq : 0 < d1 / d2 := rat_div_pos h1 h2
  have hnum_pos : 0 < (d1 / d2).num := by
    have := (Rat.lt_iff 0 (d1 / d2)).mp hq; simpa using this
  let p := (d1 / d2).num.toNat
  let r := (d1 / d2).den
  have hp : 0 < p := by omega
  have hr : 0 < r := Nat.pos_of_ne_zero (d1 / d2).den_nz
  refine ⟨p, r, hp, hr, ?_⟩
  have hnum_eq : ((p : Nat) : Int) = (d1 / d2).num := by omega
  have hrat : (d1 / d2) = (p : Rat) / (r : Rat) := by
    have h := rat_eq_num_div_den (d1 / d2)
    rw [← hnum_eq, Rat.intCast_natCast] at h
    exact h
  calc d1 * (r : Rat) = ((d1 / d2) * d2) * (r : Rat) := by rw [rat_div_mul_cancel (by grind)]
    _ = ((p : Rat) / (r : Rat) * (r : Rat)) * d2 := by rw [hrat]; grind
    _ = (p : Rat) * d2 := by rw [rat_div_mul_cancel (by have := rat_natCast_pos hr; grind)]
    _ = d2 * (p : Rat) := by grind

theorem darbouxLo_split {a b c : Rat} {p r k : Nat}
    (hp : 0 < p) (hr : 0 < r) (_hk : 0 < k)
    (hratio : (b - a) * (r : Rat) = (c - b) * (p : Rat)) :
    darbouxLo a c (k * (p + r)) = darbouxLo a b (k * p) + darbouxLo b c (k * r) := by
  unfold darbouxLo
  rw [Nat.mul_add, sumRange_split]
  have hstep1 : (c - a) * (p : Rat) = (b - a) * ((p + r : Nat) : Rat) := by
    rw [Rat.natCast_add]; grind
  have hstep2 : (c - a) * (r : Rat) = (c - b) * ((p + r : Nat) : Rat) := by
    rw [Rat.natCast_add]; grind
  have hp_pos : (0 : Rat) < (p : Rat) := rat_natCast_pos hp
  have hr_pos : (0 : Rat) < (r : Rat) := rat_natCast_pos hr
  have hpr_pos : (0 : Rat) < ((p + r : Nat) : Rat) := rat_natCast_pos (Nat.add_pos_left hp r)
  have hca_eq1 : c - a = (((p + r : Nat) : Rat) / (p : Rat)) * (b - a) := by
    have hmul : (c - a) * (p : Rat) = ((((p + r : Nat) : Rat) / (p : Rat)) * (b - a)) * (p : Rat) := by
      rw [hstep1]
      calc (b - a) * ((p + r : Nat) : Rat)
          = (b - a) * ((((p + r : Nat) : Rat) / (p : Rat)) * (p : Rat)) := by
              rw [rat_div_mul_cancel (by grind)]
        _ = ((((p + r : Nat) : Rat) / (p : Rat)) * (b - a)) * (p : Rat) := by grind
    have h2 := congrArg (· / (p : Rat)) hmul
    rwa [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at h2
  have hca_eq2 : c - a = (((p + r : Nat) : Rat) / (r : Rat)) * (c - b) := by
    have hmul : (c - a) * (r : Rat) = ((((p + r : Nat) : Rat) / (r : Rat)) * (c - b)) * (r : Rat) := by
      rw [hstep2]
      calc (c - b) * ((p + r : Nat) : Rat)
          = (c - b) * ((((p + r : Nat) : Rat) / (r : Rat)) * (r : Rat)) := by
              rw [rat_div_mul_cancel (by grind)]
        _ = ((((p + r : Nat) : Rat) / (r : Rat)) * (c - b)) * (r : Rat) := by grind
    have h2 := congrArg (· / (r : Rat)) hmul
    rwa [rat_mul_div_cancel (by grind), rat_mul_div_cancel (by grind)] at h2
  congr 1
  · refine sumRange_congr (k * p) _ _ fun j _ => ?_
    have h2 : ((k * (p + r) : Nat) : Rat) = (((p + r : Nat) : Rat) / (p : Rat)) * ((k * p : Nat) : Rat) := by
      simp only [Rat.natCast_mul]
      calc (k : Rat) * ((p + r : Nat) : Rat)
          = (k : Rat) * ((((p + r : Nat) : Rat) / (p : Rat)) * (p : Rat)) := by
              rw [rat_div_mul_cancel (by grind)]
        _ = (((p + r : Nat) : Rat) / (p : Rat)) * ((k : Rat) * (p : Rat)) := by grind
    have hmul : ((k * (p + r) : Nat) : Rat) * a + ((j + 1 : Nat) : Rat) * (c - a) =
        (((p + r : Nat) : Rat) / (p : Rat)) *
          (((k * p : Nat) : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a)) := by
      rw [hca_eq1, h2]; grind
    have hscale_ne : (((p + r : Nat) : Rat) / (p : Rat)) ≠ 0 := by
      have := rat_div_pos hpr_pos hp_pos; grind
    rw [← Nat.mul_add, hmul, hca_eq1]
    by_cases hden : ((k * p : Nat) : Rat) * a + ((j + 1 : Nat) : Rat) * (b - a) = 0
    · simp only [hden, Rat.mul_zero, Rat.div_def, show (0 : Rat)⁻¹ = 0 by grind]
    · exact rat_mul_div_mul_left hscale_ne hden
  · refine sumRange_congr (k * r) _ _ fun j _ => ?_
    have h2 : ((k * (p + r) : Nat) : Rat) = (((p + r : Nat) : Rat) / (r : Rat)) * ((k * r : Nat) : Rat) := by
      simp only [Rat.natCast_mul]
      calc (k : Rat) * ((p + r : Nat) : Rat)
          = (k : Rat) * ((((p + r : Nat) : Rat) / (r : Rat)) * (r : Rat)) := by
              rw [rat_div_mul_cancel (by grind)]
        _ = (((p + r : Nat) : Rat) / (r : Rat)) * ((k : Rat) * (r : Rat)) := by grind
    have hkp : ((k * p : Nat) : Rat) * (c - a) =
        (((p + r : Nat) : Rat) / (r : Rat)) * (((k * r : Nat) : Rat) * (b - a)) := by
      simp only [Rat.natCast_mul]
      calc (k : Rat) * (p : Rat) * (c - a)
          = (k : Rat) * ((b - a) * ((p + r : Nat) : Rat)) := by
              rw [Rat.mul_assoc, Rat.mul_comm (p : Rat) (c - a), hstep1]
        _ = (k : Rat) * ((b - a) * ((((p + r : Nat) : Rat) / (r : Rat)) * (r : Rat))) := by
              rw [rat_div_mul_cancel (by grind)]
        _ = (((p + r : Nat) : Rat) / (r : Rat)) * ((k : Rat) * (r : Rat) * (b - a)) := by grind
    have hsplit : ((k * p + j + 1 : Nat) : Rat) * (c - a) =
        ((k * p : Nat) : Rat) * (c - a) + ((j + 1 : Nat) : Rat) * (c - a) := by
      simp only [Rat.natCast_add]; grind
    have hmul : ((k * (p + r) : Nat) : Rat) * a + (((k * p + j + 1 : Nat) : Rat)) * (c - a) =
        (((p + r : Nat) : Rat) / (r : Rat)) *
          (((k * r : Nat) : Rat) * b + ((j + 1 : Nat) : Rat) * (c - b)) := by
      rw [hsplit, hkp, h2, hca_eq2]; grind
    have hscale_ne : (((p + r : Nat) : Rat) / (r : Rat)) ≠ 0 := by
      have := rat_div_pos hpr_pos hr_pos; grind
    rw [← Nat.mul_add, hmul, hca_eq2]
    by_cases hden : ((k * r : Nat) : Rat) * b + ((j + 1 : Nat) : Rat) * (c - b) = 0
    · simp only [hden, Rat.mul_zero, Rat.div_def, show (0 : Rat)⁻¹ = 0 by grind]
    · exact rat_mul_div_mul_left hscale_ne hden

theorem intInv_add {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    intInv a b ha hab + intInv b c (by grind) hbc = intInv a c ha (by grind) := by
  by_cases h1 : a = b
  · subst h1; rw [intInv_self ha, QReal.zero_add]
  by_cases h2 : b = c
  · subst h2; rw [intInv_self (by grind), QReal.add_zero]
  have hd1 : 0 < b - a := by grind
  have hd2 : 0 < c - b := by grind
  obtain ⟨p, r, hp, hr, hratio⟩ := rat_exists_nat_ratio hd1 hd2
  have hle1 : intInv a b ha hab + intInv b c (by grind) hbc ≤ intInv a c ha (by grind) := by
    -- For every k > 0: darbouxLo a b (k*p) + darbouxLo b c (k*r) = darbouxLo a c (k*(p+r)) ≤ intInv a c.
    -- Use Cauchy limit directly via QReal.le_trans with darbouxHi!
    have hstep : ∀ k : Nat, 0 < k →
        intInv a b ha hab + intInv b c (by grind) hbc ≤
          intInv a c ha (by grind) +
          QReal.ofRat ((darbouxHi a b (k * p) - darbouxLo a b (k * p)) +
                       (darbouxHi b c (k * r) - darbouxLo b c (k * r))) := by
      intro k hk
      have hkp : 0 < k * p := Nat.mul_pos hk hp
      have hkr : 0 < k * r := Nat.mul_pos hk hr
      have hkpr : 0 < k * (p + r) := Nat.mul_pos hk (Nat.add_pos_left hp r)
      have hhi1 := intInv_le_darbouxHi ha hab hkp
      have hhi2 := intInv_le_darbouxHi (by grind : 0 < b) hbc hkr
      have hlo3 := darbouxLo_le_intInv ha (by grind : a ≤ c) hkpr
      rw [darbouxLo_split hp hr hk hratio] at hlo3
      have hsum := QReal.add_le_add hhi1 hhi2
      have hrew : QReal.ofRat (darbouxHi a b (k * p)) + QReal.ofRat (darbouxHi b c (k * r)) =
          QReal.ofRat (darbouxLo a b (k * p) + darbouxLo b c (k * r)) +
          QReal.ofRat ((darbouxHi a b (k * p) - darbouxLo a b (k * p)) +
                       (darbouxHi b c (k * r) - darbouxLo b c (k * r))) := by
        rw [← QReal.ofRat_add, ← QReal.ofRat_add]; congr 1; grind
      rw [hrew] at hsum
      exact QReal.le_trans hsum (QReal.add_le_add hlo3 (QReal.le_refl _))
    intro ε hε
    have hε3 : 0 < ε / 3 := rat_div_pos hε (by decide)
    have hc1 : 0 ≤ ((b - a) * (b - a)) / (a * a) :=
      rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (rat_mul_pos ha ha)
    have hc2 : 0 ≤ ((c - b) * (c - b)) / (b * b) :=
      rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (rat_mul_pos (by grind) (by grind))
    obtain ⟨K1, hK1p, hK1⟩ := rat_exists_div_lt hc1 hε3
    obtain ⟨K2, hK2p, hK2⟩ := rat_exists_div_lt hc2 hε3
    let k := max K1 K2
    have hk : 0 < k := Nat.lt_of_lt_of_le hK1p (Nat.le_max_left _ _)
    have hw1 : darbouxHi a b (k * p) - darbouxLo a b (k * p) < ε / 3 := by
      have hle := darbouxHi_sub_darbouxLo_le ha hab (Nat.mul_pos hk hp)
      have hdiv : ((b - a) * (b - a)) / (((k * p : Nat) : Rat) * a * a) =
          (((b - a) * (b - a)) / (a * a)) / ((k * p : Nat) : Rat) := by
        rw [rat_div_div (by have := rat_mul_pos ha ha; grind) (by have := rat_natCast_pos (Nat.mul_pos hk hp); grind)]
        congr 1; grind
      have hKle : (K1 : Rat) ≤ ((k * p : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_left K1 K2) (Nat.le_mul_of_pos_right k hp))
      have hmono := rat_div_le_div_of_nonneg_left hc1 (rat_natCast_pos hK1p) hKle
      grind
    have hw2 : darbouxHi b c (k * r) - darbouxLo b c (k * r) < ε / 3 := by
      have hle := darbouxHi_sub_darbouxLo_le (by grind : 0 < b) hbc (Nat.mul_pos hk hr)
      have hdiv : ((c - b) * (c - b)) / (((k * r : Nat) : Rat) * b * b) =
          (((c - b) * (c - b)) / (b * b)) / ((k * r : Nat) : Rat) := by
        rw [rat_div_div (by have := rat_mul_pos (by grind : 0 < b) (by grind : 0 < b); grind)
                        (by have := rat_natCast_pos (Nat.mul_pos hk hr); grind)]
        congr 1; grind
      have hKle : (K2 : Rat) ≤ ((k * r : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_max_right K1 K2) (Nat.le_mul_of_pos_right k hr))
      have hmono := rat_div_le_div_of_nonneg_left hc2 (rat_natCast_pos hK2p) hKle
      grind
    obtain ⟨N, hN⟩ := hstep k hk (ε / 3) hε3
    refine ⟨N, fun n hn => ?_⟩
    have hNn := hN n hn
    simp only [CSeq.add, CSeq.const] at hNn ⊢
    grind
  have hle2 : intInv a c ha (by grind) ≤ intInv a b ha hab + intInv b c (by grind) hbc := by
    have hstep : ∀ k : Nat, 0 < k →
        intInv a c ha (by grind) ≤
          (intInv a b ha hab + intInv b c (by grind) hbc) +
          QReal.ofRat (darbouxHi a c (k * (p + r)) - darbouxLo a c (k * (p + r))) := by
      intro k hk
      have hkp : 0 < k * p := Nat.mul_pos hk hp
      have hkr : 0 < k * r := Nat.mul_pos hk hr
      have hkpr : 0 < k * (p + r) := Nat.mul_pos hk (Nat.add_pos_left hp r)
      have hhi3 := intInv_le_darbouxHi ha (by grind : a ≤ c) hkpr
      have hlo1 := darbouxLo_le_intInv ha hab hkp
      have hlo2 := darbouxLo_le_intInv (by grind : 0 < b) hbc hkr
      have hsum := QReal.add_le_add hlo1 hlo2
      rw [← QReal.ofRat_add, ← darbouxLo_split hp hr hk hratio] at hsum
      have hrew : QReal.ofRat (darbouxHi a c (k * (p + r))) =
          QReal.ofRat (darbouxLo a c (k * (p + r))) +
          QReal.ofRat (darbouxHi a c (k * (p + r)) - darbouxLo a c (k * (p + r))) := by
        rw [← QReal.ofRat_add]; congr 1; grind
      rw [hrew] at hhi3
      exact QReal.le_trans hhi3 (QReal.add_le_add hsum (QReal.le_refl _))
    intro ε hε
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    have hc3 : 0 ≤ ((c - a) * (c - a)) / (a * a) :=
      rat_div_nonneg (rat_mul_nonneg (by grind) (by grind)) (rat_mul_pos ha ha)
    obtain ⟨K, hKp, hK⟩ := rat_exists_div_lt hc3 hε2
    have hw3 : darbouxHi a c (K * (p + r)) - darbouxLo a c (K * (p + r)) < ε / 2 := by
      have hle := darbouxHi_sub_darbouxLo_le ha (by grind : a ≤ c) (Nat.mul_pos hKp (Nat.add_pos_left hp r))
      have hdiv : ((c - a) * (c - a)) / (((K * (p + r) : Nat) : Rat) * a * a) =
          (((c - a) * (c - a)) / (a * a)) / ((K * (p + r) : Nat) : Rat) := by
        rw [rat_div_div (by have := rat_mul_pos ha ha; grind)
                        (by have := rat_natCast_pos (Nat.mul_pos hKp (Nat.add_pos_left hp r)); grind)]
        congr 1; grind
      have hKle : (K : Rat) ≤ ((K * (p + r) : Nat) : Rat) :=
        Rat.natCast_le_natCast.mpr (Nat.le_mul_of_pos_right K (Nat.add_pos_left hp r))
      have hmono := rat_div_le_div_of_nonneg_left hc3 (rat_natCast_pos hKp) hKle
      grind
    obtain ⟨N, hN⟩ := hstep K hKp (ε / 2) hε2
    refine ⟨N, fun n hn => ?_⟩
    have hNn := hN n hn
    simp only [CSeq.add, CSeq.const] at hNn ⊢
    grind
  exact QReal.le_antisymm hle1 hle2

/-! ### Part 4: Natural Logarithm `ln : Rat → QReal` and Its Elementary Properties -/

def ln (x : Rat) : QReal :=
  if h1 : 1 ≤ x then intInv 1 x (by decide) h1
  else if h0 : 0 < x then -(intInv x 1 h0 (by grind))
  else 0

theorem ln_of_ge_one {x : Rat} (hx : 1 ≤ x) : ln x = intInv 1 x (by decide) hx := by
  simp [ln, hx]

theorem ln_of_lt_one {x : Rat} (h0 : 0 < x) (h1 : x < 1) :
    ln x = -(intInv x 1 h0 (by grind)) := by
  have hnot : ¬(1 ≤ x) := by grind
  simp [ln, hnot, h0]

theorem ln_one : ln 1 = 0 := by
  rw [ln_of_ge_one (by decide), intInv_self (by decide)]

theorem ln_intInv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    intInv a b ha hab = ln (b / a) := by
  have hge : 1 ≤ b / a := by rw [rat_le_div_iff ha]; grind
  rw [ln_of_ge_one hge]
  have hsc := intInv_scale (rat_inv_pos ha) ha hab
  have h1 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a (by grind)
  have h2 : a⁻¹ * b = b / a := by rw [Rat.div_def, Rat.mul_comm]
  simpa [h1, h2] using hsc.symm

theorem ln_inv {x : Rat} (hx : 0 < x) : ln x⁻¹ = -ln x := by
  by_cases h1 : 1 ≤ x
  · by_cases heq : x = 1
    · subst heq; rw [show (1 : Rat)⁻¹ = 1 by grind, ln_one]
      rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel]
    · have hinv_pos : 0 < x⁻¹ := rat_inv_pos hx
      have hinv_lt : x⁻¹ < 1 := by
        have hlt : 1 < x := by grind
        have := Rat.mul_lt_mul_of_pos_right hlt hinv_pos
        rwa [Rat.one_mul, Rat.mul_inv_cancel x (by grind)] at this
      rw [ln_of_lt_one hinv_pos hinv_lt, ln_of_ge_one h1]
      congr 1
      have hsc := intInv_scale hx hinv_pos (by grind : x⁻¹ ≤ 1)
      simpa [Rat.mul_inv_cancel x (by grind), Rat.mul_one] using hsc.symm
  · have hlt : x < 1 := by grind
    have hinv_ge : 1 ≤ x⁻¹ := by
      have := Rat.mul_le_mul_of_nonneg_left (by grind : x ≤ 1) (by have := rat_inv_pos hx; grind : 0 ≤ x⁻¹)
      rwa [Rat.inv_mul_cancel x (by grind), Rat.mul_one] at this
    rw [ln_of_ge_one hinv_ge, ln_of_lt_one hx hlt, QReal.neg_neg]
    have hsc := intInv_scale hx (by decide : (0 : Rat) < 1) hinv_ge
    simpa [Rat.mul_one, Rat.mul_inv_cancel x (by grind)] using hsc.symm

theorem ln_mul {x y : Rat} (hx : 0 < x) (hy : 0 < y) : ln (x * y) = ln x + ln y := by
  suffices hge : ∀ a b : Rat, 1 ≤ a → 0 < b → ln (a * b) = ln a + ln b by
    by_cases h1 : 1 ≤ x
    · exact hge x y h1 hy
    · have hinv : 1 ≤ x⁻¹ := by
        have := Rat.mul_le_mul_of_nonneg_left (by grind : x ≤ 1) (by have := rat_inv_pos hx; grind : 0 ≤ x⁻¹)
        rwa [Rat.inv_mul_cancel x (by grind), Rat.mul_one] at this
      have hm := hge x⁻¹ (x * y) hinv (rat_mul_pos hx hy)
      have hcan : x⁻¹ * (x * y) = y := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel x (by grind), Rat.one_mul]
      rw [hcan, ln_inv hx] at hm
      -- hm : ln y = -ln x + ln (x * y)
      calc ln (x * y) = ln x + (-ln x + ln (x * y)) := by rw [← QReal.add_assoc, QReal.add_neg_cancel, QReal.zero_add]
        _ = ln x + ln y := by rw [← hm]
  intro a b ha hb
  have ha0 : 0 < a := by grind
  by_cases hb1 : 1 ≤ b
  · have hab : 1 ≤ a * b := by
      have := Rat.mul_le_mul_of_nonneg_left hb1 (by grind : 0 ≤ a); grind
    rw [ln_of_ge_one hab, ln_of_ge_one ha, ln_of_ge_one hb1]
    have hadd := intInv_add (by decide : (0 : Rat) < 1) ha (by
      have := Rat.mul_le_mul_of_nonneg_left hb1 (by grind : 0 ≤ a); simpa using this : a ≤ a * b)
    have hsc := intInv_scale ha0 (by decide : (0 : Rat) < 1) hb1
    simp only [Rat.mul_one] at hsc
    rw [hsc] at hadd
    exact hadd.symm
  · by_cases hab : 1 ≤ a * b
    · have hle : a * b ≤ a := by
        have := Rat.mul_le_mul_of_nonneg_left (by grind : b ≤ 1) (by grind : 0 ≤ a); simpa using this
      rw [ln_of_ge_one hab, ln_of_ge_one ha, ln_of_lt_one hb (by grind)]
      have hadd := intInv_add (by decide : (0 : Rat) < 1) hab hle
      have hsc := intInv_scale ha0 hb (by grind : b ≤ 1)
      simp only [Rat.mul_one] at hsc
      rw [hsc] at hadd
      calc intInv 1 (a * b) (by decide) hab
          = (intInv 1 (a * b) (by decide) hab + intInv b 1 hb (by grind)) + -(intInv b 1 hb (by grind)) := by
              rw [QReal.add_assoc, QReal.add_neg_cancel, QReal.add_zero]
        _ = intInv 1 a (by decide) ha + -(intInv b 1 hb (by grind)) := by rw [hadd]
    · have hab_pos : 0 < a * b := rat_mul_pos ha0 hb
      have hle : b ≤ a * b := by
        have := rat_mul_le_mul_of_nonneg_right ha (by grind : 0 ≤ b); simpa using this
      rw [ln_of_lt_one hab_pos (by grind), ln_of_ge_one ha, ln_of_lt_one hb (by grind)]
      have hadd := intInv_add hb hle (by grind : a * b ≤ 1)
      have hsc := intInv_scale hb (by decide : (0 : Rat) < 1) ha
      simp only [Rat.mul_one, Rat.mul_comm b a] at hsc
      rw [hsc] at hadd
      -- hadd : intInv 1 a + intInv (a*b) 1 = intInv b 1
      calc -(intInv (a * b) 1 hab_pos (by grind))
          = intInv 1 a (by decide) ha + -(intInv 1 a (by decide) ha + intInv (a * b) 1 hab_pos (by grind)) := by
              rw [QReal.neg_add, ← QReal.add_assoc, QReal.add_neg_cancel, QReal.zero_add]
        _ = intInv 1 a (by decide) ha + -(intInv b 1 hb (by grind)) := by rw [hadd]

theorem ln_div {x y : Rat} (hx : 0 < x) (hy : 0 < y) : ln (x / y) = ln x - ln y := by
  rw [Rat.div_def, ln_mul hx (rat_inv_pos hy), ln_inv hy, QReal.sub_eq_add_neg]

theorem ln_pow {x : Rat} (hx : 0 < x) (k : Nat) : ln (x ^ k) = (k : Rat) • ln x := by
  induction k with
  | zero => simp [ln_one, QReal.zero_smul]
  | succ m ih =>
    rw [Rat.pow_succ, ln_mul (rat_pow_pos hx m) hx, ih, Rat.natCast_add, QReal.add_smul]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, QReal.one_smul]

theorem ln_le_sub_one {x : Rat} (hx : 0 < x) : ln x ≤ QReal.ofRat (x - 1) := by
  by_cases h1 : 1 ≤ x
  · rw [ln_of_ge_one h1]
    have hhi := intInv_le_darbouxHi (by decide : (0 : Rat) < 1) h1 (M := 1) (by decide)
    have hval : darbouxHi 1 x 1 = x - 1 := by
      simp only [darbouxHi, sumRange]
      rw [show ((1 : Nat) : Rat) = 1 from rfl, show ((0 : Nat) : Rat) = 0 from rfl]; grind
    rwa [hval] at hhi
  · rw [ln_of_lt_one hx (by grind)]
    have hlo := darbouxLo_le_intInv hx (by grind : x ≤ 1) (M := 1) (by decide)
    have hval : darbouxLo x 1 1 = 1 - x := by
      simp only [darbouxLo, sumRange]
      rw [show ((1 : Nat) : Rat) = 1 from rfl]
      rw [show 1 * x + 1 * (1 - x) = 1 by grind]; grind
    rw [hval] at hlo
    have hneg := QReal.neg_le_neg hlo
    rwa [← QReal.ofRat_neg, show -(1 - x) = x - 1 by grind] at hneg

theorem ln_nonneg {x : Rat} (hx : 1 ≤ x) : 0 ≤ ln x := by
  rw [ln_of_ge_one hx]
  have hlo := darbouxLo_le_intInv (by decide : (0 : Rat) < 1) hx (M := 1) (by decide)
  have hval : 0 ≤ darbouxLo 1 x 1 := by
    simp only [darbouxLo, sumRange]
    rw [show ((1 : Nat) : Rat) = 1 from rfl]
    rw [show 0 + (x - 1) / (1 * 1 + 1 * (x - 1)) = (x - 1) / x by congr 1 <;> grind]
    exact rat_div_nonneg (by grind) (by grind)
  exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr hval) hlo

theorem ln_mono {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) : ln x ≤ ln y := by
  have hge : 1 ≤ y / x := by rw [rat_le_div_iff hx]; grind
  have hnn := ln_nonneg hge
  rw [ln_div (by grind) hx] at hnn
  exact QReal.sub_nonneg_iff.mp hnn

theorem le_of_ln_le {x y : Rat} (hx : 0 < x) (hy : 0 < y) (h : ln x ≤ ln y) : x ≤ y := by
  exact Classical.byContradiction fun hlt => by
    have hgt : y < x := by grind
    have hge : 1 ≤ x / y := by rw [rat_le_div_iff hy]; grind
    have hlo := darbouxLo_le_intInv (by decide : (0 : Rat) < 1) hge (M := 1) (by decide)
    rw [← ln_of_ge_one hge, ln_div hx hy] at hlo
    have hle0 : ln x - ln y ≤ 0 := QReal.sub_le_of_le_add (by simpa [QReal.zero_add] using h)
    have hrat := QReal.ofRat_le_ofRat.mp (QReal.le_trans hlo hle0)
    have hval : darbouxLo 1 (x / y) 1 = (x / y - 1) / (x / y) := by
      simp [darbouxLo, sumRange]
      congr 1; grind
    rw [hval] at hrat
    have hpos : 0 < (x / y - 1) / (x / y) := by
      have h1 : 1 < x / y := by
        have hm := Rat.mul_lt_mul_of_pos_right hgt (rat_inv_pos hy)
        rwa [Rat.mul_inv_cancel y (by grind), ← Rat.div_def] at hm
      exact rat_div_pos (by grind) (by grind)
    grind

/-! ### Part 5: Elementary Polynomial & Pinsker Bounds via Darboux Comparison -/

/-- For every `k : Nat` and `0 ≤ u ≤ v`:
    `(k + 1) * u^k * (v - u) ≤ v^(k+1) - u^(k+1) ≤ (k + 1) * v^k * (v - u)`. -/
theorem pow_sub_pow_bounds (k : Nat) {u v : Rat} (hu : 0 ≤ u) (huv : u ≤ v) :
    ((k + 1 : Nat) : Rat) * u ^ k * (v - u) ≤ v ^ (k + 1) - u ^ (k + 1) ∧
    v ^ (k + 1) - u ^ (k + 1) ≤ ((k + 1 : Nat) : Rat) * v ^ k * (v - u) := by
  have hv : 0 ≤ v := by grind
  induction k with
  | zero => simp
  | succ m ih =>
    have hident : v ^ (m + 2) - u ^ (m + 2) =
        v * (v ^ (m + 1) - u ^ (m + 1)) + u ^ (m + 1) * (v - u) := by
      rw [Rat.pow_succ v (m + 1), Rat.pow_succ u (m + 1)]; grind
    have hident2 : v ^ (m + 2) - u ^ (m + 2) =
        u * (v ^ (m + 1) - u ^ (m + 1)) + v ^ (m + 1) * (v - u) := by
      rw [Rat.pow_succ v (m + 1), Rat.pow_succ u (m + 1)]; grind
    constructor
    · rw [hident]
      have h1 := Rat.mul_le_mul_of_nonneg_left ih.1 hv
      have h2 : u * (((m + 1 : Nat) : Rat) * u ^ m * (v - u)) ≤
          v * (((m + 1 : Nat) : Rat) * u ^ m * (v - u)) :=
        rat_mul_le_mul_of_nonneg_right huv
          (rat_mul_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg hu m)) (by grind))
      have h3 : u * (((m + 1 : Nat) : Rat) * u ^ m * (v - u)) + u ^ (m + 1) * (v - u) =
          ((m + 2 : Nat) : Rat) * u ^ (m + 1) * (v - u) := by
        rw [Rat.pow_succ u m, Rat.natCast_add]; grind
      grind
    · rw [hident2]
      have h1 := Rat.mul_le_mul_of_nonneg_left ih.2 hu
      have h2 : u * (((m + 1 : Nat) : Rat) * v ^ m * (v - u)) ≤
          v * (((m + 1 : Nat) : Rat) * v ^ m * (v - u)) :=
        rat_mul_le_mul_of_nonneg_right huv
          (rat_mul_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg hv m)) (by grind))
      have h3 : v * (((m + 1 : Nat) : Rat) * v ^ m * (v - u)) + v ^ (m + 1) * (v - u) =
          ((m + 2 : Nat) : Rat) * v ^ (m + 1) * (v - u) := by
        rw [Rat.pow_succ v m, Rat.natCast_add]; grind
      grind

/-- Uniform grid power-sum bounds on `[0, x]`:
    `sum_{j=0}^{M-1} (x/M) (j x / M)^k ≤ x^(k+1)/(k+1) ≤ sum_{j=0}^{M-1} (x/M) ((j+1) x / M)^k`. -/
theorem sumRange_pow_bounds (k : Nat) {x : Rat} (hx : 0 ≤ x) {M : Nat} (hM : 0 < M) :
    sumRange M (fun j => (x / (M : Rat)) * ((j : Rat) * x / (M : Rat)) ^ k) ≤
      x ^ (k + 1) / ((k + 1 : Nat) : Rat) ∧
    x ^ (k + 1) / ((k + 1 : Nat) : Rat) ≤
      sumRange M (fun j => (x / (M : Rat)) * (((j + 1 : Nat) : Rat) * x / (M : Rat)) ^ k) := by
  have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
  have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  let grid (j : Nat) : Rat := (j : Rat) * x / (M : Rat)
  have hstep : ∀ j, grid (j + 1) - grid j = x / (M : Rat) := by
    intro j; simp only [grid, Rat.natCast_add, rat_div_sub_div]; congr 1; grind
  have htel : sumRange M (fun j => (grid (j + 1) ^ (k + 1) - grid j ^ (k + 1)) / ((k + 1 : Nat) : Rat)) =
      x ^ (k + 1) / ((k + 1 : Nat) : Rat) := by
    have h1 := sumRange_telescope M (fun j => grid j ^ (k + 1) / ((k + 1 : Nat) : Rat))
    have h2 : sumRange M (fun j => (grid (j + 1) ^ (k + 1) - grid j ^ (k + 1)) / ((k + 1 : Nat) : Rat)) =
        sumRange M (fun j => grid (j + 1) ^ (k + 1) / ((k + 1 : Nat) : Rat) - grid j ^ (k + 1) / ((k + 1 : Nat) : Rat)) := by
      congr 1; funext j; exact rat_div_sub_div.symm
    rw [h2, h1]
    have h0 : grid 0 = 0 := by simp only [grid]; rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
    have hM' : grid M = x := by
      simp only [grid]; rw [Rat.mul_comm (M : Rat) x, rat_mul_div_cancel (by grind)]
    rw [h0, hM', show (0 : Rat) ^ (k + 1) = 0 by rw [Rat.pow_succ]; grind]
    grind
  rw [← htel]
  constructor
  · refine sumRange_mono M _ _ fun j _ => ?_
    have hgu : 0 ≤ grid j := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg j) hx) hMpos
    have hle : grid j ≤ grid (j + 1) := by
      have hs := hstep j; have := rat_div_nonneg hx hMpos; grind
    have hb := (pow_sub_pow_bounds k hgu hle).1
    rw [hstep j] at hb
    rw [rat_le_div_iff hkpos]
    have hrew : (x / (M : Rat)) * grid j ^ k * ((k + 1 : Nat) : Rat) =
        ((k + 1 : Nat) : Rat) * grid j ^ k * (x / (M : Rat)) := by grind
    rw [hrew]; exact hb
  · refine sumRange_mono M _ _ fun j _ => ?_
    have hgu : 0 ≤ grid j := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg j) hx) hMpos
    have hle : grid j ≤ grid (j + 1) := by
      have hs := hstep j; have := rat_div_nonneg hx hMpos; grind
    have hb := (pow_sub_pow_bounds k hgu hle).2
    rw [hstep j] at hb
    rw [rat_div_le_iff hkpos]
    have hrew : (x / (M : Rat)) * grid (j + 1) ^ k * ((k + 1 : Nat) : Rat) =
        ((k + 1 : Nat) : Rat) * grid (j + 1) ^ k * (x / (M : Rat)) := by grind
    rw [hrew]; exact hb

theorem sumRange_rev (n : Nat) (f : Nat → Rat) :
    sumRange n (fun j => f (n - 1 - j)) = sumRange n f := by
  suffices ∀ k, k ≤ n → sumRange k (fun j => f (n - 1 - j)) + sumRange (n - k) f = sumRange n f by
    have := this n (Nat.le_refl n)
    rw [Nat.sub_self, show sumRange 0 f = 0 from rfl] at this; grind
  intro k hk
  induction k with
  | zero => simp only [sumRange, Nat.sub_zero]; grind
  | succ t ih =>
    have hsplit : n - t = (n - (t + 1)) + 1 := by omega
    have h1 := ih (by omega)
    rw [hsplit, sumRange] at h1
    rw [sumRange]
    have heq : n - 1 - t = n - (t + 1) := by omega
    rw [heq]; grind

/-- `-ln (1 - x) ≥ x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6` for `0 ≤ x < 1`. -/
theorem neg_ln_one_sub_ge_sum6 {x : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    QReal.ofRat (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6) ≤
      -ln (1 - x) := by
  by_cases hxz : x = 0
  · subst hxz
    rw [show (1 - 0 : Rat) = 1 by grind, ln_one]
    rw [show (0 + 0 ^ 2 / 2 + 0 ^ 3 / 3 + 0 ^ 4 / 4 + 0 ^ 5 / 5 + 0 ^ 6 / 6 : Rat) = 0 by grind]
    rw [← QReal.zero_add (-(0 : QReal)), QReal.add_neg_cancel]; exact QReal.le_refl 0
  have hpos : 0 < 1 - x := by grind
  rw [ln_of_lt_one hpos (by grind), QReal.neg_neg]
  have hstep : ∀ M : Nat, 0 < M →
      x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6 ≤ darbouxHi (1 - x) 1 M := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    have hb0 := (sumRange_pow_bounds 0 hx0 hM).2
    have hb1 := (sumRange_pow_bounds 1 hx0 hM).2
    have hb2 := (sumRange_pow_bounds 2 hx0 hM).2
    have hb3 := (sumRange_pow_bounds 3 hx0 hM).2
    have hb4 := (sumRange_pow_bounds 4 hx0 hM).2
    have hb5 := (sumRange_pow_bounds 5 hx0 hM).2
    have hsum_hi : darbouxHi (1 - x) 1 M =
        sumRange M (fun i => (x / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * x / (M : Rat))) := by
      rw [← sumRange_rev M (fun i => (x / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * x / (M : Rat)))]
      unfold darbouxHi
      refine sumRange_congr M _ _ fun j hj => ?_
      have hidx : M - 1 - j + 1 = M - j := by omega
      rw [hidx]
      have hMj : ((M - j : Nat) : Rat) = (M : Rat) - (j : Rat) := by
        have hadd : M - j + j = M := Nat.sub_add_cancel (by omega)
        have := congrArg (fun n : Nat => (n : Rat)) hadd
        rw [Rat.natCast_add] at this; grind
      have hnum : 1 - (1 - x) = x := by grind
      rw [hnum, hMj]
      have hden : 1 - ((M : Rat) - (j : Rat)) * x / (M : Rat) =
          ((M : Rat) * (1 - x) + (j : Rat) * x) / (M : Rat) := by
        have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by grind)]
        rw [h1, rat_div_sub_div]; congr 1; grind
      rw [hden]
      have hdpos : 0 < (M : Rat) * (1 - x) + (j : Rat) * x := by
        have := darboux_denom_pos hpos (by grind : 1 - x ≤ 1) hM j
        simpa [hnum] using this
      exact (rat_div_div_cancel (by grind) (by grind)).symm
    rw [hsum_hi]
    have hpoly_le :
        sumRange M (fun i =>
          (x / (M : Rat)) * (1 + (((i + 1 : Nat) : Rat) * x / (M : Rat))
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 2
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 3
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 4
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 5)) ≤
        sumRange M (fun i => (x / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * x / (M : Rat))) := by
      refine sumRange_mono M _ _ fun i hi => ?_
      let u : Rat := ((i + 1 : Nat) : Rat) * x / (M : Rat)
      change (x / (M : Rat)) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5) ≤ (x / (M : Rat)) / (1 - u)
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) hx0) hMpos
      have hu_le : u ≤ x := by
        rw [rat_div_le_iff hMpos, Rat.mul_comm x (M : Rat)]
        exact rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hx0
      have h1u : 0 < 1 - u := by grind
      rw [rat_le_div_iff h1u]
      have hgeom : (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5) * (1 - u) = 1 - u ^ 6 := by grind
      have hu6 : 0 ≤ u ^ 6 := rat_pow_nonneg hu0 6
      have hmul : (x / (M : Rat)) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5) * (1 - u) =
          (x / (M : Rat)) * (1 - u ^ 6) := by rw [Rat.mul_assoc, hgeom]
      rw [hmul]
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - u ^ 6 ≤ 1) (rat_div_nonneg hx0 hMpos)
      simpa using this
    have hsum_split :
        sumRange M (fun i =>
          (x / (M : Rat)) * (1 + (((i + 1 : Nat) : Rat) * x / (M : Rat))
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 2
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 3
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 4
            + (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 5)) =
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 0) +
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 1) +
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 2) +
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 3) +
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 4) +
        sumRange M (fun i => (x / (M : Rat)) * (((i + 1 : Nat) : Rat) * x / (M : Rat)) ^ 5) := by
      simp only [← sumRange_add]
      congr 1; funext i; grind
    rw [hsum_split] at hpoly_le
    have hpow1 : x ^ 1 / ((1 : Nat) : Rat) = x := by rw [show ((1 : Nat) : Rat) = 1 from rfl]; grind
    have hpow2 : x ^ 2 / ((2 : Nat) : Rat) = x ^ 2 / 2 := rfl
    have hpow3 : x ^ 3 / ((3 : Nat) : Rat) = x ^ 3 / 3 := rfl
    have hpow4 : x ^ 4 / ((4 : Nat) : Rat) = x ^ 4 / 4 := rfl
    have hpow5 : x ^ 5 / ((5 : Nat) : Rat) = x ^ 5 / 5 := rfl
    have hpow6 : x ^ 6 / ((6 : Nat) : Rat) = x ^ 6 / 6 := rfl
    grind
  -- Now pass from `∀ M > 0, S ≤ darbouxHi (1 - x) 1 M` to `ofRat S ≤ intInv (1 - x) 1`!
  intro ε hε
  have hc : 0 ≤ (x * x) / ((1 - x) * (1 - x)) :=
    rat_div_nonneg (rat_mul_nonneg hx0 hx0) (rat_mul_pos hpos hpos)
  obtain ⟨N, hNp, hNlt⟩ := rat_exists_div_lt hc hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.const, darbouxCSeq]
  have h1 := hstep (n + 1) (Nat.succ_pos n)
  have h2 := darbouxHi_sub_darbouxLo_le hpos (by grind : 1 - x ≤ 1) (Nat.succ_pos n)
  have hnum : 1 - (1 - x) = x := by grind
  rw [hnum] at h2
  have hdiv : (x * x) / (((n + 1 : Nat) : Rat) * (1 - x) * (1 - x)) =
      ((x * x) / ((1 - x) * (1 - x))) / ((n + 1 : Nat) : Rat) := by
    rw [rat_div_div (by have := rat_mul_pos hpos hpos; grind) (by have := rat_natCast_pos (Nat.succ_pos n); grind)]
    congr 1; grind
  have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNp)
    (Rat.natCast_le_natCast.mpr (by omega : N ≤ n + 1))
  grind

/-- `ln (1 + t) ≤ t - t^2/2 + t^3/3` for all `t ≥ 0`. -/
theorem ln_one_add_le_cubic {t : Rat} (ht : 0 ≤ t) :
    ln (1 + t) ≤ QReal.ofRat (t - t ^ 2 / 2 + t ^ 3 / 3) := by
  have hge : 1 ≤ 1 + t := by grind
  rw [ln_of_ge_one hge]
  -- For EVERY M > 0:
  --   darbouxLo 1 (1+t) M ≤ sum_{j=0}^{M-1} (t/M) * (1 - u_j + u_j^2) ?
  -- Use u_{j+1} = (j+1)*t/M:
  --   darbouxLo term is (t/M) / (1 + u_{j+1}) ≤ (t/M) * (1 - u_{j+1} + u_{j+1}^2)
  --   = (t/M)*1 - (t/M)*u_{j+1} + (t/M)*u_{j+1}^2.
  -- Notice:
  --   sum (t/M)*1 = t,
  --   sum (t/M)*u_{j+1} ≥ t^2/2 (upper sum of u^1!),
  --   sum (t/M)*u_{j+1}^2 = sum (t/M)*u_j^2 + (t/M)*t^2 ≤ t^3/3 + t^3/M!
  -- Taking M → ∞ gives `intInv 1 (1 + t) ≤ t - t^2/2 + t^3/3`!
  have hstep : ∀ M : Nat, 0 < M →
      darbouxLo 1 (1 + t) M ≤ t - t ^ 2 / 2 + t ^ 3 / 3 + t ^ 3 / (M : Rat) := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    have hlo_eq : darbouxLo 1 (1 + t) M =
        sumRange M (fun j => (t / (M : Rat)) / (1 + ((j + 1 : Nat) : Rat) * t / (M : Rat))) := by
      unfold darbouxLo
      congr 1; funext j
      have hnum : 1 + t - 1 = t := by grind
      rw [hnum]
      have hden : 1 + ((j + 1 : Nat) : Rat) * t / (M : Rat) =
          ((M : Rat) * 1 + ((j + 1 : Nat) : Rat) * t) / (M : Rat) := by
        have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by grind)]
        rw [h1, rat_div_add_div]; congr 1; grind
      rw [hden]
      have hdpos : 0 < (M : Rat) * 1 + ((j + 1 : Nat) : Rat) * t := by
        have := darboux_denom_pos (by decide : (0 : Rat) < 1) hge hM (j + 1)
        simpa [hnum] using this
      exact (rat_div_div_cancel (by grind) (by grind)).symm
    rw [hlo_eq]
    have hpw :
        sumRange M (fun j => (t / (M : Rat)) / (1 + ((j + 1 : Nat) : Rat) * t / (M : Rat))) ≤
        sumRange M (fun j => (t / (M : Rat)) * (1 - ((j + 1 : Nat) : Rat) * t / (M : Rat)
          + (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 2)) := by
      refine sumRange_mono M _ _ fun j _ => ?_
      let u : Rat := ((j + 1 : Nat) : Rat) * t / (M : Rat)
      change (t / (M : Rat)) / (1 + u) ≤ (t / (M : Rat)) * (1 - u + u ^ 2)
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) ht) hMpos
      have h1u : 0 < 1 + u := by grind
      rw [rat_div_le_iff h1u]
      have hident : (1 - u + u ^ 2) * (1 + u) = 1 + u ^ 3 := by grind
      have hu3 : 0 ≤ u ^ 3 := rat_pow_nonneg hu0 3
      rw [Rat.mul_assoc, hident]
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 ≤ 1 + u ^ 3) (rat_div_nonneg ht hMpos)
      simpa using this
    have hsplit :
        sumRange M (fun j => (t / (M : Rat)) * (1 - ((j + 1 : Nat) : Rat) * t / (M : Rat)
          + (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 2)) =
        sumRange M (fun _ => t / (M : Rat))
        - sumRange M (fun j => (t / (M : Rat)) * (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 1)
        + sumRange M (fun j => (t / (M : Rat)) * (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 2) := by
      rw [← sumRange_sub, ← sumRange_add]; congr 1; funext j; grind
    have hs0 : sumRange M (fun _ => t / (M : Rat)) = t := by
      rw [sumRange_const, Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have hs1 : t ^ 2 / 2 ≤ sumRange M (fun j => (t / (M : Rat)) * (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 1) := by
      simpa using (sumRange_pow_bounds 1 ht hM).2
    have hshift :
        sumRange M (fun j => (t / (M : Rat)) * (((j + 1 : Nat) : Rat) * t / (M : Rat)) ^ 2) -
        sumRange M (fun j => (t / (M : Rat)) * ((j : Rat) * t / (M : Rat)) ^ 2) =
        t ^ 3 / (M : Rat) := by
      rw [← sumRange_sub]
      have htel := sumRange_telescope M (fun j => (t / (M : Rat)) * ((j : Rat) * t / (M : Rat)) ^ 2)
      rw [htel]
      have h0 : ((0 : Nat) : Rat) * t / (M : Rat) = 0 := by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
      have hM' : (M : Rat) * t / (M : Rat) = t := by rw [Rat.mul_comm, rat_mul_div_cancel (by grind)]
      rw [h0, hM']
      rw [show (0 : Rat) ^ 2 = 0 by decide]
      rw [Rat.div_def, Rat.div_def]; grind
    have hs2 : sumRange M (fun j => (t / (M : Rat)) * ((j : Rat) * t / (M : Rat)) ^ 2) ≤ t ^ 3 / 3 := by
      simpa using (sumRange_pow_bounds 2 ht hM).1
    grind
  intro ε hε
  have hc : 0 ≤ t ^ 3 := rat_pow_nonneg ht 3
  obtain ⟨N, hNp, hNlt⟩ := rat_exists_div_lt hc hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [darbouxCSeq, CSeq.const]
  have h1 := hstep (n + 1) (Nat.succ_pos n)
  have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNp)
    (Rat.natCast_le_natCast.mpr (by omega : N ≤ n + 1))
  grind

/-- `t - t^2/2 ≤ ln (1 + t)` for all `t ≥ 0`. -/
theorem ln_one_add_ge_quad {t : Rat} (ht : 0 ≤ t) :
    QReal.ofRat (t - t ^ 2 / 2) ≤ ln (1 + t) := by
  have hge : 1 ≤ 1 + t := by grind
  rw [ln_of_ge_one hge]
  have hstep : ∀ M : Nat, 0 < M →
      t - t ^ 2 / 2 ≤ darbouxHi 1 (1 + t) M := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    have hhi_eq : darbouxHi 1 (1 + t) M =
        sumRange M (fun j => (t / (M : Rat)) / (1 + (j : Rat) * t / (M : Rat))) := by
      unfold darbouxHi
      congr 1; funext j
      have hnum : 1 + t - 1 = t := by grind
      rw [hnum]
      have hden : 1 + (j : Rat) * t / (M : Rat) = ((M : Rat) * 1 + (j : Rat) * t) / (M : Rat) := by
        have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by grind)]
        rw [h1, rat_div_add_div]; congr 1; grind
      rw [hden]
      have hdpos : 0 < (M : Rat) * 1 + (j : Rat) * t := by
        have := darboux_denom_pos (by decide : (0 : Rat) < 1) hge hM j
        simpa [hnum] using this
      exact (rat_div_div_cancel (by grind) (by grind)).symm
    rw [hhi_eq]
    have hpw :
        sumRange M (fun j => (t / (M : Rat)) * (1 - (j : Rat) * t / (M : Rat))) ≤
        sumRange M (fun j => (t / (M : Rat)) / (1 + (j : Rat) * t / (M : Rat))) := by
      refine sumRange_mono M _ _ fun j _ => ?_
      let u : Rat := (j : Rat) * t / (M : Rat)
      change (t / (M : Rat)) * (1 - u) ≤ (t / (M : Rat)) / (1 + u)
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) ht) hMpos
      have h1u : 0 < 1 + u := by grind
      rw [rat_le_div_iff h1u, Rat.mul_assoc, show (1 - u) * (1 + u) = 1 - u ^ 2 by grind]
      have hu2 : 0 ≤ u ^ 2 := rat_pow_nonneg hu0 2
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - u ^ 2 ≤ 1) (rat_div_nonneg ht hMpos)
      simpa using this
    have hsplit :
        sumRange M (fun j => (t / (M : Rat)) * (1 - (j : Rat) * t / (M : Rat))) =
        sumRange M (fun _ => t / (M : Rat)) -
        sumRange M (fun j => (t / (M : Rat)) * ((j : Rat) * t / (M : Rat)) ^ 1) := by
      rw [← sumRange_sub]; congr 1; funext j; grind
    have hs0 : sumRange M (fun _ => t / (M : Rat)) = t := by
      rw [sumRange_const, Rat.mul_comm, rat_div_mul_cancel (by grind)]
    have hs1 : sumRange M (fun j => (t / (M : Rat)) * ((j : Rat) * t / (M : Rat)) ^ 1) ≤ t ^ 2 / 2 := by
      simpa using (sumRange_pow_bounds 1 ht hM).1
    grind
  intro ε hε
  have hc : 0 ≤ t * t := rat_mul_nonneg ht ht
  obtain ⟨N, hNp, hNlt⟩ := rat_exists_div_lt hc hε
  refine ⟨N, fun n hn => ?_⟩
  simp only [CSeq.const, darbouxCSeq]
  have h1 := hstep (n + 1) (Nat.succ_pos n)
  have h2 := darbouxHi_sub_darbouxLo_le (by decide : (0 : Rat) < 1) hge (Nat.succ_pos n)
  have hnum : 1 + t - 1 = t := by grind
  rw [hnum] at h2
  have hdiv : (t * t) / (((n + 1 : Nat) : Rat) * 1 * 1) = (t * t) / ((n + 1 : Nat) : Rat) := by
    congr 1; grind
  have hmono := rat_div_le_div_of_nonneg_left hc (rat_natCast_pos hNp)
    (Rat.natCast_le_natCast.mpr (by omega : N ≤ n + 1))
  grind

/-- **Binary Pinsker inequality** (exact 2-line Darboux integral proof!):
    `((1+x)/2) ln(1+x) + ((1-x)/2) ln(1-x) ≥ x^2 / 2` for `0 ≤ x < 1`. -/
theorem binary_pinsker {x : Rat} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    QReal.ofRat (x ^ 2 / 2) ≤ ((1 + x) / 2) • ln (1 + x) + ((1 - x) / 2) • ln (1 - x) := by
  by_cases hxz : x = 0
  · subst hxz
    rw [show (1 + 0 : Rat) = 1 by grind, show (1 - 0 : Rat) = 1 by grind, ln_one,
        QReal.smul_zero, QReal.add_zero, show (0 ^ 2 / 2 : Rat) = 0 by grind]
    exact QReal.le_refl 0
  have hpos : 0 < 1 - x := by grind
  have hge : 1 ≤ 1 + x := by grind
  rw [ln_of_ge_one hge, ln_of_lt_one hpos (by grind), QReal.smul_neg]
  -- Pointwise at grid points `u_{j+1} = (j+1) * x / M` (`j = 0 .. M-1`):
  --   ((1+x)/2) * (x/M)/(1 + u_{j+1}) - ((1-x)/2) * (x/M)/(1 - u_{j+1})
  --   = (x/M) * (x - u_{j+1}) / (1 - u_{j+1}^2) ≥ (x/M) * (x - u_{j+1})!
  -- Notice:
  --   sum_j (x/M)/(1 + u_{j+1}) = darbouxLo 1 (1+x) M,
  --   sum_j (x/M)/(1 - u_{j+1}) = darbouxHi (1-x) 1 M (by reversal i = M - 1 - j!),
  --   sum_j (x/M)*(x - u_{j+1}) = x^2 - (upper sum of u^1) = x^2 - (lower sum of u^1 + x^2/M) ≥ x^2/2 - x^2/M!
  have hstep : ∀ M : Nat, 0 < M →
      x ^ 2 / 2 - x ^ 2 / (M : Rat) ≤
        ((1 + x) / 2) * darbouxLo 1 (1 + x) M - ((1 - x) / 2) * darbouxHi (1 - x) 1 M := by
    intro M hM
    have hMpos : (0 : Rat) < (M : Rat) := rat_natCast_pos hM
    have hlo_eq : darbouxLo 1 (1 + x) M =
        sumRange M (fun j => (x / (M : Rat)) / (1 + ((j + 1 : Nat) : Rat) * x / (M : Rat))) := by
      unfold darbouxLo
      congr 1; funext j
      have hnum : 1 + x - 1 = x := by grind
      rw [hnum]
      have hden : 1 + ((j + 1 : Nat) : Rat) * x / (M : Rat) =
          ((M : Rat) * 1 + ((j + 1 : Nat) : Rat) * x) / (M : Rat) := by
        have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by grind)]
        rw [h1, rat_div_add_div]; congr 1; grind
      rw [hden]
      have hdpos : 0 < (M : Rat) * 1 + ((j + 1 : Nat) : Rat) * x := by
        have := darboux_denom_pos (by decide : (0 : Rat) < 1) hge hM (j + 1)
        simpa [hnum] using this
      exact (rat_div_div_cancel (by grind) (by grind)).symm
    have hhi_eq : darbouxHi (1 - x) 1 M =
        sumRange M (fun i => (x / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * x / (M : Rat))) := by
      rw [← sumRange_rev M (fun i => (x / (M : Rat)) / (1 - ((i + 1 : Nat) : Rat) * x / (M : Rat)))]
      unfold darbouxHi
      refine sumRange_congr M _ _ fun j hj => ?_
      have hidx : M - 1 - j + 1 = M - j := by omega
      rw [hidx]
      have hMj : ((M - j : Nat) : Rat) = (M : Rat) - (j : Rat) := by
        have hadd : M - j + j = M := Nat.sub_add_cancel (by omega)
        have := congrArg (fun n : Nat => (n : Rat)) hadd
        rw [Rat.natCast_add] at this; grind
      have hnum : 1 - (1 - x) = x := by grind
      rw [hnum, hMj]
      have hden : 1 - ((M : Rat) - (j : Rat)) * x / (M : Rat) =
          ((M : Rat) * (1 - x) + (j : Rat) * x) / (M : Rat) := by
        have h1 : (1 : Rat) = (M : Rat) / (M : Rat) := by
          rw [Rat.div_def, Rat.mul_inv_cancel (M : Rat) (by grind)]
        rw [h1, rat_div_sub_div]; congr 1; grind
      rw [hden]
      have hdpos : 0 < (M : Rat) * (1 - x) + (j : Rat) * x := by
        have := darboux_denom_pos hpos (by grind : 1 - x ≤ 1) hM j
        simpa [hnum] using this
      exact (rat_div_div_cancel (by grind) (by grind)).symm
    rw [hlo_eq, hhi_eq, ← sumRange_smul, ← sumRange_smul, ← sumRange_sub]
    have hpw :
        sumRange M (fun j => (x / (M : Rat)) * (x - ((j + 1 : Nat) : Rat) * x / (M : Rat))) ≤
        sumRange M (fun j =>
          ((1 + x) / 2) * ((x / (M : Rat)) / (1 + ((j + 1 : Nat) : Rat) * x / (M : Rat))) -
          ((1 - x) / 2) * ((x / (M : Rat)) / (1 - ((j + 1 : Nat) : Rat) * x / (M : Rat)))) := by
      refine sumRange_mono M _ _ fun j hj => ?_
      let u : Rat := ((j + 1 : Nat) : Rat) * x / (M : Rat)
      change (x / (M : Rat)) * (x - u) ≤
        ((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) - ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u))
      have hu0 : 0 ≤ u := rat_div_nonneg (rat_mul_nonneg (rat_natCast_nonneg _) hx0) hMpos
      have hux : u ≤ x := by
        rw [rat_div_le_iff hMpos, Rat.mul_comm x (M : Rat)]
        exact rat_mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) hx0
      have h1pu : 0 < 1 + u := by grind
      have h1mu : 0 < 1 - u := by grind
      have h1u2 : 0 < 1 - u ^ 2 := by
        have : 1 - u ^ 2 = (1 - u) * (1 + u) := by grind
        rw [this]; exact rat_mul_pos h1mu h1pu
      have hident :
          ((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) -
          ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u)) =
          ((x / (M : Rat)) * (x - u)) / (1 - u ^ 2) := by
        have hmul : (((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) -
            ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u))) * (1 - u ^ 2) =
            (x / (M : Rat)) * (x - u) := by
          have hdist : (((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) -
              ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u))) * ((1 + u) * (1 - u)) =
              ((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) * ((1 + u) * (1 - u)) -
              ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u)) * ((1 + u) * (1 - u)) := by grind
          rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by grind, hdist]
          have t1 : ((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) * ((1 + u) * (1 - u)) =
              ((1 + x) / 2) * (x / (M : Rat)) * (1 - u) := by
            calc ((1 + x) / 2) * ((x / (M : Rat)) / (1 + u)) * ((1 + u) * (1 - u))
                = ((1 + x) / 2) * (((x / (M : Rat)) / (1 + u)) * (1 + u)) * (1 - u) := by grind
              _ = ((1 + x) / 2) * (x / (M : Rat)) * (1 - u) := by rw [rat_div_mul_cancel (by grind)]
          have t2 : ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u)) * ((1 + u) * (1 - u)) =
              ((1 - x) / 2) * (x / (M : Rat)) * (1 + u) := by
            calc ((1 - x) / 2) * ((x / (M : Rat)) / (1 - u)) * ((1 + u) * (1 - u))
                = ((1 - x) / 2) * (((x / (M : Rat)) / (1 - u)) * (1 - u)) * (1 + u) := by grind
              _ = ((1 - x) / 2) * (x / (M : Rat)) * (1 + u) := by rw [rat_div_mul_cancel (by grind)]
          rw [t1, t2]; grind
        have h2 := congrArg (· / (1 - u ^ 2)) hmul
        rwa [rat_mul_div_cancel (by grind)] at h2
      rw [hident, rat_le_div_iff h1u2]
      have hu2 : 0 ≤ u ^ 2 := rat_pow_nonneg hu0 2
      have hnn : 0 ≤ (x / (M : Rat)) * (x - u) := rat_mul_nonneg (rat_div_nonneg hx0 hMpos) (by grind)
      have := Rat.mul_le_mul_of_nonneg_left (by grind : 1 - u ^ 2 ≤ 1) hnn
      simpa using this
    have hsplit :
        sumRange M (fun j => (x / (M : Rat)) * (x - ((j + 1 : Nat) : Rat) * x / (M : Rat))) =
        sumRange M (fun _ => (x / (M : Rat)) * x) -
        sumRange M (fun j => (x / (M : Rat)) * (((j + 1 : Nat) : Rat) * x / (M : Rat)) ^ 1) := by
      rw [← sumRange_sub]; congr 1; funext j; grind
    have hs0 : sumRange M (fun _ => (x / (M : Rat)) * x) = x ^ 2 := by
      rw [sumRange_const]
      calc (M : Rat) * (x / (M : Rat) * x) = ((x / (M : Rat)) * (M : Rat)) * x := by grind
        _ = x * x := by rw [rat_div_mul_cancel (by grind)]
        _ = x ^ 2 := by grind
    have hshift :
        sumRange M (fun j => (x / (M : Rat)) * (((j + 1 : Nat) : Rat) * x / (M : Rat)) ^ 1) -
        sumRange M (fun j => (x / (M : Rat)) * ((j : Rat) * x / (M : Rat)) ^ 1) =
        x ^ 2 / (M : Rat) := by
      rw [← sumRange_sub]
      have htel := sumRange_telescope M (fun j => (x / (M : Rat)) * ((j : Rat) * x / (M : Rat)) ^ 1)
      rw [htel]
      have h0 : ((0 : Nat) : Rat) * x / (M : Rat) = 0 := by rw [show ((0 : Nat) : Rat) = 0 from rfl]; grind
      have hM' : (M : Rat) * x / (M : Rat) = x := by rw [Rat.mul_comm, rat_mul_div_cancel (by grind)]
      rw [h0, hM', Rat.div_def, Rat.div_def]; grind
    have hs1 : sumRange M (fun j => (x / (M : Rat)) * ((j : Rat) * x / (M : Rat)) ^ 1) ≤ x ^ 2 / 2 := by
      simpa using (sumRange_pow_bounds 1 hx0 hM).1
    grind
  -- Pass to QReal via M → ∞:
  -- For every M > 0:
  --   ofRat (x^2/2 - x^2/M) ≤ ((1+x)/2)•darbouxLo 1 (1+x) M - ((1-x)/2)•darbouxHi (1-x) 1 M
  --                         ≤ ((1+x)/2)•intInv 1 (1+x) - ((1-x)/2)•intInv (1-x) 1!
  have hMle : ∀ M : Nat, 0 < M →
      QReal.ofRat (x ^ 2 / 2 - x ^ 2 / (M : Rat)) ≤
        ((1 + x) / 2) • intInv 1 (1 + x) (by decide) hge +
        -(((1 - x) / 2) • intInv (1 - x) 1 hpos (by grind)) := by
    intro M hM
    have h1 := QReal.ofRat_le_ofRat.mpr (hstep M hM)
    have hrew : QReal.ofRat (((1 + x) / 2) * darbouxLo 1 (1 + x) M - ((1 - x) / 2) * darbouxHi (1 - x) 1 M) =
        ((1 + x) / 2) • QReal.ofRat (darbouxLo 1 (1 + x) M) +
        -(((1 - x) / 2) • QReal.ofRat (darbouxHi (1 - x) 1 M)) := by
      rw [QReal.ofRat_sub, QReal.sub_eq_add_neg, ← QReal.ofRat_smul, ← QReal.ofRat_smul]
    rw [hrew] at h1
    have hlo := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (1 + x) / 2)
      (darbouxLo_le_intInv (by decide : (0 : Rat) < 1) hge hM)
    have hhi := QReal.neg_le_neg (QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (1 - x) / 2)
      (intInv_le_darbouxHi hpos (by grind : 1 - x ≤ 1) hM))
    exact QReal.le_trans h1 (QReal.add_le_add hlo hhi)
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨M, hMp, hMlt⟩ := rat_exists_div_lt (rat_pow_nonneg hx0 2) hε2
  obtain ⟨N, hN⟩ := hMle M hMp (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  have hNn := hN n hn
  simp only [CSeq.const, CSeq.add, CSeq.neg, CSeq.smul] at hNn ⊢
  grind

/-! ### Part 6: Concrete Rational Bounds on `ln 2` -/

/-- Exact factorization `2 = (21/20)^14 * (2 * 20^14 / 21^14)` yields both `2/3 ≤ ln 2` and
    `(49/25) * ln 2 ≤ 20869/15360` in two lines from `ln_one_add_le_cubic` / `ln_one_add_ge_quad`. -/
theorem ln_two_ge_two_thirds : QReal.ofRat (2 / 3) ≤ ln 2 := by
  have hfac : (2 : Rat) = (1 + 1 / 20 : Rat) ^ 14 * (1 + (2 * 20 ^ 14 - 21 ^ 14 : Rat) / 21 ^ 14) := by
    grind
  rw [hfac, ln_mul (rat_pow_pos (by grind) 14) (by grind), ln_pow (by grind) 14]
  have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (14 : Nat))
    (ln_one_add_ge_quad (by grind : (0 : Rat) ≤ 1 / 20))
  have h2 := ln_one_add_ge_quad (by grind : (0 : Rat) ≤ (2 * 20 ^ 14 - 21 ^ 14 : Rat) / 21 ^ 14)
  have hsum := QReal.add_le_add h1 h2
  rw [QReal.ofRat_smul, ← QReal.ofRat_add] at hsum
  exact QReal.le_trans (QReal.ofRat_le_ofRat.mpr (by grind)) hsum

theorem ln_two_upper_1245 : (49 / 25 : Rat) • ln 2 ≤ QReal.ofRat (20869 / 15360) := by
  have hfac : (2 : Rat) = (1 + 1 / 20 : Rat) ^ 14 * (1 + (2 * 20 ^ 14 - 21 ^ 14 : Rat) / 21 ^ 14) := by
    grind
  rw [hfac, ln_mul (rat_pow_pos (by grind) 14) (by grind), ln_pow (by grind) 14]
  have h1 := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ (14 : Nat))
    (ln_one_add_le_cubic (by grind : (0 : Rat) ≤ 1 / 20))
  have h2 := ln_one_add_le_cubic (by grind : (0 : Rat) ≤ (2 * 20 ^ 14 - 21 ^ 14 : Rat) / 21 ^ 14)
  have hsum := QReal.smul_le_smul_of_nonneg (by grind : (0 : Rat) ≤ 49 / 25) (QReal.add_le_add h1 h2)
  rw [QReal.ofRat_smul, ← QReal.ofRat_add, QReal.ofRat_smul] at hsum
  exact QReal.le_trans hsum (QReal.ofRat_le_ofRat.mpr (by grind))

end DarbouxLog
