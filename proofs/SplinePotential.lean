module

public import SplineCertData

/-!
# `SplinePotential`: Machine-Checked Properties of the `1.270894` Rational Cubic Spline

Pure core Lean 4.35.0 (zero Mathlib, zero `sorry`, zero `native_decide`, zero logarithms).

Defines the 68-piece symmetric `C^1` concave rational cubic spline `h : Rat → Rat` from
`SplineCertData` and proves all hypotheses of the single-pass collision bound with
`V_fresh = 635447 / 500000 = 1.270894`:
1. `h_zero`, `h_one`, `h_symm`, `h_nonneg`
2. `h_concave`, `h_secant_le`, `h_fkg_gate`
3. `h_env`: `h p ≤ 16 * p * (1 - p)` on `[0, 1]`
4. `h_ff`: `2 * V_fresh - 2 * h (3 / 8) ≤ 1 / 4`
5. `h_fp`: `V_fresh + h p - h (p / 2) - h ((1 + p) / 2) ≤ 1 / 2` on `[0, 1]`
6. `h_pp`: `h p + h q - h (p * q) - h (p + q - p * q) ≤ p + q - 2 * p * q` on `[0, 1]^2`
-/

@[expose] public section

namespace SplinePotential

open SplineCertData

def V_fresh : Rat := 635447 / 500000

def knotQ (k : Nat) : Rat := (knotVal k : Rat) / 8192

def pieceEval (k : Nat) (x : Rat) : Rat :=
  let (c0, c1, c2, c3) := polyCoeff k
  let t := 1024 * x
  ((c0 : Rat) + (c1 : Rat) * t + (c2 : Rat) * t * t + (c3 : Rat) * t * t * t) / (S : Rat)

def pieceDeriv (k : Nat) (x : Rat) : Rat :=
  let (_, c1, c2, c3) := polyCoeff k
  let t := 1024 * x
  1024 * ((c1 : Rat) + 2 * (c2 : Rat) * t + 3 * (c3 : Rat) * t * t) / (S : Rat)

def findPieceAux (x : Rat) : Nat → Nat
  | 0 => 67
  | n + 1 =>
    let k := 67 - n
    if x ≤ knotQ (k + 1) then k else findPieceAux x n

def findPiece (x : Rat) : Nat := findPieceAux x 68

def h (x : Rat) : Rat :=
  if x < 0 ∨ 1 < x then 0 else pieceEval (findPiece x) x

def hDeriv (x : Rat) : Rat :=
  pieceDeriv (findPiece x) x

/-! ### Part 1: Finite Integer Certificate Checks (`decide`, zero `native_decide`) -/

private def checkKnots : Bool :=
  knotVal 0 == 0 && knotVal 34 == 4096 && knotVal 68 == 8192 &&
  (List.range 68).all (fun k => knotVal k < knotVal (k + 1)) &&
  (List.range 69).all (fun k => knotVal k % 8 == 0 && knotVal (68 - k) == 8192 - knotVal k)

private theorem knots_cert : checkKnots = true := by decide

private def evalIntT (k : Nat) (t : Int) : Int :=
  let (c0, c1, c2, c3) := polyCoeff k
  c0 + c1 * t + c2 * t * t + c3 * t * t * t

private def derivIntT (k : Nat) (t : Int) : Int :=
  let (_, c1, c2, c3) := polyCoeff k
  c1 + 2 * c2 * t + 3 * c3 * t * t

private def ddIntT (k : Nat) (t : Int) : Int :=
  let (_, _, c2, c3) := polyCoeff k
  2 * c2 + 6 * c3 * t

private def checkC0C1Concave : Bool :=
  evalIntT 0 0 == 0 && evalIntT 67 1024 == 0 &&
  (List.range 67).all (fun k =>
    let t := knotVal (k + 1) / 8
    evalIntT k t == evalIntT (k + 1) t && derivIntT k t == derivIntT (k + 1) t) &&
  (List.range 68).all (fun k =>
    let tl := knotVal k / 8
    let tr := knotVal (k + 1) / 8
    ddIntT k tl <= 0 && ddIntT k tr <= 0) &&
  (List.range 68).all (fun k =>
    let (c0, c1, c2, c3) := polyCoeff k
    let (d0, d1, d2, d3) := polyCoeff (67 - k)
    let M : Int := 1024
    d0 == c0 + c1 * M + c2 * M * M + c3 * M * M * M &&
    d1 == -c1 - 2 * c2 * M - 3 * c3 * M * M &&
    d2 == c2 + 3 * c3 * M &&
    d3 == -c3)

private theorem c0c1_cert : checkC0C1Concave = true := by decide

private def shiftIntT (k : Nat) (a w : Int) : Int × Int × Int × Int :=
  let (c0, c1, c2, c3) := polyCoeff k
  (c0 + a * (c1 + a * (c2 + a * c3)),
   w * (c1 + a * (2 * c2 + 3 * a * c3)),
   w * w * (c2 + 3 * a * c3),
   w * w * w * c3)

private def shiftIntTHalf (k : Nat) (A W : Int) : Int × Int × Int × Int :=
  let (c0, c1, c2, c3) := polyCoeff k
  let C0 := 8 * c0; let C1 := 4 * c1; let C2 := 2 * c2; let C3 := c3
  (C0 + A * (C1 + A * (C2 + A * C3)),
   W * (C1 + A * (2 * C2 + 3 * A * C3)),
   W * W * (C2 + 3 * A * C3),
   W * W * W * C3)

private def checkEnv : Bool :=
  (List.range 34).all fun k =>
    let a := knotVal k / 8
    let w := (knotVal (k + 1) - knotVal k) / 8
    let (d0, d1, d2, d3) := shiftIntT k a w
    let K16 : Int := 1600000000
    let e0 := K16 * a * (1024 - a)
    let e1 := K16 * w * (1024 - 2 * a)
    let e2 := -K16 * w * w
    okRow (e0 - d0) (e1 - d1) (e2 - d2) (-d3)

private theorem env_cert : checkEnv = true := by decide

/-- Find segment `i < 68` with `2 * knotVal i ≤ lo` and `hi ≤ 2 * knotVal (i + 1)`. -/
private def findSegHalfAux (lo hi : Int) : Nat → Nat
  | 0 => 68
  | n + 1 =>
    let i := 67 - n
    if 2 * knotVal i <= lo && hi <= 2 * knotVal (i + 1) then i
    else findSegHalfAux lo hi n

private def findSegHalf (lo hi : Int) : Nat := findSegHalfAux lo hi 68

/-- Check `8 * S * (1/2 - V_fresh - h(x) + h(x/2) + h((1+x)/2)) >= 0` on each `[x_k, x_{k+1}]`. -/
private def checkFP : Bool :=
  (List.range 34).all fun k =>
    let al := knotVal k
    let bl := knotVal (k + 1)
    let kl := findSegHalf al bl
    let kr := findSegHalf (8192 + al) (8192 + bl)
    if !(kl < 68 && kr < 68 &&
         2 * knotVal kl <= al && bl <= 2 * knotVal (kl + 1) &&
         2 * knotVal kr <= 8192 + al && 8192 + bl <= 2 * knotVal (kr + 1)) then false
    else
      let a := al / 8; let w := (bl - al) / 8
      let (p0, p1, p2, p3) := shiftIntTHalf k (2 * a) (2 * w)
      let (l0, l1, l2, l3) := shiftIntTHalf kl a w
      let (r0, r1, r2, r3) := shiftIntTHalf kr (1024 + a) w
      let cConst : Int := 8 * 200 * 1048576 * (-385447)
      okRow (cConst - p0 + l0 + r0) (-p1 + l1 + r1) (-p2 + l2 + r2) (-p3 + l3 + r3)

private theorem fp_cert : checkFP = true := by decide

/-! ### Part 2: Elementary `Rat` Helpers and Univariate/Bivariate Bernstein Soundness -/

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb ha
  simpa using this

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact rat_mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have := rat_mul_nonneg hn hn
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ b⁻¹ := by
    by_cases h : 0 ≤ b⁻¹
    · exact h
    · have hlt : b⁻¹ < 0 := by grind
      have hmul : b * b⁻¹ < b * 0 := Rat.mul_lt_mul_of_pos_left hlt hb
      have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b (by grind)
      grind
  rw [Rat.div_def]
  exact rat_mul_nonneg ha hinv

theorem rat_mul_right_cancel {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * c⁻¹) h
  have hc1 : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hc
  grind

private theorem bool_true_of_not_bang {b : Bool} (h : ((!b) = true) → False) : b = true := by
  cases b
  · exfalso; exact h rfl
  · rfl

theorem intCast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  exact Rat.intCast_le_intCast.mpr h

theorem intCast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  exact Rat.intCast_lt_intCast.mpr h

theorem bernstein3_nonneg {c0 c1 c2 c3 u : Rat}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hb0 : 0 ≤ 3 * c0)
    (hb1 : 0 ≤ 3 * c0 + c1)
    (hb2 : 0 ≤ 3 * c0 + 2 * c1 + c2)
    (hb3 : 0 ≤ 3 * c0 + 3 * c1 + 3 * c2 + 3 * c3) :
    0 ≤ c0 + c1 * u + c2 * u * u + c3 * u * u * u := by
  have h1u : 0 ≤ 1 - u := by grind
  have ht0 : 0 ≤ (3 * c0) * ((1 - u) * (1 - u) * (1 - u)) :=
    rat_mul_nonneg hb0 (rat_mul_nonneg (rat_mul_nonneg h1u h1u) h1u)
  have ht1 : 0 ≤ 3 * (3 * c0 + c1) * (u * (1 - u) * (1 - u)) :=
    rat_mul_nonneg (by grind) (rat_mul_nonneg (rat_mul_nonneg hu0 h1u) h1u)
  have ht2 : 0 ≤ 3 * (3 * c0 + 2 * c1 + c2) * (u * u * (1 - u)) :=
    rat_mul_nonneg (by grind) (rat_mul_nonneg (rat_mul_nonneg hu0 hu0) h1u)
  have ht3 : 0 ≤ (3 * c0 + 3 * c1 + 3 * c2 + 3 * c3) * (u * u * u) :=
    rat_mul_nonneg hb3 (rat_mul_nonneg (rat_mul_nonneg hu0 hu0) hu0)
  have hid : 3 * (c0 + c1 * u + c2 * u * u + c3 * u * u * u) =
      (3 * c0) * ((1 - u) * (1 - u) * (1 - u)) +
      3 * (3 * c0 + c1) * (u * (1 - u) * (1 - u)) +
      3 * (3 * c0 + 2 * c1 + c2) * (u * u * (1 - u)) +
      (3 * c0 + 3 * c1 + 3 * c2 + 3 * c3) * (u * u * u) := by grind
  grind

private theorem okRow_sound {c0 c1 c2 c3 : Int} (hok : okRow c0 c1 c2 c3 = true)
    {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (c0 : Rat) + (c1 : Rat) * u + (c2 : Rat) * u * u + (c3 : Rat) * u * u * u := by
  simp only [okRow, bern3x3, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have r0 : (0 : Rat) ≤ ((3 * c0 : Int) : Rat) := intCast_le (of_decide_eq_true h0)
  have r1 : (0 : Rat) ≤ ((3 * c0 + c1 : Int) : Rat) := intCast_le (of_decide_eq_true h1)
  have r2 : (0 : Rat) ≤ ((3 * c0 + 2 * c1 + c2 : Int) : Rat) := intCast_le (of_decide_eq_true h2)
  have r3 : (0 : Rat) ≤ ((3 * c0 + 3 * c1 + 3 * c2 + 3 * c3 : Int) : Rat) := intCast_le (of_decide_eq_true h3)
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at r0 r1 r2 r3
  exact bernstein3_nonneg hu0 hu1 r0 r1 r2 r3

private theorem okMat4_sound {M : Mat4}
    (hmat :
      let (t00, t10, t20, t30) := bern3x3 M.a00 M.a10 M.a20 M.a30
      let (t01, t11, t21, t31) := bern3x3 M.a01 M.a11 M.a21 M.a31
      let (t02, t12, t22, t32) := bern3x3 M.a02 M.a12 M.a22 M.a32
      let (t03, t13, t23, t33) := bern3x3 M.a03 M.a13 M.a23 M.a33
      okRow t00 t01 t02 t03 && okRow t10 t11 t12 t13 &&
      okRow t20 t21 t22 t23 && okRow t30 t31 t32 t33 = true)
    {s1 s2 : Rat} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) :
    0 ≤ ((M.a00 : Rat) + (M.a01 : Rat) * s2 + (M.a02 : Rat) * s2 * s2 + (M.a03 : Rat) * s2 * s2 * s2) +
        ((M.a10 : Rat) + (M.a11 : Rat) * s2 + (M.a12 : Rat) * s2 * s2 + (M.a13 : Rat) * s2 * s2 * s2) * s1 +
        ((M.a20 : Rat) + (M.a21 : Rat) * s2 + (M.a22 : Rat) * s2 * s2 + (M.a23 : Rat) * s2 * s2 * s2) * s1 * s1 +
        ((M.a30 : Rat) + (M.a31 : Rat) * s2 + (M.a32 : Rat) * s2 * s2 + (M.a33 : Rat) * s2 * s2 * s2) * s1 * s1 * s1 := by
  simp only [bern3x3, Bool.and_eq_true] at hmat
  rcases hmat with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
  have b0 := okRow_sound hr0 hs20 hs21
  have b1 := okRow_sound hr1 hs20 hs21
  have b2 := okRow_sound hr2 hs20 hs21
  have b3 := okRow_sound hr3 hs20 hs21
  simp only [bern3x3, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at b0 b1 b2 b3
  let r0 := (M.a00 : Rat) + (M.a01 : Rat) * s2 + (M.a02 : Rat) * s2 * s2 + (M.a03 : Rat) * s2 * s2 * s2
  let r1 := (M.a10 : Rat) + (M.a11 : Rat) * s2 + (M.a12 : Rat) * s2 * s2 + (M.a13 : Rat) * s2 * s2 * s2
  let r2 := (M.a20 : Rat) + (M.a21 : Rat) * s2 + (M.a22 : Rat) * s2 * s2 + (M.a23 : Rat) * s2 * s2 * s2
  let r3 := (M.a30 : Rat) + (M.a31 : Rat) * s2 + (M.a32 : Rat) * s2 * s2 + (M.a33 : Rat) * s2 * s2 * s2
  have hb0 : 0 ≤ 3 * r0 := by grind
  have hb1 : 0 ≤ 3 * r0 + r1 := by grind
  have hb2 : 0 ≤ 3 * r0 + 2 * r1 + r2 := by grind
  have hb3 : 0 ≤ 3 * r0 + 3 * r1 + 3 * r2 + 3 * r3 := by
    have heq : 3 * r0 + 3 * r1 + 3 * r2 + 3 * r3 =
      (3 * (M.a00 : Rat) + 3 * (M.a10 : Rat) + 3 * (M.a20 : Rat) + 3 * (M.a30 : Rat)) +
      (3 * (M.a01 : Rat) + 3 * (M.a11 : Rat) + 3 * (M.a21 : Rat) + 3 * (M.a31 : Rat)) * s2 +
      (3 * (M.a02 : Rat) + 3 * (M.a12 : Rat) + 3 * (M.a22 : Rat) + 3 * (M.a32 : Rat)) * s2 * s2 +
      (3 * (M.a03 : Rat) + 3 * (M.a13 : Rat) + 3 * (M.a23 : Rat) + 3 * (M.a33 : Rat)) * s2 * s2 * s2 := by grind
    rw [heq]; exact b3
  exact bernstein3_nonneg hs10 hs11 hb0 hb1 hb2 hb3

/-! ### Part 3: Knot Ordering, Regularity, Symmetry, and Piece-Independence -/

theorem knotQ_zero : knotQ 0 = 0 := by simp [knotQ, knotVal]; grind
theorem knotQ_mid : knotQ 34 = 1 / 2 := by simp [knotQ, knotVal]; grind
theorem knotQ_end : knotQ 68 = 1 := by simp [knotQ, knotVal]; grind

theorem knotVal_lt {k : Nat} (hk : k < 68) : knotVal k < knotVal (k + 1) := by
  have hc := knots_cert
  simp only [checkKnots, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc.1.2 k hk

theorem knotVal_mod8 {k : Nat} (hk : k ≤ 68) : knotVal k % 8 = 0 := by
  have hc := knots_cert
  simp only [checkKnots, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact (hc.2 k (by omega)).1

theorem knotVal_symm {k : Nat} (hk : k ≤ 68) : knotVal (68 - k) = 8192 - knotVal k := by
  have hc := knots_cert
  simp only [checkKnots, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  exact (hc.2 k (by omega)).2

theorem knotQ_lt {k : Nat} (hk : k < 68) : knotQ k < knotQ (k + 1) := by
  have hlt := intCast_lt (knotVal_lt hk)
  unfold knotQ
  grind

theorem knotQ_mono {i j : Nat} (hij : i ≤ j) (hj : j ≤ 68) : knotQ i ≤ knotQ j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    rw [this]; grind
  | succ m ih =>
    by_cases h : i ≤ m
    · have h1 := ih h (by omega)
      have h2 := knotQ_lt (k := m) (by omega)
      grind
    · have : i = m + 1 := by omega
      rw [this]; grind

theorem knotQ_strict_mono {i j : Nat} (hij : i < j) (hj : j ≤ 68) : knotQ i < knotQ j := by
  have h1 := knotQ_lt (k := i) (by omega)
  have h2 := knotQ_mono (i := i + 1) (j := j) (by omega) hj
  grind

theorem knotQ_symm {k : Nat} (hk : k ≤ 68) : knotQ (68 - k) = 1 - knotQ k := by
  unfold knotQ
  rw [knotVal_symm hk, Rat.intCast_sub]
  have h8192 : ((8192 : Int) : Rat) = 8192 := rfl
  rw [h8192]; grind

private theorem knotQ_mul1024 {k : Nat} (hk : k ≤ 68) :
    1024 * knotQ k = ((knotVal k / 8 : Int) : Rat) := by
  have hmod := knotVal_mod8 hk
  have hdiv : 8 * (knotVal k / 8) = knotVal k := by omega
  have hcast : (knotVal k : Rat) = 8 * ((knotVal k / 8 : Int) : Rat) := by
    have := congrArg (fun z : Int => (z : Rat)) hdiv
    rw [Rat.intCast_mul] at this
    exact this.symm
  unfold knotQ; rw [hcast]; grind

theorem pieceEval_c0 {k : Nat} (hk : k < 67) :
    pieceEval k (knotQ (k + 1)) = pieceEval (k + 1) (knotQ (k + 1)) := by
  have hc := c0c1_cert
  simp only [checkC0C1Concave, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  have heq := (hc.1.1.2 k hk).1
  unfold evalIntT at heq
  have hcast := congrArg (fun z : Int => (z : Rat)) heq
  simp only [Rat.intCast_add, Rat.intCast_mul] at hcast
  unfold pieceEval
  rw [knotQ_mul1024 (by omega)]
  dsimp only
  rw [hcast]

theorem pieceDeriv_c1 {k : Nat} (hk : k < 67) :
    pieceDeriv k (knotQ (k + 1)) = pieceDeriv (k + 1) (knotQ (k + 1)) := by
  have hc := c0c1_cert
  simp only [checkC0C1Concave, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  have heq := (hc.1.1.2 k hk).2
  unfold derivIntT at heq
  have hcast := congrArg (fun z : Int => (z : Rat)) heq
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at hcast
  unfold pieceDeriv
  rw [knotQ_mul1024 (by omega)]
  dsimp only
  rw [hcast]

theorem pieceEval_symm {k : Nat} (hk : k < 68) (x : Rat) :
    pieceEval (67 - k) (1 - x) = pieceEval k x := by
  have hc := c0c1_cert
  simp only [checkC0C1Concave, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  rcases hc.2 k hk with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩
  have hc0 := congrArg (fun z : Int => (z : Rat)) hd0
  have hc1 := congrArg (fun z : Int => (z : Rat)) hd1
  have hc2 := congrArg (fun z : Int => (z : Rat)) hd2
  have hc3 := congrArg (fun z : Int => (z : Rat)) hd3
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat] at hc0 hc1 hc2 hc3
  unfold pieceEval; dsimp only
  rw [hc0, hc1, hc2, hc3]; grind

theorem pieceDeriv_symm {k : Nat} (hk : k < 68) (x : Rat) :
    pieceDeriv (67 - k) (1 - x) = -pieceDeriv k x := by
  have hc := c0c1_cert
  simp only [checkC0C1Concave, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  rcases hc.2 k hk with ⟨⟨⟨_, hd1⟩, hd2⟩, hd3⟩
  have hc1 := congrArg (fun z : Int => (z : Rat)) hd1
  have hc2 := congrArg (fun z : Int => (z : Rat)) hd2
  have hc3 := congrArg (fun z : Int => (z : Rat)) hd3
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat] at hc1 hc2 hc3
  unfold pieceDeriv; dsimp only
  rw [hc1, hc2, hc3]; grind

private theorem findPieceAux_spec (x : Rat) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) (hn : n ≤ 68)
    (hprev : ∀ j, j < 68 - n → knotQ (j + 1) < x) :
    findPieceAux x n < 68 ∧
    knotQ (findPieceAux x n) ≤ x ∧
    x ≤ knotQ (findPieceAux x n + 1) := by
  induction n with
  | zero =>
    have h67 := hprev 67 (by omega)
    have h1 : knotQ 68 = 1 := knotQ_end
    grind
  | succ m ih =>
    simp only [findPieceAux]
    split
    · rename_i hle
      refine ⟨by omega, ?_, hle⟩
      by_cases hz : 67 - m = 0
      · rw [hz, knotQ_zero]; exact hx0
      · have hp := hprev (67 - m - 1) (by omega)
        have heq : 67 - m - 1 + 1 = 67 - m := by omega
        rw [heq] at hp; grind
    · rename_i hle
      apply ih (by omega)
      intro j hj
      by_cases hje : j = 67 - m
      · rw [hje]; grind
      · exact hprev j (by omega)

theorem findPiece_spec {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    findPiece x < 68 ∧ knotQ (findPiece x) ≤ x ∧ x ≤ knotQ (findPiece x + 1) :=
  findPieceAux_spec x hx0 hx1 68 (Nat.le_refl 68) (fun _ h => absurd h (by omega))

private theorem findPieceAux_gt (x : Rat) (hx0 : 0 < x) (hx1 : x ≤ 1) (n : Nat) (hn : n ≤ 68)
    (hprev : ∀ j, j < 68 - n → knotQ (j + 1) < x) :
    findPieceAux x n < 68 ∧
    knotQ (findPieceAux x n) < x ∧
    x ≤ knotQ (findPieceAux x n + 1) := by
  induction n with
  | zero =>
    have h67 := hprev 67 (by omega)
    have h1 : knotQ 68 = 1 := knotQ_end
    grind
  | succ m ih =>
    simp only [findPieceAux]
    split
    · rename_i hle
      refine ⟨by omega, ?_, hle⟩
      by_cases hz : 67 - m = 0
      · rw [hz, knotQ_zero]; exact hx0
      · have hp := hprev (67 - m - 1) (by omega)
        have heq : 67 - m - 1 + 1 = 67 - m := by omega
        rw [heq] at hp; exact hp
    · rename_i hle
      apply ih (by omega)
      intro j hj
      by_cases hje : j = 67 - m
      · rw [hje]; grind
      · exact hprev j (by omega)

theorem findPiece_spec_pos {x : Rat} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    findPiece x < 68 ∧ knotQ (findPiece x) < x ∧ x ≤ knotQ (findPiece x + 1) :=
  findPieceAux_gt x hx0 hx1 68 (Nat.le_refl 68) (fun _ h => absurd h (by omega))

theorem h_eq_piece {k : Nat} (hk : k < 68) {x : Rat}
    (hl : knotQ k ≤ x) (hr : x ≤ knotQ (k + 1)) :
    h x = pieceEval k x := by
  have hx0 : 0 ≤ x := by
    have := knotQ_mono (i := 0) (j := k) (Nat.zero_le k) (by omega)
    rw [knotQ_zero] at this; grind
  have hx1 : x ≤ 1 := by
    have := knotQ_mono (i := k + 1) (j := 68) (by omega) (Nat.le_refl 68)
    rw [knotQ_end] at this; grind
  unfold h
  have hnot : ¬(x < 0 ∨ 1 < x) := by grind
  simp only [hnot, ↓reduceIte]
  have ⟨hfp, hfl, hfr⟩ := findPiece_spec hx0 hx1
  let j := findPiece x
  change pieceEval j x = pieceEval k x
  by_cases hjk : j = k
  · rw [hjk]
  · by_cases hlt : j < k
    · by_cases hsucc : j + 1 = k
      · have hxk : x = knotQ (j + 1) := by
          have : knotQ (j + 1) ≤ x := by rw [hsucc]; exact hl
          grind
        rw [hxk, pieceEval_c0 (by omega), hsucc]
      · have := knotQ_strict_mono (i := j + 1) (j := k) (by omega) (by omega)
        grind
    · by_cases hsucc : k + 1 = j
      · have hxj : x = knotQ (k + 1) := by
          have : knotQ (k + 1) ≤ x := by rw [hsucc]; exact hfl
          grind
        rw [hxj, ← hsucc, ← pieceEval_c0 (by omega)]
      · have := knotQ_strict_mono (i := k + 1) (j := j) (by omega) (by omega)
        grind

theorem hDeriv_eq_piece {k : Nat} (hk : k < 68) {x : Rat}
    (hl : knotQ k ≤ x) (hr : x ≤ knotQ (k + 1)) :
    hDeriv x = pieceDeriv k x := by
  have hx0 : 0 ≤ x := by
    have := knotQ_mono (i := 0) (j := k) (Nat.zero_le k) (by omega)
    rw [knotQ_zero] at this; grind
  have hx1 : x ≤ 1 := by
    have := knotQ_mono (i := k + 1) (j := 68) (by omega) (Nat.le_refl 68)
    rw [knotQ_end] at this; grind
  unfold hDeriv
  have ⟨hfp, hfl, hfr⟩ := findPiece_spec hx0 hx1
  let j := findPiece x
  change pieceDeriv j x = pieceDeriv k x
  by_cases hjk : j = k
  · rw [hjk]
  · by_cases hlt : j < k
    · by_cases hsucc : j + 1 = k
      · have hxk : x = knotQ (j + 1) := by
          have : knotQ (j + 1) ≤ x := by rw [hsucc]; exact hl
          grind
        rw [hxk, pieceDeriv_c1 (by omega), hsucc]
      · have := knotQ_strict_mono (i := j + 1) (j := k) (by omega) (by omega)
        grind
    · by_cases hsucc : k + 1 = j
      · have hxj : x = knotQ (k + 1) := by
          have : knotQ (k + 1) ≤ x := by rw [hsucc]; exact hfl
          grind
        rw [hxj, ← hsucc, ← pieceDeriv_c1 (by omega)]
      · have := knotQ_strict_mono (i := k + 1) (j := j) (by omega) (by omega)
        grind

private theorem pieceEval_eq_evalIntT (k : Nat) (t : Int) :
    pieceEval k ((t : Rat) / 1024) = (evalIntT k t : Rat) / (S : Rat) := by
  unfold pieceEval evalIntT
  dsimp only
  simp only [Rat.intCast_add, Rat.intCast_mul]
  have h1024 : 1024 * ((t : Rat) / 1024) = (t : Rat) := by grind
  rw [h1024]

theorem h_zero : h 0 = 0 := by
  have h0 : h 0 = pieceEval 0 0 := h_eq_piece (k := 0) (by omega)
    (by rw [knotQ_zero]; grind)
    (by have := knotQ_lt (k := 0) (by omega); rw [knotQ_zero] at this; grind)
  have he : evalIntT 0 0 = 0 := by decide
  have hz : (0 : Rat) = ((0 : Int) : Rat) / 1024 := by simp; grind
  rw [h0, hz, pieceEval_eq_evalIntT, he, Rat.intCast_zero]; grind

theorem h_one : h 1 = 0 := by
  have h1 : h 1 = pieceEval 67 1 := h_eq_piece (k := 67) (by omega)
    (by have := knotQ_lt (k := 67) (by omega); rw [knotQ_end] at this; grind)
    (by rw [knotQ_end]; grind)
  have he : evalIntT 67 1024 = 0 := by decide
  have ho : (1 : Rat) = ((1024 : Int) : Rat) / 1024 := by simp [Rat.intCast_ofNat]; grind
  rw [h1, ho, pieceEval_eq_evalIntT, he, Rat.intCast_zero]; grind

theorem h_symm {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : h (1 - x) = h x := by
  have ⟨hk, hl, hr⟩ := findPiece_spec hx0 hx1
  let k := findPiece x
  have h1 : h x = pieceEval k x := h_eq_piece hk hl hr
  have hl' : knotQ (67 - k) ≤ 1 - x := by
    have : 67 - k = 68 - (k + 1) := by omega
    rw [this, knotQ_symm (by omega)]; grind
  have hr' : 1 - x ≤ knotQ (67 - k + 1) := by
    have : 67 - k + 1 = 68 - k := by omega
    rw [this, knotQ_symm (by omega)]; grind
  rw [h1, h_eq_piece (k := 67 - k) (by omega) hl' hr', pieceEval_symm hk]

theorem hDeriv_symm {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : hDeriv (1 - x) = -hDeriv x := by
  have ⟨hk, hl, hr⟩ := findPiece_spec hx0 hx1
  let k := findPiece x
  have h1 : hDeriv x = pieceDeriv k x := hDeriv_eq_piece hk hl hr
  have hl' : knotQ (67 - k) ≤ 1 - x := by
    have : 67 - k = 68 - (k + 1) := by omega
    rw [this, knotQ_symm (by omega)]; grind
  have hr' : 1 - x ≤ knotQ (67 - k + 1) := by
    have : 67 - k + 1 = 68 - k := by omega
    rw [this, knotQ_symm (by omega)]; grind
  rw [h1, hDeriv_eq_piece (k := 67 - k) (by omega) hl' hr', pieceDeriv_symm hk]

/-! ### Part 4: Global Concavity via the Pure-Algebra Cubic Tangent Identity -/

private theorem piece_dd_nonpos {k : Nat} (hk : k < 68) {x : Rat}
    (hl : knotQ k ≤ x) (hr : x ≤ knotQ (k + 1)) :
    2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x) ≤ 0 := by
  have hc := c0c1_cert
  simp only [checkC0C1Concave, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have ⟨hdl, hdr⟩ := hc.1.2 k hk
  clear hc
  unfold ddIntT at hdl hdr
  have hdl' := intCast_le hdl
  have hdr' := intCast_le hdr
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at hdl' hdr'
  rw [← knotQ_mul1024 (by omega)] at hdl'
  rw [← knotQ_mul1024 (by omega)] at hdr'
  have hkn : knotQ k < knotQ (k + 1) := knotQ_lt hk
  have hne : knotQ (k + 1) - knotQ k ≠ 0 := by grind
  let α := (x - knotQ k) / (knotQ (k + 1) - knotQ k)
  let β := (knotQ (k + 1) - x) / (knotQ (k + 1) - knotQ k)
  have ht0 : 0 ≤ α := rat_div_nonneg (by grind) (by grind)
  have ht1 : 0 ≤ β := rat_div_nonneg (by grind) (by grind)
  have ha_mul : α * (knotQ (k + 1) - knotQ k) = x - knotQ k := Rat.div_mul_cancel hne
  have hb_mul : β * (knotQ (k + 1) - knotQ k) = knotQ (k + 1) - x := Rat.div_mul_cancel hne
  have hsum : α + β = 1 :=
    rat_mul_right_cancel hne (by grind)
  have hxrep : x = β * knotQ k + α * knotQ (k + 1) :=
    (rat_mul_right_cancel hne (by grind)).symm
  have h1 : β * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ k)) ≤ 0 := by
    have := rat_mul_nonneg ht1 (show 0 ≤ -(2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ k)) by grind)
    grind
  have h2 : α * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ (k + 1))) ≤ 0 := by
    have := rat_mul_nonneg ht0 (show 0 ≤ -(2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ (k + 1))) by grind)
    grind
  have hid : 2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x) =
      β * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ k)) +
      α * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * knotQ (k + 1))) := by
    rw [hxrep]; grind
  rw [hid]; grind

private theorem piece_tangent_le {k : Nat} (hk : k < 68) {x y : Rat}
    (hxl : knotQ k ≤ x) (hxr : x ≤ knotQ (k + 1))
    (hyl : knotQ k ≤ y) (hyr : y ≤ knotQ (k + 1)) :
    pieceEval k y ≤ pieceEval k x + pieceDeriv k x * (y - x) := by
  have hddx := piece_dd_nonpos hk hxl hxr
  have hddy := piece_dd_nonpos hk hyl hyr
  have hsq : 0 ≤ (1024 * (y - x)) * (1024 * (y - x)) := rat_sq_nonneg _
  have hcomb : 0 ≤ -(2 * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x)) +
      (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * y))) := by grind
  have hprod := rat_mul_nonneg hsq hcomb
  have hS : (0 : Rat) < (S : Rat) := by unfold S; decide
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  have hid : (S : Rat) * (pieceEval k x + pieceDeriv k x * (y - x) - pieceEval k y) =
      ((1024 * (y - x)) * (1024 * (y - x)) *
       (-(2 * (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x)) +
          (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * y))))) / 6 := by
    unfold pieceEval pieceDeriv; grind
  have hnonneg : 0 ≤ (S : Rat) * (pieceEval k x + pieceDeriv k x * (y - x) - pieceEval k y) := by
    rw [hid]; exact rat_div_nonneg hprod (by decide)
  have hdiv := rat_div_nonneg hnonneg hS
  have hsimp : (S : Rat) * (pieceEval k x + pieceDeriv k x * (y - x) - pieceEval k y) / (S : Rat) =
      pieceEval k x + pieceDeriv k x * (y - x) - pieceEval k y := by grind
  rw [hsimp] at hdiv; grind

private theorem pieceDeriv_anti {k : Nat} (hk : k < 68) {x y : Rat}
    (hxl : knotQ k ≤ x) (hxr : x ≤ knotQ (k + 1))
    (hyl : knotQ k ≤ y) (hyr : y ≤ knotQ (k + 1)) (hxy : x ≤ y) :
    pieceDeriv k y ≤ pieceDeriv k x := by
  have hddx := piece_dd_nonpos hk hxl hxr
  have hddy := piece_dd_nonpos hk hyl hyr
  have hdx : 0 ≤ 1024 * (y - x) := by grind
  have hcomb : 0 ≤ -((2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x)) +
      (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * y))) := by grind
  have hprod := rat_mul_nonneg hdx hcomb
  have hS : (0 : Rat) < (S : Rat) := by unfold S; decide
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  have hid : (S : Rat) * (pieceDeriv k x - pieceDeriv k y) =
      (1024 * ((1024 * (y - x)) *
        (-((2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * x)) +
           (2 * ((polyCoeff k).2.2.1 : Rat) + 6 * ((polyCoeff k).2.2.2 : Rat) * (1024 * y)))))) / 2 := by
    unfold pieceDeriv; grind
  have hnn : 0 ≤ (S : Rat) * (pieceDeriv k x - pieceDeriv k y) := by
    rw [hid]
    exact rat_div_nonneg (rat_mul_nonneg (show (0 : Rat) ≤ 1024 by decide) hprod) (by decide)
  have hdiv := rat_div_nonneg hnn hS
  have hsimp : (S : Rat) * (pieceDeriv k x - pieceDeriv k y) / (S : Rat) = pieceDeriv k x - pieceDeriv k y := by grind
  rw [hsimp] at hdiv; grind

private theorem h_step_right (d : Nat) :
    ∀ k : Nat, k + d < 68 →
    ∀ x y : Rat, knotQ k ≤ x → x ≤ knotQ (k + 1) →
      knotQ (k + d) ≤ y → y ≤ knotQ (k + d + 1) → x ≤ y →
      hDeriv y ≤ hDeriv x ∧ h y ≤ h x + hDeriv x * (y - x) := by
  induction d with
  | zero =>
    intro k hk x y hxl hxr hyl hyr hxy
    have hk' : k < 68 := by omega
    rw [h_eq_piece hk' hxl hxr, h_eq_piece hk' hyl hyr,
        hDeriv_eq_piece hk' hxl hxr, hDeriv_eq_piece hk' hyl hyr]
    exact ⟨pieceDeriv_anti hk' hxl hxr hyl hyr hxy, piece_tangent_le hk' hxl hxr hyl hyr⟩
  | succ m ih =>
    intro k hk x y hxl hxr hyl hyr _hxy
    let z := knotQ (k + m + 1)
    have hxz : x ≤ z := by
      have := knotQ_mono (i := k + 1) (j := k + m + 1) (by omega) (by omega)
      grind
    have hzl : knotQ (k + m) ≤ z := knotQ_mono (i := k + m) (j := k + m + 1) (by omega) (by omega)
    have hzr : z ≤ knotQ (k + m + 1) := by grind
    have ⟨hd1, ht1⟩ := ih k (by omega) x z hxl hxr hzl hzr hxz
    have hk2 : k + m + 1 < 68 := by omega
    have hzy : z ≤ y := hyl
    have hzr2 : z ≤ knotQ (k + m + 1 + 1) :=
      knotQ_mono (i := k + m + 1) (j := k + m + 1 + 1) (by omega) (by omega)
    have hzl2 : knotQ (k + m + 1) ≤ z := by grind
    have hd2 : hDeriv y ≤ hDeriv z := by
      rw [hDeriv_eq_piece hk2 hzl2 hzr2, hDeriv_eq_piece hk2 hyl hyr]
      exact pieceDeriv_anti hk2 hzl2 hzr2 hyl hyr hzy
    have ht2 : h y ≤ h z + hDeriv z * (y - z) := by
      rw [h_eq_piece hk2 hzl2 hzr2, h_eq_piece hk2 hyl hyr,
          hDeriv_eq_piece hk2 hzl2 hzr2]
      exact piece_tangent_le hk2 hzl2 hzr2 hyl hyr
    have hslope : 0 ≤ (hDeriv x - hDeriv z) * (y - z) :=
      rat_mul_nonneg (by grind) (by grind)
    exact ⟨by grind, by grind⟩

private theorem h_tangent_right {x y : Rat} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    h y ≤ h x + hDeriv x * (y - x) := by
  have ⟨hkx, hxl, hxr⟩ := findPiece_spec hx0 (by grind)
  have ⟨hky, hyl, hyr⟩ := findPiece_spec (by grind) hy1
  let kx := findPiece x
  let ky := findPiece y
  by_cases hle : kx ≤ ky
  · have hstep := h_step_right (ky - kx) kx (by omega) x y hxl hxr
      (by simpa [kx, ky, Nat.add_sub_cancel' hle] using hyl)
      (by simpa [kx, ky, Nat.add_sub_cancel' hle] using hyr)
      hxy
    exact hstep.2
  · have hmono := knotQ_mono (i := ky + 1) (j := kx) (by omega) (by omega)
    have hxy_eq : x = y := by grind
    rw [hxy_eq]; grind

/-- Global tangent upper bound for `h` on `[0, 1]`. -/
theorem h_tangent_le {x y : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    h y ≤ h x + hDeriv x * (y - x) := by
  by_cases hxy : x ≤ y
  · exact h_tangent_right hx0 hxy hy1
  · have h1 := h_tangent_right (x := 1 - x) (y := 1 - y) (by grind) (by grind) (by grind)
    rw [h_symm hy0 hy1, h_symm hx0 hx1, hDeriv_symm hx0 hx1] at h1
    grind

/-- Global concavity of `h` on `[0, 1]`. -/
theorem h_concave {x y t : Rat}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * h x + t * h y ≤ h ((1 - t) * x + t * y) := by
  let m := (1 - t) * x + t * y
  have hm0 : 0 ≤ m := by
    have h1 := rat_mul_nonneg (show 0 ≤ 1 - t by grind) hx0
    have h2 := rat_mul_nonneg ht0 hy0
    grind
  have hm1 : m ≤ 1 := by
    have h1 := rat_mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 1 - x by grind)
    have h2 := rat_mul_nonneg ht0 (show 0 ≤ 1 - y by grind)
    grind
  have tx := h_tangent_le hm0 hm1 hx0 hx1
  have ty := h_tangent_le hm0 hm1 hy0 hy1
  have h1 := rat_mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ h m + hDeriv m * (x - m) - h x by grind)
  have h2 := rat_mul_nonneg ht0 (show 0 ≤ h m + hDeriv m * (y - m) - h y by grind)
  grind

theorem h_nonneg {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h x := by
  have hc := h_concave (x := 0) (y := 1) (t := x) (by decide) (by decide) (by decide) (by decide) hx0 hx1
  rw [h_zero, h_one] at hc
  have hm : (1 - x) * 0 + x * 1 = x := by grind
  rw [hm] at hc; grind

/-- Secant lower bound from concavity: on `[a, b] ⊆ [0, 1]`, the chord lies below `h`. -/
theorem h_secant_le {a b x : Rat}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hax : a ≤ x) (hxb : x ≤ b) :
    (b - x) * h a + (x - a) * h b ≤ (b - a) * h x := by
  have hba_pos : 0 < b - a := by grind
  have hba_ne : b - a ≠ 0 := by grind
  let t := (x - a) / (b - a)
  have ht0 : 0 ≤ t := rat_div_nonneg (by grind) hba_pos
  have ht_mul : t * (b - a) = x - a := Rat.div_mul_cancel hba_ne
  have ht1 : t ≤ 1 := by
    have h := rat_div_nonneg (show 0 ≤ b - x by grind) hba_pos
    have h2 : (b - x) / (b - a) * (b - a) = b - x := Rat.div_mul_cancel hba_ne
    have hsum : t + (b - x) / (b - a) = 1 := rat_mul_right_cancel hba_ne (by grind)
    grind
  have hxrep : (1 - t) * a + t * b = x :=
    rat_mul_right_cancel hba_ne (by grind)
  have hc := h_concave ha0 (by grind) (by grind) hb1 ht0 ht1
  rw [hxrep] at hc
  have hmul := rat_mul_nonneg (show 0 ≤ b - a by grind)
    (show 0 ≤ h x - ((1 - t) * h a + t * h b) by grind)
  have hid : (b - a) * (h x - ((1 - t) * h a + t * h b)) =
      (b - a) * h x - ((b - x) * h a + (x - a) * h b) := by
    have hta : (b - a) * (1 - t) = b - x := by grind
    have htb : (b - a) * t = x - a := by grind
    grind
  rw [hid] at hmul; grind

/-! ### Part 5: Envelope, Fresh–Fresh, and Fresh–Pool Inequalities -/

private theorem shiftIntT_eval (k : Nat) (a w : Int) (u : Rat) :
    let (d0, d1, d2, d3) := shiftIntT k a w
    ((d0 : Rat) + (d1 : Rat) * u + (d2 : Rat) * u * u + (d3 : Rat) * u * u * u) =
      (S : Rat) * pieceEval k (((a : Rat) + (w : Rat) * u) / 1024) := by
  simp only [shiftIntT, pieceEval, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  grind

private theorem shiftIntTHalf_eval (k : Nat) (A W : Int) (u : Rat) :
    let (d0, d1, d2, d3) := shiftIntTHalf k A W
    ((d0 : Rat) + (d1 : Rat) * u + (d2 : Rat) * u * u + (d3 : Rat) * u * u * u) =
      8 * (S : Rat) * pieceEval k (((A : Rat) + (W : Rat) * u) / 2048) := by
  simp only [shiftIntTHalf, pieceEval, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  grind

private theorem findPiece_half {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ k : Nat, k < 34 ∧ knotQ k ≤ x ∧ x ≤ knotQ (k + 1) := by
  by_cases hpos : 0 < x
  · have ⟨hk, hl, hr⟩ := findPiece_spec_pos hpos (by grind)
    have hk34 : findPiece x < 34 := by
      by_cases hlt : findPiece x < 34
      · exact hlt
      · exfalso
        have := knotQ_mono (i := 34) (j := findPiece x) (by omega) (by omega)
        rw [knotQ_mid] at this; grind
    exact ⟨findPiece x, hk34, by grind, hr⟩
  · have hx_eq : x = 0 := by grind
    rw [hx_eq]
    exact ⟨0, by omega, by rw [knotQ_zero]; grind,
      by have := knotQ_lt (k := 0) (by omega); rw [knotQ_zero] at this; grind⟩

private theorem env_combine_helper {S K16 a w u d0 d1 d2 d3 x hx : Rat}
    (hs : 0 ≤ (K16 * a * (1024 - a) - d0) + (K16 * w * (1024 - 2 * a) - d1) * u +
              ((-K16) * w * w - d2) * u * u + (-d3) * u * u * u)
    (hd : d0 + d1 * u + d2 * u * u + d3 * u * u * u = S * hx)
    (ht : a + w * u = 1024 * x)
    (hKS : K16 * 1024 * 1024 = 16 * S) :
    0 ≤ S * (16 * x * (1 - x) - hx) := by
  have he : K16 * a * (1024 - a) + K16 * w * (1024 - 2 * a) * u +
      ((-K16) * w * w) * u * u = K16 * (a + w * u) * (1024 - (a + w * u)) := by grind
  have hK : K16 * (1024 * x) * (1024 - 1024 * x) = S * (16 * x * (1 - x)) := by grind
  grind

private theorem h_env_half {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    h x ≤ 16 * x * (1 - x) := by
  rcases findPiece_half hx0 hx1 with ⟨k, hk, hl, hr⟩
  have hc := env_cert
  simp only [checkEnv, List.all_eq_true, List.mem_range] at hc
  have hok := hc k hk
  clear hc
  have hlt : knotQ k < knotQ (k + 1) := knotQ_lt (by omega)
  have hden_pos : 0 < knotQ (k + 1) - knotQ k := by grind
  have hden_ne : knotQ (k + 1) - knotQ k ≠ 0 := by grind
  let u := (x - knotQ k) / (knotQ (k + 1) - knotQ k)
  have hu0 : 0 ≤ u := rat_div_nonneg (by grind) hden_pos
  have hu_mul : u * (knotQ (k + 1) - knotQ k) = x - knotQ k := Rat.div_mul_cancel hden_ne
  have hu1 : u ≤ 1 := by
    have h := rat_div_nonneg (show 0 ≤ knotQ (k + 1) - x by grind) hden_pos
    have h2 : (knotQ (k + 1) - x) / (knotQ (k + 1) - knotQ k) * (knotQ (k + 1) - knotQ k) =
        knotQ (k + 1) - x := Rat.div_mul_cancel hden_ne
    have hsum : u + (knotQ (k + 1) - x) / (knotQ (k + 1) - knotQ k) = 1 :=
      rat_mul_right_cancel hden_ne (by grind)
    grind
  have hsound := okRow_sound hok hu0 hu1
  have hmod1 : 8 * (knotVal k / 8) = knotVal k := by have := knotVal_mod8 (k := k) (by omega); omega
  have hmod2 : 8 * (knotVal (k + 1) / 8) = knotVal (k + 1) := by have := knotVal_mod8 (k := k + 1) (by omega); omega
  have hw_div : 8 * ((knotVal (k + 1) - knotVal k) / 8) = knotVal (k + 1) - knotVal k := by omega
  have hx_t : (((knotVal k / 8 : Int) : Rat) + (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) * u) / 1024 = x := by
    have ha_eq : ((knotVal k / 8 : Int) : Rat) = 1024 * knotQ k := (knotQ_mul1024 (by omega)).symm
    have hw_eq : (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) = 1024 * (knotQ (k + 1) - knotQ k) := by
      have h1 : ((knotVal (k + 1) - knotVal k : Int) : Rat) =
          8 * (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) := by
        have := congrArg (fun z : Int => (z : Rat)) hw_div
        rw [Rat.intCast_mul] at this
        exact this.symm
      rw [Rat.intCast_sub] at h1
      unfold knotQ; grind
    rw [ha_eq, hw_eq]; grind
  have hsh := shiftIntT_eval k (knotVal k / 8) ((knotVal (k + 1) - knotVal k) / 8) u
  dsimp only at hsh
  rw [hx_t, ← h_eq_piece (by omega) hl hr] at hsh
  have hSpos : (0 : Rat) < (S : Rat) := intCast_lt (by decide : (0 : Int) < S)
  have hSne : (S : Rat) ≠ 0 := by grind
  have hdiff : 0 ≤ (S : Rat) * (16 * x * (1 - x) - h x) := by
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat] at hsound
    have ht : ((knotVal k / 8 : Int) : Rat) + (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) * u = 1024 * x := by grind
    have hKS : (1600000000 : Rat) * 1024 * 1024 = 16 * (S : Rat) := by
      have h1 : (1600000000 : Int) * 1024 * 1024 = 16 * S := by decide
      have h2 := congrArg (fun z : Int => (z : Rat)) h1
      simp only [Rat.intCast_mul, Rat.intCast_ofNat] at h2; exact h2
    exact env_combine_helper (K16 := 1600000000) hsound hsh ht hKS
  have hdiv := rat_div_nonneg hdiff hSpos
  have hsimp : (S : Rat) * (16 * x * (1 - x) - h x) / (S : Rat) = 16 * x * (1 - x) - h x := by grind
  rw [hsimp] at hdiv; grind

/-- Envelope bound `h(x) ≤ 16 x (1 - x)` on `[0, 1]`. -/
theorem h_env {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : h x ≤ 16 * x * (1 - x) := by
  by_cases hhalf : x ≤ 1 / 2
  · exact h_env_half hx0 hhalf
  · have h1 := h_env_half (x := 1 - x) (by grind) (by grind)
    rw [h_symm hx0 hx1] at h1
    grind

private theorem ff_alg_helper {Sv ev : Rat} (hS : 0 < Sv)
    (h : 4 * 635447 * Sv - 2000000 * ev ≤ 250000 * Sv) :
    2 * (635447 / 500000 : Rat) - 2 * (ev / Sv) ≤ 1 / 4 := by
  have hSne : Sv ≠ 0 := by grind
  have hdiv := rat_div_nonneg (show 0 ≤ 250000 * Sv - (4 * 635447 * Sv - 2000000 * ev) by grind)
    (show 0 < 1000000 * Sv by have := rat_mul_nonneg (show (0 : Rat) ≤ 1000000 by decide) (show 0 ≤ Sv by grind); grind)
  have hid : (250000 * Sv - (4 * 635447 * Sv - 2000000 * ev)) / (1000000 * Sv) =
      1 / 4 - (2 * (635447 / 500000 : Rat) - 2 * (ev / Sv)) := by
    apply rat_mul_right_cancel (show 1000000 * Sv ≠ 0 by grind)
    rw [Rat.div_mul_cancel (by grind)]
    have hev : (ev / Sv) * Sv = ev := Rat.div_mul_cancel hSne
    have hrhs : ∀ q : Rat, (1 / 4 - (2 * (635447 / 500000 : Rat) - 2 * q)) * (1000000 * Sv) =
        250000 * Sv - 4 * 635447 * Sv + 2000000 * (q * Sv) := by intro q; grind
    rw [hrhs (ev / Sv), hev]; grind
  rw [hid] at hdiv; grind

/-- Fresh–Fresh inequality: `2 V_fresh - 2 h(3/8) ≤ 1/4`. -/
theorem h_ff : 2 * V_fresh - 2 * h (3 / 8) ≤ 1 / 4 := by
  have h38 : h (3 / 8) = pieceEval 30 (3 / 8) :=
    h_eq_piece (k := 30) (by omega)
      (by have : knotVal 30 = 3072 := rfl; unfold knotQ; rw [this, Rat.intCast_ofNat]; grind)
      (by have : knotVal 31 = 3328 := rfl; unfold knotQ; rw [this, Rat.intCast_ofNat]; grind)
  have hrep : (3 / 8 : Rat) = ((384 : Int) : Rat) / 1024 := by rw [Rat.intCast_ofNat]; grind
  have hcert : 4 * 635447 * S - 2000000 * evalIntT 30 384 ≤ 250000 * S := by decide
  have hr := intCast_le hcert
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat] at hr
  have hSpos : (0 : Rat) < (S : Rat) := intCast_lt (by decide : (0 : Int) < S)
  rw [h38, hrep, pieceEval_eq_evalIntT]
  unfold V_fresh
  exact ff_alg_helper hSpos hr

private theorem fp_combine_helper {S cConst p0 p1 p2 p3 l0 l1 l2 l3 r0 r1 r2 r3 u V hx hl hr : Rat}
    (hs : 0 ≤ (cConst - p0 + l0 + r0) + (-p1 + l1 + r1) * u + (-p2 + l2 + r2) * u * u + (-p3 + l3 + r3) * u * u * u)
    (hc : cConst = 8 * S * (1 / 2 - V))
    (hp : p0 + p1 * u + p2 * u * u + p3 * u * u * u = 8 * S * hx)
    (hl' : l0 + l1 * u + l2 * u * u + l3 * u * u * u = 8 * S * hl)
    (hr' : r0 + r1 * u + r2 * u * u + r3 * u * u * u = 8 * S * hr) :
    0 ≤ 8 * S * (1 / 2 - V - hx + hl + hr) := by
  grind

private theorem fp_piece_sound (k kl kr : Nat) (hk : k < 34) {x : Rat}
    (hl : knotQ k ≤ x) (hr : x ≤ knotQ (k + 1))
    (hck :
      let al := knotVal k
      let bl := knotVal (k + 1)
      (if !(kl < 68 && kr < 68 &&
           2 * knotVal kl <= al && bl <= 2 * knotVal (kl + 1) &&
           2 * knotVal kr <= 8192 + al && 8192 + bl <= 2 * knotVal (kr + 1)) then false
      else
        let a := al / 8; let w := (bl - al) / 8
        let (p0, p1, p2, p3) := shiftIntTHalf k (2 * a) (2 * w)
        let (l0, l1, l2, l3) := shiftIntTHalf kl a w
        let (r0, r1, r2, r3) := shiftIntTHalf kr (1024 + a) w
        let cConst : Int := 8 * 200 * 1048576 * (-385447)
        okRow (cConst - p0 + l0 + r0) (-p1 + l1 + r1) (-p2 + l2 + r2) (-p3 + l3 + r3)) = true) :
    V_fresh + h x - h (x / 2) - h ((1 + x) / 2) ≤ 1 / 2 := by
  dsimp only at hck
  split at hck
  · cases hck
  · rename_i hcond
    have hcond' := bool_true_of_not_bang hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
    rcases hcond' with ⟨⟨⟨⟨⟨hkl68, hkr68⟩, hkl_l⟩, hkl_r⟩, hkr_l⟩, hkr_r⟩
    have hlt : knotQ k < knotQ (k + 1) := knotQ_lt (by omega)
    have hden_pos : 0 < knotQ (k + 1) - knotQ k := by grind
    have hden_ne : knotQ (k + 1) - knotQ k ≠ 0 := by grind
    let u := (x - knotQ k) / (knotQ (k + 1) - knotQ k)
    have hu0 : 0 ≤ u := rat_div_nonneg (by grind) hden_pos
    have hu_mul : u * (knotQ (k + 1) - knotQ k) = x - knotQ k := Rat.div_mul_cancel hden_ne
    have hu1 : u ≤ 1 := by
      have h := rat_div_nonneg (show 0 ≤ knotQ (k + 1) - x by grind) hden_pos
      have h2 : (knotQ (k + 1) - x) / (knotQ (k + 1) - knotQ k) * (knotQ (k + 1) - knotQ k) =
          knotQ (k + 1) - x := Rat.div_mul_cancel hden_ne
      have hsum : u + (knotQ (k + 1) - x) / (knotQ (k + 1) - knotQ k) = 1 :=
        rat_mul_right_cancel hden_ne (by grind)
      grind
    have hsound := okRow_sound hck hu0 hu1
    have hmod1 : 8 * (knotVal k / 8) = knotVal k := by have := knotVal_mod8 (k := k) (by omega); omega
    have hmod2 : 8 * (knotVal (k + 1) / 8) = knotVal (k + 1) := by have := knotVal_mod8 (k := k + 1) (by omega); omega
    have hw_def : 8 * ((knotVal (k + 1) - knotVal k) / 8) = knotVal (k + 1) - knotVal k := by omega
    have hx_t : (((knotVal k / 8 : Int) : Rat) + (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) * u) / 1024 = x := by
      have ha_eq : ((knotVal k / 8 : Int) : Rat) = 1024 * knotQ k := (knotQ_mul1024 (by omega)).symm
      have hw_eq : (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) = 1024 * (knotQ (k + 1) - knotQ k) := by
        have h1 : ((knotVal (k + 1) - knotVal k : Int) : Rat) = 8 * (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) := by
          have := congrArg (fun z : Int => (z : Rat)) hw_def
          rw [Rat.intCast_mul] at this; exact this.symm
        rw [Rat.intCast_sub] at h1; unfold knotQ; grind
      rw [ha_eq, hw_eq]; grind
    have hxp_t : (((2 * (knotVal k / 8) : Int) : Rat) + ((2 * ((knotVal (k + 1) - knotVal k) / 8) : Int) : Rat) * u) / 2048 = x := by
      simp only [Rat.intCast_mul, Rat.intCast_ofNat]; grind
    have hxl_t : (((knotVal k / 8 : Int) : Rat) + (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) * u) / 2048 = x / 2 := by grind
    have hxr_t : (((1024 + knotVal k / 8 : Int) : Rat) + (((knotVal (k + 1) - knotVal k) / 8 : Int) : Rat) * u) / 2048 = (1 + x) / 2 := by
      simp only [Rat.intCast_add, Rat.intCast_ofNat]; grind
    have hshp := shiftIntTHalf_eval k (2 * (knotVal k / 8)) (2 * ((knotVal (k + 1) - knotVal k) / 8)) u
    have hshl := shiftIntTHalf_eval kl (knotVal k / 8) ((knotVal (k + 1) - knotVal k) / 8) u
    have hshr := shiftIntTHalf_eval kr (1024 + knotVal k / 8) ((knotVal (k + 1) - knotVal k) / 8) u
    dsimp only at hshp hshl hshr
    rw [hxp_t, ← h_eq_piece (by omega) hl hr] at hshp
    have hxl_lo : knotQ kl ≤ x / 2 := by
      unfold knotQ at hl ⊢
      have h1 := intCast_le hkl_l
      simp only [Rat.intCast_mul, Rat.intCast_ofNat] at h1; grind
    have hxl_hi : x / 2 ≤ knotQ (kl + 1) := by
      unfold knotQ at hr ⊢
      have h1 := intCast_le hkl_r
      simp only [Rat.intCast_mul, Rat.intCast_ofNat] at h1; grind
    have hxr_lo : knotQ kr ≤ (1 + x) / 2 := by
      unfold knotQ at hl ⊢
      have h1 := intCast_le hkr_l
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at h1; grind
    have hxr_hi : (1 + x) / 2 ≤ knotQ (kr + 1) := by
      unfold knotQ at hr ⊢
      have h1 := intCast_le hkr_r
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat] at h1; grind
    rw [hxl_t, ← h_eq_piece hkl68 hxl_lo hxl_hi] at hshl
    rw [hxr_t, ← h_eq_piece hkr68 hxr_lo hxr_hi] at hshr
    have hconst : ((8 * 200 * 1048576 * (-385447) : Int) : Rat) = 8 * (S : Rat) * (1 / 2 - V_fresh) := by
      have hi : (500000 : Int) * (8 * 200 * 1048576 * (-385447)) = 8 * S * (250000 - 635447) := by decide
      have hr := congrArg (fun z : Int => (z : Rat)) hi
      simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_ofNat] at hr
      unfold V_fresh
      grind
    have hdiff : 0 ≤ 8 * (S : Rat) * (1 / 2 - V_fresh - h x + h (x / 2) + h ((1 + x) / 2)) := by
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_neg] at hsound
      exact fp_combine_helper hsound hconst hshp hshl hshr
    have h8Spos : (0 : Rat) < 8 * (S : Rat) := by
      have := intCast_lt (by decide : (0 : Int) < 8 * S)
      simpa [Rat.intCast_mul, Rat.intCast_ofNat] using this
    have h8Sne : 8 * (S : Rat) ≠ 0 := by grind
    have hdiv := rat_div_nonneg hdiff h8Spos
    have hsimp : 8 * (S : Rat) * (1 / 2 - V_fresh - h x + h (x / 2) + h ((1 + x) / 2)) / (8 * (S : Rat)) =
        1 / 2 - V_fresh - h x + h (x / 2) + h ((1 + x) / 2) := by grind
    rw [hsimp] at hdiv; grind

private theorem h_fp_half {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    V_fresh + h x - h (x / 2) - h ((1 + x) / 2) ≤ 1 / 2 := by
  rcases findPiece_half hx0 hx1 with ⟨k, hk, hl, hr⟩
  have hc := fp_cert
  simp only [checkFP, List.all_eq_true, List.mem_range] at hc
  exact fp_piece_sound k (findSegHalf (knotVal k) (knotVal (k + 1)))
    (findSegHalf (8192 + knotVal k) (8192 + knotVal (k + 1))) hk hl hr (hc k hk)

/-- Fresh–Pool inequality on all of `[0, 1]`. -/
theorem h_fp {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    V_fresh + h x - h (x / 2) - h ((1 + x) / 2) ≤ 1 / 2 := by
  by_cases hhalf : x ≤ 1 / 2
  · exact h_fp_half hx0 hhalf
  · have h1 := h_fp_half (x := 1 - x) (by grind) (by grind)
    have hxa : (1 - x) / 2 = 1 - (1 + x) / 2 := by grind
    have hxb : (1 + (1 - x)) / 2 = 1 - x / 2 := by grind
    rw [h_symm hx0 hx1, hxa, h_symm (by grind) (by grind), hxb, h_symm (by grind) (by grind)] at h1
    grind

/-! ### Part 6: Pool–Pool Bivariate Bernstein Soundness -/

private theorem evalPolyScaled_eq {idx : Nat} (hidx : idx < 68) {v : Int}
    (hl : knotVal idx * M1 ≤ v) (hr : v ≤ knotVal (idx + 1) * M1) :
    (evalPolyScaled idx v : Rat) = (F2cu : Rat) * (S : Rat) * h ((v : Rat) / ((M1 : Rat) * (M1 : Rat))) := by
  have hkl : knotQ idx ≤ (v : Rat) / ((M1 : Rat) * (M1 : Rat)) := by
    have hc := intCast_le hl
    simp only [Rat.intCast_mul] at hc
    unfold knotQ; unfold M1 at hc ⊢; grind
  have hkr : (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ knotQ (idx + 1) := by
    have hc := intCast_le hr
    simp only [Rat.intCast_mul] at hc
    unfold knotQ; unfold M1 at hc ⊢; grind
  rw [h_eq_piece hidx hkl hkr]
  unfold evalPolyScaled pieceEval F2cu F2sq F2 M1
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  grind

private theorem shift1_eval (k : Nat) (a w : Int) (s : Rat) :
    let (d0, d1, d2, d3) := shift1 k a w
    ((d0 : Rat) + (d1 : Rat) * s + (d2 : Rat) * s * s + (d3 : Rat) * s * s * s) =
      (F2cu : Rat) * (S : Rat) * pieceEval k (((a : Rat) + (w : Rat) * s) / (M1 : Rat)) := by
  simp only [shift1, pieceEval, F2cu, F2sq, F2, M1, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  have hSne : (S : Rat) ≠ 0 := by unfold S; decide
  grind

private def evalMat4 (M : Mat4) (s1 s2 : Rat) : Rat :=
  ((M.a00 : Rat) + (M.a01 : Rat) * s2 + (M.a02 : Rat) * s2 * s2 + (M.a03 : Rat) * s2 * s2 * s2) +
  ((M.a10 : Rat) + (M.a11 : Rat) * s2 + (M.a12 : Rat) * s2 * s2 + (M.a13 : Rat) * s2 * s2 * s2) * s1 +
  ((M.a20 : Rat) + (M.a21 : Rat) * s2 + (M.a22 : Rat) * s2 * s2 + (M.a23 : Rat) * s2 * s2 * s2) * s1 * s1 +
  ((M.a30 : Rat) + (M.a31 : Rat) * s2 + (M.a32 : Rat) * s2 * s2 + (M.a33 : Rat) * s2 * s2 * s2) * s1 * s1 * s1

private theorem poly3_alg_id (c0 c1 c2 c3 A B C D mult s1 s2 : Rat) :
    let t200 := A*A; let t201 := 2*A*C; let t202 := C*C
    let t210 := 2*A*B; let t211 := 2*(A*D + B*C); let t212 := 2*C*D
    let t220 := B*B; let t221 := 2*B*D; let t222 := D*D
    let Z := A + B*s1 + C*s2 + D*s1*s2
    ((c0 + c1*A + c2*t200 + c3*(t200*A))*mult +
     (c1*C + c2*t201 + c3*(t200*C + t201*A))*mult * s2 +
     (c2*t202 + c3*(t201*C + t202*A))*mult * s2 * s2 +
     (c3*(t202*C))*mult * s2 * s2 * s2) +
    ((c1*B + c2*t210 + c3*(t200*B + t210*A))*mult +
     (c1*D + c2*t211 + c3*(t200*D + t201*B + t210*C + t211*A))*mult * s2 +
     (c2*t212 + c3*(t201*D + t202*B + t211*C + t212*A))*mult * s2 * s2 +
     (c3*(t202*D + t212*C))*mult * s2 * s2 * s2) * s1 +
    ((c2*t220 + c3*(t210*B + t220*A))*mult +
     (c2*t221 + c3*(t210*D + t211*B + t220*C + t221*A))*mult * s2 +
     (c2*t222 + c3*(t211*D + t212*B + t221*C + t222*A))*mult * s2 * s2 +
     (c3*(t212*D + t222*C))*mult * s2 * s2 * s2) * s1 * s1 +
    ((c3*(t220*B))*mult +
     (c3*(t220*D + t221*B))*mult * s2 +
     (c3*(t221*D + t222*B))*mult * s2 * s2 +
     (c3*(t222*D))*mult * s2 * s2 * s2) * s1 * s1 * s1 =
    mult * (c0 + c1*Z + c2*Z*Z + c3*Z*Z*Z) := by
  intro t200 t201 t202 t210 t211 t212 t220 t221 t222 Z
  have hZ2 : Z * Z = (t200 + t201*s2 + t202*s2*s2) +
      (t210 + t211*s2 + t212*s2*s2)*s1 +
      (t220 + t221*s2 + t222*s2*s2)*s1*s1 := by grind
  have hZ3_step : ∀ u00 u01 u02 u10 u11 u12 u20 u21 u22 : Rat,
      ((u00 + u01*s2 + u02*s2*s2) + (u10 + u11*s2 + u12*s2*s2)*s1 + (u20 + u21*s2 + u22*s2*s2)*s1*s1) *
      (A + B*s1 + C*s2 + D*s1*s2) =
      ((u00*A) + (u00*C + u01*A)*s2 + (u01*C + u02*A)*s2*s2 + (u02*C)*s2*s2*s2) +
      ((u00*B + u10*A) + (u00*D + u01*B + u10*C + u11*A)*s2 +
       (u01*D + u02*B + u11*C + u12*A)*s2*s2 + (u02*D + u12*C)*s2*s2*s2)*s1 +
      ((u10*B + u20*A) + (u10*D + u11*B + u20*C + u21*A)*s2 +
       (u11*D + u12*B + u21*C + u22*A)*s2*s2 + (u12*D + u22*C)*s2*s2*s2)*s1*s1 +
      ((u20*B) + (u20*D + u21*B)*s2 + (u21*D + u22*B)*s2*s2 + (u22*D)*s2*s2*s2)*s1*s1*s1 := by
    intro u00 u01 u02 u10 u11 u12 u20 u21 u22; grind
  have hZ3 := hZ3_step t200 t201 t202 t210 t211 t212 t220 t221 t222
  rw [← hZ2] at hZ3
  have hZ3' : Z * Z * Z = _ := hZ3
  have hcomb : ∀ p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3 : Rat,
      ((c0 + c1*A + c2*t200 + c3*p0)*mult + (c1*C + c2*t201 + c3*p1)*mult*s2 + (c2*t202 + c3*p2)*mult*s2*s2 + (c3*p3)*mult*s2*s2*s2) +
      ((c1*B + c2*t210 + c3*q0)*mult + (c1*D + c2*t211 + c3*q1)*mult*s2 + (c2*t212 + c3*q2)*mult*s2*s2 + (c3*q3)*mult*s2*s2*s2)*s1 +
      ((c2*t220 + c3*r0)*mult + (c2*t221 + c3*r1)*mult*s2 + (c2*t222 + c3*r2)*mult*s2*s2 + (c3*r3)*mult*s2*s2*s2)*s1*s1 +
      ((c3*(t220*B))*mult + (c3*(t220*D + t221*B))*mult*s2 + (c3*(t221*D + t222*B))*mult*s2*s2 + (c3*(t222*D))*mult*s2*s2*s2)*s1*s1*s1 =
      mult * (c0 + c1*(A + B*s1 + C*s2 + D*s1*s2) +
        c2*((t200 + t201*s2 + t202*s2*s2) + (t210 + t211*s2 + t212*s2*s2)*s1 + (t220 + t221*s2 + t222*s2*s2)*s1*s1) +
        c3*((p0 + p1*s2 + p2*s2*s2 + p3*s2*s2*s2) + (q0 + q1*s2 + q2*s2*s2 + q3*s2*s2*s2)*s1 +
            (r0 + r1*s2 + r2*s2*s2 + r3*s2*s2*s2)*s1*s1 +
            ((t220*B) + (t220*D + t221*B)*s2 + (t221*D + t222*B)*s2*s2 + (t222*D)*s2*s2*s2)*s1*s1*s1)) := by
    intro p0 p1 p2 p3 q0 q1 q2 q3 r0 r1 r2 r3; grind
  rw [hcomb, ← hZ2, ← hZ3']
  simp only [Z, Rat.mul_assoc]

private theorem poly3Mat_eval (k : Nat) (A B C D mult : Int) (s1 s2 : Rat) :
    evalMat4 (poly3Mat k A B C D mult) s1 s2 =
      (mult : Rat) * (F2cu : Rat) * (S : Rat) *
        pieceEval k (((A : Rat) + (B : Rat) * s1 + (C : Rat) * s2 + (D : Rat) * s1 * s2) / ((M1 : Rat) * (M1 : Rat))) := by
  unfold evalMat4 poly3Mat
  dsimp only
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
  rw [poly3_alg_id]
  unfold pieceEval
  dsimp only
  have hSval : (S : Rat) ≠ 0 := by have := intCast_lt (by decide : (0 : Int) < S); grind
  have hF2 : (F2 : Rat) = 65536 := by simp [F2, Rat.intCast_ofNat]
  have hF2sq : (F2sq : Rat) = 65536 * 65536 := by simp [F2sq, Rat.intCast_ofNat]; grind
  have hF2cu : (F2cu : Rat) = 65536 * 65536 * 65536 := by simp [F2cu, Rat.intCast_ofNat]; grind
  have hM1 : (M1 : Rat) = 8192 := by simp [M1, Rat.intCast_ofNat]
  rw [hF2, hF2sq, hF2cu, hM1]
  let Z := (A : Rat) + (B : Rat) * s1 + (C : Rat) * s2 + (D : Rat) * s1 * s2
  change (mult : Rat) * (((polyCoeff k).1 : Rat) * (65536 * 65536 * 65536) +
      ((polyCoeff k).2.1 : Rat) * (65536 * 65536) * Z +
      ((polyCoeff k).2.2.1 : Rat) * 65536 * Z * Z +
      ((polyCoeff k).2.2.2 : Rat) * Z * Z * Z) =
    (mult : Rat) * (65536 * 65536 * 65536) * (S : Rat) *
      ((((polyCoeff k).1 : Rat) + ((polyCoeff k).2.1 : Rat) * (1024 * (Z / (8192 * 8192))) +
        ((polyCoeff k).2.2.1 : Rat) * (1024 * (Z / (8192 * 8192))) * (1024 * (Z / (8192 * 8192))) +
        ((polyCoeff k).2.2.2 : Rat) * (1024 * (Z / (8192 * 8192))) * (1024 * (Z / (8192 * 8192))) *
          (1024 * (Z / (8192 * 8192)))) / (S : Rat))
  grind

private theorem secantMat_eval (iLo iHi : Nat) (lo hi A B C D multOther : Int) (s1 s2 : Rat) :
    evalMat4 (secantMat iLo iHi lo hi A B C D multOther) s1 s2 =
      (multOther : Rat) *
        (((hi : Rat) - ((A : Rat) + (B : Rat) * s1 + (C : Rat) * s2 + (D : Rat) * s1 * s2)) * (evalPolyScaled iLo lo : Rat) +
         (((A : Rat) + (B : Rat) * s1 + (C : Rat) * s2 + (D : Rat) * s1 * s2) - (lo : Rat)) * (evalPolyScaled iHi hi : Rat)) := by
  unfold evalMat4 secantMat
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_zero]
  grind

private theorem inSeg_bounds {idx : Nat} {v : Int} (h : inSeg idx v = true) :
    idx < 68 ∧ knotVal idx * M1 ≤ v ∧ v ≤ knotVal (idx + 1) * M1 ∧
    knotQ idx ≤ (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ∧
    (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ knotQ (idx + 1) ∧
    0 ≤ (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ∧
    (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ 1 := by
  simp only [inSeg, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hidx, hlo⟩, hhi⟩
  have hkl : knotQ idx ≤ (v : Rat) / ((M1 : Rat) * (M1 : Rat)) := by
    have hc := intCast_le hlo
    simp only [Rat.intCast_mul] at hc
    unfold knotQ; unfold M1 at hc ⊢; grind
  have hkr : (v : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ knotQ (idx + 1) := by
    have hc := intCast_le hhi
    simp only [Rat.intCast_mul] at hc
    unfold knotQ; unfold M1 at hc ⊢; grind
  have h0 : 0 ≤ knotQ idx := by
    have := knotQ_mono (i := 0) (j := idx) (Nat.zero_le idx) (by omega)
    rw [knotQ_zero] at this; exact this
  have h1 : knotQ (idx + 1) ≤ 1 := by
    have := knotQ_mono (i := idx + 1) (j := 68) (by omega) (Nat.le_refl 68)
    rw [knotQ_end] at this; exact this
  exact ⟨hidx, hlo, hhi, hkl, hkr, by grind, by grind⟩

private theorem secant_scaled_le {lo hi v hLo hHi hv mult C M2 : Rat}
    (hsec : (hi / M2 - v / M2) * hLo + (v / M2 - lo / M2) * hHi ≤ (hi / M2 - lo / M2) * hv)
    (hM2 : 0 < M2) (hfac : 0 ≤ mult * C) :
    mult * ((hi - v) * (C * hLo) + (v - lo) * (C * hHi)) ≤ ((hi - lo) * mult) * C * hv := by
  have hM2_ne : M2 ≠ 0 := by grind
  have h1 := rat_mul_nonneg (show 0 ≤ M2 by grind)
    (show 0 ≤ (hi / M2 - lo / M2) * hv - ((hi / M2 - v / M2) * hLo + (v / M2 - lo / M2) * hHi) by grind)
  have h2 : M2 * ((hi / M2 - lo / M2) * hv - ((hi / M2 - v / M2) * hLo + (v / M2 - lo / M2) * hHi)) =
      (hi - lo) * hv - ((hi - v) * hLo + (v - lo) * hHi) := by
    have ha : hi / M2 * M2 = hi := Rat.div_mul_cancel hM2_ne
    have hb : lo / M2 * M2 = lo := Rat.div_mul_cancel hM2_ne
    have hc : v / M2 * M2 = v := Rat.div_mul_cancel hM2_ne
    grind
  rw [h2] at h1
  have h3 := rat_mul_nonneg hfac h1
  grind

private theorem leaf_mat_identity
    (m00 m10 m01 m11 sc hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 : Rat) (R Q : Mat4) (s1 s2 : Rat) :
    ((m00 - sc * (hp0 + hq0) + (R.a00 : Rat) + (Q.a00 : Rat)) +
     (m01 - sc * hq1 + (R.a01 : Rat) + (Q.a01 : Rat)) * s2 +
     (-sc * hq2 + (R.a02 : Rat) + (Q.a02 : Rat)) * s2 * s2 +
     (-sc * hq3 + (R.a03 : Rat) + (Q.a03 : Rat)) * s2 * s2 * s2) +
    ((m10 - sc * hp1 + (R.a10 : Rat) + (Q.a10 : Rat)) +
     (m11 + (R.a11 : Rat) + (Q.a11 : Rat)) * s2 +
     ((R.a12 : Rat) + (Q.a12 : Rat)) * s2 * s2 +
     ((R.a13 : Rat) + (Q.a13 : Rat)) * s2 * s2 * s2) * s1 +
    ((-sc * hp2 + (R.a20 : Rat) + (Q.a20 : Rat)) +
     ((R.a21 : Rat) + (Q.a21 : Rat)) * s2 +
     ((R.a22 : Rat) + (Q.a22 : Rat)) * s2 * s2 +
     ((R.a23 : Rat) + (Q.a23 : Rat)) * s2 * s2 * s2) * s1 * s1 +
    ((-sc * hp3 + (R.a30 : Rat) + (Q.a30 : Rat)) +
     ((R.a31 : Rat) + (Q.a31 : Rat)) * s2 +
     ((R.a32 : Rat) + (Q.a32 : Rat)) * s2 * s2 +
     ((R.a33 : Rat) + (Q.a33 : Rat)) * s2 * s2 * s2) * s1 * s1 * s1 =
    (m00 + m10 * s1 + m01 * s2 + m11 * s1 * s2) -
    sc * (hp0 + hp1 * s1 + hp2 * s1 * s1 + hp3 * s1 * s1 * s1) -
    sc * (hq0 + hq1 * s2 + hq2 * s2 * s2 + hq3 * s2 * s2 * s2) +
    evalMat4 R s1 s2 + evalMat4 Q s1 s2 := by
  unfold evalMat4; grind

private theorem rat_M1_pos : (0 : Rat) < (M1 : Rat) := intCast_lt (by decide : (0 : Int) < M1)
private theorem rat_M2_pos : (0 : Rat) < (M1 : Rat) * (M1 : Rat) := by
  have := intCast_lt (by decide : (0 : Int) < M1 * M1)
  simpa [Rat.intCast_mul] using this
private theorem rat_F2cu_pos : (0 : Rat) < (F2cu : Rat) := intCast_lt (by decide : (0 : Int) < F2cu)
private theorem rat_S_pos : (0 : Rat) < (S : Rat) := intCast_lt (by decide : (0 : Int) < S)

private theorem rat_div_lt_div_of_pos {a b c : Rat} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  have hinv : 0 < c⁻¹ := by
    have hnn := rat_div_nonneg (show (0 : Rat) ≤ 1 by decide) hc
    have hc1 : c * c⁻¹ = 1 := Rat.mul_inv_cancel c (by grind)
    have hne : c⁻¹ ≠ 0 := by intro h; rw [h] at hc1; grind
    rw [Rat.div_def, Rat.one_mul] at hnn; grind
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_lt_mul_of_pos_right hab hinv

private theorem leaf_finish {sc F2c Sv hp hq hr hQ p q m00 m10 m01 m11
    hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 s1 s2 : Rat} {R Q : Mat4}
    (hsc : 0 < sc) (hF2 : 0 < F2c) (hS : 0 < Sv)
    (hmat : 0 ≤
      ((m00 - sc * (hp0 + hq0) + (R.a00 : Rat) + (Q.a00 : Rat)) +
       (m01 - sc * hq1 + (R.a01 : Rat) + (Q.a01 : Rat)) * s2 +
       (-sc * hq2 + (R.a02 : Rat) + (Q.a02 : Rat)) * s2 * s2 +
       (-sc * hq3 + (R.a03 : Rat) + (Q.a03 : Rat)) * s2 * s2 * s2) +
      ((m10 - sc * hp1 + (R.a10 : Rat) + (Q.a10 : Rat)) +
       (m11 + (R.a11 : Rat) + (Q.a11 : Rat)) * s2 +
       ((R.a12 : Rat) + (Q.a12 : Rat)) * s2 * s2 +
       ((R.a13 : Rat) + (Q.a13 : Rat)) * s2 * s2 * s2) * s1 +
      ((-sc * hp2 + (R.a20 : Rat) + (Q.a20 : Rat)) +
       ((R.a21 : Rat) + (Q.a21 : Rat)) * s2 +
       ((R.a22 : Rat) + (Q.a22 : Rat)) * s2 * s2 +
       ((R.a23 : Rat) + (Q.a23 : Rat)) * s2 * s2 * s2) * s1 * s1 +
      ((-sc * hp3 + (R.a30 : Rat) + (Q.a30 : Rat)) +
       ((R.a31 : Rat) + (Q.a31 : Rat)) * s2 +
       ((R.a32 : Rat) + (Q.a32 : Rat)) * s2 * s2 +
       ((R.a33 : Rat) + (Q.a33 : Rat)) * s2 * s2 * s2) * s1 * s1 * s1)
    (hm : m00 + m10 * s1 + m01 * s2 + m11 * s1 * s2 = sc * F2c * Sv * (p + q - 2 * p * q))
    (hsp : hp0 + hp1 * s1 + hp2 * s1 * s1 + hp3 * s1 * s1 * s1 = F2c * Sv * hp)
    (hsq : hq0 + hq1 * s2 + hq2 * s2 * s2 + hq3 * s2 * s2 * s2 = F2c * Sv * hq)
    (hR_le : evalMat4 R s1 s2 ≤ sc * F2c * Sv * hr)
    (hQ_le : evalMat4 Q s1 s2 ≤ sc * F2c * Sv * hQ) :
    hp + hq - hr - hQ ≤ p + q - 2 * p * q := by
  rw [leaf_mat_identity, hm, hsp, hsq] at hmat
  have htot : 0 ≤ (sc * F2c * Sv) * (p + q - 2 * p * q - hp - hq + hr + hQ) := by grind
  have hden : 0 < sc * F2c * Sv := by
    have h1 : 0 < sc * F2c := by have := Rat.mul_lt_mul_of_pos_right hsc hF2; simpa using this
    have := Rat.mul_lt_mul_of_pos_right h1 hS; simpa using this
  have hdiv := rat_div_nonneg htot hden
  have hne : sc * F2c * Sv ≠ 0 := by grind
  have hcancel : (sc * F2c * Sv) * (p + q - 2 * p * q - hp - hq + hr + hQ) / (sc * F2c * Sv) =
      p + q - 2 * p * q - hp - hq + hr + hQ := by
    rw [Rat.div_def, Rat.mul_comm (sc * F2c * Sv), Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
  rw [hcancel] at hdiv; grind

private theorem checkLeafBox_sound {a1 b1 a2 b2 : Int} {k1 k2 iRL iRH iQL iQH : Nat}
    (hk1 : k1 < 68) (hk2 : k2 < 68)
    (ha1_0 : 0 ≤ a1) (hb1_m : b1 ≤ M1) (ha2_0 : 0 ≤ a2) (hb2_m : b2 ≤ M1)
    (hchk : checkLeafBox a1 b1 a2 b2 k1 k2 iRL iRH iQL iQH = true)
    {p q : Rat}
    (hp_l : (a1 : Rat) / (M1 : Rat) ≤ p) (hp_r : p ≤ (b1 : Rat) / (M1 : Rat))
    (hq_l : (a2 : Rat) / (M1 : Rat) ≤ q) (hq_r : q ≤ (b2 : Rat) / (M1 : Rat))
    (hp_k1_l : knotQ k1 ≤ p) (hp_k1_r : p ≤ knotQ (k1 + 1))
    (hq_k2_l : knotQ k2 ≤ q) (hq_k2_r : q ≤ knotQ (k2 + 1)) :
    h p + h q - h (p * q) - h (p + q - p * q) ≤ p + q - 2 * p * q := by
  unfold checkLeafBox at hchk
  dsimp only at hchk
  split at hchk
  · cases hchk
  · rename_i hcond
    have hcond' := bool_true_of_not_bang hcond
    clear hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
    rcases hcond' with ⟨⟨⟨⟨⟨hab1, hab2⟩, hRL⟩, hRH⟩, hQL⟩, hQH⟩
    revert hchk
    let w1 := b1 - a1
    let w2 := b2 - a2
    have hw1_pos : (0 : Rat) < (w1 : Rat) := intCast_lt (show (0 : Int) < b1 - a1 by omega)
    have hw2_pos : (0 : Rat) < (w2 : Rat) := intCast_lt (show (0 : Int) < b2 - a2 by omega)
    have hM1_pos : (0 : Rat) < (M1 : Rat) := rat_M1_pos
    have hM1_ne : (M1 : Rat) ≠ 0 := by grind
    have ha1_div : (a1 : Rat) / (M1 : Rat) * (M1 : Rat) = (a1 : Rat) := Rat.div_mul_cancel hM1_ne
    have hb1_div : (b1 : Rat) / (M1 : Rat) * (M1 : Rat) = (b1 : Rat) := Rat.div_mul_cancel hM1_ne
    have ha2_div : (a2 : Rat) / (M1 : Rat) * (M1 : Rat) = (a2 : Rat) := Rat.div_mul_cancel hM1_ne
    have hb2_div : (b2 : Rat) / (M1 : Rat) * (M1 : Rat) = (b2 : Rat) := Rat.div_mul_cancel hM1_ne
    let s1 := (p * (M1 : Rat) - (a1 : Rat)) / (w1 : Rat)
    let s2 := (q * (M1 : Rat) - (a2 : Rat)) / (w2 : Rat)
    have hs1_mul : s1 * (w1 : Rat) = p * (M1 : Rat) - (a1 : Rat) := Rat.div_mul_cancel (by grind)
    have hs2_mul : s2 * (w2 : Rat) = q * (M1 : Rat) - (a2 : Rat) := Rat.div_mul_cancel (by grind)
    have hp_rep : ((a1 : Rat) + (w1 : Rat) * s1) / (M1 : Rat) = p :=
      rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
    have hq_rep : ((a2 : Rat) + (w2 : Rat) * s2) / (M1 : Rat) = q :=
      rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
    have hs10 : 0 ≤ s1 := rat_div_nonneg (by
      have := rat_mul_nonneg (show 0 ≤ p - (a1 : Rat) / (M1 : Rat) by grind) (by grind : (0 : Rat) ≤ (M1 : Rat))
      grind) hw1_pos
    have hs11 : s1 ≤ 1 := by
      have h := rat_div_nonneg (show 0 ≤ (b1 : Rat) - p * (M1 : Rat) by
        have := rat_mul_nonneg (show 0 ≤ (b1 : Rat) / (M1 : Rat) - p by grind) (by grind : (0 : Rat) ≤ (M1 : Rat))
        grind) hw1_pos
      have h2 : ((b1 : Rat) - p * (M1 : Rat)) / (w1 : Rat) * (w1 : Rat) = (b1 : Rat) - p * (M1 : Rat) :=
        Rat.div_mul_cancel (by grind)
      have hw : (w1 : Rat) = (b1 : Rat) - (a1 : Rat) := Rat.intCast_sub b1 a1
      have hsum : s1 + ((b1 : Rat) - p * (M1 : Rat)) / (w1 : Rat) = 1 :=
        rat_mul_right_cancel (show (w1 : Rat) ≠ 0 by grind) (by grind)
      grind
    have hs20 : 0 ≤ s2 := rat_div_nonneg (by
      have := rat_mul_nonneg (show 0 ≤ q - (a2 : Rat) / (M1 : Rat) by grind) (by grind : (0 : Rat) ≤ (M1 : Rat))
      grind) hw2_pos
    have hs21 : s2 ≤ 1 := by
      have h := rat_div_nonneg (show 0 ≤ (b2 : Rat) - q * (M1 : Rat) by
        have := rat_mul_nonneg (show 0 ≤ (b2 : Rat) / (M1 : Rat) - q by grind) (by grind : (0 : Rat) ≤ (M1 : Rat))
        grind) hw2_pos
      have h2 : ((b2 : Rat) - q * (M1 : Rat)) / (w2 : Rat) * (w2 : Rat) = (b2 : Rat) - q * (M1 : Rat) :=
        Rat.div_mul_cancel (by grind)
      have hw : (w2 : Rat) = (b2 : Rat) - (a2 : Rat) := Rat.intCast_sub b2 a2
      have hsum : s2 + ((b2 : Rat) - q * (M1 : Rat)) / (w2 : Rat) = 1 :=
        rat_mul_right_cancel (show (w2 : Rat) ≠ 0 by grind) (by grind)
      grind
    have bRL := inSeg_bounds hRL
    have bRH := inSeg_bounds hRH
    have bQL := inSeg_bounds hQL
    have bQH := inSeg_bounds hQH
    let rA := a1 * a2; let rB := w1 * a2; let rC := a1 * w2; let rD := w1 * w2
    let qA := (a1 + a2) * M1 - rA; let qB := w1 * M1 - rB; let qC := w2 * M1 - rC; let qD := -rD
    let rLo := a1 * a2; let rHi := b1 * b2
    let qLo := (a1 + a2) * M1 - rLo; let qHi := (b1 + b2) * M1 - rHi
    have hr_lt : rLo < rHi := by
      have h1 : 0 < (b1 - a1) * b2 := Int.mul_pos (by omega) (by omega)
      have h2 : 0 ≤ a1 * (b2 - a2) := Int.mul_nonneg ha1_0 (by omega)
      have hid : rHi - rLo = (b1 - a1) * b2 + a1 * (b2 - a2) := by grind
      omega
    have hq_lt : qLo < qHi := by
      have h1 : 0 ≤ (b1 - a1) * (M1 - b2) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 < (b2 - a2) * (M1 - a1) := Int.mul_pos (by omega) (by omega)
      have hid : qHi - qLo = (b1 - a1) * (M1 - b2) + (b2 - a2) * (M1 - a1) := by grind
      omega
    let dr : Int := if (iRL == iRH) then 1 else rHi - rLo
    let dq : Int := if (iQL == iQH) then 1 else qHi - qLo
    have hdr_pos : (0 : Int) < dr := by
      change (0 : Int) < if (iRL == iRH) then 1 else rHi - rLo
      split <;> omega
    have hdq_pos : (0 : Int) < dq := by
      change (0 : Int) < if (iQL == iQH) then 1 else qHi - qLo
      split <;> omega
    let scale : Int := dr * dq
    have hscale_int_pos : (0 : Int) < scale := Int.mul_pos hdr_pos hdq_pos
    have hscale_pos : (0 : Rat) < (scale : Rat) := intCast_lt hscale_int_pos
    have hM2_ne : (M1 : Rat) * (M1 : Rat) ≠ 0 := by have := rat_M2_pos; grind
    have hpq_rep : ((rA : Rat) + (rB : Rat) * s1 + (rC : Rat) * s2 + (rD : Rat) * s1 * s2) / ((M1 : Rat) * (M1 : Rat)) = p * q := by
      have h1 : (a1 : Rat) + (w1 : Rat) * s1 = p * (M1 : Rat) := by grind
      have h2 : (a2 : Rat) + (w2 : Rat) * s2 = q * (M1 : Rat) := by grind
      have hrA : (rA : Rat) = (a1 : Rat) * (a2 : Rat) := Rat.intCast_mul a1 a2
      have hrB : (rB : Rat) = (w1 : Rat) * (a2 : Rat) := Rat.intCast_mul w1 a2
      have hrC : (rC : Rat) = (a1 : Rat) * (w2 : Rat) := Rat.intCast_mul a1 w2
      have hrD : (rD : Rat) = (w1 : Rat) * (w2 : Rat) := Rat.intCast_mul w1 w2
      apply rat_mul_right_cancel hM2_ne
      rw [Rat.div_mul_cancel hM2_ne, hrA, hrB, hrC, hrD]; grind
    have hqpq_rep : ((qA : Rat) + (qB : Rat) * s1 + (qC : Rat) * s2 + (qD : Rat) * s1 * s2) / ((M1 : Rat) * (M1 : Rat)) = p + q - p * q := by
      have h1 : (a1 : Rat) + (w1 : Rat) * s1 = p * (M1 : Rat) := by grind
      have h2 : (a2 : Rat) + (w2 : Rat) * s2 = q * (M1 : Rat) := by grind
      have hqA : (qA : Rat) = ((a1 : Rat) + (a2 : Rat)) * (M1 : Rat) - (a1 : Rat) * (a2 : Rat) := by
        simp only [qA, rA, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add]
      have hqB : (qB : Rat) = (w1 : Rat) * (M1 : Rat) - (w1 : Rat) * (a2 : Rat) := by
        simp only [qB, rB, Rat.intCast_sub, Rat.intCast_mul]
      have hqC : (qC : Rat) = (w2 : Rat) * (M1 : Rat) - (a1 : Rat) * (w2 : Rat) := by
        simp only [qC, rC, Rat.intCast_sub, Rat.intCast_mul]
      have hqD : (qD : Rat) = -((w1 : Rat) * (w2 : Rat)) := by
        simp only [qD, rD, Rat.intCast_neg, Rat.intCast_mul]
      apply rat_mul_right_cancel hM2_ne
      rw [Rat.div_mul_cancel hM2_ne, hqA, hqB, hqC, hqD]; grind
    have hmul_div : ∀ x y : Rat, (x / (M1 : Rat)) * (y / (M1 : Rat)) = (x * y) / ((M1 : Rat) * (M1 : Rat)) := by
      intro x y
      apply rat_mul_right_cancel hM2_ne
      rw [Rat.div_mul_cancel hM2_ne]
      have hx : x / (M1 : Rat) * (M1 : Rat) = x := Rat.div_mul_cancel hM1_ne
      have hy : y / (M1 : Rat) * (M1 : Rat) = y := Rat.div_mul_cancel hM1_ne
      have hprod : (x / (M1 : Rat) * (y / (M1 : Rat))) * ((M1 : Rat) * (M1 : Rat)) =
          (x / (M1 : Rat) * (M1 : Rat)) * (y / (M1 : Rat) * (M1 : Rat)) := by grind
      rw [hprod, hx, hy]
    have hpq_lo : (rLo : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ p * q := by
      have ha1r : (0 : Rat) ≤ (a1 : Rat) / (M1 : Rat) := rat_div_nonneg (intCast_le ha1_0) hM1_pos
      have hq0 : (0 : Rat) ≤ q := by
        have := rat_div_nonneg (intCast_le ha2_0) hM1_pos; grind
      have m1 := rat_mul_nonneg (show 0 ≤ p - (a1 : Rat) / (M1 : Rat) by grind) hq0
      have m2 := rat_mul_nonneg ha1r (show 0 ≤ q - (a2 : Rat) / (M1 : Rat) by grind)
      have hrL : (rLo : Rat) = (a1 : Rat) * (a2 : Rat) := Rat.intCast_mul a1 a2
      rw [hrL, ← hmul_div]; grind
    have hpq_hi : p * q ≤ (rHi : Rat) / ((M1 : Rat) * (M1 : Rat)) := by
      have hb2_0 : (0 : Int) ≤ b2 := Int.le_trans ha2_0 (Int.le_of_lt hab2)
      have hb2r : (0 : Rat) ≤ (b2 : Rat) / (M1 : Rat) := rat_div_nonneg (intCast_le hb2_0) hM1_pos
      have hp0 : (0 : Rat) ≤ p := by
        have := rat_div_nonneg (intCast_le ha1_0) hM1_pos; grind
      have m1 := rat_mul_nonneg (show 0 ≤ (b1 : Rat) / (M1 : Rat) - p by grind) hb2r
      have m2 := rat_mul_nonneg hp0 (show 0 ≤ (b2 : Rat) / (M1 : Rat) - q by grind)
      have hrH : (rHi : Rat) = (b1 : Rat) * (b2 : Rat) := Rat.intCast_mul b1 b2
      rw [hrH, ← hmul_div]; grind
    have hqpq_lo : (qLo : Rat) / ((M1 : Rat) * (M1 : Rat)) ≤ p + q - p * q := by
      have h1m : 0 ≤ 1 - (a1 : Rat) / (M1 : Rat) := by
        have : (a1 : Rat) ≤ (M1 : Rat) := intCast_le (Int.le_trans (Int.le_of_lt hab1) hb1_m)
        have h := rat_div_nonneg (show 0 ≤ (M1 : Rat) - (a1 : Rat) by grind) hM1_pos
        have hrew : ((M1 : Rat) - (a1 : Rat)) / (M1 : Rat) = 1 - (a1 : Rat) / (M1 : Rat) :=
          rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
        rw [← hrew]; exact h
      have h1q : 0 ≤ 1 - q := by
        have : (b2 : Rat) ≤ (M1 : Rat) := intCast_le hb2_m
        have h := rat_div_nonneg (show 0 ≤ (M1 : Rat) - (b2 : Rat) by grind) hM1_pos
        have hrew : ((M1 : Rat) - (b2 : Rat)) / (M1 : Rat) = 1 - (b2 : Rat) / (M1 : Rat) :=
          rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
        rw [hrew] at h; grind
      have m1 := rat_mul_nonneg (show 0 ≤ p - (a1 : Rat) / (M1 : Rat) by grind) h1q
      have m2 := rat_mul_nonneg h1m (show 0 ≤ q - (a2 : Rat) / (M1 : Rat) by grind)
      have hqL_eq : (qLo : Rat) / ((M1 : Rat) * (M1 : Rat)) =
          (a1 : Rat) / (M1 : Rat) + (a2 : Rat) / (M1 : Rat) - (a1 : Rat) / (M1 : Rat) * ((a2 : Rat) / (M1 : Rat)) := by
        have hqL : (qLo : Rat) = ((a1 : Rat) + (a2 : Rat)) * (M1 : Rat) - (a1 : Rat) * (a2 : Rat) := by
          simp only [qLo, rLo, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add]
        apply rat_mul_right_cancel hM2_ne
        rw [Rat.div_mul_cancel hM2_ne, hqL, hmul_div]
        have hx1 : ((a1 : Rat) / (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) = (a1 : Rat) * (M1 : Rat) := by
          rw [← Rat.mul_assoc, ha1_div]
        have hx2 : ((a2 : Rat) / (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) = (a2 : Rat) * (M1 : Rat) := by
          rw [← Rat.mul_assoc, ha2_div]
        have hx3 : ((a1 : Rat) * (a2 : Rat)) / ((M1 : Rat) * (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) =
            (a1 : Rat) * (a2 : Rat) := Rat.div_mul_cancel hM2_ne
        grind
      rw [hqL_eq]; grind
    have hqpq_hi : p + q - p * q ≤ (qHi : Rat) / ((M1 : Rat) * (M1 : Rat)) := by
      have h1m : 0 ≤ 1 - (b2 : Rat) / (M1 : Rat) := by
        have : (b2 : Rat) ≤ (M1 : Rat) := intCast_le hb2_m
        have h := rat_div_nonneg (show 0 ≤ (M1 : Rat) - (b2 : Rat) by grind) hM1_pos
        have hrew : ((M1 : Rat) - (b2 : Rat)) / (M1 : Rat) = 1 - (b2 : Rat) / (M1 : Rat) :=
          rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
        rw [← hrew]; exact h
      have h1p : 0 ≤ 1 - p := by
        have : (b1 : Rat) ≤ (M1 : Rat) := intCast_le hb1_m
        have h := rat_div_nonneg (show 0 ≤ (M1 : Rat) - (b1 : Rat) by grind) hM1_pos
        have hrew : ((M1 : Rat) - (b1 : Rat)) / (M1 : Rat) = 1 - (b1 : Rat) / (M1 : Rat) :=
          rat_mul_right_cancel hM1_ne (by rw [Rat.div_mul_cancel hM1_ne]; grind)
        rw [hrew] at h; grind
      have m1 := rat_mul_nonneg (show 0 ≤ (b1 : Rat) / (M1 : Rat) - p by grind) h1m
      have m2 := rat_mul_nonneg h1p (show 0 ≤ (b2 : Rat) / (M1 : Rat) - q by grind)
      have hqH_eq : (qHi : Rat) / ((M1 : Rat) * (M1 : Rat)) =
          (b1 : Rat) / (M1 : Rat) + (b2 : Rat) / (M1 : Rat) - (b1 : Rat) / (M1 : Rat) * ((b2 : Rat) / (M1 : Rat)) := by
        have hqH : (qHi : Rat) = ((b1 : Rat) + (b2 : Rat)) * (M1 : Rat) - (b1 : Rat) * (b2 : Rat) := by
          simp only [qHi, rHi, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add]
        apply rat_mul_right_cancel hM2_ne
        rw [Rat.div_mul_cancel hM2_ne, hqH, hmul_div]
        have hx1 : ((b1 : Rat) / (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) = (b1 : Rat) * (M1 : Rat) := by
          rw [← Rat.mul_assoc, hb1_div]
        have hx2 : ((b2 : Rat) / (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) = (b2 : Rat) * (M1 : Rat) := by
          rw [← Rat.mul_assoc, hb2_div]
        have hx3 : ((b1 : Rat) * (b2 : Rat)) / ((M1 : Rat) * (M1 : Rat)) * ((M1 : Rat) * (M1 : Rat)) =
            (b1 : Rat) * (b2 : Rat) := Rat.div_mul_cancel hM2_ne
        grind
      rw [hqH_eq]; grind
    -- Compute m_eval before introducing R and Q
    let colK : Int := 4194304 * S * scale
    let m00 := colK * ((a1 + a2) * M1 - 2 * rA)
    let m10 := colK * (w1 * M1 - 2 * rB)
    let m01 := colK * (w2 * M1 - 2 * rC)
    let m11 := colK * (-2 * rD)
    have hm_eval : (m00 : Rat) + (m10 : Rat) * s1 + (m01 : Rat) * s2 + (m11 : Rat) * s1 * s2 =
        (scale : Rat) * (F2cu : Rat) * (S : Rat) * (p + q - 2 * p * q) := by
      have hM1_ne : (M1 : Rat) ≠ 0 := by grind
      have h1 : (a1 : Rat) + (w1 : Rat) * s1 = p * (M1 : Rat) := by
        have := congrArg (· * (M1 : Rat)) hp_rep
        rw [Rat.div_mul_cancel hM1_ne] at this; exact this
      have h2 : (a2 : Rat) + (w2 : Rat) * s2 = q * (M1 : Rat) := by
        have := congrArg (· * (M1 : Rat)) hq_rep
        rw [Rat.div_mul_cancel hM1_ne] at this; exact this
      have hcol : (colK : Rat) * ((M1 : Rat) * (M1 : Rat)) = (scale : Rat) * (F2cu : Rat) * (S : Rat) := by
        have hc : colK * (M1 * M1) = scale * F2cu * S := by
          have : (4194304 : Int) * (M1 * M1) = F2cu := by decide
          change 4194304 * S * scale * (M1 * M1) = scale * F2cu * S
          rw [← this]; grind
        have hcr := congrArg (fun z : Int => (z : Rat)) hc
        simp only [Rat.intCast_mul] at hcr; exact hcr
      have hlin : (m00 : Rat) + (m10 : Rat) * s1 + (m01 : Rat) * s2 + (m11 : Rat) * s1 * s2 =
          (colK : Rat) * (((a1 : Rat) + (w1 : Rat) * s1 + ((a2 : Rat) + (w2 : Rat) * s2)) * (M1 : Rat) -
          2 * (((a1 : Rat) + (w1 : Rat) * s1) * ((a2 : Rat) + (w2 : Rat) * s2))) := by
        have hm00 : (m00 : Rat) = (colK : Rat) * (((a1 : Rat) + (a2 : Rat)) * (M1 : Rat) - 2 * ((a1 : Rat) * (a2 : Rat))) := by
          simp only [m00, rA, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat]
        have hm10 : (m10 : Rat) = (colK : Rat) * ((w1 : Rat) * (M1 : Rat) - 2 * ((w1 : Rat) * (a2 : Rat))) := by
          simp only [m10, rB, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat]
        have hm01 : (m01 : Rat) = (colK : Rat) * ((w2 : Rat) * (M1 : Rat) - 2 * ((a1 : Rat) * (w2 : Rat))) := by
          simp only [m01, rC, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat]
        have hm11 : (m11 : Rat) = (colK : Rat) * (-(2 * ((w1 : Rat) * (w2 : Rat)))) := by
          simp only [m11, rD, Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_ofNat]; grind
        rw [hm00, hm10, hm01, hm11]; grind
      rw [hlin, h1, h2]
      have hfact : (p * (M1 : Rat) + q * (M1 : Rat)) * (M1 : Rat) - 2 * (p * (M1 : Rat) * (q * (M1 : Rat))) =
          ((M1 : Rat) * (M1 : Rat)) * (p + q - 2 * p * q) := by grind
      rw [hfact, ← Rat.mul_assoc, hcol]
    let R := if (iRL == iRH) then poly3Mat iRL rA rB rC rD scale else secantMat iRL iRH rLo rHi rA rB rC rD dq
    have hR_le : evalMat4 R s1 s2 ≤ (scale : Rat) * (F2cu : Rat) * (S : Rat) * h (p * q) := by
      change evalMat4 (if (iRL == iRH) then poly3Mat iRL rA rB rC rD scale else secantMat iRL iRH rLo rHi rA rB rC rD dq) s1 s2 ≤ _
      split
      · rename_i heq
        have hi : iRL = iRH := beq_iff_eq.mp heq
        rw [poly3Mat_eval, hpq_rep]
        have hkl : knotQ iRL ≤ p * q := by grind
        have hkr : p * q ≤ knotQ (iRL + 1) := by rw [hi]; grind
        rw [h_eq_piece bRL.1 hkl hkr]; grind
      · rename_i hne
        rw [secantMat_eval, evalPolyScaled_eq bRL.1 bRL.2.1 bRL.2.2.1, evalPolyScaled_eq bRH.1 bRH.2.1 bRH.2.2.1]
        have hdr_eq : dr = rHi - rLo := ite_eq_right (fun h => absurd h hne)
        have hM2_pos : (0 : Rat) < (M1 : Rat) * (M1 : Rat) := rat_M2_pos
        have hM2_ne : (M1 : Rat) * (M1 : Rat) ≠ 0 := by grind
        have hsec := h_secant_le (a := (rLo : Rat) / ((M1 : Rat) * (M1 : Rat)))
          (b := (rHi : Rat) / ((M1 : Rat) * (M1 : Rat))) (x := p * q)
          bRL.2.2.2.2.2.1 (rat_div_lt_div_of_pos (intCast_lt hr_lt) hM2_pos)
          bRH.2.2.2.2.2.2 hpq_lo hpq_hi
        have hrv : (rA : Rat) + (rB : Rat) * s1 + (rC : Rat) * s2 + (rD : Rat) * s1 * s2 = p * q * ((M1 : Rat) * (M1 : Rat)) := by
          have := congrArg (· * ((M1 : Rat) * (M1 : Rat))) hpq_rep
          rw [Rat.div_mul_cancel hM2_ne] at this; exact this
        have hsc : (scale : Rat) = ((rHi : Rat) - (rLo : Rat)) * (dq : Rat) := by
          have h1 : scale = (rHi - rLo) * dq := by change dr * dq = _; rw [hdr_eq]
          rw [h1, Rat.intCast_mul, Rat.intCast_sub]
        have hfac : 0 ≤ (dq : Rat) * ((F2cu : Rat) * (S : Rat)) :=
          rat_mul_nonneg (intCast_le (Int.le_of_lt hdq_pos)) (rat_mul_nonneg (by have := rat_F2cu_pos; grind) (by have := rat_S_pos; grind))
        have hsec' : (((rHi : Rat) / ((M1 : Rat) * (M1 : Rat)) - (p * q * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat))) *
            h ((rLo : Rat) / ((M1 : Rat) * (M1 : Rat))) +
            ((p * q * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat)) - (rLo : Rat) / ((M1 : Rat) * (M1 : Rat))) *
            h ((rHi : Rat) / ((M1 : Rat) * (M1 : Rat)))) ≤
            ((rHi : Rat) / ((M1 : Rat) * (M1 : Rat)) - (rLo : Rat) / ((M1 : Rat) * (M1 : Rat))) * h (p * q) := by
          have hcancel : (p * q * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat)) = p * q := by
            rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hM2_ne, Rat.mul_one]
          rw [hcancel]; exact hsec
        have hbd := secant_scaled_le hsec' hM2_pos hfac
        rw [hrv, hsc]
        have h1 : ((rHi : Rat) - (rLo : Rat)) * (dq : Rat) * ((F2cu : Rat) * (S : Rat)) * h (p * q) =
            ((rHi : Rat) - (rLo : Rat)) * (dq : Rat) * (F2cu : Rat) * (S : Rat) * h (p * q) := by
          simp only [Rat.mul_assoc]
        rw [← h1]; exact hbd
    let Q := if (iQL == iQH) then poly3Mat iQL qA qB qC qD scale else secantMat iQL iQH qLo qHi qA qB qC qD dr
    have hQ_le : evalMat4 Q s1 s2 ≤ (scale : Rat) * (F2cu : Rat) * (S : Rat) * h (p + q - p * q) := by
      change evalMat4 (if (iQL == iQH) then poly3Mat iQL qA qB qC qD scale else secantMat iQL iQH qLo qHi qA qB qC qD dr) s1 s2 ≤ _
      split
      · rename_i heq
        have hi : iQL = iQH := beq_iff_eq.mp heq
        rw [poly3Mat_eval, hqpq_rep]
        have hkl : knotQ iQL ≤ p + q - p * q := by grind
        have hkr : p + q - p * q ≤ knotQ (iQL + 1) := by rw [hi]; grind
        rw [h_eq_piece bQL.1 hkl hkr]; grind
      · rename_i hne
        rw [secantMat_eval, evalPolyScaled_eq bQL.1 bQL.2.1 bQL.2.2.1, evalPolyScaled_eq bQH.1 bQH.2.1 bQH.2.2.1]
        have hdq_eq : dq = qHi - qLo := ite_eq_right (fun h => absurd h hne)
        have hM2_pos : (0 : Rat) < (M1 : Rat) * (M1 : Rat) := rat_M2_pos
        have hsec := h_secant_le (a := (qLo : Rat) / ((M1 : Rat) * (M1 : Rat)))
          (b := (qHi : Rat) / ((M1 : Rat) * (M1 : Rat))) (x := p + q - p * q)
          bQL.2.2.2.2.2.1 (rat_div_lt_div_of_pos (intCast_lt hq_lt) hM2_pos)
          bQH.2.2.2.2.2.2 hqpq_lo hqpq_hi
        have hqv : (qA : Rat) + (qB : Rat) * s1 + (qC : Rat) * s2 + (qD : Rat) * s1 * s2 = (p + q - p * q) * ((M1 : Rat) * (M1 : Rat)) := by
          have := congrArg (· * ((M1 : Rat) * (M1 : Rat))) hqpq_rep
          rw [Rat.div_mul_cancel hM2_ne] at this; exact this
        have hsc : (scale : Rat) = ((qHi : Rat) - (qLo : Rat)) * (dr : Rat) := by
          have h1 : scale = (qHi - qLo) * dr := by change dr * dq = _; rw [hdq_eq, Int.mul_comm]
          rw [h1, Rat.intCast_mul, Rat.intCast_sub]
        have hfac : 0 ≤ (dr : Rat) * ((F2cu : Rat) * (S : Rat)) :=
          rat_mul_nonneg (intCast_le (Int.le_of_lt hdr_pos)) (rat_mul_nonneg (by have := rat_F2cu_pos; grind) (by have := rat_S_pos; grind))
        have hsec' : (((qHi : Rat) / ((M1 : Rat) * (M1 : Rat)) - ((p + q - p * q) * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat))) *
            h ((qLo : Rat) / ((M1 : Rat) * (M1 : Rat))) +
            (((p + q - p * q) * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat)) - (qLo : Rat) / ((M1 : Rat) * (M1 : Rat))) *
            h ((qHi : Rat) / ((M1 : Rat) * (M1 : Rat)))) ≤
            ((qHi : Rat) / ((M1 : Rat) * (M1 : Rat)) - (qLo : Rat) / ((M1 : Rat) * (M1 : Rat))) * h (p + q - p * q) := by
          have hcancel : ((p + q - p * q) * ((M1 : Rat) * (M1 : Rat))) / ((M1 : Rat) * (M1 : Rat)) = p + q - p * q := by
            rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hM2_ne, Rat.mul_one]
          rw [hcancel]; exact hsec
        have hbd := secant_scaled_le hsec' hM2_pos hfac
        rw [hqv, hsc]
        have h1 : ((qHi : Rat) - (qLo : Rat)) * (dr : Rat) * ((F2cu : Rat) * (S : Rat)) * h (p + q - p * q) =
            ((qHi : Rat) - (qLo : Rat)) * (dr : Rat) * (F2cu : Rat) * (S : Rat) * h (p + q - p * q) := by
          simp only [Rat.mul_assoc]
        rw [← h1]; exact hbd
    have hshp := shift1_eval k1 a1 w1 s1
    have hshq := shift1_eval k2 a2 w2 s2
    dsimp only at hshp hshq
    rw [hp_rep, ← h_eq_piece hk1 hp_k1_l hp_k1_r] at hshp
    rw [hq_rep, ← h_eq_piece hk2 hq_k2_l hq_k2_r] at hshq
    intro hchk
    have hmat_nn := okMat4_sound (M := ⟨
      m00 - scale * ((shift1 k1 a1 w1).1 + (shift1 k2 a2 w2).1) + R.a00 + Q.a00,
      m01 - scale * (shift1 k2 a2 w2).2.1 + R.a01 + Q.a01,
      -scale * (shift1 k2 a2 w2).2.2.1 + R.a02 + Q.a02,
      -scale * (shift1 k2 a2 w2).2.2.2 + R.a03 + Q.a03,
      m10 - scale * (shift1 k1 a1 w1).2.1 + R.a10 + Q.a10,
      m11 + R.a11 + Q.a11, R.a12 + Q.a12, R.a13 + Q.a13,
      -scale * (shift1 k1 a1 w1).2.2.1 + R.a20 + Q.a20,
      R.a21 + Q.a21, R.a22 + Q.a22, R.a23 + Q.a23,
      -scale * (shift1 k1 a1 w1).2.2.2 + R.a30 + Q.a30,
      R.a31 + Q.a31, R.a32 + Q.a32, R.a33 + Q.a33⟩) hchk hs10 hs11 hs20 hs21
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg] at hmat_nn
    exact leaf_finish hscale_pos rat_F2cu_pos rat_S_pos hmat_nn hm_eval hshp hshq hR_le hQ_le

private theorem checkTree_sound (t : SubdivTree) :
    ∀ (a1 b1 a2 b2 : Int) (k1 k2 : Nat),
    k1 < 68 → k2 < 68 →
    0 ≤ a1 → a1 ≤ b1 → b1 ≤ M1 → 0 ≤ a2 → a2 ≤ b2 → b2 ≤ M1 →
    checkTree a1 b1 a2 b2 k1 k2 t = true →
    ∀ p q : Rat,
    p ≤ q → p + q ≤ 1 →
    (a1 : Rat) / (M1 : Rat) < p → p ≤ (b1 : Rat) / (M1 : Rat) →
    (a2 : Rat) / (M1 : Rat) ≤ q → q ≤ (b2 : Rat) / (M1 : Rat) →
    knotQ k1 ≤ p → p ≤ knotQ (k1 + 1) →
    knotQ k2 ≤ q → q ≤ knotQ (k2 + 1) →
    h p + h q - h (p * q) - h (p + q - p * q) ≤ p + q - 2 * p * q := by
  induction t with
  | out =>
    intro a1 b1 a2 b2 _ _ _ _ _ _ _ _ _ _ hchk p q hpq hpq1 hpl _ hql hqr _ _ _ _
    simp only [checkTree, Bool.or_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with h1 | h2
    · have hc := intCast_le h1
      unfold M1 at hpl hqr; grind
    · have hc := intCast_le h2
      rw [Rat.intCast_add] at hc
      have h8 : ((8192 : Int) : Rat) = 8192 := rfl
      rw [h8] at hc
      unfold M1 at hpl hql; grind
  | leaf iRL iRH iQL iQH =>
    intro a1 b1 a2 b2 k1 k2 hk1 hk2 ha1 _ hb1 ha2 _ hb2 hchk p q _ _ hpl hpr hql hqr hk1l hk1r hk2l hk2r
    exact checkLeafBox_sound hk1 hk2 ha1 hb1 ha2 hb2 hchk (by grind) hpr hql hqr hk1l hk1r hk2l hk2r
  | sx l r ihl ihr =>
    intro a1 b1 a2 b2 k1 k2 hk1 hk2 ha1 hab1 hb1 ha2 hab2 hb2 hchk p q hpq hpq1 hpl hpr hql hqr hk1l hk1r hk2l hk2r
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hmid, hl⟩, hr⟩
    let m := (a1 + b1) / 2
    have hm_le : m ≤ M1 := by omega
    have hm_ge : 0 ≤ m := by omega
    have hm_a : a1 ≤ m := by omega
    have hm_b : m ≤ b1 := by omega
    by_cases hpm : p ≤ (m : Rat) / (M1 : Rat)
    · exact ihl a1 m a2 b2 k1 k2 hk1 hk2 ha1 hm_a hm_le ha2 hab2 hb2 hl p q hpq hpq1 hpl hpm hql hqr hk1l hk1r hk2l hk2r
    · exact ihr m b1 a2 b2 k1 k2 hk1 hk2 hm_ge hm_b hb1 ha2 hab2 hb2 hr p q hpq hpq1 (by grind) hpr hql hqr hk1l hk1r hk2l hk2r
  | sy l r ihl ihr =>
    intro a1 b1 a2 b2 k1 k2 hk1 hk2 ha1 hab1 hb1 ha2 hab2 hb2 hchk p q hpq hpq1 hpl hpr hql hqr hk1l hk1r hk2l hk2r
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hmid, hl⟩, hr⟩
    let m := (a2 + b2) / 2
    have hm_le : m ≤ M1 := by omega
    have hm_ge : 0 ≤ m := by omega
    have hm_a : a2 ≤ m := by omega
    have hm_b : m ≤ b2 := by omega
    by_cases hqm : q ≤ (m : Rat) / (M1 : Rat)
    · exact ihl a1 b1 a2 m k1 k2 hk1 hk2 ha1 hab1 hb1 ha2 hm_a hm_le hl p q hpq hpq1 hpl hpr hql hqm hk1l hk1r hk2l hk2r
    · exact ihr a1 b1 m b2 k1 k2 hk1 hk2 ha1 hab1 hb1 hm_ge hm_b hb2 hr p q hpq hpq1 hpl hpr (by grind) hqr hk1l hk1r hk2l hk2r

private theorem h_pp_tri {p q : Rat}
    (hp0 : 0 < p) (hpq : p ≤ q) (hpq1 : p + q ≤ 1) :
    h p + h q - h (p * q) - h (p + q - p * q) ≤ p + q - 2 * p * q := by
  have ⟨hk1_68, hk1l, hk1r⟩ := findPiece_spec_pos hp0 (by grind)
  let k1 := findPiece p
  have hk1 : k1 < 34 := by
    by_cases hlt : k1 < 34
    · exact hlt
    · exfalso
      have := knotQ_mono (i := 34) (j := k1) (by omega) (by omega)
      rw [knotQ_mid] at this; grind
  have ⟨hk2, hk2l, hk2r⟩ := findPiece_spec (x := q) (by grind) (by grind)
  let k2 := findPiece q
  have hchk := checkCell_of_lt k1 k2 hk1 hk2
  have ha1 : 0 ≤ knotVal k1 := by
    have := knotQ_mono (i := 0) (j := k1) (Nat.zero_le k1) (by omega)
    rw [knotQ_zero] at this; unfold knotQ at this
    have h0 : ((0 : Int) : Rat) ≤ (knotVal k1 : Rat) := by grind
    exact Rat.intCast_le_intCast.mp h0
  have hab1 : knotVal k1 ≤ knotVal (k1 + 1) := Int.le_of_lt (knotVal_lt (by omega))
  have hb1 : knotVal (k1 + 1) ≤ M1 := by
    have := knotQ_mono (i := k1 + 1) (j := 68) (by omega) (Nat.le_refl 68)
    rw [knotQ_end] at this; unfold knotQ at this
    have h1 : (knotVal (k1 + 1) : Rat) ≤ (M1 : Rat) := by unfold M1; grind
    exact Rat.intCast_le_intCast.mp h1
  have ha2 : 0 ≤ knotVal k2 := by
    have := knotQ_mono (i := 0) (j := k2) (Nat.zero_le k2) (by omega)
    rw [knotQ_zero] at this; unfold knotQ at this
    have h0 : ((0 : Int) : Rat) ≤ (knotVal k2 : Rat) := by grind
    exact Rat.intCast_le_intCast.mp h0
  have hab2 : knotVal k2 ≤ knotVal (k2 + 1) := Int.le_of_lt (knotVal_lt hk2)
  have hb2 : knotVal (k2 + 1) ≤ M1 := by
    have := knotQ_mono (i := k2 + 1) (j := 68) (by omega) (Nat.le_refl 68)
    rw [knotQ_end] at this; unfold knotQ at this
    have h1 : (knotVal (k2 + 1) : Rat) ≤ (M1 : Rat) := by unfold M1; grind
    exact Rat.intCast_le_intCast.mp h1
  exact checkTree_sound (cellTree k1 k2)
    (knotVal k1) (knotVal (k1 + 1)) (knotVal k2) (knotVal (k2 + 1))
    k1 k2 (by omega) hk2 ha1 hab1 hb1 ha2 hab2 hb2 hchk p q hpq hpq1
    (by unfold knotQ at hk1l; unfold M1; exact hk1l)
    (by unfold knotQ at hk1r; unfold M1; exact hk1r)
    (by unfold knotQ at hk2l; unfold M1; exact hk2l)
    (by unfold knotQ at hk2r; unfold M1; exact hk2r)
    (by grind) hk1r hk2l hk2r

/-- Pool–Pool independent gate inequality on all of `[0, 1]^2`. -/
theorem h_pp {p q : Rat} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    h p + h q - h (p * q) - h (p + q - p * q) ≤ p + q - 2 * p * q := by
  by_cases hpz : p = 0
  · rw [hpz, h_zero]
    have h0q : (0 : Rat) * q = 0 := by grind
    have h0q2 : (0 : Rat) + q - 0 = q := by grind
    rw [h0q, h0q2, h_zero]; grind
  by_cases hqz : q = 0
  · rw [hqz, h_zero]
    have hp0' : p * (0 : Rat) = 0 := by grind
    have hp02 : p + (0 : Rat) - 0 = p := by grind
    rw [hp0', hp02, h_zero]; grind
  by_cases hp_one : p = 1
  · rw [hp_one, h_one]
    have h1q : (1 : Rat) * q = q := by grind
    have h2q : (1 : Rat) + q - q = 1 := by grind
    rw [h1q, h2q, h_one]; grind
  by_cases hq_one : q = 1
  · rw [hq_one, h_one]
    have hp1' : p * (1 : Rat) = p := by grind
    have hp2' : p + (1 : Rat) - p = 1 := by grind
    rw [hp1', hp2', h_one]; grind
  have hpq0 : 0 ≤ p * q := rat_mul_nonneg hp0 hq0
  have hpq_le : p * q ≤ 1 := by
    have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hq0; grind
  have hqpq0 : 0 ≤ p + q - p * q := by
    have := rat_mul_nonneg hp0 (show 0 ≤ 1 - q by grind); grind
  have hqpq1 : p + q - p * q ≤ 1 := by
    have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ 1 - q by grind); grind
  by_cases hpq : p ≤ q
  · by_cases hsum : p + q ≤ 1
    · exact h_pp_tri (by grind) hpq hsum
    · have h1 := h_pp_tri (p := 1 - q) (q := 1 - p) (by grind) (by grind) (by grind)
      have hm2 : (1 - q) + (1 - p) - (1 - q) * (1 - p) = 1 - p * q := by grind
      have hm1 : (1 - q) * (1 - p) = 1 - (p + q - p * q) := by grind
      rw [h_symm hq0 hq1, h_symm hp0 hp1, hm2, hm1, h_symm hqpq0 hqpq1, h_symm hpq0 hpq_le] at h1
      grind
  · by_cases hsum : q + p ≤ 1
    · have h1 := h_pp_tri (p := q) (q := p) (by grind) (by grind) hsum
      have hm2 : q + p - q * p = p + q - p * q := by grind
      have hm1 : q * p = p * q := by grind
      rw [hm2, hm1] at h1; grind
    · have h1 := h_pp_tri (p := 1 - p) (q := 1 - q) (by grind) (by grind) (by grind)
      have hm2 : (1 - p) + (1 - q) - (1 - p) * (1 - q) = 1 - p * q := by grind
      have hm1 : (1 - p) * (1 - q) = 1 - (p + q - p * q) := by grind
      rw [h_symm hp0 hp1, h_symm hq0 hq1, hm2, hm1, h_symm hqpq0 hqpq1, h_symm hpq0 hpq_le] at h1
      grind

/-- FKG lift: positive correlation `p*q ≤ r ≤ min(p, q)` preserves the Pool–Pool gate inequality. -/
theorem h_fkg_gate {p q r : Rat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr_lo : p * q ≤ r) (hr_p : r ≤ p) (hr_q : r ≤ q) :
    h p + h q - h r - h (p + q - r) ≤ p + q - 2 * r := by
  let m := if p ≤ q then p else q
  let M := if p ≤ q then q else p
  have hm_eq : m + M = p + q := by change (if p ≤ q then p else q) + (if p ≤ q then q else p) = _; split <;> grind
  have hhm : h m + h M = h p + h q := by change h (if p ≤ q then p else q) + h (if p ≤ q then q else p) = _; split <;> grind
  have hr_m : r ≤ m := by change r ≤ if p ≤ q then p else q; split <;> grind
  have hpm_le : p * q ≤ m := by
    change p * q ≤ if p ≤ q then p else q; split
    · have := rat_mul_nonneg hp0 (show 0 ≤ 1 - q by grind); grind
    · have := rat_mul_nonneg hq0 (show 0 ≤ 1 - p by grind); grind
  have hm_M : m ≤ M := by change (if p ≤ q then p else q) ≤ if p ≤ q then q else p; split <;> grind
  have hpp := h_pp hp0 hp1 hq0 hq1
  by_cases heq : p * q = m
  · have hr_eq : r = p * q := by grind
    rw [hr_eq]; grind
  · have hden_pos : 0 < m - p * q := by grind
    have hden_ne : m - p * q ≠ 0 := by grind
    let t := (r - p * q) / (m - p * q)
    have ht0 : 0 ≤ t := rat_div_nonneg (by grind) hden_pos
    have ht_mul : t * (m - p * q) = r - p * q := Rat.div_mul_cancel hden_ne
    have ht1 : t ≤ 1 := by
      have h := rat_div_nonneg (show 0 ≤ m - r by grind) hden_pos
      have h2 : (m - r) / (m - p * q) * (m - p * q) = m - r := Rat.div_mul_cancel hden_ne
      have hsum : t + (m - r) / (m - p * q) = 1 := rat_mul_right_cancel hden_ne (by grind)
      grind
    have hr_rep : (1 - t) * (p * q) + t * m = r :=
      rat_mul_right_cancel hden_ne (by grind)
    have hs_rep : (1 - t) * (p + q - p * q) + t * M = p + q - r := by grind
    have hpq0 : 0 ≤ p * q := rat_mul_nonneg hp0 hq0
    have hpq1 : p * q ≤ 1 := by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) hq0; grind
    have hqpq0 : 0 ≤ p + q - p * q := by have := rat_mul_nonneg hp0 (show 0 ≤ 1 - q by grind); grind
    have hqpq1 : p + q - p * q ≤ 1 := by have := rat_mul_nonneg (show 0 ≤ 1 - p by grind) (show 0 ≤ 1 - q by grind); grind
    have hm0 : 0 ≤ m := by change 0 ≤ if p ≤ q then p else q; split <;> assumption
    have hm1 : m ≤ 1 := by change (if p ≤ q then p else q) ≤ 1; split <;> assumption
    have hM0 : 0 ≤ M := by change 0 ≤ if p ≤ q then q else p; split <;> assumption
    have hM1 : M ≤ 1 := by change (if p ≤ q then q else p) ≤ 1; split <;> assumption
    have hc1 := h_concave hpq0 hpq1 hm0 hm1 ht0 ht1
    have hc2 := h_concave hqpq0 hqpq1 hM0 hM1 ht0 ht1
    rw [hr_rep] at hc1
    rw [hs_rep] at hc2
    have hterm1 := rat_mul_nonneg (show 0 ≤ 1 - t by grind)
      (show 0 ≤ (p + q - 2 * (p * q)) - (h p + h q - h (p * q) - h (p + q - p * q)) by grind)
    have hterm2 := rat_mul_nonneg ht0 (show 0 ≤ M - m by grind)
    grind

end SplinePotential
